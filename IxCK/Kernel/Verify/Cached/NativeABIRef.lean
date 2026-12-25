module

public import IxCK.Kernel.Checker.NativeABI
public import IxCK.Kernel.Verify.Cached.NativeRef
public import IxCK.Kernel.Model.PartitionCoherence
public import IxCK.Kernel.Rules.ThmBlind
import IxCK.Kernel.Model.Capstone

public section

/-!
# End-to-End Refinement & ZFC Soundness for `NativeABI`

Proves that starting from `nativeEnvEmpty capHint`, folding any list of
`CFK1` chunks via `nativeEnvAddBatch` (covering `mode = 0`, `1`, and `2`,
with `env.failed = false`), and verifying every task `[0, env.tasks.size)` via
either:
* `nativeCheckBatch` (stateless per-slice cache), OR
* `nativeCheckBatchCached` (persistent worker-local `WorkerCache` threaded
  across arbitrarily ordered or repeated slices starting from
  `nativeWorkerCacheEmpty`)

returning `hi - lo` with zero error bits (`CF_CHECK_ERR_BIT` unset) implies:
* existence of certified `envCtx envMod : Env .anon` (with `EnvThmEquiv envCtx envMod`)
  corresponding to the exact decoded `Declaration .anon` list across all `CFK1` chunks;
* `Nonempty (Ix.Kernel.Cached.StrongModel V envMod)`;
* `∃ M : Ix.Kernel.Model V envMod, Ix.Kernel.Cached.ValueClauses M`;
* `no_proof_of_False` and `no_proof_of_Empty` for every constant in `envMod`
  (and in `envCtx`).

Zero `sorry`, zero `admit`, zero `maxHeartbeats` bumps, strictly
`[propext, Classical.choice, Quot.sound]`.
-/

namespace Ix.Kernel

open Ix.Kernel.Semantics Ix.Kernel.Model

universe w

/-! ## Section 1: `EnvThmSub` — theorem-value transport preserving all `Rules` (incl. `.deltaThm`) -/

/-- `EnvThmEquiv env₁ env₂` strengthened with inclusion of all erased entries in `env₂.consts`
and all closed theorem values (`env₁` stores `.bvar 0` for deferred `mode = 1`/`2` theorems
and the exact same proof term as `env₂` for synchronous `mode = 0` theorems). -/
structure EnvThmSub {md : Mode} (env₁ env₂ : Env md) : Prop where
  equiv     : EnvThmEquiv env₁ env₂
  mem_erase : ∀ c ∈ env₁.consts, ∃ c' ∈ env₂.consts, c.eraseThmVal = c'.eraseThmVal
  find_thm  : ∀ {k : Key md} {cv : ConstantVal md} {v : Expr md},
    env₁.find? k = some (.thmInfo cv v) →
    v.looseBVarsBounded 0 = true →
    env₂.find? k = some (.thmInfo cv v)

namespace EnvThmSub

theorem refl (env : Env md) : EnvThmSub env env where
  equiv     := EnvThmEquiv.refl env
  mem_erase := fun c hc => ⟨c, hc, rfl⟩
  find_thm  := fun h _ => h

theorem cons_same {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂) (c : ConstantInfo md) :
    EnvThmSub ⟨c :: env₁.consts⟩ ⟨c :: env₂.consts⟩ where
  equiv := h.equiv.cons_same c
  mem_erase := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨x, List.mem_cons_self, rfl⟩
    · obtain ⟨c', hc', heq⟩ := h.mem_erase x hx'
      exact ⟨c', List.mem_cons_of_mem c hc', heq⟩
  find_thm := fun {k cv v} hf hvb => by
    rw [Env.find?_cons] at hf ⊢
    by_cases heq : c.name = k
    · simp only [heq, ↓reduceIte] at hf ⊢; exact hf
    · simp only [heq, ↓reduceIte] at hf ⊢; exact h.find_thm hf hvb

theorem append_same {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂) :
    ∀ cs : List (ConstantInfo md), EnvThmSub ⟨cs ++ env₁.consts⟩ ⟨cs ++ env₂.consts⟩
  | [] => h
  | c :: cs => (append_same h cs).cons_same c

theorem cons_thm_bvar {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂)
    (cv : ConstantVal md) (v₂ : Expr md) :
    EnvThmSub ⟨.thmInfo cv (.bvar 0) :: env₁.consts⟩ ⟨.thmInfo cv v₂ :: env₂.consts⟩ where
  equiv := h.equiv.cons_thm_replace cv (.bvar 0) v₂
  mem_erase := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨.thmInfo cv v₂, List.mem_cons_self, rfl⟩
    · obtain ⟨c', hc', heq⟩ := h.mem_erase x hx'
      exact ⟨c', List.mem_cons_of_mem _ hc', heq⟩
  find_thm := fun {k cv' v} hf hvb => by
    rw [Env.find?_cons] at hf ⊢
    by_cases heq : cv.name = k
    · change (if cv.name = k then some (ConstantInfo.thmInfo cv (.bvar 0)) else env₁.find? k) = _ at hf
      rw [ite_eq_left heq] at hf
      have h0 : v = .bvar 0 := by cases hf; rfl
      subst h0
      exact nomatch hvb
    · change (if cv.name = k then some (ConstantInfo.thmInfo cv (.bvar 0)) else env₁.find? k) = _ at hf
      change (if cv.name = k then some (ConstantInfo.thmInfo cv v₂) else env₂.find? k) = _
      rw [ite_eq_right heq] at hf ⊢
      exact h.find_thm hf hvb

theorem find?_nonThm {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂)
    {k : Key md} {c : ConstantInfo md}
    (hf : env₁.find? k = some c) (hnt : c.isThm = false) :
    env₂.find? k = some c := by
  have he := h.equiv k
  rw [hf] at he
  cases h2 : env₂.find? k with
  | none => rw [h2] at he; exact nomatch he
  | some c' =>
    rw [h2] at he
    have he' := Option.some.inj he
    cases c <;> cases c' <;> simp_all [ConstantInfo.eraseThmVal, ConstantInfo.isThm]

theorem find?_any_same_cv {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂)
    {k : Key md} {c : ConstantInfo md} (hf : env₁.find? k = some c) :
    ∃ c', env₂.find? k = some c' ∧ c'.toConstantVal = c.toConstantVal ∧
      c'.isThm = c.isThm ∧ c'.isTowerEntry = c.isTowerEntry := by
  have he := h.equiv k
  rw [hf] at he
  cases h2 : env₂.find? k with
  | none => rw [h2] at he; exact nomatch he
  | some c' =>
    rw [h2] at he
    have he' : c.eraseThmVal = c'.eraseThmVal := Option.some.inj he
    cases c <;> cases c' <;>
      simp_all [ConstantInfo.eraseThmVal, ConstantInfo.toConstantVal, ConstantInfo.isThm,
                ConstantInfo.isTowerEntry]

theorem findProj?_eq {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂) (T : Key md) (i : Nat) :
    env₂.findProj? T i = env₁.findProj? T i :=
  (h.equiv.findProj?_eq T i).symm

theorem natLitSupported_eq {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂) :
    natLitSupported env₂ = natLitSupported env₁ := by
  have hx1 := EnvExtThmBlind.of_thmEquiv h.equiv
  have hx2 := EnvExtThmBlind.of_thmEquiv h.equiv.symm
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hn; exact hx2.natLitSupported_mono_of_erase (by rwa [natLitSupported_eraseThmVals])
  · intro hn; exact hx1.natLitSupported_mono_of_erase (by rwa [natLitSupported_eraseThmVals])

theorem strLitSupported_eq {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂) :
    strLitSupported env₂ = strLitSupported env₁ := by
  have hx1 := EnvExtThmBlind.of_thmEquiv h.equiv
  have hx2 := EnvExtThmBlind.of_thmEquiv h.equiv.symm
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hn; exact hx2.strLitSupported_mono_of_erase (by rwa [strLitSupported_eraseThmVals])
  · intro hn; exact hx1.strLitSupported_mono_of_erase (by rwa [strLitSupported_eraseThmVals])

theorem find_match_eq {α : Type} {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂)
    (k : Key md) (f : Option (ConstantInfo md) → α)
    (hthm : ∀ cv v₁ v₂, f (some (.thmInfo cv v₁)) = f (some (.thmInfo cv v₂))) :
    f (env₂.find? k) = f (env₁.find? k) := by
  have he := h.equiv k
  match h1 : env₁.find? k, h2 : env₂.find? k with
  | none, none => rfl
  | none, some _ => rw [h1, h2] at he; exact nomatch he
  | some _, none => rw [h1, h2] at he; exact nomatch he
  | some c1, some c2 =>
    rw [h1, h2] at he
    have he' := Option.some.inj he
    cases c1 <;> cases c2 <;> simp_all [ConstantInfo.eraseThmVal]
    exact hthm _ _ _

theorem punitReady_eq {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂) :
    punitReady env₂ = punitReady env₁ := by
  unfold punitReady
  let f1 : Option (ConstantInfo md) → Bool := fun
    | some (.indInfo _ _) => true | _ => false
  let f2 : Option (ConstantInfo md) → Bool := fun
    | some (.recInfo _ mI rP [r]) => mI == rP && r.nfields == 0 | _ => false
  change (f1 (env₂.find? punitName) && f2 (env₂.find? punitRecName)) =
         (f1 (env₁.find? punitName) && f2 (env₁.find? punitRecName))
  rw [h.find_match_eq punitName f1 (fun _ _ _ => rfl),
      h.find_match_eq punitRecName f2 (fun _ _ _ => rfl)]

theorem natOpStored_eq {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂) (c : Key md) :
    natOpStored env₂ c = natOpStored env₁ c :=
  h.find_match_eq c (fun o => match o with | some (.defnInfo _ _ _) => true | _ => false)
    (fun _ _ _ => rfl)

theorem natAddTyOk_eq {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂) (k : Key md) :
    Rules.natAddTyOk (env₂.find? k) = Rules.natAddTyOk (env₁.find? k) :=
  h.find_match_eq k Rules.natAddTyOk (fun _ _ _ => rfl)

theorem unfoldDefinition_eq {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂) (e : Expr md) :
    unfoldDefinition env₂ e = unfoldDefinition env₁ e := by
  unfold unfoldDefinition
  cases e.getAppFn with
  | const c us =>
    let f : Option (ConstantInfo md) → Option (Expr md) := fun
      | some (.defnInfo cv val _) =>
        if us.length = cv.levelParams.length then
          some (Expr.mkAppN (val.instantiateLevelParams cv.levelParams us) e.getAppArgs)
        else none
      | _ => none
    exact h.find_match_eq c f (fun _ _ _ => rfl)
  | _ => rfl

theorem isUnitLikeTy_eq {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂) (e : Expr md) :
    isUnitLikeTy env₂ e = isUnitLikeTy env₁ e := by
  unfold isUnitLikeTy
  cases e with
  | const c _ =>
    let f1 : Option (ConstantInfo md) → Bool := fun
      | some (.indInfo _ _) => true | _ => false
    let f2 : Option (ConstantInfo md) → Bool := fun
      | some (.recInfo _ mI rP [r]) => mI == rP && r.nfields == 0 | _ => false
    change ((c == punitName) && f1 (env₂.find? punitName) && f2 (env₂.find? punitRecName)) =
           ((c == punitName) && f1 (env₁.find? punitName) && f2 (env₁.find? punitRecName))
    rw [h.find_match_eq punitName f1 (fun _ _ _ => rfl),
        h.find_match_eq punitRecName f2 (fun _ _ _ => rfl)]
  | _ => rfl

theorem isProofFast_eq {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂) (e : Expr md) :
    isProofFast env₂.find? e = isProofFast env₁.find? e :=
  (isProofFast_of_thmEquiv (fun k => (h.equiv k).symm) e)

theorem towerSlotsAll_eq {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂) (T : Key md) (n : Nat) :
    towerSlotsAll env₂ T n = towerSlotsAll env₁ T n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [towerSlotsAll, h.findProj?_eq]

theorem recSlotsAll_eq {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂) (T : Key md) (n : Nat) :
    recSlotsAll env₂ T n = recSlotsAll env₁ T n := by
  unfold recSlotsAll
  have hgo : ∀ (l : List Nat),
      l.all (fun j => match env₂.find? (projFnName T j) with | some (.recInfo _ _ _ _) => true | _ => false) =
      l.all (fun j => match env₁.find? (projFnName T j) with | some (.recInfo _ _ _ _) => true | _ => false) := by
    intro l
    induction l with
    | nil => rfl
    | cons j js ih =>
      simp only [List.all_cons, ih]
      exact congrArg (· && _) (h.find_match_eq (projFnName T j)
        (fun o => match o with | some (.recInfo _ _ _ _) => true | _ => false)
        (fun _ _ _ => rfl))
  exact hgo (List.range n)

theorem etaProjs_eq {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂)
    (T : Key md) (us : List Level) (targs : List (Expr md)) (b : Expr md) (nF : Nat) :
    etaProjs env₂ T us targs b nF = etaProjs env₁ T us targs b nF := by
  unfold etaProjs; rw [h.towerSlotsAll_eq]

theorem etaFabArgsE_eq {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂)
    (T : Key md) (ust : List Level) (targs : List (Expr md)) (major : Expr md) (nF : Nat) :
    etaFabArgsE env₂ T ust targs major nF = etaFabArgsE env₁ T ust targs major nF := by
  unfold etaFabArgsE; rw [h.etaProjs_eq]

theorem natOpGuardInv {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂)
    (hg : NatOpGuardInv env₂) : NatOpGuardInv env₁ := by
  intro c hc hs
  have hs2 : natOpStored env₂ c = true := by rwa [h.natOpStored_eq c]
  have hgu2 := hg c hc hs2
  have hgeq : natOpGuard env₂ c = natOpGuard env₁ c := by
    unfold natOpGuard
    rw [h.natLitSupported_eq]
    have hgo : ∀ (l : List (Key md)),
        l.all (fun n => match env₂.find? n with
          | some (.defnInfo cv _ _) => cv.levelParams.isEmpty | _ => false) =
        l.all (fun n => match env₁.find? n with
          | some (.defnInfo cv _ _) => cv.levelParams.isEmpty | _ => false) := by
      intro l
      induction l with
      | nil => rfl
      | cons n ns ih =>
        simp only [List.all_cons, ih]
        exact congrArg (· && _) (h.find_match_eq n (fun o => match o with
          | some (.defnInfo cv _ _) => cv.levelParams.isEmpty | _ => false) (fun _ _ _ => rfl))
    have htail :
        (if c = natBeqName || c = natBleName || natDivModNames.contains c then
          (match env₂.find? boolTrueName with
            | some ci => ci.toConstantVal.levelParams.isEmpty | none => false) &&
          (match env₂.find? boolFalseName with
            | some ci => ci.toConstantVal.levelParams.isEmpty | none => false)
         else true) =
        (if c = natBeqName || c = natBleName || natDivModNames.contains c then
          (match env₁.find? boolTrueName with
            | some ci => ci.toConstantVal.levelParams.isEmpty | none => false) &&
          (match env₁.find? boolFalseName with
            | some ci => ci.toConstantVal.levelParams.isEmpty | none => false)
         else true) := by
      let fB : Option (ConstantInfo md) → Bool := fun
        | some ci => ci.toConstantVal.levelParams.isEmpty | none => false
      split
      · have h1 := h.find_match_eq boolTrueName fB (fun _ _ _ => rfl)
        have h2 := h.find_match_eq boolFalseName fB (fun _ _ _ => rfl)
        exact congr (congrArg (· && ·) h1) h2
      · rfl
    exact congr (congrArg (· && ·) (congrArg (natLitSupported env₁ && ·) (hgo (natOpDeps c)))) htail
  rwa [← hgeq]

theorem recCtorsResolved {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂)
    (hrc : RecCtorsResolved env₂) : RecCtorsResolved env₁ := by
  intro c hc cv mI rP rules hrec rl hrl
  obtain ⟨c', hc', heq⟩ := h.mem_erase c hc
  subst hrec
  have hc'eq : c' = .recInfo cv mI rP rules := by
    cases c' <;> simp [ConstantInfo.eraseThmVal] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq; rfl
  subst hc'eq
  have hsome := hrc _ hc' cv mI rP rules rfl rl hrl
  rwa [h.equiv.find?_isSome rl.ctor]

theorem envWF {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂)
    (hwf : EnvWF env₂) : EnvWF env₁ := by
  intro c hc
  obtain ⟨c', hc', heq⟩ := h.mem_erase c hc
  have hcw := hwf c' hc'
  have hcr := h.equiv.constsResolve_eq
  have hcv : c.toConstantVal = c'.toConstantVal := by
    cases c <;> cases c' <;> simp_all [ConstantInfo.eraseThmVal, ConstantInfo.toConstantVal]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcv]; exact hcw.1
  · rw [hcv]; exact hcw.2.1
  · rw [hcv, hcr]; exact hcw.2.2.1
  · rw [hcv]; exact hcw.2.2.2.1
  · intro cv v hint hce
    subst hce
    have hc'eq : c' = .defnInfo cv v hint := by
      cases c' <;> simp [ConstantInfo.eraseThmVal] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq; rfl
    obtain ⟨hf, hl, hres, hb⟩ := hcw.2.2.2.2.1 cv v hint hc'eq
    exact ⟨hf, hl, by rwa [hcr], hb⟩
  · intro cv mI rP rules hce r hr
    subst hce
    have hc'eq : c' = .recInfo cv mI rP rules := by
      cases c' <;> simp [ConstantInfo.eraseThmVal] at heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq; rfl
    obtain ⟨hf, hl, hres, hb, hnest⟩ := hcw.2.2.2.2.2.1 cv mI rP rules hc'eq r hr
    refine ⟨hf, hl, by rwa [hcr], hb, fun lvls pins hfi => ?_⟩
    obtain ⟨hle, hlv, hpins, hrest⟩ := hnest lvls pins hfi
    exact ⟨hle, hlv, fun pin hp =>
      let ⟨pf, pl, pr, pb⟩ := hpins pin hp
      ⟨pf, pl, by rwa [hcr], pb⟩, hrest⟩
  · intro tbl hce
    subst hce
    have hc'eq : c' = .projInfo tbl := by
      cases c' <;> simp [ConstantInfo.eraseThmVal] at heq
      exact heq ▸ rfl
    obtain ⟨hsz, hbd⟩ := hcw.2.2.2.2.2.2.1 tbl hc'eq
    exact ⟨hsz, fun i b hb =>
      let ⟨bf, bl, br, bb⟩ := hbd i b hb
      ⟨bf, bl, by rwa [hcr], bb⟩⟩
  · intro cv caps hce
    subst hce
    have hc'eq : c' = .indInfo cv caps := by
      cases c' <;> simp [ConstantInfo.eraseThmVal] at heq
      obtain ⟨rfl, rfl⟩ := heq; rfl
    exact hcw.2.2.2.2.2.2.2 cv caps hc'eq

theorem typeSortPW_eq {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂) (e : Expr md) :
    typeSortPW env₂.find? e = typeSortPW env₁.find? e :=
  typeSortPW_of_thmEquiv (fun k => (h.equiv k).symm) e

end EnvThmSub

mutual

theorem red_of_thmSub {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂) :
    ∀ {d : Nat} {e e' : Expr md}, Rules.Red env₁ d e e' → Rules.Red env₂ d e e'
  | _, _, _, .refl => .refl
  | _, _, _, .trans h₁ h₂ => .trans (red_of_thmSub h h₁) (red_of_thmSub h h₂)
  | _, _, _, .appFn h₁ => .appFn (red_of_thmSub h h₁)
  | _, _, _, .projArg h₁ => .projArg (red_of_thmSub h h₁)
  | _, _, _, .appArg h₁ => .appArg (red_of_thmSub h h₁)
  | _, _, _, .betaGate hnev => .betaGate hnev
  | _, _, _, .beta hta hd => .beta (infer_of_thmSub h hta) (defEq_of_thmSub h hd)
  | _, _, _, .delta hu => .delta (by rwa [h.unfoldDefinition_eq])
  | _, _, _, .deltaThm hf hlen hus hvb hty hp hwf hres hred =>
    .deltaThm (h.find_thm hf hvb) hlen hus hvb (infer_of_thmSub h hty) (defEq_of_thmSub h hp)
      (infer_of_thmSub h hwf) (red_of_thmSub h hres) hred
  | _, _, _, .eqProof hhead hf hp hwp hbp hlp ha hda hb hdb hTT hred hv => by
    obtain ⟨c', hc', -, -⟩ := h.find?_any_same_cv hf
    exact .eqProof hhead hc' (infer_of_thmSub h hp) hwp hbp hlp
      (infer_of_thmSub h ha) (defEq_of_thmSub h hda)
      (infer_of_thmSub h hb) (defEq_of_thmSub h hdb)
      (infer_of_thmSub h hTT) (red_of_thmSub h hred) hv
  | _, _, _, .defEqClosed hsp haf hab hbf hbb ha'f ha'b hb'f hb'b hia hra hib hrb hde =>
    .defEqClosed hsp haf hab hbf hbb ha'f ha'b hb'f hb'b
      (infer_of_thmSub h hia) (red_of_thmSub h hra)
      (infer_of_thmSub h hib) (red_of_thmSub h hrb)
      (defEq_of_thmSub h hde)
  | _, _, _, .natLit hn => .natLit (by rwa [h.natLitSupported_eq])
  | _, _, _, .natZeroLit hn => .natZeroLit (by rwa [h.natLitSupported_eq])
  | _, _, _, .strLit hs => .strLit (by rwa [h.strLitSupported_eq])
  | _, _, _, .strLitFold hs => .strLitFold (by rwa [h.strLitSupported_eq])
  | _, _, _, .natSucc hsup hw hn =>
    .natSucc (by rwa [h.natLitSupported_eq]) (red_of_thmSub h hw) hn
  | _, _, _, .natPred hst hw hn =>
    .natPred (by rwa [h.natOpStored_eq]) (red_of_thmSub h hw) hn
  | _, _, _, .natOp hc hst hwa hn₁ hwb hn₂ hr =>
    .natOp hc (by rwa [h.natOpStored_eq]) (red_of_thmSub h hwa) hn₁
      (red_of_thmSub h hwb) hn₂ hr
  | _, _, _, .natAddSucc hs ht =>
    .natAddSucc (by rwa [h.natLitSupported_eq]) (by rwa [h.natAddTyOk_eq])
  | _, _, _, .natAddZero hs ht hw hn =>
    .natAddZero (by rwa [h.natLitSupported_eq]) (by rwa [h.natAddTyOk_eq])
      (red_of_thmSub h hw) hn
  | _, _, _, .proj hent hhead hi hlen hus hfire hctor hcerts =>
    .proj (by rwa [h.findProj?_eq]) hhead hi hlen hus hfire
      (h.find?_nonThm hctor rfl) (certs_of_thmSub h hcerts)
  | _, _, _, .iota hhead hrec hlen hus hmajor hmhead hctor hrule hmlen hfire hlv
      hparams hcertR hcertC hres hidx =>
    .iota hhead (h.find?_nonThm hrec rfl) hlen hus
      (red_of_thmSub h hmajor) hmhead
      (h.find?_nonThm hctor rfl) hrule hmlen hfire hlv
      (fun hc => defEqList_of_thmSub h (hparams hc))
      (certs_of_thmSub h hcertR) (certs_of_thmSub h hcertC) hres
      (fun hne => defEqList_of_thmSub h (hidx hne))
  | _, _, _, .rescueK hrec hk hctor hres hind htm htmaj hthead hlv hnP hfab hws hb hlv'
      hcerts htf hdt hpi =>
    .rescueK (h.find?_nonThm hrec rfl) hk
      (h.find?_nonThm hctor rfl) hres
      (h.find?_nonThm hind rfl)
      (infer_of_thmSub h htm) (red_of_thmSub h htmaj) hthead hlv hnP hfab hws hb hlv'
      (certs_of_thmSub h hcerts) (infer_of_thmSub h htf)
      (defEq_of_thmSub h hdt) (defEq_of_thmSub h hpi)
  | _, _, _, .rescueEta (major := major) (tmaj := tmaj) (T := T) (ust := ust) (caps := caps)
      hrec heta hctor hres hind htm htmaj hthead hlen hlv hnz hfab hws hb hlv'
      hcerts hproj hpi => by
    have hargs := h.etaFabArgsE_eq T ust tmaj.getAppArgs major caps.etaFields
    exact .rescueEta (h.find?_nonThm hrec rfl) heta
      (h.find?_nonThm hctor rfl) hres
      (h.find?_nonThm hind rfl)
      (infer_of_thmSub h htm) (red_of_thmSub h htmaj) hthead hlen hlv hnz
      (by rw [hargs]; exact hfab) hws hb hlv'
      (by rw [hargs]; exact certs_of_thmSub h hcerts)
      (fun hno => by
        rw [h.towerSlotsAll_eq] at hno
        exact etaProjCerts_of_thmSub h (hproj hno))
      (defEq_of_thmSub h hpi)
  | _, _, _, .rescueAnd hrec hctor hres hind htm htmaj hthead hlen hlv hslots hfab hws hb hlv'
      hcerts htf hdt hpi =>
    .rescueAnd (h.find?_nonThm hrec rfl)
      (h.find?_nonThm hctor rfl) hres
      (h.find?_nonThm hind rfl)
      (infer_of_thmSub h htm) (red_of_thmSub h htmaj) hthead hlen hlv
      (fun j hj => by
        obtain ⟨e, hfe, hct, hnP, hnF, hfire⟩ := hslots j hj
        exact ⟨e, by rwa [h.findProj?_eq], hct, hnP, hnF, hfire⟩)
      hfab hws hb hlv' (certs_of_thmSub h hcerts) (infer_of_thmSub h htf)
      (defEq_of_thmSub h hdt) (defEq_of_thmSub h hpi)

theorem defEq_of_thmSub {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂) :
    ∀ {d : Nat} {a b : Expr md}, Rules.DefEq env₁ d a b → Rules.DefEq env₂ d a b
  | _, _, _, .refl => .refl
  | _, _, _, .symm h₁ => .symm (defEq_of_thmSub h h₁)
  | _, _, _, .redL hr hd => .redL (red_of_thmSub h hr) (defEq_of_thmSub h hd)
  | _, _, _, .sort hs => .sort hs
  | _, _, _, .fvar => .fvar
  | _, _, _, .const hc => .const hc
  | _, _, _, .natZero => .natZero
  | _, _, _, .natSucc h₁ => .natSucc (defEq_of_thmSub h h₁)
  | _, _, _, .natOffset hs ht ha hb h₁ =>
    .natOffset (by rwa [h.natLitSupported_eq])
      (fun ho => by rw [h.natAddTyOk_eq]; exact ht ho) ha hb (defEq_of_thmSub h h₁)
  | _, _, _, .forallE ht hb hpw =>
    .forallE (defEq_of_thmSub h ht) (defEq_of_thmSub h hb) hpw
  | _, _, _, .lam ht hb hpw =>
    .lam (defEq_of_thmSub h ht) (defEq_of_thmSub h hb) hpw
  | _, _, _, .app hf ha => .app (defEq_of_thmSub h hf) (defEq_of_thmSub h ha)
  | _, _, _, .proj h₁ => .proj (defEq_of_thmSub h h₁)
  | _, _, _, .eta htb hwtb ht hb hpw =>
    .eta (infer_of_thmSub h htb) (red_of_thmSub h hwtb)
      (defEq_of_thmSub h ht) (defEq_of_thmSub h hb) hpw
  | _, _, _, .proofFast ha hb =>
    .proofFast (by rwa [h.isProofFast_eq]) (by rwa [h.isProofFast_eq])
  | _, _, _, .proofIrrel hta htta hu hu0 htb httb hv hv0 =>
    .proofIrrel (infer_of_thmSub h hta) (infer_of_thmSub h htta) (red_of_thmSub h hu) hu0
      (infer_of_thmSub h htb) (infer_of_thmSub h httb) (red_of_thmSub h hv) hv0
  | _, _, _, .unitLike hta hwta hua htb hwtb hub =>
    .unitLike (infer_of_thmSub h hta) (red_of_thmSub h hwta)
      (by rwa [h.isUnitLikeTy_eq])
      (infer_of_thmSub h htb) (red_of_thmSub h hwtb)
      (by rwa [h.isUnitLikeTy_eq])
  | _, _, _, .structEta (b := b) (wtb := wtb) (T := T) (us' := us') (caps := caps)
      htb hwtb hhead hctor hlen hthead hind heta hetaCtor hresT hresc htlen hlv hlps
      hslots hus hcerts hproj hparams hfields => by
    have hps := h.etaProjs_eq T us' wtb.getAppArgs b caps.etaFields
    exact .structEta (infer_of_thmSub h htb) (red_of_thmSub h hwtb) hhead
      (h.find?_nonThm hctor rfl) hlen hthead
      (h.find?_nonThm hind rfl) heta hetaCtor hresT hresc
      htlen hlv hlps (by rw [h.towerSlotsAll_eq, h.recSlotsAll_eq]; exact hslots)
      hus (certs_of_thmSub h hcerts)
      (fun hno => by
        rw [h.towerSlotsAll_eq] at hno
        exact etaProjCerts_of_thmSub h (hproj hno))
      (defEqList_of_thmSub h hparams)
      (by rw [hps]; exact defEqList_of_thmSub h hfields)
  | _, _, _, .structUnit hta hwta hthead hind hunit hresT htlen hlv htb hwtb hd hcerts =>
    .structUnit (infer_of_thmSub h hta) (red_of_thmSub h hwta) hthead
      (h.find?_nonThm hind rfl) hunit hresT htlen hlv
      (infer_of_thmSub h htb) (red_of_thmSub h hwtb) (defEq_of_thmSub h hd)
      (certs_of_thmSub h hcerts)
  | _, _, _, .proofIrrelTy hta htta hu hu0 htb hde =>
    .proofIrrelTy (infer_of_thmSub h hta) (infer_of_thmSub h htta) (red_of_thmSub h hu) hu0
      (infer_of_thmSub h htb) (defEq_of_thmSub h hde)
  | _, _, _, .unitLikeTy hta hwta hthead hind hunit htlen hcerts hres htb hde =>
    .unitLikeTy (infer_of_thmSub h hta) (red_of_thmSub h hwta) hthead
      (h.find?_nonThm hind rfl) hunit htlen
      (certs_of_thmSub h hcerts)
      (hres.elim Or.inl (fun hu => Or.inr (by rwa [h.isUnitLikeTy_eq])))
      (infer_of_thmSub h htb) (defEq_of_thmSub h hde)
  | _, _, _, .structEtaTy hhead hctor hlen hind heta hetaCtor hpos htw hta hwta hcerts
      htb hde hfields =>
    .structEtaTy hhead (h.find?_nonThm hctor rfl) hlen
      (h.find?_nonThm hind rfl) heta hetaCtor hpos
      (by rw [h.towerSlotsAll_eq]; exact htw)
      (infer_of_thmSub h hta) (red_of_thmSub h hwta) (certs_of_thmSub h hcerts)
      (infer_of_thmSub h htb) (defEq_of_thmSub h hde) (defEqList_of_thmSub h hfields)
  | _, _, _, .eqProof hf haf hab hbf hbb hpf hpb hp ha hda hb hdb hTT hred hv => by
    obtain ⟨c', hc', -, -⟩ := h.find?_any_same_cv hf
    exact .eqProof hc' haf hab hbf hbb hpf hpb (infer_of_thmSub h hp)
      (infer_of_thmSub h ha) (defEq_of_thmSub h hda)
      (infer_of_thmSub h hb) (defEq_of_thmSub h hdb)
      (infer_of_thmSub h hTT) (red_of_thmSub h hred) hv
  | _, _, _, .instClosed hlen hla hlb haf hab hbf hbb hde =>
    .instClosed hlen hla hlb haf hab hbf hbb (defEq_of_thmSub h hde)
  | _, _, _, .transClosed hbf hbb hb'f hb'b hib hpr hab hbc =>
    .transClosed hbf hbb hb'f hb'b (infer_of_thmSub h hib) (piRed_of_thmSub h hpr)
      (defEq_of_thmSub h hab) (defEq_of_thmSub h hbc)

theorem infer_of_thmSub {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂) :
    ∀ {g : Rules.Grade} {d : Nat} {e t : Expr md}, Rules.Infer env₁ g d e t → Rules.Infer env₂ g d e t
  | _, _, _, _, .sort => .sort
  | _, _, _, _, .fvar hf => .fvar hf
  | g, d, _, _, .const (n := n) (us := us) (ci := ci) hf hnt hlen => by
    obtain ⟨ci', hci', hcv, _, htow⟩ := h.find?_any_same_cv hf
    have hconst : Rules.Infer env₂ g d (.const n us)
        (ci'.toConstantVal.type.instantiateLevelParams ci'.toConstantVal.levelParams us) :=
      Rules.Infer.const hci' (by rw [htow]; exact hnt) (by rw [hcv]; exact hlen)
    rw [hcv] at hconst
    exact hconst
  | _, _, _, _, .natLit hn => .natLit (by rwa [h.natLitSupported_eq])
  | _, _, _, _, .strLit hs => .strLit (by rwa [h.strLitSupported_eq])
  | _, _, _, _, .forallE hty hu hb hv hpw =>
    .forallE (infer_of_thmSub h hty) (red_of_thmSub h hu)
      (infer_of_thmSub h hb) (red_of_thmSub h hv) hpw
  | _, _, _, _, .lam hty hu hb hpwI hbtt hv hpw =>
    .lam (fun hg => infer_of_thmSub h (hty hg)) (fun hg => red_of_thmSub h (hu hg))
      (infer_of_thmSub h hb) hpwI
      (fun hn => infer_of_thmSub h (hbtt hn)) (fun hn => red_of_thmSub h (hv hn)) hpw
  | _, _, _, _, .lamPW hty hu hb hnone hts =>
    .lamPW (fun hg => infer_of_thmSub h (hty hg)) (fun hg => red_of_thmSub h (hu hg))
      (infer_of_thmSub h hb) hnone (by rw [h.typeSortPW_eq]; exact hts)
  | _, _, _, _, .app hf hwf ha hde =>
    .app (infer_of_thmSub h hf) (red_of_thmSub h hwf)
      (infer_of_thmSub h ha) (defEq_of_thmSub h hde)
  | _, _, _, _, .appSkip hf hwf hnev =>
    .appSkip (infer_of_thmSub h hf) (red_of_thmSub h hwf) hnev
  | _, _, _, _, .proj hpe hte hhead hent hlen hus hfire =>
    .proj (infer_of_thmSub h hpe) (red_of_thmSub h hte) hhead
      (by rwa [h.findProj?_eq]) hlen hus hfire

theorem certs_of_thmSub {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂) :
    ∀ {d : Nat} {lic : Bool} {T : Expr md} {args : List (Expr md)},
      Rules.Certs env₁ d lic T args → Rules.Certs env₂ d lic T args
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .skip hlic hnev rest => .skip hlic hnev (certs_of_thmSub h rest)
  | _, _, _, _, .cert hta hd rest =>
    .cert (infer_of_thmSub h hta) (defEq_of_thmSub h hd) (certs_of_thmSub h rest)

theorem defEqList_of_thmSub {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂) :
    ∀ {d : Nat} {as bs : List (Expr md)}, Rules.DefEqList env₁ d as bs → Rules.DefEqList env₂ d as bs
  | _, _, _, .nil => .nil
  | _, _, _, .cons h₁ rest => .cons (defEq_of_thmSub h h₁) (defEqList_of_thmSub h rest)

theorem etaProjCerts_of_thmSub {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂) :
    ∀ {d : Nat} {T : Key md} {us' : List Level} {targs : List (Expr md)} {b : Expr md}
      {lpsT : List LevelParam} {is : List Nat},
      Rules.EtaProjCerts env₁ d T us' targs b lpsT is →
      Rules.EtaProjCerts env₂ d T us' targs b lpsT is
  | _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, _, .cons hf hlps hsp hcerts rest =>
    .cons (h.find?_nonThm hf rfl) hlps hsp
      (certs_of_thmSub h hcerts) (etaProjCerts_of_thmSub h rest)

theorem piRed_of_thmSub {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂) :
    ∀ {d : Nat} {e e' : Expr md}, Rules.PiRed env₁ d e e' → Rules.PiRed env₂ d e e'
  | _, _, _, .ofRed hr => .ofRed (red_of_thmSub h hr)
  | _, _, _, .app hf ha => .app (piRed_of_thmSub h hf) (piRed_of_thmSub h ha)
  | _, _, _, .forallE hws hA hB => .forallE hws (piRed_of_thmSub h hA) (piRed_of_thmSub h hB)
  | _, _, _, .lam hws hA hB => .lam hws (piRed_of_thmSub h hA) (piRed_of_thmSub h hB)

end

/-! ## Section 2: `cfkReadExprTablesGo` and `cfkReadConstValIds` specs -/

private theorem array_getD_push_spec {α : Type} [Inhabited α] (arr : Array α) (x : α)
    (d : α) (i : Nat) (hi : i < arr.size + 1) :
    (arr.push x).getD i d = if i < arr.size then arr.getD i d else x := by
  by_cases hlt : i < arr.size
  · have hlt' : i < (arr.push x).size := by rw [Array.size_push]; exact hi
    rw [ite_eq_left hlt]
    simp only [Array.getD, hlt, hlt', ↓reduceDIte]
    exact Array.getElem_push_lt hlt
  · have heq : i = arr.size := by omega
    subst heq
    have hlt' : arr.size < (arr.push x).size := by rw [Array.size_push]; omega
    rw [ite_eq_right hlt]
    simp only [Array.getD, hlt', ↓reduceDIte]
    exact Array.getElem_push_eq

private theorem lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

private theorem cfkReadConstValIds_lt {ws : Array UInt32} {nWords numExprs pos pos' : Nat}
    {v : CfkConstValIds}
    (h : cfkReadConstValIds ws nWords numExprs pos = ⟨true, v, pos'⟩) :
    v.tyId < numExprs := by
  unfold cfkReadConstValIds at h
  dsimp only at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  next hok =>
  cases h
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hok
  exact lt_of_blt hok.2

/-- Invariant linking parallel DAG-decoded `hExprs` and `rawExprs` tables. -/
def CfkExprTablesOk (tbl : CfkExprTables) : Prop :=
  tbl.hExprs.size = tbl.rawExprs.size ∧
  ∀ i, i < tbl.hExprs.size →
    (tbl.hExprs.getD i HExpr.dummy).Wf ∧
    (tbl.hExprs.getD i HExpr.dummy).toExpr = tbl.rawExprs.getD i (.sort .zero)

private theorem cfkExprTables_push {hAcc : Array (HExpr .anon)} {rAcc : Array (Expr .anon)}
    (hsz : hAcc.size = rAcc.size)
    (hinv : ∀ i, i < hAcc.size →
      (hAcc.getD i HExpr.dummy).Wf ∧
      (hAcc.getD i HExpr.dummy).toExpr = rAcc.getD i (.sort .zero))
    {he : HExpr .anon} {re : Expr .anon} (hwf : he.Wf) (hto : he.toExpr = re) :
    (hAcc.push he).size = (rAcc.push re).size ∧
    ∀ i, i < (hAcc.push he).size →
      ((hAcc.push he).getD i HExpr.dummy).Wf ∧
      ((hAcc.push he).getD i HExpr.dummy).toExpr = (rAcc.push re).getD i (.sort .zero) := by
  refine ⟨by simp [hsz], fun i hi => ?_⟩
  simp only [Array.size_push] at hi
  rw [array_getD_push_spec hAcc he HExpr.dummy i hi,
      array_getD_push_spec rAcc re (.sort .zero) i (by omega)]
  by_cases hlt : i < hAcc.size
  · have hlt2 : i < rAcc.size := by omega
    simp only [hlt, hlt2, ↓reduceIte]
    exact hinv i hlt
  · have hge2 : ¬ (i < rAcc.size) := by omega
    simp only [hlt, hge2, ↓reduceIte]
    exact ⟨hwf, hto⟩

private theorem cfkReadExprTablesGo_eq_proj (ctx : FinalHEnv .anon) (ws : Array UInt32) (nWords : Nat)
    (lvls : Array Level) (rem pos : Nat) (hAcc : Array (HExpr .anon)) (rAcc : Array (Expr .anon))
    (tPos : Nat) (sVal : Key .anon) (sPos : Nat) (idxVal idxPos : Nat) (subVal subPos : Nat)
    (hT : cfkReadNat ws nWords pos = ⟨true, 10, tPos⟩)
    (hS : cfkReadKey ws nWords tPos = ⟨true, sVal, sPos⟩)
    (hIdx : cfkReadNat ws nWords sPos = ⟨true, idxVal, idxPos⟩)
    (hSub : cfkReadNat ws nWords idxPos = ⟨true, subVal, subPos⟩)
    (hlt : Nat.blt subVal hAcc.size = true) :
    cfkReadExprTablesGo ctx ws nWords lvls (rem + 1) pos hAcc rAcc =
      cfkReadExprTablesGo ctx ws nWords lvls rem subPos
        (hAcc.push (HExpr.mkProj (ctx.internKey sVal) idxVal (hAcc.getD subVal HExpr.dummy)))
        (rAcc.push (Expr.proj (ctx.internKey sVal) idxVal (rAcc.getD subVal (.sort .zero)))) := by
  unfold cfkReadExprTablesGo
  simp only [hT, hS, hIdx, hSub, hlt, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  cases rem <;> rfl

theorem cfkReadExprTablesGo_spec (ctx : FinalHEnv .anon) (ws : Array UInt32) (nWords : Nat)
    (lvls : Array Level) :
    ∀ (rem pos : Nat) (hAcc : Array (HExpr .anon)) (rAcc : Array (Expr .anon))
      (tbl : CfkExprTables) (pos' : Nat),
      hAcc.size = rAcc.size →
      (∀ i, i < hAcc.size →
        (hAcc.getD i HExpr.dummy).Wf ∧
        (hAcc.getD i HExpr.dummy).toExpr = rAcc.getD i (.sort .zero)) →
      cfkReadExprTablesGo ctx ws nWords lvls rem pos hAcc rAcc = ⟨true, tbl, pos'⟩ →
      CfkExprTablesOk tbl := by
  intro rem
  induction rem with
  | zero =>
    intro pos hAcc rAcc tbl pos' hsz hinv h
    cases h
    exact ⟨hsz, hinv⟩
  | succ rem ih =>
    intro pos hAcc rAcc tbl pos' hsz hinv h
    have hOrig := h
    unfold cfkReadExprTablesGo at h
    cases hT : cfkReadNat ws nWords pos with
    | mk tOk tVal tPos =>
      rw [hT] at h; dsimp only at h
      cases tOk with
      | false => exact nomatch h
      | true =>
        rw [show (!true) = false from rfl, ite_eq_right (by decide)] at h
        have hsplit : tVal = 0 ∨ tVal = 1 ∨ tVal = 2 ∨ tVal = 3 ∨ tVal = 4 ∨
            tVal = 5 ∨ tVal = 6 ∨ tVal = 7 ∨ tVal = 8 ∨ tVal = 9 ∨ tVal = 10 ∨ 11 ≤ tVal := by
          omega
        rcases hsplit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hge
        · cases hI : cfkReadNat ws nWords tPos with
          | mk iOk iVal iPos =>
            rw [hI] at h; dsimp only at h
            cases iOk with
            | false => exact nomatch h
            | true =>
              obtain ⟨hsz', hinv'⟩ := cfkExprTables_push hsz hinv (.bvar iVal) rfl
              exact ih iPos _ _ tbl pos' hsz' hinv' h
        · cases hI : cfkReadNat ws nWords tPos with
          | mk iOk iVal iPos =>
            cases hTy : cfkReadNat ws nWords iPos with
            | mk tyOk tyVal tyPos =>
              rw [hI, hTy] at h; dsimp only at h
              by_cases hbad : (!iOk || !tyOk || !Nat.blt tyVal hAcc.size) = true
              · rw [ite_eq_left hbad] at h; exact nomatch h
              rw [ite_eq_right hbad] at h
              have hlt : tyVal < hAcc.size := by
                simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hbad
                exact lt_of_blt hbad.2
              obtain ⟨hwf, hto⟩ := hinv tyVal hlt
              obtain ⟨hsz', hinv'⟩ := cfkExprTables_push hsz hinv (.fvar iVal hwf)
                (re := .fvar iVal (rAcc.getD tyVal (.sort .zero)))
                (by rw [HExpr.toExpr_mkFVar, hto])
              exact ih tyPos _ _ tbl pos' hsz' hinv' h
        · cases hU : cfkReadNat ws nWords tPos with
          | mk uOk uVal uPos =>
            rw [hU] at h; dsimp only at h
            by_cases hbad : (!uOk || !Nat.blt uVal lvls.size) = true
            · rw [ite_eq_left hbad] at h; exact nomatch h
            rw [ite_eq_right hbad] at h
            obtain ⟨hsz', hinv'⟩ := cfkExprTables_push hsz hinv (.sort _) rfl
            exact ih uPos _ _ tbl pos' hsz' hinv' h
        · cases hK : cfkReadKey ws nWords tPos with
          | mk kOk kVal kPos =>
            rw [hK] at h; dsimp only at h
            cases kOk with
            | false => exact nomatch h
            | true =>
              cases hUs : cfkReadLevelIdList ws nWords lvls kPos with
              | mk usOk usVal usPos =>
                rw [hUs] at h; dsimp only at h
                cases usOk with
                | false => exact nomatch h
                | true =>
                  obtain ⟨hsz', hinv'⟩ := cfkExprTables_push hsz hinv (.const _ _) rfl
                  exact ih usPos _ _ tbl pos' hsz' hinv' h
        · cases hF : cfkReadNat ws nWords tPos with
          | mk fOk fVal fPos =>
            cases hA : cfkReadNat ws nWords fPos with
            | mk aOk aVal aPos =>
              rw [hF, hA] at h; dsimp only at h
              by_cases hbad : (!fOk || !aOk || !Nat.blt fVal hAcc.size || !Nat.blt aVal hAcc.size) = true
              · rw [ite_eq_left hbad] at h; exact nomatch h
              rw [ite_eq_right hbad] at h
              simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hbad
              obtain ⟨hwf1, hto1⟩ := hinv fVal (lt_of_blt hbad.1.2)
              obtain ⟨hwf2, hto2⟩ := hinv aVal (lt_of_blt hbad.2)
              obtain ⟨hsz', hinv'⟩ := cfkExprTables_push hsz hinv (.app hwf1 hwf2)
                (re := .app (rAcc.getD fVal (.sort .zero)) (rAcc.getD aVal (.sort .zero)))
                (by rw [HExpr.toExpr_mkApp, hto1, hto2])
              exact ih aPos _ _ tbl pos' hsz' hinv' h
        · cases hTy : cfkReadNat ws nWords tPos with
          | mk tyOk tyVal tyPos =>
            cases hB : cfkReadNat ws nWords tyPos with
            | mk bOk bVal bPos =>
              rw [hTy, hB] at h; dsimp only at h
              cases tyOk with
              | false => exact nomatch h
              | true =>
                cases bOk with
                | false => exact nomatch h
                | true =>
                  cases hb1 : Nat.blt tyVal hAcc.size with
                  | false => rw [hb1] at h; exact nomatch h
                  | true =>
                    cases hb2 : Nat.blt bVal hAcc.size with
                    | false => rw [hb1, hb2] at h; exact nomatch h
                      | true =>
                        rw [hb1, hb2] at h
                        cases hBm : cfkReadBinderMeta ws nWords bPos with
                      | mk bmOk bmVal bmPos =>
                        rw [hBm] at h; dsimp only at h
                        cases bmOk with
                        | false => exact nomatch h
                        | true =>
                          obtain ⟨hwf1, hto1⟩ := hinv tyVal (lt_of_blt hb1)
                          obtain ⟨hwf2, hto2⟩ := hinv bVal (lt_of_blt hb2)
                          obtain ⟨hsz', hinv'⟩ := cfkExprTables_push hsz hinv (.lam bmVal hwf1 hwf2)
                            (re := .lam (rAcc.getD tyVal (.sort .zero)) (rAcc.getD bVal (.sort .zero)) bmVal)
                            (by rw [HExpr.toExpr_mkLam, hto1, hto2])
                          exact ih bmPos _ _ tbl pos' hsz' hinv' h
        · cases hTy : cfkReadNat ws nWords tPos with
          | mk tyOk tyVal tyPos =>
            cases hB : cfkReadNat ws nWords tyPos with
            | mk bOk bVal bPos =>
              rw [hTy, hB] at h; dsimp only at h
              cases tyOk with
              | false => exact nomatch h
              | true =>
                cases bOk with
                | false => exact nomatch h
                | true =>
                  cases hb1 : Nat.blt tyVal hAcc.size with
                  | false => rw [hb1] at h; exact nomatch h
                  | true =>
                    cases hb2 : Nat.blt bVal hAcc.size with
                    | false => rw [hb1, hb2] at h; exact nomatch h
                      | true =>
                        rw [hb1, hb2] at h
                        cases hBm : cfkReadBinderMeta ws nWords bPos with
                      | mk bmOk bmVal bmPos =>
                        rw [hBm] at h; dsimp only at h
                        cases bmOk with
                        | false => exact nomatch h
                        | true =>
                          obtain ⟨hwf1, hto1⟩ := hinv tyVal (lt_of_blt hb1)
                          obtain ⟨hwf2, hto2⟩ := hinv bVal (lt_of_blt hb2)
                          obtain ⟨hsz', hinv'⟩ := cfkExprTables_push hsz hinv (.forallE bmVal hwf1 hwf2)
                            (re := .forallE (rAcc.getD tyVal (.sort .zero)) (rAcc.getD bVal (.sort .zero)) bmVal)
                            (by rw [HExpr.toExpr_mkForallE, hto1, hto2])
                          exact ih bmPos _ _ tbl pos' hsz' hinv' h
        · cases hTy : cfkReadNat ws nWords tPos with
          | mk tyOk tyVal tyPos =>
            cases hV : cfkReadNat ws nWords tyPos with
            | mk vOk vVal vPos =>
              cases hB : cfkReadNat ws nWords vPos with
              | mk bOk bVal bPos =>
                rw [hTy, hV, hB] at h; dsimp only at h
                by_cases hbad : (!tyOk || !vOk || !bOk || !Nat.blt tyVal hAcc.size || !Nat.blt vVal hAcc.size || !Nat.blt bVal hAcc.size) = true
                · rw [ite_eq_left hbad] at h; exact nomatch h
                rw [ite_eq_right hbad] at h
                simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hbad
                cases hLm : cfkReadLetMeta ws nWords bPos with
                | mk lmOk lmVal lmPos =>
                  rw [hLm] at h; dsimp only at h
                  cases lmOk with
                  | false => exact nomatch h
                  | true =>
                    obtain ⟨hwf1, hto1⟩ := hinv tyVal (lt_of_blt hbad.1.1.2)
                    obtain ⟨hwf2, hto2⟩ := hinv vVal (lt_of_blt hbad.1.2)
                    obtain ⟨hwf3, hto3⟩ := hinv bVal (lt_of_blt hbad.2)
                    obtain ⟨hsz', hinv'⟩ := cfkExprTables_push hsz hinv (.letE lmVal hwf1 hwf2 hwf3)
                      (re := .letE (rAcc.getD tyVal (.sort .zero)) (rAcc.getD vVal (.sort .zero)) (rAcc.getD bVal (.sort .zero)) lmVal)
                      (by rw [HExpr.toExpr_mkLetE, hto1, hto2, hto3])
                    exact ih lmPos _ _ tbl pos' hsz' hinv' h
        · cases hN : cfkReadBigNat ws nWords tPos with
          | mk nOk nVal nPos =>
            rw [hN] at h; dsimp only at h
            cases nOk with
            | false => exact nomatch h
            | true =>
              obtain ⟨hsz', hinv'⟩ := cfkExprTables_push hsz hinv (.lit _) rfl
              exact ih nPos _ _ tbl pos' hsz' hinv' h
        · cases hL : cfkReadNat ws nWords tPos with
          | mk lOk lVal lPos =>
            rw [hL] at h; dsimp only at h
            by_cases hbad : (!lOk || !Nat.ble lVal (nWords - lPos)) = true
            · rw [ite_eq_left hbad] at h; exact nomatch h
            rw [ite_eq_right hbad] at h
            cases hCs : cfkReadCharListGo ws nWords lVal lPos [] with
            | mk csOk csVal csPos =>
              rw [hCs] at h; dsimp only at h
              cases csOk with
              | false => exact nomatch h
              | true =>
                obtain ⟨hsz', hinv'⟩ := cfkExprTables_push hsz hinv (.lit _) rfl
                exact ih csPos _ _ tbl pos' hsz' hinv' h
        · cases hS : cfkReadKey ws nWords tPos with
          | mk sOk sVal sPos =>
            rw [hS] at h; dsimp only at h
            cases sOk with
            | false => exact nomatch h
            | true =>
              cases hIdx : cfkReadNat ws nWords sPos with
              | mk idxOk idxVal idxPos =>
                cases hSub : cfkReadNat ws nWords idxPos with
                | mk subOk subVal subPos =>
                  rw [hIdx, hSub] at h; dsimp only at h
                  by_cases hbad : (!idxOk || !subOk || !Nat.blt subVal hAcc.size) = true
                  · rw [ite_eq_left hbad] at h; exact nomatch h
                  rw [ite_eq_right hbad] at h
                  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hbad
                  have hlt := lt_of_blt hbad.2
                  rw [hbad.1.1] at hIdx; rw [hbad.1.2] at hSub
                  rw [cfkReadExprTablesGo_eq_proj ctx ws nWords lvls rem pos hAcc rAcc tPos sVal sPos
                    idxVal idxPos subVal subPos hT hS hIdx hSub hbad.2] at hOrig
                  obtain ⟨hwf, hto⟩ := hinv subVal hlt
                  obtain ⟨hsz', hinv'⟩ := cfkExprTables_push hsz hinv (.proj (ctx.internKey sVal) idxVal hwf)
                    (re := Expr.proj (ctx.internKey sVal) idxVal (rAcc.getD subVal (.sort .zero)))
                    (by rw [HExpr.toExpr_mkProj, hto])
                  exact ih subPos _ _ tbl pos' hsz' hinv' hOrig
        · match tVal, hge with
          | t' + 11, _ => exact nomatch h

/-! ## Section 3: Environment irrelevance for `checkDeclNativeSeq` -/

private theorem seqInstallList_env_irrel {md : Mode} :
    ∀ (cs : List (ConstantInfo md)) (ctx : FinalHEnv md) (limit : Nat)
      (env₁ env₂ : Env md) (indTrie : FinalTrie md) (lc : LiftCache md)
      (ctx' : FinalHEnv md) (limit' : Nat) (env₁' : Env md) (indTrie' : FinalTrie md) (lc' : LiftCache md),
      seqInstallList ctx limit env₁ indTrie lc cs = .ok (ctx', limit', env₁', indTrie', lc') →
      ∃ added, env₁'.consts = added ++ env₁.consts ∧
        seqInstallList ctx limit env₂ indTrie lc cs =
          .ok (ctx', limit', ⟨added ++ env₂.consts⟩, indTrie', lc')
  | [], _, _, env₁, env₂, _, _, _, _, _, _, _, h => by
    unfold seqInstallList at h ⊢
    cases h
    exact ⟨[], rfl, rfl⟩
  | ci :: rest, ctx, limit, env₁, env₂, indTrie, lc, ctx', limit', env₁', indTrie', lc', h => by
    unfold seqInstallList at h ⊢
    by_cases h1 : Nat.ble 1073741823 limit = true
    · rw [ite_eq_left h1] at h; exact nomatch h
    rw [ite_eq_right h1] at h ⊢
    by_cases h2 : (ctx.indexedFind? limit ci.name).isSome = true
    · rw [ite_eq_left h2] at h; exact nomatch h
    rw [ite_eq_right h2] at h ⊢
    obtain ⟨added, heq, hrest⟩ := seqInstallList_env_irrel rest _ _ ⟨ci :: env₁.consts⟩
      ⟨ci :: env₂.consts⟩ _ _ _ _ _ _ _ h
    exact ⟨added ++ [ci], by rw [heq, List.append_assoc]; rfl, by rw [List.append_assoc, List.singleton_append]; exact hrest⟩

private theorem seqInstallBasis_env_irrel {md : Mode}
    (ctx : FinalHEnv md) (limit : Nat) (env₁ env₂ : Env md) (indTrie : FinalTrie md)
    (cache : CheckCache md) (lc : LiftCache md) (uc : UnliftCache md) (arena : DualArena md)
    (kind : BasisKind) (st' : CachedCheckState md)
    (h : seqInstallBasis ⟨ctx, limit, env₁, indTrie, cache, lc, uc, arena⟩ kind = .ok st') :
    ∃ added, st'.env.consts = added ++ env₁.consts ∧
      seqInstallBasis ⟨ctx, limit, env₂, indTrie, cache, lc, uc, arena⟩ kind =
        .ok { st' with env := ⟨added ++ env₂.consts⟩ } := by
  unfold seqInstallBasis at h ⊢
  dsimp only at h ⊢
  by_cases hq : (!(!basisKindIsQuotFO kind || hOptIsEqA (ctx.indexedFind? limit eqName))) = true
  · rw [ite_eq_left hq] at h; exact nomatch h
  rw [ite_eq_right hq] at h ⊢
  cases hs : seqInstallList ctx limit env₁ indTrie lc kind.declsA with
  | error _ => rw [hs] at h; exact nomatch h
  | ok r =>
    rw [hs] at h
    rcases r with ⟨ctx', limit', env₁', indTrie', lc'⟩
    cases h
    obtain ⟨added, heq, hs2⟩ := seqInstallList_env_irrel kind.declsA ctx limit env₁ env₂ indTrie lc
      ctx' limit' env₁' indTrie' lc' hs
    exact ⟨added, heq, by rw [hs2]⟩

theorem checkDeclNativeSeq_env_irrel {md : Mode}
    (fuel : Nat) (pre : Bool) (ev : Evidences md)
    (ctx : FinalHEnv md) (limit : Nat) (env₁ env₂ : Env md)
    (indTrie : FinalTrie md) (cache : CheckCache md) (lc : LiftCache md) (uc : UnliftCache md)
    (arena : DualArena md)
    (d : Declaration md) (st' : CachedCheckState md)
    (h : checkDeclNativeSeq fuel pre ev ⟨ctx, limit, env₁, indTrie, cache, lc, uc, arena⟩ d = .ok st') :
    ∃ added, st'.env.consts = added ++ env₁.consts ∧
      checkDeclNativeSeq fuel pre ev ⟨ctx, limit, env₂, indTrie, cache, lc, uc, arena⟩ d =
        .ok { st' with env := ⟨added ++ env₂.consts⟩ } := by
  unfold checkDeclNativeSeq at h ⊢
  by_cases hlim : Nat.ble 1073741823 limit = true
  · rw [ite_eq_left hlim] at h; exact nomatch h
  rw [ite_eq_right hlim] at h ⊢
  by_cases hanc : (!declAnchorOkFO d) = true
  · rw [ite_eq_left hanc] at h; exact nomatch h
  rw [ite_eq_right hanc] at h ⊢
  cases d with
  | defnDecl cv value hint =>
    dsimp only at h ⊢
    by_cases hct : keyIsCompilerTrustFO cv.name = true
    · rw [ite_eq_left hct] at h; exact nomatch h
    rw [ite_eq_right hct] at h ⊢
    cases hcv : checkConstantValCached fuel pre ctx limit cv cache.bumpIntern lc uc with
    | error _ => rw [hcv] at h; exact nomatch h
    | ok rcv =>
      rcases rcv with ⟨cv', tyH', c1, lc1, uc1⟩
      rw [hcv] at h; dsimp only at h ⊢
      by_cases hlb : (!HExpr.looseBVarsBounded 0 (hLiftExprIC value lc1 c1).1) = true
      · rw [ite_eq_left hlb] at h; exact nomatch h
      rw [ite_eq_right hlb] at h ⊢
      by_cases hfv : HExpr.hasFvar (hLiftExprIC value lc1 c1).1 = true
      · rw [ite_eq_left hfv] at h; exact nomatch h
      rw [ite_eq_right hfv] at h ⊢
      by_cases hres : (!(hConstsResolveAtC ctx limit (hLiftExprIC value lc1 c1).1 (hLiftExprIC value lc1 c1).2.2).1) = true
      · rw [ite_eq_left hres] at h; exact nomatch h
      rw [ite_eq_right hres] at h ⊢
      cases hann : annotateCached fuel ctx pre 0 (hLiftExprIC value lc1 c1).1 (hConstsResolveAtC ctx limit (hLiftExprIC value lc1 c1).1 (hLiftExprIC value lc1 c1).2.2).cache with
      | err => rw [hann] at h; exact nomatch h
      | ok jvH c2 =>
        rw [hann] at h; dsimp only at h ⊢
        by_cases hlp : (!(hAllLevelParamsDefined cv'.levelParams jvH &&
            Bool.casesOn (motive := fun _ => Bool) pre (hAllLevelParamsDefined cv'.levelParams (hLiftExprIC value lc1 c1).1) true)) = true
        · rw [ite_eq_left hlp] at h; exact nomatch h
        rw [ite_eq_right hlp] at h ⊢
        cases hinf : inferCached fuel ctx 0 jvH c2 with
        | err => rw [hinf] at h; exact nomatch h
        | ok vtype c3 =>
          rw [hinf] at h; dsimp only at h ⊢
          cases hde : isDefEqCached fuel ctx 0 vtype tyH' c3 with
          | err => rw [hde] at h; exact nomatch h
          | ok b c4 =>
            rw [hde] at h; cases b with
            | false => exact nomatch h
            | true =>
              dsimp only at h ⊢
              by_cases hfp : (!(keyListContainsFO natOpNames cv'.name || keyListContainsFO natDivModNames cv'.name)) = true
              · rw [ite_eq_left hfp] at h ⊢; obtain rfl := SilentM.ok.inj h; exact ⟨[_], rfl, rfl⟩
              rw [ite_eq_right hfp] at h ⊢
              let jv := (hUnliftIfChanged value (hLiftExprIC value lc1 c1).1 jvH uc1).1
              let ci : ConstantInfo md := .defnInfo cv' jv hint
              let hci : HConstInfo md := .defnInfo ⟨cv'.name, cv'.levelParams, tyH'⟩ jvH hint
              let ctx2 := (ctx.insertSlot (UInt32.ofNat (limit + 1)) hci).refreshCaps (limit + 1)
              have hnat : ∀ (step : SilentM md (CheckCache md)),
                  ((match step with
                    | SilentM.error _ => SilentM.error ()
                    | SilentM.ok c5 =>
                      if keyListContainsFO natDivModNames cv'.name then
                        match checkDivModEvidenceCached fuel pre ev ctx ctx2 indTrie limit (limit + 1) cv'.name jv c5 with
                        | SilentM.ok c6 => SilentM.ok ⟨ctx2, limit + 1, ⟨ci :: env₁.consts⟩, indTrie.overlay ci, c6, (hLiftExprIC value lc1 c1).2.1, (hUnliftIfChanged value (hLiftExprIC value lc1 c1).1 jvH uc1).2, arena.resetLocal.cycleDeclScratch tyH'⟩
                        | SilentM.error _ => SilentM.error ()
                      else SilentM.ok ⟨ctx2, limit + 1, ⟨ci :: env₁.consts⟩, indTrie.overlay ci, c5, (hLiftExprIC value lc1 c1).2.1, (hUnliftIfChanged value (hLiftExprIC value lc1 c1).1 jvH uc1).2, arena.resetLocal.cycleDeclScratch tyH'⟩) : SilentM md (CachedCheckState md)) = SilentM.ok st' →
                  ∃ added, st'.env.consts = added ++ env₁.consts ∧
                    ((match step with
                      | SilentM.error _ => SilentM.error ()
                      | SilentM.ok c5 =>
                        if keyListContainsFO natDivModNames cv'.name then
                          match checkDivModEvidenceCached fuel pre ev ctx ctx2 indTrie limit (limit + 1) cv'.name jv c5 with
                          | SilentM.ok c6 => SilentM.ok ⟨ctx2, limit + 1, ⟨ci :: env₂.consts⟩, indTrie.overlay ci, c6, (hLiftExprIC value lc1 c1).2.1, (hUnliftIfChanged value (hLiftExprIC value lc1 c1).1 jvH uc1).2, arena.resetLocal.cycleDeclScratch tyH'⟩
                          | SilentM.error _ => SilentM.error ()
                        else SilentM.ok ⟨ctx2, limit + 1, ⟨ci :: env₂.consts⟩, indTrie.overlay ci, c5, (hLiftExprIC value lc1 c1).2.1, (hUnliftIfChanged value (hLiftExprIC value lc1 c1).1 jvH uc1).2, arena.resetLocal.cycleDeclScratch tyH'⟩) : SilentM md (CachedCheckState md)) = SilentM.ok { st' with env := ⟨added ++ env₂.consts⟩ } := by
                intro step hs0
                cases step with
                | error _ => exact nomatch hs0
                | ok c5 =>
                  dsimp only at hs0 ⊢
                  by_cases hdm : keyListContainsFO natDivModNames cv'.name = true
                  · rw [ite_eq_left hdm] at hs0 ⊢
                    cases hdv : checkDivModEvidenceCached fuel pre ev ctx ctx2 indTrie limit (limit + 1) cv'.name jv c5 with
                    | error _ => rw [hdv] at hs0; exact nomatch hs0
                    | ok c6 => rw [hdv] at hs0; obtain rfl := SilentM.ok.inj hs0; exact ⟨[ci], rfl, rfl⟩
                  · rw [ite_eq_right hdm] at hs0 ⊢; obtain rfl := SilentM.ok.inj hs0; exact ⟨[ci], rfl, rfl⟩
              exact hnat _ h
  | thmDecl cv value =>
    dsimp only at h ⊢
    by_cases hct : keyIsCompilerTrustFO cv.name = true
    · rw [ite_eq_left hct] at h; exact nomatch h
    rw [ite_eq_right hct] at h ⊢
    cases hcv : checkConstantValCached fuel pre ctx limit cv cache.bumpIntern lc uc with
    | error _ => rw [hcv] at h; exact nomatch h
    | ok rcv =>
      rcases rcv with ⟨cv', tyH', c1, lc1, uc1⟩
      rw [hcv] at h; dsimp only at h ⊢
      cases hst : inferCached fuel ctx 0 tyH' c1 with
      | err => rw [hst] at h; exact nomatch h
      | ok stype c2 =>
        rw [hst] at h; dsimp only at h ⊢
        cases hso : ensureSortCached fuel ctx 0 stype c2 with
        | err => rw [hso] at h; exact nomatch h
        | ok u c3 =>
          rw [hso] at h; dsimp only at h ⊢
          by_cases hz : (!Level.isAlwaysZero u) = true
          · rw [ite_eq_left hz] at h; exact nomatch h
          rw [ite_eq_right hz] at h ⊢
          by_cases hlb : (!HExpr.looseBVarsBounded 0 (hLiftExprIC value lc1 c3).1) = true
          · rw [ite_eq_left hlb] at h; exact nomatch h
          rw [ite_eq_right hlb] at h ⊢
          by_cases hfv : HExpr.hasFvar (hLiftExprIC value lc1 c3).1 = true
          · rw [ite_eq_left hfv] at h; exact nomatch h
          rw [ite_eq_right hfv] at h ⊢
          by_cases hres : (!(hConstsResolveAtC ctx limit (hLiftExprIC value lc1 c3).1 (hLiftExprIC value lc1 c3).2.2).1) = true
          · rw [ite_eq_left hres] at h; exact nomatch h
          rw [ite_eq_right hres] at h ⊢
          cases hann : annotateCached fuel ctx pre 0 (hLiftExprIC value lc1 c3).1 (hConstsResolveAtC ctx limit (hLiftExprIC value lc1 c3).1 (hLiftExprIC value lc1 c3).2.2).cache with
          | err => rw [hann] at h; exact nomatch h
          | ok jvH c4 =>
            rw [hann] at h; dsimp only at h ⊢
            by_cases hlp : (!(hAllLevelParamsDefined cv'.levelParams jvH &&
                Bool.casesOn (motive := fun _ => Bool) pre (hAllLevelParamsDefined cv'.levelParams (hLiftExprIC value lc1 c3).1) true)) = true
            · rw [ite_eq_left hlp] at h; exact nomatch h
            rw [ite_eq_right hlp] at h ⊢
            cases hinf : inferCached fuel ctx 0 jvH c4 with
            | err => rw [hinf] at h; exact nomatch h
            | ok vtype c5 =>
              rw [hinf] at h; dsimp only at h ⊢
              cases hde : isDefEqCached fuel ctx 0 vtype tyH' c5 with
              | err => rw [hde] at h; exact nomatch h
              | ok b c6 =>
                rw [hde] at h; cases b with
                | false => exact nomatch h
                | true => obtain rfl := SilentM.ok.inj h; exact ⟨[_], rfl, rfl⟩
  | opaqueDecl cv value =>
    dsimp only at h ⊢
    by_cases hct : keyIsCompilerTrustOpaqueFO cv.name = true
    · rw [ite_eq_left hct] at h ⊢
      by_cases ham : (anchorMismatch?FO cv).isNone = true
      · rw [ite_eq_left ham] at h ⊢
        by_cases hso : (ctx.indexedFind? limit cv.name).isSome = true
        · rw [ite_eq_left hso] at h; exact nomatch h
        rw [ite_eq_right hso] at h ⊢
        by_cases hlb : (!HExpr.looseBVarsBounded 0 (hOfExprMemo value lc).1) = true
        · rw [ite_eq_left hlb] at h; exact nomatch h
        rw [ite_eq_right hlb] at h ⊢
        by_cases hfv : HExpr.hasFvar (hOfExprMemo value lc).1 = true
        · rw [ite_eq_left hfv] at h; exact nomatch h
        rw [ite_eq_right hfv] at h ⊢
        by_cases hlp : (!hAllLevelParamsDefined cv.levelParams (hOfExprMemo value lc).1) = true
        · rw [ite_eq_left hlp] at h; exact nomatch h
        rw [ite_eq_right hlp] at h ⊢
        cases hcv : checkConstantValCached fuel pre ctx limit cv cache.bumpIntern (hOfExprMemo value lc).2 uc with
        | error _ => rw [hcv] at h; exact nomatch h
        | ok rcv => rw [hcv] at h; obtain rfl := SilentM.ok.inj h; exact ⟨[], rfl, rfl⟩
      · rw [ite_eq_right ham] at h; exact nomatch h
    · rw [ite_eq_right hct] at h ⊢
      by_cases hax : keyIsCompilerTrustAxiomFO cv.name = true
      · rw [ite_eq_left hax] at h; exact nomatch h
      rw [ite_eq_right hax] at h ⊢
      cases hcv : checkConstantValCached fuel pre ctx limit cv cache.bumpIntern lc uc with
      | error _ => rw [hcv] at h; exact nomatch h
      | ok rcv =>
        rcases rcv with ⟨cv', tyH', c1, lc1, uc1⟩
        rw [hcv] at h; dsimp only at h ⊢
        by_cases hlb : (!HExpr.looseBVarsBounded 0 (hLiftExprIC value lc1 c1).1) = true
        · rw [ite_eq_left hlb] at h; exact nomatch h
        rw [ite_eq_right hlb] at h ⊢
        by_cases hfv : HExpr.hasFvar (hLiftExprIC value lc1 c1).1 = true
        · rw [ite_eq_left hfv] at h; exact nomatch h
        rw [ite_eq_right hfv] at h ⊢
        by_cases hres : (!(hConstsResolveAtC ctx limit (hLiftExprIC value lc1 c1).1 (hLiftExprIC value lc1 c1).2.2).1) = true
        · rw [ite_eq_left hres] at h; exact nomatch h
        rw [ite_eq_right hres] at h ⊢
        cases hann : annotateCached fuel ctx pre 0 (hLiftExprIC value lc1 c1).1 (hConstsResolveAtC ctx limit (hLiftExprIC value lc1 c1).1 (hLiftExprIC value lc1 c1).2.2).cache with
        | err => rw [hann] at h; exact nomatch h
        | ok jvH c2 =>
          rw [hann] at h; dsimp only at h ⊢
          by_cases hlp : (!(hAllLevelParamsDefined cv'.levelParams jvH &&
              Bool.casesOn (motive := fun _ => Bool) pre (hAllLevelParamsDefined cv'.levelParams (hLiftExprIC value lc1 c1).1) true)) = true
          · rw [ite_eq_left hlp] at h; exact nomatch h
          rw [ite_eq_right hlp] at h ⊢
          cases hinf : inferCached fuel ctx 0 jvH c2 with
          | err => rw [hinf] at h; exact nomatch h
          | ok vtype c3 =>
            rw [hinf] at h; dsimp only at h ⊢
            cases hde : isDefEqCached fuel ctx 0 vtype tyH' c3 with
            | err => rw [hde] at h; exact nomatch h
            | ok b c4 =>
              rw [hde] at h; cases b with
              | false => exact nomatch h
              | true => obtain rfl := SilentM.ok.inj h; exact ⟨[_], rfl, rfl⟩
  | axiomDecl cv =>
    dsimp only at h ⊢
    by_cases hqs : keyEqArr cv.name quotSoundName = true
    · rw [ite_eq_left hqs] at h ⊢
      by_cases hcan : quotSoundAxiomCanonEqFO cv = true
      · rw [ite_eq_left hcan] at h ⊢; obtain rfl := SilentM.ok.inj h; exact ⟨[], rfl, rfl⟩
      · rw [ite_eq_right hcan] at h; exact nomatch h
    · rw [ite_eq_right hqs] at h ⊢
      by_cases hax : keyIsCompilerTrustAxiomFO cv.name = true
      · rw [ite_eq_left hax] at h ⊢
        by_cases ham : (anchorMismatch?FO cv).isNone = true
        · rw [ite_eq_left ham] at h ⊢
          by_cases hso : (ctx.indexedFind? limit cv.name).isSome = true
          · rw [ite_eq_left hso] at h; exact nomatch h
          rw [ite_eq_right hso] at h ⊢
          by_cases htc : keyIsTrustCompilerFO cv.name = true
          · rw [ite_eq_left htc] at h ⊢
            cases hcv : checkConstantValCached fuel pre ctx limit cv cache.bumpIntern lc uc with
            | error _ => rw [hcv] at h; exact nomatch h
            | ok rcv => rw [hcv] at h; obtain rfl := SilentM.ok.inj h; exact ⟨[], rfl, rfl⟩
          · rw [ite_eq_right htc] at h ⊢
            by_cases hnd : (!natListNodupFO cv.levelParams) = true
            · rw [ite_eq_left hnd] at h; exact nomatch h
            rw [ite_eq_right hnd] at h ⊢
            by_cases hlb : (!HExpr.looseBVarsBounded 0 (hOfExprMemo cv.type lc).1) = true
            · rw [ite_eq_left hlb] at h; exact nomatch h
            rw [ite_eq_right hlb] at h ⊢
            by_cases hfv : HExpr.hasFvar (hOfExprMemo cv.type lc).1 = true
            · rw [ite_eq_left hfv] at h; exact nomatch h
            rw [ite_eq_right hfv] at h ⊢
            by_cases hlp : (!hAllLevelParamsDefined cv.levelParams (hOfExprMemo cv.type lc).1) = true
            · rw [ite_eq_left hlp] at h; exact nomatch h
            rw [ite_eq_right hlp] at h ⊢; obtain rfl := SilentM.ok.inj h; exact ⟨[], rfl, rfl⟩
        · rw [ite_eq_right ham] at h; exact nomatch h
      · rw [ite_eq_right hax] at h ⊢
        by_cases hct : keyIsCompilerTrustOpaqueFO cv.name = true
        · rw [ite_eq_left hct] at h; exact nomatch h
        rw [ite_eq_right hct] at h ⊢
        cases hcv : checkConstantValCached fuel pre ctx limit cv cache.bumpIntern lc uc with
        | error _ => rw [hcv] at h; exact nomatch h
        | ok rcv =>
          rcases rcv with ⟨cvA, tyH', c1, lc1, uc1⟩
          rw [hcv] at h; dsimp only at h ⊢
          by_cases hstd : hStdAxiomOk ctx limit cvA = true
          · rw [ite_eq_left hstd] at h ⊢; obtain rfl := SilentM.ok.inj h; exact ⟨[_], rfl, rfl⟩
          rw [ite_eq_right hstd] at h ⊢
          by_cases hpc : (keyEqArr cvA.name propextName || keyEqArr cvA.name choiceName) = true
          · rw [ite_eq_left hpc] at h; exact nomatch h
          rw [ite_eq_right hpc] at h ⊢
          by_cases hsa : keyEqArr cvA.name sorryAxName = true
          · rw [ite_eq_left hsa] at h ⊢; obtain rfl := SilentM.ok.inj h; exact ⟨[], rfl, rfl⟩
          · rw [ite_eq_right hsa] at h; exact nomatch h
  | basisDecl kind =>
    exact seqInstallBasis_env_irrel ctx limit env₁ env₂ indTrie cache.bumpIntern lc uc arena.resetLocal kind st' h
  | indDecl block nP =>
    dsimp only at h ⊢
    cases hsh : hIndShapeOkC ctx limit block cache.bumpIntern lc with
    | mk shapeOk r =>
      rcases r with ⟨cache0, lc0⟩
      rw [hsh] at h
      dsimp only at h ⊢
      by_cases hokS : (!shapeOk) = true
      · rw [ite_eq_left hokS] at h; exact nomatch h
      rw [ite_eq_right hokS] at h ⊢
      cases hpin : basisPinHitFO block with
      | some kind =>
        rw [hpin] at h; dsimp only at h ⊢
        exact seqInstallBasis_env_irrel ctx limit env₁ env₂ indTrie cache0 lc0 uc arena.resetLocal kind st' h
      | none =>
        rw [hpin] at h; dsimp only at h ⊢
        by_cases hno : indParamsOkFO nP block = true
        · rw [ite_eq_left hno] at h ⊢
          cases hparts : blockParts?FO nP block with
          | none => rw [hparts] at h; exact nomatch h
          | some p =>
            rw [hparts] at h; dsimp only at h ⊢
            cases hblk : checkBlockWithTrie indTrie block p ctx.natOps with
            | error _ => rw [hblk] at h; exact nomatch h
            | ok added =>
              rw [hblk] at h; dsimp only at h ⊢
              by_cases hnb : hAddedNoBackAux ctx limit added = true
              · rw [ite_eq_right (by simp [hnb])] at h ⊢
                cases hseq : seqInstallList ctx limit env₁ indTrie lc0 added.reverse with
                | error _ => rw [hseq] at h; exact nomatch h
                | ok r =>
                  obtain ⟨ctx', limit', env1', indTrie', lc'⟩ := r
                  rw [hseq] at h; dsimp only at h ⊢
                  obtain ⟨add2, heq2, hseq2⟩ :=
                    seqInstallList_env_irrel added.reverse ctx limit env₁ env₂ indTrie lc0 _ _ _ _ _ hseq
                  rw [hseq2]; dsimp only at h ⊢
                  by_cases hrc : hAddedRecCtorsOk ctx' limit' added = true
                  · rw [ite_eq_left hrc] at h ⊢
                    obtain rfl := SilentM.ok.inj h
                    exact ⟨add2, heq2, rfl⟩
                  · rw [ite_eq_right hrc] at h; exact nomatch h
              · rw [ite_eq_left (by simp [hnb])] at h; exact nomatch h
        · rw [ite_eq_right hno] at h; exact nomatch h
  | quotDecl k cv =>
    dsimp only at h ⊢
    by_cases hq : quotPinHitFO k cv = true
    · rw [ite_eq_left hq] at h ⊢
      cases k with
      | type => exact seqInstallBasis_env_irrel ctx limit env₁ env₂ indTrie cache.bumpIntern lc uc arena.resetLocal .quotK st' h
      | ctor | lift | ind | sound =>
        obtain rfl := SilentM.ok.inj h
        exact ⟨[], rfl, rfl⟩
    · rw [ite_eq_right hq] at h; exact nomatch h

/-! ## Section 4: `checkHDeclPairCachedExpected` soundness (modes 1 and 2) -/

theorem checkHDeclValExpected_sound {md : Mode} {env : Env md} {ctx : FinalHEnv md} {limit : Nat}
    (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx limit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env)
    (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel : Nat} {valPreAnnotated checkValResolve checkValEq : Bool} {lps : List LevelParam}
    {tyA valH expectedValH : HExpr md} {cache cache' : CheckCache md}
    (htyAW : tyA.Wf) (htyARes : tyA.toExpr.constsResolve env = true)
    (hvalW : valH.Wf) (hexpVW : expectedValH.Wf)
    (hpreRes : valPreAnnotated = true → checkValResolve = false → valH.toExpr.constsResolve env = true)
    (hc : cache.Ok env)
    (h : checkHDeclValExpected fuel valPreAnnotated checkValResolve checkValEq ctx limit lps tyA valH expectedValH cache = .ok true cache') :
    cache'.Ok env ∧
    ∃ valA : HExpr md, ∃ vtype : Expr md,
      valA.Wf ∧
      (valPreAnnotated = true → valA = valH) ∧
      (valPreAnnotated = false →
        valH.toExpr.looseBVarsBounded 0 = true ∧
        valH.toExpr.hasFvar = false ∧
        valH.toExpr.allLevelParamsDefined lps = true ∧
        valH.toExpr.constsResolve env = true ∧
        valA.toExpr.allLevelParamsDefined lps = true ∧
        Rules.Annot 0 valH.toExpr valA.toExpr ∧
        (checkValEq = true → valA = expectedValH)) ∧
      valA.toExpr.constsResolve env = true ∧
      Rules.Infer env .full 0 valA.toExpr vtype ∧
      Rules.DefEq env 0 vtype tyA.toExpr := by
  unfold checkHDeclValExpected at h
  cases valPreAnnotated with
  | true =>
    dsimp only at h
    cases checkValResolve with
    | true =>
      obtain ⟨himp, hc3a⟩ := hConstsResolveAtC_sound hag hfa.caps hvalW hc
      rcases hcr : hConstsResolveAtC ctx limit valH cache with ⟨valOk, c3a⟩
      simp only [hcr] at himp hc3a h
      by_cases hok : valOk = true
      case neg => simp [hok] at h
      simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hres : valH.toExpr.constsResolve env = true := himp hok
      cases hinf : inferCached fuel ctx 0 valH c3a with
      | err => rw [hinf] at h; exact nomatch h
      | ok vtype c5 =>
        rw [hinf] at h
        obtain ⟨hvtyW, hvtyRes, hInfV, hc5⟩ := inferCached_sound hfa hwf hrc hnop hvalW hres hc3a hinf
        obtain ⟨hc', hDef⟩ := isDefEqCached_sound hfa hwf hrc hnop hvtyW htyAW hvtyRes htyARes hc5 h
        exact ⟨hc', valH, vtype.toExpr, hvalW, fun _ => rfl, fun hf => False.elim (Bool.noConfusion hf), hres, hInfV, hDef rfl⟩
    | false =>
      cases hinf : inferCached fuel ctx 0 valH cache with
      | err => rw [hinf] at h; exact nomatch h
      | ok vtype c5 =>
        rw [hinf] at h
        obtain ⟨hvtyW, hvtyRes, hInfV, hc5⟩ := inferCached_sound hfa hwf hrc hnop hvalW (hpreRes rfl rfl) hc hinf
        obtain ⟨hc', hDef⟩ := isDefEqCached_sound hfa hwf hrc hnop hvtyW htyAW hvtyRes htyARes hc5 h
        exact ⟨hc', valH, vtype.toExpr, hvalW, fun _ => rfl, fun hf => False.elim (Bool.noConfusion hf), hpreRes rfl rfl, hInfV, hDef rfl⟩
  | false =>
    dsimp only at h
    rw [hvalW.looseBVarsBounded_eq 0, hvalW.hasFvar_eq, hAllLevelParamsDefined_eq lps hvalW] at h
    by_cases hg : (!valH.toExpr.looseBVarsBounded 0 || valH.toExpr.hasFvar ||
        !valH.toExpr.allLevelParamsDefined lps) = true
    · rw [ite_eq_left hg] at h; exact nomatch h
    rw [ite_eq_right hg] at h
    have hgF : (!valH.toExpr.looseBVarsBounded 0 || valH.toExpr.hasFvar ||
        !valH.toExpr.allLevelParamsDefined lps) = false := by
      cases hb : (!valH.toExpr.looseBVarsBounded 0 || valH.toExpr.hasFvar ||
          !valH.toExpr.allLevelParamsDefined lps) <;> simp_all
    obtain ⟨h12, hlp0⟩ := Bool.or_eq_false_iff.mp hgF
    obtain ⟨hlb0, hfv⟩ := Bool.or_eq_false_iff.mp h12
    have hlb : valH.toExpr.looseBVarsBounded 0 = true := by
      cases hb : valH.toExpr.looseBVarsBounded 0 <;> simp_all
    have hlp : valH.toExpr.allLevelParamsDefined lps = true := by
      cases hb : valH.toExpr.allLevelParamsDefined lps <;> simp_all
    obtain ⟨himp, hc3a⟩ := hConstsResolveAtC_sound hag hfa.caps hvalW hc
    rcases hcr : hConstsResolveAtC ctx limit valH cache with ⟨valOk, c3a⟩
    simp only [hcr] at himp hc3a h
    by_cases hok : valOk = true
    case neg => simp [hok] at h
    simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have hres : valH.toExpr.constsResolve env = true := himp hok
    cases hann : annotateCached fuel ctx false 0 valH c3a with
    | err => rw [hann] at h; exact nomatch h
    | ok valA c4 =>
      rw [hann] at h; dsimp only at h
      obtain ⟨hvalAW, hvalARes, hAnnV, hc4⟩ := annotateCached_sound hfa hwf hrc hnop hvalW hres hc3a hann
      rw [hAllLevelParamsDefined_eq lps hvalAW] at h
      by_cases hfail : (!valA.toExpr.allLevelParamsDefined lps ||
          (checkValEq && !hexprEqFO valA expectedValH)) = true
      · rw [ite_eq_left hfail] at h; exact nomatch h
      rw [ite_eq_right hfail] at h
      have hfailF : (!valA.toExpr.allLevelParamsDefined lps ||
          (checkValEq && !hexprEqFO valA expectedValH)) = false := by
        cases hb : (!valA.toExpr.allLevelParamsDefined lps ||
            (checkValEq && !hexprEqFO valA expectedValH)) <;> simp_all
      obtain ⟨hlpA0, heqC0⟩ := Bool.or_eq_false_iff.mp hfailF
      have hlpA : valA.toExpr.allLevelParamsDefined lps = true := by
        cases hb : valA.toExpr.allLevelParamsDefined lps <;> simp_all
      have heqVal : checkValEq = true → valA = expectedValH := by
        intro hcv
        rw [hcv, Bool.true_and] at heqC0
        have heqB : hexprEqFO valA expectedValH = true := by
          cases hb : hexprEqFO valA expectedValH <;> simp_all
        exact HExpr.Wf.eq_of_hexprEqFO hvalAW hexpVW heqB
      cases hinf : inferCached fuel ctx 0 valA c4 with
      | err => rw [hinf] at h; exact nomatch h
      | ok vtype c5 =>
        rw [hinf] at h
        obtain ⟨hvtyW, hvtyRes, hInfV, hc5⟩ := inferCached_sound hfa hwf hrc hnop hvalAW hvalARes hc4 hinf
        obtain ⟨hc', hDef⟩ := isDefEqCached_sound hfa hwf hrc hnop hvtyW htyAW hvtyRes htyARes hc5 h
        exact ⟨hc', valA, vtype.toExpr, hvalAW, fun ht => False.elim (Bool.noConfusion ht),
          fun _ => ⟨hlb, hfv, hlp, hres, hlpA, hAnnV, heqVal⟩, hvalARes, hInfV, hDef rfl⟩

theorem checkHDeclTyPostExpected_sound {md : Mode} {env : Env md} {ctx : FinalHEnv md} {limit : Nat}
    (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx limit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env)
    (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel : Nat} {valPreAnnotated checkValResolve isThm checkValEq : Bool} {lps : List LevelParam}
    {tyA valH expectedValH : HExpr md} {cache cache' : CheckCache md}
    (htyAW : tyA.Wf) (htyARes : tyA.toExpr.constsResolve env = true)
    (hvalW : valH.Wf) (hexpVW : expectedValH.Wf)
    (hpreRes : valPreAnnotated = true → checkValResolve = false → valH.toExpr.constsResolve env = true)
    (hc : cache.Ok env)
    (h : checkHDeclTyPostExpected fuel valPreAnnotated checkValResolve isThm checkValEq ctx limit lps tyA valH expectedValH cache = .ok true cache') :
    cache'.Ok env ∧
    (∃ stype : Expr md, ∃ u : Level,
      Rules.Infer env .full 0 tyA.toExpr stype ∧
      Rules.Red env 0 stype (.sort u) ∧
      (isThm = true → ∀ φ, Level.eval φ u = 0)) ∧
    ∃ valA : HExpr md, ∃ vtype : Expr md,
      valA.Wf ∧
      (valPreAnnotated = true → valA = valH) ∧
      (valPreAnnotated = false →
        valH.toExpr.looseBVarsBounded 0 = true ∧
        valH.toExpr.hasFvar = false ∧
        valH.toExpr.allLevelParamsDefined lps = true ∧
        valH.toExpr.constsResolve env = true ∧
        valA.toExpr.allLevelParamsDefined lps = true ∧
        Rules.Annot 0 valH.toExpr valA.toExpr ∧
        (checkValEq = true → valA = expectedValH)) ∧
      valA.toExpr.constsResolve env = true ∧
      Rules.Infer env .full 0 valA.toExpr vtype ∧
      Rules.DefEq env 0 vtype tyA.toExpr := by
  unfold checkHDeclTyPostExpected at h
  cases hinf : inferCached fuel ctx 0 tyA cache with
  | err => rw [hinf] at h; exact nomatch h
  | ok stype c2 =>
    rw [hinf] at h; dsimp only at h
    obtain ⟨hstyW, hstyRes, hInfT, hc2⟩ := inferCached_sound hfa hwf hrc hnop htyAW htyARes hc hinf
    cases hso : ensureSortCached fuel ctx 0 stype c2 with
    | err => rw [hso] at h; exact nomatch h
    | ok u c3 =>
      rw [hso] at h; dsimp only at h
      obtain ⟨hSortT, hc3⟩ := ensureSortCached_sound hfa hwf hrc hnop hstyW hstyRes hc2 hso
      by_cases hthm : (isThm && !Level.isAlwaysZero u) = true
      · rw [ite_eq_left hthm] at h; exact nomatch h
      rw [ite_eq_right hthm] at h
      have hthmZ : isThm = true → ∀ φ, Level.eval φ u = 0 := by
        intro his
        have hz : Level.isAlwaysZero u = true := by
          cases hb : Level.isAlwaysZero u with
          | true => rfl | false => exact absurd (by simp [his, hb]) hthm
        exact Level.isAlwaysZero_sound hz
      obtain ⟨hc', hval⟩ := checkHDeclValExpected_sound hfa hag hwf hrc hnop htyAW htyARes
        hvalW hexpVW hpreRes hc3 h
      exact ⟨hc', ⟨stype.toExpr, u, hInfT, hSortT, hthmZ⟩, hval⟩

theorem checkHDeclPairCachedExpected_sound {md : Mode} {env : Env md} {ctx : FinalHEnv md} {limit : Nat}
    (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx limit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env)
    (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel : Nat} {preAnnotated valPreAnnotated checkTyResolve checkValResolve isThm checkValEq : Bool}
    {lps : List LevelParam} {tyH valH expectedTyH expectedValH : HExpr md}
    {cache cache' : CheckCache md}
    (htyW : tyH.Wf) (hvalW : valH.Wf) (hexpTW : expectedTyH.Wf) (hexpVW : expectedValH.Wf)
    (hpreTyRes : preAnnotated = true → checkTyResolve = false → tyH.toExpr.constsResolve env = true)
    (hpreValRes : valPreAnnotated = true → checkValResolve = false → valH.toExpr.constsResolve env = true)
    (hc : cache.Ok env)
    (h : checkHDeclPairCachedExpected fuel preAnnotated valPreAnnotated checkTyResolve checkValResolve isThm checkValEq
          ctx limit lps tyH valH expectedTyH expectedValH cache = .ok true cache') :
    cache'.Ok env ∧
    ∃ tyA : HExpr md, ∃ stype : Expr md, ∃ u : Level,
      tyA.Wf ∧
      (preAnnotated = true → tyA = tyH) ∧
      (preAnnotated = false →
        LevelParam.nodup lps = true ∧
        tyH.toExpr.looseBVarsBounded 0 = true ∧
        tyH.toExpr.hasFvar = false ∧
        tyH.toExpr.allLevelParamsDefined lps = true ∧
        tyH.toExpr.constsResolve env = true ∧
        tyA.toExpr.allLevelParamsDefined lps = true ∧
        Rules.Annot 0 tyH.toExpr tyA.toExpr ∧
        tyA = expectedTyH) ∧
      tyA.toExpr.constsResolve env = true ∧
      Rules.Infer env .full 0 tyA.toExpr stype ∧
      Rules.Red env 0 stype (.sort u) ∧
      (isThm = true → ∀ φ, Level.eval φ u = 0) ∧
      ∃ valA : HExpr md, ∃ vtype : Expr md,
        valA.Wf ∧
        (valPreAnnotated = true → valA = valH) ∧
        (valPreAnnotated = false →
          valH.toExpr.looseBVarsBounded 0 = true ∧
          valH.toExpr.hasFvar = false ∧
          valH.toExpr.allLevelParamsDefined lps = true ∧
          valH.toExpr.constsResolve env = true ∧
          valA.toExpr.allLevelParamsDefined lps = true ∧
          Rules.Annot 0 valH.toExpr valA.toExpr ∧
          (checkValEq = true → valA = expectedValH)) ∧
        valA.toExpr.constsResolve env = true ∧
        Rules.Infer env .full 0 valA.toExpr vtype ∧
        Rules.DefEq env 0 vtype tyA.toExpr := by
  unfold checkHDeclPairCachedExpected at h; dsimp only at h
  have hcB : cache.bumpIntern.Ok env := hc.bumpIntern
  cases preAnnotated with
  | true =>
    cases checkTyResolve with
    | true =>
      obtain ⟨himp, hc0⟩ := hConstsResolveAtC_sound hag hfa.caps htyW hcB
      rcases hcr : hConstsResolveAtC ctx limit tyH cache.bumpIntern with ⟨tyOk, c0⟩
      simp only [hcr] at himp hc0 h
      by_cases hok : tyOk = true
      case neg => simp [hok] at h
      simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hres : tyH.toExpr.constsResolve env = true := himp hok
      obtain ⟨hc', ⟨stype, u, hInfT, hSortT, hthmZ⟩, hval⟩ :=
        checkHDeclTyPostExpected_sound hfa hag hwf hrc hnop htyW hres
          hvalW hexpVW hpreValRes hc0 h
      exact ⟨hc', tyH, stype, u, htyW, fun _ => rfl, fun hf => False.elim (Bool.noConfusion hf),
        hres, hInfT, hSortT, hthmZ, hval⟩
    | false =>
      obtain ⟨hc', ⟨stype, u, hInfT, hSortT, hthmZ⟩, hval⟩ :=
        checkHDeclTyPostExpected_sound hfa hag hwf hrc hnop htyW (hpreTyRes rfl rfl)
          hvalW hexpVW hpreValRes hcB h
      exact ⟨hc', tyH, stype, u, htyW, fun _ => rfl, fun hf => False.elim (Bool.noConfusion hf),
        hpreTyRes rfl rfl, hInfT, hSortT, hthmZ, hval⟩
  | false =>
    rw [natListNodupFO_eq, htyW.looseBVarsBounded_eq 0, htyW.hasFvar_eq,
      hAllLevelParamsDefined_eq lps htyW] at h
    by_cases hg : (!LevelParam.nodup lps || !tyH.toExpr.looseBVarsBounded 0 ||
        tyH.toExpr.hasFvar || !tyH.toExpr.allLevelParamsDefined lps) = true
    · rw [ite_eq_left hg] at h; exact nomatch h
    rw [ite_eq_right hg] at h
    have hgF : (!LevelParam.nodup lps || !tyH.toExpr.looseBVarsBounded 0 ||
        tyH.toExpr.hasFvar || !tyH.toExpr.allLevelParamsDefined lps) = false := by
      cases hb : (!LevelParam.nodup lps || !tyH.toExpr.looseBVarsBounded 0 ||
          tyH.toExpr.hasFvar || !tyH.toExpr.allLevelParamsDefined lps) <;> simp_all
    obtain ⟨h123, hlp0⟩ := Bool.or_eq_false_iff.mp hgF
    obtain ⟨h12, hfv⟩ := Bool.or_eq_false_iff.mp h123
    obtain ⟨hnd0, hlb0⟩ := Bool.or_eq_false_iff.mp h12
    have hnd : LevelParam.nodup lps = true := by cases hb : LevelParam.nodup lps <;> simp_all
    have hlb : tyH.toExpr.looseBVarsBounded 0 = true := by cases hb : tyH.toExpr.looseBVarsBounded 0 <;> simp_all
    have hlp : tyH.toExpr.allLevelParamsDefined lps = true := by cases hb : tyH.toExpr.allLevelParamsDefined lps <;> simp_all
    obtain ⟨himp, hc0⟩ := hConstsResolveAtC_sound hag hfa.caps htyW hcB
    rcases hcr : hConstsResolveAtC ctx limit tyH cache.bumpIntern with ⟨tyOk, c0⟩
    simp only [hcr] at himp hc0 h
    by_cases hok : tyOk = true
    case neg => simp [hok] at h
    simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have hres : tyH.toExpr.constsResolve env = true := himp hok
    cases hann : annotateCached fuel ctx false 0 tyH c0 with
    | err => rw [hann] at h; exact nomatch h
    | ok tyA c1 =>
      rw [hann] at h; dsimp only at h
      obtain ⟨htyAW, htyARes, hAnnT, hc1⟩ := annotateCached_sound hfa hwf hrc hnop htyW hres hc0 hann
      rw [hAllLevelParamsDefined_eq lps htyAW] at h
      by_cases hfail : (!tyA.toExpr.allLevelParamsDefined lps || !hexprEqFO tyA expectedTyH) = true
      · rw [ite_eq_left hfail] at h; exact nomatch h
      rw [ite_eq_right hfail] at h
      have hfailF : (!tyA.toExpr.allLevelParamsDefined lps || !hexprEqFO tyA expectedTyH) = false := by
        cases hb : (!tyA.toExpr.allLevelParamsDefined lps || !hexprEqFO tyA expectedTyH) <;> simp_all
      obtain ⟨hlpA0, heqT0⟩ := Bool.or_eq_false_iff.mp hfailF
      have hlpA : tyA.toExpr.allLevelParamsDefined lps = true := by
        cases hb : tyA.toExpr.allLevelParamsDefined lps <;> simp_all
      have heqTB : hexprEqFO tyA expectedTyH = true := by
        cases hb : hexprEqFO tyA expectedTyH <;> simp_all
      have heqT : tyA = expectedTyH := HExpr.Wf.eq_of_hexprEqFO htyAW hexpTW heqTB
      obtain ⟨hc', ⟨stype, u, hInfT, hSortT, hthmZ⟩, hval⟩ :=
        checkHDeclTyPostExpected_sound hfa hag hwf hrc hnop htyAW htyARes
          hvalW hexpVW hpreValRes hc1 h
      exact ⟨hc', tyA, stype, u, htyAW, fun ht => False.elim (Bool.noConfusion ht),
        fun _ => ⟨hnd, hlb, hfv, hlp, hres, hlpA, hAnnT, heqT⟩,
        htyARes, hInfT, hSortT, hthmZ, hval⟩

/-! ## Section 5: Structural cache provenance & Phase-B batch extraction -/

/-- Finite derivation tree certifying that a `CheckCache` either is freshly empty
or was returned by accepting some task `j` whose prefix limit is `≤ bound`. -/
inductive CacheProv (ctx : FinalHEnv .anon) (envNatOpCount : Nat)
    (tasks : Array (HDeclTask .anon)) (fuel : Nat) : Nat → CheckCache .anon → Prop where
  | emptySmall (bound : Nat) : CacheProv ctx envNatOpCount tasks fuel bound (CheckCache.empty 256 512 512 128)
  | emptyFull  (bound : Nat) : CacheProv ctx envNatOpCount tasks fuel bound (CheckCache.empty 16384 32768 32768 8192)
  | stepVal {bound j : Nat} {cPrev cNext : CheckCache .anon}
      {isThm checkValEq preAnn valPreAnn chkTyRes chkValRes : Bool}
      {tLim : Nat} {hNat hStr hPU : Bool} {nO : Nat}
      {lps : List LevelParam} {tyH valH expTyH expValH : HExpr .anon}
      (hj : j < tasks.size)
      (ht : tasks.getD j default =
        .valTask isThm checkValEq preAnn valPreAnn chkTyRes chkValRes tLim hNat hStr hPU nO lps tyH valH expTyH expValH)
      (hlim : tLim ≤ bound)
      (hprev : CacheProv ctx envNatOpCount tasks fuel tLim cPrev)
      (hrun : checkHDeclPairCachedExpected fuel preAnn valPreAnn chkTyRes chkValRes isThm checkValEq
        (cfTaskCtx ctx envNatOpCount (tasks.getD j default)) tLim lps tyH valH expTyH expValH
        cPrev = .ok true cNext) :
      CacheProv ctx envNatOpCount tasks fuel bound cNext
  | stepInd {bound j : Nat} {cPrev cNext : CheckCache .anon}
      {tLim : Nat} {hNat hStr hPU : Bool} {nO nP : Nat}
      {indTrie : FinalTrie .anon} {block plannedAdded : List (ConstantInfo .anon)}
      (hj : j < tasks.size)
      (ht : tasks.getD j default = .indTask tLim hNat hStr hPU nO nP indTrie block plannedAdded)
      (hlim : tLim ≤ bound)
      (hprev : CacheProv ctx envNatOpCount tasks fuel tLim cPrev)
      (hrun : checkIndBlockTaskCached
        (cfTaskCtx ctx envNatOpCount (tasks.getD j default)) tLim nP indTrie block plannedAdded
        cPrev = .ok true cNext) :
      CacheProv ctx envNatOpCount tasks fuel bound cNext

theorem CacheProv.mono {ctx : FinalHEnv .anon} {envNatOpCount : Nat}
    {tasks : Array (HDeclTask .anon)} {fuel b₁ b₂ : Nat} {c : CheckCache .anon}
    (h : CacheProv ctx envNatOpCount tasks fuel b₁ c) (hle : b₁ ≤ b₂) :
    CacheProv ctx envNatOpCount tasks fuel b₂ c := by
  cases h with
  | emptySmall _ => exact .emptySmall b₂
  | emptyFull _ => exact .emptyFull b₂
  | stepVal hj ht hl hp hr => exact .stepVal hj ht (Nat.le_trans hl hle) hp hr
  | stepInd hj ht hl hp hr => exact .stepInd hj ht (Nat.le_trans hl hle) hp hr

/-- Acceptance certificate for task `i` with finite non-circular `CacheProv`. -/
def TaskAccepted (ctx : FinalHEnv .anon) (envNatOpCount : Nat)
    (tasks : Array (HDeclTask .anon)) (fuel : Nat) (i : Nat) : Prop :=
  match tasks.getD i default with
  | .valTask isThm checkValEq preAnn valPreAnn chkTyRes chkValRes tLim _ _ _ _ lps tyH valH expTyH expValH =>
    ∃ cIn c1 : CheckCache .anon,
      CacheProv ctx envNatOpCount tasks fuel tLim cIn ∧
      checkHDeclPairCachedExpected fuel preAnn valPreAnn chkTyRes chkValRes isThm checkValEq
        (cfTaskCtx ctx envNatOpCount (tasks.getD i default)) tLim lps tyH valH expTyH expValH
        cIn = .ok true c1
  | .indTask tLim _ _ _ _ nP indTrie block plannedAdded =>
    ∃ cIn c1 : CheckCache .anon,
      CacheProv ctx envNatOpCount tasks fuel tLim cIn ∧
      checkIndBlockTaskCached
        (cfTaskCtx ctx envNatOpCount (tasks.getD i default)) tLim nP indTrie block plannedAdded
        cIn = .ok true c1

theorem nativeWorkerCacheEmpty_prov (ctx : FinalHEnv .anon) (envNatOpCount : Nat)
    (tasks : Array (HDeclTask .anon)) (fuel : Nat) (small : Nat) :
    let wc := nativeWorkerCacheEmpty small
    CacheProv ctx envNatOpCount tasks fuel wc.limit wc.cache := by
  unfold nativeWorkerCacheEmpty
  split
  · exact .emptyFull 0
  · exact .emptySmall 0

private theorem cf_step_val_prov {ctx : FinalHEnv .anon} {envNatOpCount : Nat}
    {tasks : Array (HDeclTask .anon)} {fuel i : Nat} {wc : WorkerCache .anon}
    {c1 : CheckCache .anon}
    {isThm checkValEq preAnn valPreAnn chkTyRes chkValRes : Bool}
    {tLim : Nat} {hNat hStr hPU : Bool} {nO : Nat}
    {lps : List LevelParam} {tyH valH expTyH expValH : HExpr .anon}
    (hi : i < tasks.size)
    (ht : tasks.getD i default =
      .valTask isThm checkValEq preAnn valPreAnn chkTyRes chkValRes tLim hNat hStr hPU nO lps tyH valH expTyH expValH)
    (hprov : CacheProv ctx envNatOpCount tasks fuel wc.limit wc.cache)
    (hrun :
      let cIn := if Nat.ble wc.limit tLim then wc.cache else CheckCache.empty 16384 32768 32768 8192
      checkHDeclPairCachedExpected fuel preAnn valPreAnn chkTyRes chkValRes isThm checkValEq
        (cfTaskCtx ctx envNatOpCount (tasks.getD i default)) tLim lps tyH valH expTyH expValH
        cIn = .ok true c1) :
    CacheProv ctx envNatOpCount tasks fuel tLim c1 ∧
    TaskAccepted ctx envNatOpCount tasks fuel i := by
  dsimp only [TaskAccepted] at ⊢
  rw [ht]
  dsimp only at hrun
  by_cases hle : Nat.ble wc.limit tLim = true
  · rw [ite_eq_left hle] at hrun
    have hprev := hprov.mono (Nat.le_of_ble_eq_true hle)
    exact ⟨.stepVal hi ht (Nat.le_refl _) hprev hrun, wc.cache, c1, hprev, by rw [← ht]; exact hrun⟩
  · rw [ite_eq_right hle] at hrun
    exact ⟨.stepVal hi ht (Nat.le_refl _) (.emptyFull tLim) hrun,
      CheckCache.empty 16384 32768 32768 8192, c1, .emptyFull tLim, by rw [← ht]; exact hrun⟩

private theorem cf_step_ind_prov {ctx : FinalHEnv .anon} {envNatOpCount : Nat}
    {tasks : Array (HDeclTask .anon)} {fuel i : Nat} {wc : WorkerCache .anon}
    {c1 : CheckCache .anon}
    {tLim : Nat} {hNat hStr hPU : Bool} {nO nP : Nat}
    {indTrie : FinalTrie .anon} {block plannedAdded : List (ConstantInfo .anon)}
    (hi : i < tasks.size)
    (ht : tasks.getD i default = .indTask tLim hNat hStr hPU nO nP indTrie block plannedAdded)
    (hprov : CacheProv ctx envNatOpCount tasks fuel wc.limit wc.cache)
    (hrun :
      let cIn := if Nat.ble wc.limit tLim then wc.cache else CheckCache.empty 16384 32768 32768 8192
      checkIndBlockTaskCached
        (cfTaskCtx ctx envNatOpCount (tasks.getD i default)) tLim nP indTrie block plannedAdded
        cIn = .ok true c1) :
    CacheProv ctx envNatOpCount tasks fuel tLim c1 ∧
    TaskAccepted ctx envNatOpCount tasks fuel i := by
  dsimp only [TaskAccepted] at ⊢
  rw [ht]
  dsimp only at hrun
  by_cases hle : Nat.ble wc.limit tLim = true
  · rw [ite_eq_left hle] at hrun
    have hprev := hprov.mono (Nat.le_of_ble_eq_true hle)
    exact ⟨.stepInd hi ht (Nat.le_refl _) hprev hrun, wc.cache, c1, hprev, by rw [← ht]; exact hrun⟩
  · rw [ite_eq_right hle] at hrun
    exact ⟨.stepInd hi ht (Nat.le_refl _) (.emptyFull tLim) hrun,
      CheckCache.empty 16384 32768 32768 8192, c1, .emptyFull tLim, by rw [← ht]; exact hrun⟩

theorem checkBatchLoop_sound (ctx : FinalHEnv .anon) (envNatOpCount : Nat)
    (tasks : Array (HDeclTask .anon)) (fuel hi : Nat) :
    ∀ (rem i checked : Nat) (wc : WorkerCache .anon),
      CacheProv ctx envNatOpCount tasks fuel wc.limit wc.cache →
      checked + rem < cfCheckErrBit →
      i + rem ≤ tasks.size →
      checkBatchLoop ctx envNatOpCount tasks fuel hi rem i checked wc = checked + rem →
      ∀ k, i ≤ k → k < i + rem → TaskAccepted ctx envNatOpCount tasks fuel k
  | 0, _, _, _, _, _, _, _ => fun _ h1 h2 => by omega
  | rem + 1, i, checked, wc, hprov, hltE, hsz, h => by
    unfold checkBatchLoop at h
    split at h
    · omega
    · dsimp only at h
      cases ht : tasks.getD i default with
      | valTask isThm checkValEq preAnn valPreAnn chkTyRes chkValRes tLim hNat hStr hPU nO lps tyH valH expTyH expValH =>
        rw [ht] at h; simp only [HDeclTask.limit] at h
        split at h
        · next c1 hrun =>
          obtain ⟨hprov1, hiAcc⟩ := cf_step_val_prov (by omega) ht hprov (by rw [ht]; exact hrun)
          have hrest := checkBatchLoop_sound ctx envNatOpCount tasks fuel hi rem (i + 1) (checked + 1)
            ⟨c1, tLim⟩ hprov1 (by omega) (by omega)
            (by rw [show checked + 1 + rem = checked + (rem + 1) by omega]; exact h)
          intro k hk1 hk2
          by_cases heq : k = i
          · exact heq ▸ hiAcc
          · exact hrest k (by omega) (by omega)
        · have hbad : cfCheckErrBit + i = checked + (rem + 1) := h
          unfold cfCheckErrBit at hltE hbad; omega
        · have hbad : cfCheckErrBit + i = checked + (rem + 1) := h
          unfold cfCheckErrBit at hltE hbad; omega
      | indTask tLim hNat hStr hPU nO nP indTrie block plannedAdded =>
        rw [ht] at h; simp only [HDeclTask.limit] at h
        split at h
        · next c1 hrun =>
          obtain ⟨hprov1, hiAcc⟩ := cf_step_ind_prov (by omega) ht hprov (by rw [ht]; exact hrun)
          have hrest := checkBatchLoop_sound ctx envNatOpCount tasks fuel hi rem (i + 1) (checked + 1)
            ⟨c1, tLim⟩ hprov1 (by omega) (by omega)
            (by rw [show checked + 1 + rem = checked + (rem + 1) by omega]; exact h)
          intro k hk1 hk2
          by_cases heq : k = i
          · exact heq ▸ hiAcc
          · exact hrest k (by omega) (by omega)
        · have hbad : cfCheckErrBit + i = checked + (rem + 1) := h
          unfold cfCheckErrBit at hltE hbad; omega
        · have hbad : cfCheckErrBit + i = checked + (rem + 1) := h
          unfold cfCheckErrBit at hltE hbad; omega

theorem checkBatchLoopKeep_sound (ctx : FinalHEnv .anon) (envNatOpCount : Nat)
    (tasks : Array (HDeclTask .anon)) (fuel hi : Nat) :
    ∀ (rem i checked : Nat) (wc wc' : WorkerCache .anon),
      CacheProv ctx envNatOpCount tasks fuel wc.limit wc.cache →
      checked + rem < cfCheckErrBit →
      i + rem ≤ tasks.size →
      checkBatchLoopKeep ctx envNatOpCount tasks fuel hi rem i checked wc = ⟨checked + rem, wc'⟩ →
      CacheProv ctx envNatOpCount tasks fuel wc'.limit wc'.cache ∧
      ∀ k, i ≤ k → k < i + rem → TaskAccepted ctx envNatOpCount tasks fuel k
  | 0, _, _, wc, wc', hprov, _, _, h => by
    cases h
    exact ⟨hprov, fun _ h1 h2 => by omega⟩
  | rem + 1, i, checked, wc, wc', hprov, hltE, hsz, h => by
    unfold checkBatchLoopKeep at h
    split at h
    · have h0 := congrArg WorkerBatchRes.result h; dsimp only at h0; omega
    · dsimp only at h
      cases ht : tasks.getD i default with
      | valTask isThm checkValEq preAnn valPreAnn chkTyRes chkValRes tLim hNat hStr hPU nO lps tyH valH expTyH expValH =>
        rw [ht] at h; simp only [HDeclTask.limit] at h
        split at h
        · next c1 hrun =>
          obtain ⟨hprov1, hiAcc⟩ := cf_step_val_prov (by omega) ht hprov (by rw [ht]; exact hrun)
          obtain ⟨hprov', hrest⟩ := checkBatchLoopKeep_sound ctx envNatOpCount tasks fuel hi rem
            (i + 1) (checked + 1) ⟨c1, tLim⟩ wc' hprov1 (by omega) (by omega)
            (by rw [show checked + 1 + rem = checked + (rem + 1) by omega]; exact h)
          refine ⟨hprov', fun k hk1 hk2 => ?_⟩
          by_cases heq : k = i
          · exact heq ▸ hiAcc
          · exact hrest k (by omega) (by omega)
        · have h0 := congrArg WorkerBatchRes.result h; dsimp only at h0; omega
        · have h0 := congrArg WorkerBatchRes.result h; dsimp only at h0; omega
      | indTask tLim hNat hStr hPU nO nP indTrie block plannedAdded =>
        rw [ht] at h; simp only [HDeclTask.limit] at h
        split at h
        · next c1 hrun =>
          obtain ⟨hprov1, hiAcc⟩ := cf_step_ind_prov (by omega) ht hprov (by rw [ht]; exact hrun)
          obtain ⟨hprov', hrest⟩ := checkBatchLoopKeep_sound ctx envNatOpCount tasks fuel hi rem
            (i + 1) (checked + 1) ⟨c1, tLim⟩ wc' hprov1 (by omega) (by omega)
            (by rw [show checked + 1 + rem = checked + (rem + 1) by omega]; exact h)
          refine ⟨hprov', fun k hk1 hk2 => ?_⟩
          by_cases heq : k = i
          · exact heq ▸ hiAcc
          · exact hrest k (by omega) (by omega)
        · have h0 := congrArg WorkerBatchRes.result h; dsimp only at h0; omega
        · have h0 := congrArg WorkerBatchRes.result h; dsimp only at h0; omega

theorem nativeCheckBatch_sound {env : PhaseAEnv} {lo hi fuel : Nat}
    (hlo : lo ≤ hi) (hhi : hi ≤ env.tasks.size) (hbound : hi - lo < cfCheckErrBit)
    (h : nativeCheckBatch env lo hi fuel = hi - lo) :
    env.failed = false ∧
    ∀ k, lo ≤ k → k < hi → TaskAccepted env.ctx env.natOpCount env.tasks fuel k := by
  unfold nativeCheckBatch at h
  cases hf : env.failed with
  | true => rw [hf, ite_eq_left rfl] at h; omega
  | false =>
    rw [hf, ite_eq_right (by decide)] at h
    have hcl : (if Nat.ble env.tasks.size hi then env.tasks.size else hi) = hi := by
      split
      · next hb => exact Nat.le_antisymm (Nat.le_of_ble_eq_true hb) hhi
      · rfl
    rw [hcl] at h
    refine ⟨rfl, ?_⟩
    by_cases he : Nat.ble hi lo = true
    · have heq : hi = lo := Nat.le_antisymm (Nat.le_of_ble_eq_true he) hlo
      intro k h1 h2; omega
    · rw [ite_eq_right he] at h
      have hprov : CacheProv env.ctx env.natOpCount env.tasks fuel 0
          (if Nat.ble (hi - lo) 8 then CheckCache.empty 256 512 512 128
           else CheckCache.empty 16384 32768 32768 8192) := by
        split
        · exact .emptySmall 0
        · exact .emptyFull 0
      have hacc := checkBatchLoop_sound env.ctx env.natOpCount env.tasks fuel hi (hi - lo) lo 0
        ⟨if Nat.ble (hi - lo) 8 then CheckCache.empty 256 512 512 128
         else CheckCache.empty 16384 32768 32768 8192, 0⟩ hprov (by omega) (by omega)
        (by rw [Nat.zero_add]; exact h)
      intro k h1 h2; exact hacc k h1 (by omega)

theorem nativeCheckBatchCached_sound {env : PhaseAEnv} {wc wc' : WorkerCache .anon}
    {lo hi fuel : Nat}
    (hprov : CacheProv env.ctx env.natOpCount env.tasks fuel wc.limit wc.cache)
    (hlo : lo ≤ hi) (hhi : hi ≤ env.tasks.size) (hbound : hi - lo < cfCheckErrBit)
    (h : nativeCheckBatchCached env wc lo hi fuel = ⟨hi - lo, wc'⟩) :
    env.failed = false ∧
    CacheProv env.ctx env.natOpCount env.tasks fuel wc'.limit wc'.cache ∧
    ∀ k, lo ≤ k → k < hi → TaskAccepted env.ctx env.natOpCount env.tasks fuel k := by
  unfold nativeCheckBatchCached at h
  cases hf : env.failed with
  | true =>
    rw [hf, ite_eq_left rfl] at h
    have h0 := congrArg WorkerBatchRes.result h
    dsimp only at h0
    omega
  | false =>
    rw [hf, ite_eq_right (by decide)] at h
    have hcl : (if Nat.ble env.tasks.size hi then env.tasks.size else hi) = hi := by
      split
      · next hb => exact Nat.le_antisymm (Nat.le_of_ble_eq_true hb) hhi
      · rfl
    rw [hcl] at h
    refine ⟨rfl, ?_⟩
    by_cases he : Nat.ble hi lo = true
    · rw [ite_eq_left he] at h
      have h0 := congrArg WorkerBatchRes.result h
      dsimp only at h0
      have h1 := congrArg WorkerBatchRes.cache h
      dsimp only at h1
      subst h1
      have heq : hi = lo := Nat.le_antisymm (Nat.le_of_ble_eq_true he) hlo
      exact ⟨hprov, fun _ h1 h2 => by omega⟩
    · rw [ite_eq_right he] at h
      obtain ⟨hprov', hacc⟩ := checkBatchLoopKeep_sound env.ctx env.natOpCount env.tasks fuel hi
        (hi - lo) lo 0 wc wc' hprov (by omega) (by omega) (by rw [Nat.zero_add]; exact h)
      exact ⟨hprov', fun k h1 h2 => hacc k h1 (by omega)⟩

/-! ## Section 6: Phase-A trace invariant & `nativeEnvAddBatch` preservation -/

/-- Pure ghost snapshot of the Phase-A state (zero runtime overhead in `PhaseAEnv`). -/
structure PhaseAGhost where
  ctx        : FinalHEnv .anon
  limit      : Nat
  natOpCount : Nat
  indTrie    : FinalTrie .anon
  tasks      : Array (HDeclTask .anon)
  cache      : CheckCache .anon
  lc         : LiftCache .anon
  uc         : UnliftCache .anon

def PhaseAGhost.ofEnv (e : PhaseAEnv) : PhaseAGhost :=
  ⟨e.ctx, e.limit, e.natOpCount, e.indTrie, e.tasks, e.indCache, e.lc, e.uc⟩

def PhaseAGhost.ofWork (w : CfkPhaseAWork) : PhaseAGhost :=
  ⟨w.ctx, w.limit, w.natOpCount, w.indTrie, w.tasks, w.cache, w.lc, w.uc⟩

/-- Single-expression Phase-A annotation step for `mode = 2`:
either syntactic (`!hasBLP` or `hThmFastAnnot?`, deferring `hConstsResolveAtC` to Phase B with
`chkRes = true`) or full (`hConstsResolveAtC` + `annotateCached` + `hUnliftIfChanged`,
with `chkRes = false`). -/
inductive Mode2AnnotStep (ctx : FinalHEnv .anon) (limit : Nat) (lps : List LevelParam) :
    Bool → Expr .anon → HExpr .anon → CheckCache .anon → UnliftCache .anon →
    Bool → HExpr .anon → Expr .anon → CheckCache .anon → UnliftCache .anon → Prop where
  | noBLP (bump : Bool) (raw : Expr .anon) (eH : HExpr .anon)
      (c : CheckCache .anon) (uc : UnliftCache .anon)
      (hblp : HExpr.hasBLP eH = false) :
      Mode2AnnotStep ctx limit lps bump raw eH c uc true eH raw c uc
  | thmFast (bump : Bool) (raw : Expr .anon) (eH eA : HExpr .anon)
      (c : CheckCache .anon) (uc : UnliftCache .anon)
      (hfast : hThmFastAnnot? eH = some eA) :
      Mode2AnnotStep ctx limit lps bump raw eH c uc true eA (exprThmFastAnnot raw) c uc
  | full (bump : Bool) (raw : Expr .anon) (eH eA : HExpr .anon) (rawA : Expr .anon)
      (c c0a c1 : CheckCache .anon) (uc uc1 : UnliftCache .anon)
      (hcr : hConstsResolveAtC ctx limit eH (if bump then c.bumpIntern else c) = ⟨true, c0a⟩)
      (hann : annotateCached cfPhaseAFuel ctx false 0 eH c0a = .ok eA c1)
      (hlpA : hAllLevelParamsDefined lps eA = true)
      (hu : hUnliftIfChanged raw eH eA uc = (rawA, uc1)) :
      Mode2AnnotStep ctx limit lps bump raw eH c uc false eA rawA c1 uc1

/-- Structural Phase-A step relation linking `g` to `g'` for one decoded `Declaration .anon`,
covering `mode = 0` (`sync`), `mode = 1`, `mode = 2`, and `tag = 7` parallel `indDecl` (`indPar`). -/
inductive PhaseAStep : PhaseAGhost → Declaration .anon → PhaseAGhost → Prop where
  | sync (ev : Evidences .anon) (d : Declaration .anon) (g : PhaseAGhost)
      (st' : CachedCheckState .anon)
      (hrun : checkDeclNativeSeq cfPhaseAFuel false ev
        ⟨g.ctx, g.limit, Env.empty, g.indTrie, g.cache, g.lc, g.uc, DualArena.ofEmpty 128⟩ d = .ok st') :
      PhaseAStep g d
        ⟨st'.ctx, st'.limit,
         if cfkIsNatOpDefnDecl d then g.natOpCount + 1 else g.natOpCount,
         st'.indTrie, g.tasks, st'.cache, st'.lc, st'.uc⟩
  | mode1 (g : PhaseAGhost) (isDefn isThm : Bool) (cv : ConstantVal .anon)
      (val : Expr .anon) (hint : ReducibilityHint)
      (tyH valH pTyH pValH : HExpr .anon)
      (hlim : g.limit < 1073741823)
      (hnotBoth : ¬ (isDefn = true ∧ isThm = true))
      (hanc : declAnchorOkFO
        (if isDefn = true then Declaration.defnDecl cv val hint
         else if isThm = true then Declaration.thmDecl cv val
         else Declaration.opaqueDecl cv val) = true)
      (hct : keyIsCompilerTrustFO cv.name = false)
      (hnat : isDefn = true →
        keyListContainsFO natOpNames cv.name = false ∧
        keyListContainsFO natDivModNames cv.name = false)
      (hfresh : (g.ctx.indexedFind? g.limit cv.name).isNone = true)
      (hres : keyListContainsFO reservedBasisNames cv.name = false)
      (hproj : keyIsProjFnShapeFO cv.name = false)
      (hnd : LevelParam.nodup cv.levelParams = true)
      (htyW : tyH.Wf) (hvalW : valH.Wf) (hpTyW : pTyH.Wf) (hpValW : pValH.Wf)
      (htyE : tyH.toExpr = cv.type) (hvalE : valH.toExpr = val)
      (hpTyB : pTyH.toExpr.looseBVarsBounded 0 = true)
      (hpTyF : pTyH.toExpr.hasFvar = false)
      (hpValB : isDefn = true → pValH.toExpr.looseBVarsBounded 0 = true)
      (hpValF : isDefn = true → pValH.toExpr.hasFvar = false) :
      PhaseAStep g
        (if isDefn = true then Declaration.defnDecl cv val hint
         else if isThm = true then Declaration.thmDecl cv val
         else Declaration.opaqueDecl cv val)
        ⟨(g.ctx.insertSlot (UInt32.ofNat (g.limit + 1))
            (if isDefn then .defnInfo ⟨cv.name, cv.levelParams, pTyH⟩ pValH hint
             else if isThm then .thmInfo ⟨cv.name, cv.levelParams, pTyH⟩ (HExpr.mkBVar 0)
             else .axiomInfo ⟨cv.name, cv.levelParams, pTyH⟩)).refreshCaps (g.limit + 1),
         g.limit + 1, g.natOpCount,
         g.indTrie.overlay
           (if isDefn then .defnInfo ⟨cv.name, cv.levelParams, pTyH.toExpr⟩ pValH.toExpr hint
            else if isThm then .thmInfo ⟨cv.name, cv.levelParams, pTyH.toExpr⟩ (.bvar 0)
            else .axiomInfo ⟨cv.name, cv.levelParams, pTyH.toExpr⟩),
         g.tasks.push
           (.valTask isThm isDefn false false false false g.limit
            g.ctx.hasNat g.ctx.hasStr g.ctx.hasPUnit g.natOpCount
            cv.levelParams tyH valH pTyH (if isDefn then pValH else valH)),
         g.cache, g.lc, g.uc⟩
  | mode2Defn (g : PhaseAGhost) (cv : ConstantVal .anon) (val : Expr .anon)
      (hint : ReducibilityHint) (tyH valH tyA valA : HExpr .anon)
      (tyRawA valRawA : Expr .anon) (chkTyRes chkValRes : Bool)
      (c1 c2 : CheckCache .anon) (uc1 uc2 : UnliftCache .anon)
      (hlim : g.limit < 1073741823)
      (hanc : declAnchorOkFO (.defnDecl cv val hint) = true)
      (hct : keyIsCompilerTrustFO cv.name = false)
      (hnat : keyListContainsFO natOpNames cv.name = false ∧
        keyListContainsFO natDivModNames cv.name = false)
      (hfresh : (g.ctx.indexedFind? g.limit cv.name).isNone = true)
      (hres : keyListContainsFO reservedBasisNames cv.name = false)
      (hproj : keyIsProjFnShapeFO cv.name = false)
      (hnd : LevelParam.nodup cv.levelParams = true)
      (htyW : tyH.Wf) (hvalW : valH.Wf)
      (htyE : tyH.toExpr = cv.type) (hvalE : valH.toExpr = val)
      (htyB : tyH.toExpr.looseBVarsBounded 0 = true)
      (htyF : tyH.toExpr.hasFvar = false)
      (htyL : tyH.toExpr.allLevelParamsDefined cv.levelParams = true)
      (hvalB : valH.toExpr.looseBVarsBounded 0 = true)
      (hvalF : valH.toExpr.hasFvar = false)
      (hvalL : valH.toExpr.allLevelParamsDefined cv.levelParams = true)
      (hTyStep : Mode2AnnotStep g.ctx g.limit cv.levelParams true cv.type tyH g.cache g.uc
        chkTyRes tyA tyRawA c1 uc1)
      (hValStep : Mode2AnnotStep g.ctx g.limit cv.levelParams chkTyRes val valH c1 uc1
        chkValRes valA valRawA c2 uc2) :
      PhaseAStep g (.defnDecl cv val hint)
        ⟨(g.ctx.insertSlot (UInt32.ofNat (g.limit + 1)) (.defnInfo ⟨cv.name, cv.levelParams, tyA⟩ valA hint)).refreshCaps (g.limit + 1),
         g.limit + 1, g.natOpCount,
         g.indTrie.overlay (.defnInfo ⟨cv.name, cv.levelParams, tyRawA⟩ valRawA hint),
         g.tasks.push
           (.valTask false false true true chkTyRes chkValRes g.limit
            g.ctx.hasNat g.ctx.hasStr g.ctx.hasPUnit g.natOpCount
            cv.levelParams tyA valA tyA valA),
         c2, g.lc, uc2⟩
  | mode2NonDefn (g : PhaseAGhost) (isThm : Bool) (cv : ConstantVal .anon)
      (val : Expr .anon) (tyH valH tyA : HExpr .anon) (tyRawA : Expr .anon)
      (chkTyRes : Bool) (c1 : CheckCache .anon) (uc1 : UnliftCache .anon)
      (hlim : g.limit < 1073741823)
      (hanc : declAnchorOkFO
        (if isThm = true then Declaration.thmDecl cv val else Declaration.opaqueDecl cv val) = true)
      (hct : keyIsCompilerTrustFO cv.name = false)
      (hfresh : (g.ctx.indexedFind? g.limit cv.name).isNone = true)
      (hres : keyListContainsFO reservedBasisNames cv.name = false)
      (hproj : keyIsProjFnShapeFO cv.name = false)
      (hnd : LevelParam.nodup cv.levelParams = true)
      (htyW : tyH.Wf) (hvalW : valH.Wf)
      (htyE : tyH.toExpr = cv.type) (hvalE : valH.toExpr = val)
      (htyB : tyH.toExpr.looseBVarsBounded 0 = true)
      (htyF : tyH.toExpr.hasFvar = false)
      (htyL : tyH.toExpr.allLevelParamsDefined cv.levelParams = true)
      (hTyStep : Mode2AnnotStep g.ctx g.limit cv.levelParams true cv.type tyH g.cache g.uc
        chkTyRes tyA tyRawA c1 uc1) :
      PhaseAStep g
        (if isThm = true then Declaration.thmDecl cv val else Declaration.opaqueDecl cv val)
        ⟨(g.ctx.insertSlot (UInt32.ofNat (g.limit + 1))
            (if isThm then .thmInfo ⟨cv.name, cv.levelParams, tyA⟩ (HExpr.mkBVar 0)
             else .axiomInfo ⟨cv.name, cv.levelParams, tyA⟩)).refreshCaps (g.limit + 1),
         g.limit + 1, g.natOpCount,
         g.indTrie.overlay
           (if isThm then .thmInfo ⟨cv.name, cv.levelParams, tyRawA⟩ (.bvar 0)
            else .axiomInfo ⟨cv.name, cv.levelParams, tyRawA⟩),
         g.tasks.push
           (.valTask isThm false true false chkTyRes false g.limit
            g.ctx.hasNat g.ctx.hasStr g.ctx.hasPUnit g.natOpCount
            cv.levelParams tyA valH tyA valH),
         c1, g.lc, uc1⟩
  | indPar (g : PhaseAGhost) (block : List (ConstantInfo .anon)) (nP : Nat)
      (plannedAdded : List (ConstantInfo .anon))
      (ctx' : FinalHEnv .anon) (limit' : Nat) (env' : Env .anon)
      (indTrie' : FinalTrie .anon) (lc' : LiftCache .anon)
      (hlim : g.limit < 1073741823)
      (hanc : declAnchorOkFO (.indDecl block nP) = true)
      (hpin : (basisPinHitFO block).isNone = true)
      (hpOk : indParamsOkFO nP block = true)
      (hparts : (blockParts?FO nP block).isSome = true)
      (hne : plannedAdded.isEmpty = false)
      (hnb : hAddedNoBackAux g.ctx g.limit plannedAdded = true)
      (hseq : seqInstallList g.ctx g.limit Env.empty g.indTrie g.lc plannedAdded.reverse =
        .ok (ctx', limit', env', indTrie', lc'))
      (hrcOk : hAddedRecCtorsOk ctx' limit' plannedAdded = true) :
      PhaseAStep g (.indDecl block nP)
        ⟨ctx', limit', g.natOpCount, indTrie',
         g.tasks.push (.indTask g.limit g.ctx.hasNat g.ctx.hasStr g.ctx.hasPUnit g.natOpCount
           nP g.indTrie block plannedAdded),
         g.cache, lc', g.uc⟩

/-- Reflexive-transitive closure of `PhaseAStep` (plus chunk-boundary `refreshCaps`)
over a list of decoded declarations. -/
inductive PhaseATrace : PhaseAGhost → List (Declaration .anon) → PhaseAGhost → Prop where
  | nil (g : PhaseAGhost) : PhaseATrace g [] g
  | refresh {g₀ g₁ : PhaseAGhost} {ds : List (Declaration .anon)} :
      PhaseATrace g₀ ds g₁ → PhaseATrace g₀ ds { g₁ with ctx := g₁.ctx.refreshCaps g₁.limit }
  | snoc {g₀ g₁ g₂ : PhaseAGhost} {ds : List (Declaration .anon)} {d : Declaration .anon} :
      PhaseATrace g₀ ds g₁ → PhaseAStep g₁ d g₂ → PhaseATrace g₀ (ds ++ [d]) g₂

theorem PhaseATrace.trans {g₀ g₁ g₂ : PhaseAGhost} {ds₁ ds₂ : List (Declaration .anon)}
    (h₁ : PhaseATrace g₀ ds₁ g₁) (h₂ : PhaseATrace g₁ ds₂ g₂) :
    PhaseATrace g₀ (ds₁ ++ ds₂) g₂ := by
  induction h₂ with
  | nil => simpa using h₁
  | refresh _ ih => exact .refresh ih
  | snoc _ hs ih => rw [← List.append_assoc]; exact .snoc ih hs

theorem PhaseATrace.single {g₀ g₁ : PhaseAGhost} {d : Declaration .anon}
    (hs : PhaseAStep g₀ d g₁) : PhaseATrace g₀ [d] g₁ :=
  .snoc (.nil g₀) hs

private theorem cfkRunSyncDecl_trace (ev : Evidences .anon) (w : CfkPhaseAWork)
    (d : Declaration .anon) (nextPos : Nat) (w' : CfkPhaseAWork)
    (h : cfkRunSyncDecl ev w d nextPos = w') (hok : w'.ok = true) :
    PhaseAStep (PhaseAGhost.ofWork w) d (PhaseAGhost.ofWork w') := by
  rcases w with ⟨ok, ctx, limit, natOpCount, indTrie, tasks, cache, lc, uc, pos⟩
  unfold cfkRunSyncDecl at h
  dsimp only at h
  cases hr : checkDeclNativeSeq cfPhaseAFuel false ev ⟨ctx, limit, Env.empty, indTrie, cache, lc, uc, DualArena.ofEmpty 128⟩ d with
  | error _ => rw [hr] at h; subst h; exact nomatch hok
  | ok st1 => rw [hr] at h; subst h; exact .sync ev d _ st1 hr

private theorem cfkRunParIndDecl_trace (w : CfkPhaseAWork)
    (block : List (ConstantInfo .anon)) (nP : Nat)
    (plannedAdded : List (ConstantInfo .anon)) (nextPos : Nat) (w' : CfkPhaseAWork)
    (h : cfkRunParIndDecl w block nP plannedAdded nextPos = w') (hok : w'.ok = true) :
    PhaseAStep (PhaseAGhost.ofWork w) (.indDecl block nP) (PhaseAGhost.ofWork w') := by
  rcases w with ⟨ok, ctx, limit, natOpCount, indTrie, tasks, cache, lc, uc, pos⟩
  unfold cfkRunParIndDecl at h; dsimp only at h
  by_cases hpre : (Nat.ble 1073741823 limit || !declAnchorOkFO (.indDecl block nP) ||
      !(basisPinHitFO block).isNone || !indParamsOkFO nP block ||
      !(blockParts?FO nP block).isSome || plannedAdded.isEmpty ||
      !hAddedNoBackAux ctx limit plannedAdded) = true
  · rw [ite_eq_left hpre] at h; subst h; exact nomatch hok
  rw [ite_eq_right hpre] at h
  have hpreF : (Nat.ble 1073741823 limit || !declAnchorOkFO (.indDecl block nP) ||
      !(basisPinHitFO block).isNone || !indParamsOkFO nP block ||
      !(blockParts?FO nP block).isSome || plannedAdded.isEmpty ||
      !hAddedNoBackAux ctx limit plannedAdded) = false := by
    cases hb : (Nat.ble 1073741823 limit || !declAnchorOkFO (.indDecl block nP) ||
        !(basisPinHitFO block).isNone || !indParamsOkFO nP block ||
        !(blockParts?FO nP block).isSome || plannedAdded.isEmpty ||
        !hAddedNoBackAux ctx limit plannedAdded) with
    | false => rfl
    | true => exact absurd hb hpre
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hpreF
  obtain ⟨⟨⟨⟨⟨⟨hlimF, hanc⟩, hpin⟩, hpOk⟩, hparts⟩, hne⟩, hnb⟩ := hpreF
  have hlim : limit < 1073741823 := by
    have : ¬ (1073741823 ≤ limit) := fun h1 => by rw [Nat.ble_eq_true_of_le h1] at hlimF; exact nomatch hlimF
    omega
  cases hseq : seqInstallList ctx limit Env.empty indTrie lc plannedAdded.reverse with
  | error _ => rw [hseq] at h; subst h; exact nomatch hok
  | ok r =>
    obtain ⟨ctx', limit', env', indTrie', lc'⟩ := r
    rw [hseq] at h; dsimp only at h
    by_cases hrc : (!hAddedRecCtorsOk ctx' limit' plannedAdded) = true
    · rw [ite_eq_left hrc] at h; subst h; exact nomatch hok
    rw [ite_eq_right hrc] at h
    have hrcOk : hAddedRecCtorsOk ctx' limit' plannedAdded = true := by
      cases hb : hAddedRecCtorsOk ctx' limit' plannedAdded with
      | true => rfl
      | false => rw [hb] at hrc; exact absurd rfl hrc
    subst h
    exact .indPar _ block nP plannedAdded ctx' limit' env' indTrie' lc'
      hlim hanc hpin hpOk hparts hne hnb hseq hrcOk

private theorem cfkParallelDeclPreOk_elim {ctx : FinalHEnv .anon} {limit : Nat}
    {isDefn : Bool} {d : Declaration .anon} {cv : ConstantVal .anon}
    (h : cfkParallelDeclPreOk ctx limit isDefn d cv = true) :
    limit < 1073741823 ∧
    declAnchorOkFO d = true ∧
    keyIsCompilerTrustFO cv.name = false ∧
    (isDefn = true →
      keyListContainsFO natOpNames cv.name = false ∧
      keyListContainsFO natDivModNames cv.name = false) ∧
    (ctx.indexedFind? limit cv.name).isNone = true ∧
    keyListContainsFO reservedBasisNames cv.name = false ∧
    keyIsProjFnShapeFO cv.name = false ∧
    LevelParam.nodup cv.levelParams = true := by
  unfold cfkParallelDeclPreOk at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', natListNodupFO_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨?_, h2, h3, ?_, h5, h6, h7, h8⟩
  · have : ¬ (1073741823 ≤ limit) := fun hle => by rw [Nat.ble_eq_true_of_le hle] at h1; exact nomatch h1
    omega
  · intro his; subst his; simpa [Bool.or_eq_false_iff] using h4

private theorem cfkProcessValDecl_trace (ws : Array UInt32) (nWords : Nat)
    (tbl : CfkExprTables) (ev : Evidences .anon) (kind : Nat)
    (w w' : CfkPhaseAWork) (htbl : CfkExprTablesOk tbl)
    (h : cfkProcessValDecl ws nWords tbl ev kind w = w') (hok : w'.ok = true) :
    ∃ d, PhaseAStep (PhaseAGhost.ofWork w) d (PhaseAGhost.ofWork w') := by
  rcases w with ⟨ok, ctx, limit, natOpCount, indTrie, tasks, cache, lc, uc, pos⟩
  unfold cfkProcessValDecl at h
  dsimp only at h
  cases hM : cfkReadNat ws nWords pos with
  | mk mOk modeVal mPos =>
    rw [hM] at h; dsimp only at h
    cases mOk with
    | false => subst h; exact nomatch hok
    | true =>
      cases hCv : cfkReadConstValIds ws nWords tbl.hExprs.size mPos with
      | mk cvOk cvIds cvPos =>
        rw [hCv] at h
        cases cvOk with
        | false => subst h; exact nomatch hok
        | true =>
          dsimp only at h
          have htyLt : cvIds.tyId < tbl.hExprs.size := cfkReadConstValIds_lt hCv
          obtain ⟨htyW, htyE⟩ := htbl.2 cvIds.tyId htyLt
          cases hVal : cfkReadNat ws nWords cvPos with
          | mk vOk valId vPos =>
            rw [hVal] at h; dsimp only at h
            by_cases hvalBad : (!vOk || !Nat.blt valId tbl.hExprs.size) = true
            · rw [ite_eq_left hvalBad] at h; subst h; exact nomatch hok
            rw [ite_eq_right hvalBad] at h
            have hvalLt : valId < tbl.hExprs.size := by
              have hb : Nat.blt valId tbl.hExprs.size = true := by
                cases h0 : Nat.blt valId tbl.hExprs.size with
                | true => rfl
                | false =>
                  rw [h0] at hvalBad; cases vOk <;> exact absurd hvalBad (by decide)
              exact lt_of_blt hb
            obtain ⟨hvalW, hvalE⟩ := htbl.2 valId hvalLt
            cases hHint : (if Nat.beq kind 0 then cfkReadHint ws nWords vPos else ⟨true, .opaque, vPos⟩) with
            | mk hintOk hintVal hintPos =>
              rw [hHint] at h; dsimp only at h
              cases hintOk with
              | false => subst h; exact nomatch hok
              | true =>
                let cvRaw : ConstantVal .anon := ⟨cvIds.name, cvIds.lps, tbl.rawExprs.getD cvIds.tyId (.sort .zero)⟩
                let valRaw : Expr .anon := tbl.rawExprs.getD valId (.sort .zero)
                let d : Declaration .anon :=
                  if Nat.beq kind 0 then .defnDecl cvRaw valRaw hintVal
                  else if Nat.beq kind 1 then .thmDecl cvRaw valRaw
                  else .opaqueDecl cvRaw valRaw
                by_cases hm0 : Nat.beq modeVal 0 = true
                · rw [ite_eq_left hm0] at h
                  exact ⟨d, cfkRunSyncDecl_trace ev _ d hintPos w' h hok⟩
                rw [ite_eq_right hm0] at h
                by_cases hm1 : Nat.beq modeVal 1 = true
                · rw [ite_eq_left hm1] at h
                  let isDefn := Nat.beq kind 0
                  let isThm := Nat.beq kind 1
                  cases hPTy : cfkReadNat ws nWords hintPos with
                  | mk pTyOk pTyId pTyPos =>
                    rw [hPTy] at h; dsimp only at h
                    cases hPVal : (if isDefn then cfkReadNat ws nWords pTyPos else ⟨true, valId, pTyPos⟩) with
                    | mk pValOk pValId pValPos =>
                      rw [hPVal] at h; dsimp only at h
                      by_cases hpb : (!pTyOk || !pValOk || !Nat.blt pTyId tbl.hExprs.size || !Nat.blt pValId tbl.hExprs.size) = true
                      · rw [ite_eq_left hpb] at h; subst h; exact nomatch hok
                      rw [ite_eq_right hpb] at h
                      have hpTyLt : pTyId < tbl.hExprs.size := by
                        cases hb : Nat.blt pTyId tbl.hExprs.size <;> simp_all
                      have hpValLt : pValId < tbl.hExprs.size := by
                        cases hb : Nat.blt pValId tbl.hExprs.size <;> simp_all
                      obtain ⟨hpTyW, hpTyE⟩ := htbl.2 pTyId hpTyLt
                      obtain ⟨hpValW, hpValE⟩ := htbl.2 pValId hpValLt
                      by_cases hpre : (!cfkParallelDeclPreOk ctx limit isDefn d cvRaw) = true
                      · rw [ite_eq_left hpre] at h; subst h; exact nomatch hok
                      rw [ite_eq_right hpre] at h
                      have hpreT : cfkParallelDeclPreOk ctx limit isDefn d cvRaw = true := by
                        cases hb : cfkParallelDeclPreOk ctx limit isDefn d cvRaw <;> simp_all
                      obtain ⟨hlim, hanc, hct, hnat, hfresh, hres, hproj, hnd⟩ := cfkParallelDeclPreOk_elim hpreT
                      let pTyH := tbl.hExprs.getD pTyId HExpr.dummy
                      let pValH := tbl.hExprs.getD pValId HExpr.dummy
                      by_cases hcl : (!HExpr.looseBVarsBounded 0 pTyH || HExpr.hasFvar pTyH ||
                          (isDefn && (!HExpr.looseBVarsBounded 0 pValH || HExpr.hasFvar pValH))) = true
                      · rw [ite_eq_left hcl] at h; subst h; exact nomatch hok
                      rw [ite_eq_right hcl] at h
                      subst h
                      have hclF : (!HExpr.looseBVarsBounded 0 pTyH || HExpr.hasFvar pTyH ||
                          (isDefn && (!HExpr.looseBVarsBounded 0 pValH || HExpr.hasFvar pValH))) = false := by
                        cases hb : (!HExpr.looseBVarsBounded 0 pTyH || HExpr.hasFvar pTyH ||
                            (isDefn && (!HExpr.looseBVarsBounded 0 pValH || HExpr.hasFvar pValH))) <;> simp_all
                      rw [hpTyW.looseBVarsBounded_eq 0, hpTyW.hasFvar_eq,
                          hpValW.looseBVarsBounded_eq 0, hpValW.hasFvar_eq] at hclF
                      obtain ⟨hpt12, hpv12⟩ := Bool.or_eq_false_iff.mp hclF
                      obtain ⟨hpTyB0, hpTyF⟩ := Bool.or_eq_false_iff.mp hpt12
                      have hpTyB : pTyH.toExpr.looseBVarsBounded 0 = true := by
                        cases hb : pTyH.toExpr.looseBVarsBounded 0 with
                        | false => rw [hb] at hpTyB0; exact nomatch hpTyB0
                        | true => rfl
                      have hpValBF : isDefn = true →
                          pValH.toExpr.looseBVarsBounded 0 = true ∧ pValH.toExpr.hasFvar = false := by
                        intro hd0
                        rw [hd0, Bool.true_and, Bool.or_eq_false_iff] at hpv12
                        constructor
                        · cases hb : pValH.toExpr.looseBVarsBounded 0 with
                          | false => have h0 := hpv12.1; rw [hb] at h0; exact nomatch h0
                          | true => rfl
                        · exact hpv12.2
                      have hnotBoth : ¬ (isDefn = true ∧ isThm = true) := by
                        intro ⟨h0, h1⟩
                        have hk0 : kind = 0 := Nat.eq_of_beq_eq_true h0
                        have hk1 : kind = 1 := Nat.eq_of_beq_eq_true h1
                        omega
                      have hs := PhaseAStep.mode1
                        (PhaseAGhost.ofWork ⟨ok, ctx, limit, natOpCount, indTrie, tasks, cache, lc, uc, pos⟩)
                        isDefn isThm cvRaw valRaw hintVal
                        (tbl.hExprs.getD cvIds.tyId HExpr.dummy)
                        (tbl.hExprs.getD valId HExpr.dummy) pTyH pValH
                        hlim hnotBoth hanc hct hnat hfresh hres hproj hnd
                        htyW hvalW hpTyW hpValW htyE hvalE hpTyB hpTyF
                        (fun hd0 => (hpValBF hd0).1) (fun hd0 => (hpValBF hd0).2)
                      rw [hpTyE, hpValE] at hs
                      exact ⟨d, hs⟩
                rw [ite_eq_right hm1] at h
                by_cases hm2 : Nat.beq modeVal 2 = true
                · rw [ite_eq_left hm2] at h
                  let isDefn := Nat.beq kind 0
                  let isThm := Nat.beq kind 1
                  by_cases hpre : (!cfkParallelDeclPreOk ctx limit isDefn d cvRaw) = true
                  · rw [ite_eq_left hpre] at h; subst h; exact nomatch hok
                  rw [ite_eq_right hpre] at h
                  have hpreT : cfkParallelDeclPreOk ctx limit isDefn d cvRaw = true := by
                    cases hb : cfkParallelDeclPreOk ctx limit isDefn d cvRaw with
                    | true => rfl
                    | false => rw [hb] at hpre; exact absurd rfl hpre
                  obtain ⟨hlim, hanc, hct, hnat, hfresh, hres, hproj, hnd⟩ := cfkParallelDeclPreOk_elim hpreT
                  let tyH := tbl.hExprs.getD cvIds.tyId HExpr.dummy
                  let valH := tbl.hExprs.getD valId HExpr.dummy
                  by_cases hcl : (!HExpr.looseBVarsBounded 0 tyH || HExpr.hasFvar tyH ||
                      !hAllLevelParamsDefined cvRaw.levelParams tyH) = true
                  · rw [ite_eq_left hcl] at h; subst h; exact nomatch hok
                  rw [ite_eq_right hcl] at h
                  have hclF : (!HExpr.looseBVarsBounded 0 tyH || HExpr.hasFvar tyH ||
                      !hAllLevelParamsDefined cvRaw.levelParams tyH) = false := by
                    cases hb : (!HExpr.looseBVarsBounded 0 tyH || HExpr.hasFvar tyH ||
                        !hAllLevelParamsDefined cvRaw.levelParams tyH) with
                    | false => rfl
                    | true => exact absurd hb hcl
                  rw [htyW.looseBVarsBounded_eq 0, htyW.hasFvar_eq,
                      hAllLevelParamsDefined_eq cvRaw.levelParams htyW] at hclF
                  obtain ⟨ht12, htyL0⟩ := Bool.or_eq_false_iff.mp hclF
                  obtain ⟨htyB0, htyF⟩ := Bool.or_eq_false_iff.mp ht12
                  have htyB : tyH.toExpr.looseBVarsBounded 0 = true := by
                    cases hb : tyH.toExpr.looseBVarsBounded 0 with
                    | false => rw [hb] at htyB0; exact nomatch htyB0
                    | true => rfl
                  have htyL : tyH.toExpr.allLevelParamsDefined cvRaw.levelParams = true := by
                    cases hb : tyH.toExpr.allLevelParamsDefined cvRaw.levelParams with
                    | false => rw [hb] at htyL0; exact nomatch htyL0
                    | true => rfl
                  cases hisT : isThm with
                  | true =>
                    have hk1 : Nat.beq kind 1 = true := hisT
                    have hk0 : Nat.beq kind 0 = false := by
                      have h1 : kind = 1 := Nat.eq_of_beq_eq_true hk1
                      subst h1; rfl
                    rw [hk1] at h; simp only [↓reduceIte] at h
                    have hancT : declAnchorOkFO (if isThm = true then Declaration.thmDecl cvRaw valRaw
                        else Declaration.opaqueDecl cvRaw valRaw) = true := by
                      dsimp only [d] at hanc; rw [hk0, hk1] at hanc; simpa [hisT] using hanc
                    cases hfast : hThmFastAnnot? tyH with
                    | some tyFast =>
                      rw [hfast] at h; dsimp only at h; subst h
                      exact ⟨if isThm = true then .thmDecl cvRaw valRaw else .opaqueDecl cvRaw valRaw,
                        by
                          have hs := PhaseAStep.mode2NonDefn
                            (PhaseAGhost.ofWork ⟨ok, ctx, limit, natOpCount, indTrie, tasks, cache, lc, uc, pos⟩)
                            isThm cvRaw valRaw tyH valH tyFast (exprThmFastAnnot cvRaw.type)
                            true cache uc hlim hancT hct hfresh hres hproj hnd htyW hvalW htyE hvalE
                            htyB htyF htyL (.thmFast true cvRaw.type tyH tyFast cache uc hfast)
                          simp only [hisT, ↓reduceIte] at hs ⊢; exact hs⟩
                    | none =>
                      rw [hfast] at h; dsimp only at h
                      cases hcrT : hConstsResolveAtC ctx limit tyH cache.bumpIntern with
                      | mk tyResOk c0a =>
                        rw [hcrT] at h; dsimp only at h
                        cases tyResOk with
                        | false => subst h; exact nomatch hok
                        | true =>
                          cases hannT : annotateCached cfPhaseAFuel ctx false 0 tyH c0a with
                          | err => rw [hannT] at h; subst h; exact nomatch hok
                          | ok tyA c1 =>
                            rw [hannT] at h; dsimp only at h
                            by_cases htyAL : (!hAllLevelParamsDefined cvRaw.levelParams tyA) = true
                            · rw [ite_eq_left htyAL] at h; subst h; exact nomatch hok
                            rw [ite_eq_right htyAL] at h
                            have htyALT : hAllLevelParamsDefined cvRaw.levelParams tyA = true := by
                              cases hb : hAllLevelParamsDefined cvRaw.levelParams tyA with
                              | true => rfl
                              | false => rw [hb] at htyAL; exact absurd rfl htyAL
                            rcases hu1 : hUnliftIfChanged cvRaw.type tyH tyA uc with ⟨tyRawA, uc1⟩
                            rw [hu1] at h; dsimp only at h; subst h
                            exact ⟨if isThm = true then .thmDecl cvRaw valRaw else .opaqueDecl cvRaw valRaw,
                              by
                                have hs := PhaseAStep.mode2NonDefn
                                  (PhaseAGhost.ofWork ⟨ok, ctx, limit, natOpCount, indTrie, tasks, cache, lc, uc, pos⟩)
                                  isThm cvRaw valRaw tyH valH tyA tyRawA
                                  false c1 uc1 hlim hancT hct hfresh hres hproj hnd htyW hvalW htyE hvalE
                                  htyB htyF htyL (.full true cvRaw.type tyH tyA tyRawA cache c0a c1 uc uc1 hcrT hannT htyALT hu1)
                                simp only [hisT, ↓reduceIte] at hs ⊢; exact hs⟩
                  | false =>
                    have hk1 : Nat.beq kind 1 = false := hisT
                    rw [hk1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
                    cases hisD : isDefn with
                    | true =>
                      have hk0 : Nat.beq kind 0 = true := hisD
                      rw [hisD] at hnat; rw [hk0] at h; simp only [↓reduceIte] at h
                      have hancD : declAnchorOkFO (.defnDecl cvRaw valRaw hintVal) = true := by
                        dsimp only [d] at hanc; rw [hk0] at hanc; exact hanc
                      have hnatD := hnat rfl
                      by_cases hclV : (!HExpr.looseBVarsBounded 0 valH || HExpr.hasFvar valH ||
                          !hAllLevelParamsDefined cvRaw.levelParams valH) = true
                      · rw [ite_eq_left hclV] at h; subst h; exact nomatch hok
                      rw [ite_eq_right hclV] at h
                      have hclVF : (!HExpr.looseBVarsBounded 0 valH || HExpr.hasFvar valH ||
                          !hAllLevelParamsDefined cvRaw.levelParams valH) = false := by
                        cases hb : (!HExpr.looseBVarsBounded 0 valH || HExpr.hasFvar valH ||
                            !hAllLevelParamsDefined cvRaw.levelParams valH) with
                        | false => rfl
                        | true => exact absurd hb hclV
                      rw [hvalW.looseBVarsBounded_eq 0, hvalW.hasFvar_eq,
                          hAllLevelParamsDefined_eq cvRaw.levelParams hvalW] at hclVF
                      obtain ⟨hv12, hvalL0⟩ := Bool.or_eq_false_iff.mp hclVF
                      obtain ⟨hvalB0, hvalF⟩ := Bool.or_eq_false_iff.mp hv12
                      have hvalB : valH.toExpr.looseBVarsBounded 0 = true := by
                        cases hb : valH.toExpr.looseBVarsBounded 0 with
                        | false => rw [hb] at hvalB0; exact nomatch hvalB0
                        | true => rfl
                      have hvalL : valH.toExpr.allLevelParamsDefined cvRaw.levelParams = true := by
                        cases hb : valH.toExpr.allLevelParamsDefined cvRaw.levelParams with
                        | false => rw [hb] at hvalL0; exact nomatch hvalL0
                        | true => rfl
                      cases hbt : HExpr.hasBLP tyH with
                      | false =>
                        rw [hbt] at h; simp only [Bool.not_false, ↓reduceIte] at h
                        cases hbv : HExpr.hasBLP valH with
                        | false =>
                          rw [hbv] at h; simp only [Bool.not_false, ↓reduceIte] at h; subst h
                          exact ⟨.defnDecl cvRaw valRaw hintVal,
                            .mode2Defn _ cvRaw valRaw hintVal tyH valH tyH valH cvRaw.type valRaw
                              true true cache cache uc uc hlim hancD hct hnatD hfresh hres hproj hnd
                              htyW hvalW htyE hvalE htyB htyF htyL hvalB hvalF hvalL
                              (.noBLP true cvRaw.type tyH cache uc hbt)
                              (.noBLP true valRaw valH cache uc hbv)⟩
                        | true =>
                          rw [hbv] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                          cases hcrV : hConstsResolveAtC ctx limit valH cache.bumpIntern with
                          | mk valResOk c0a =>
                            rw [hcrV] at h; dsimp only at h
                            cases valResOk with
                            | false => subst h; exact nomatch hok
                            | true =>
                              cases hannV : annotateCached cfPhaseAFuel ctx false 0 valH c0a with
                              | err => rw [hannV] at h; subst h; exact nomatch hok
                              | ok valA c1 =>
                                rw [hannV] at h; dsimp only at h
                                by_cases hvalAL : (!hAllLevelParamsDefined cvRaw.levelParams valA) = true
                                · rw [ite_eq_left hvalAL] at h; subst h; exact nomatch hok
                                rw [ite_eq_right hvalAL] at h
                                have hvalALT : hAllLevelParamsDefined cvRaw.levelParams valA = true := by
                                  cases hb : hAllLevelParamsDefined cvRaw.levelParams valA with
                                  | true => rfl
                                  | false => rw [hb] at hvalAL; exact absurd rfl hvalAL
                                rcases hu1 : hUnliftIfChanged valRaw valH valA uc with ⟨valRawA, uc1⟩
                                rw [hu1] at h; dsimp only at h; subst h
                                exact ⟨.defnDecl cvRaw valRaw hintVal,
                                  .mode2Defn _ cvRaw valRaw hintVal tyH valH tyH valA cvRaw.type valRawA
                                    true false cache c1 uc uc1 hlim hancD hct hnatD hfresh hres hproj hnd
                                    htyW hvalW htyE hvalE htyB htyF htyL hvalB hvalF hvalL
                                    (.noBLP true cvRaw.type tyH cache uc hbt)
                                    (.full true valRaw valH valA valRawA cache c0a c1 uc uc1 hcrV hannV hvalALT hu1)⟩
                      | true =>
                        rw [hbt] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                        cases hcrT : hConstsResolveAtC ctx limit tyH cache.bumpIntern with
                        | mk tyResOk c0a =>
                          rw [hcrT] at h; dsimp only at h
                          cases tyResOk with
                          | false => subst h; exact nomatch hok
                          | true =>
                            cases hannT : annotateCached cfPhaseAFuel ctx false 0 tyH c0a with
                            | err => rw [hannT] at h; subst h; exact nomatch hok
                            | ok tyA c1 =>
                              rw [hannT] at h; dsimp only at h
                              by_cases htyAL : (!hAllLevelParamsDefined cvRaw.levelParams tyA) = true
                              · rw [ite_eq_left htyAL] at h; subst h; exact nomatch hok
                              rw [ite_eq_right htyAL] at h
                              have htyALT : hAllLevelParamsDefined cvRaw.levelParams tyA = true := by
                                cases hb : hAllLevelParamsDefined cvRaw.levelParams tyA with
                                | true => rfl
                                | false => rw [hb] at htyAL; exact absurd rfl htyAL
                              cases hbv : HExpr.hasBLP valH with
                              | false =>
                                rw [hbv] at h; simp only [Bool.not_false, ↓reduceIte] at h
                                rcases hu1 : hUnliftIfChanged cvRaw.type tyH tyA uc with ⟨tyRawA, uc1⟩
                                rw [hu1] at h; dsimp only at h; subst h
                                exact ⟨.defnDecl cvRaw valRaw hintVal,
                                  .mode2Defn _ cvRaw valRaw hintVal tyH valH tyA valH tyRawA valRaw
                                    false true c1 c1 uc1 uc1 hlim hancD hct hnatD hfresh hres hproj hnd
                                    htyW hvalW htyE hvalE htyB htyF htyL hvalB hvalF hvalL
                                    (.full true cvRaw.type tyH tyA tyRawA cache c0a c1 uc uc1 hcrT hannT htyALT hu1)
                                    (.noBLP false valRaw valH c1 uc1 hbv)⟩
                              | true =>
                                rw [hbv] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                                cases hcrV : hConstsResolveAtC ctx limit valH c1 with
                                | mk valResOk c1a =>
                                  rw [hcrV] at h; dsimp only at h
                                  cases valResOk with
                                  | false => subst h; exact nomatch hok
                                  | true =>
                                    cases hannV : annotateCached cfPhaseAFuel ctx false 0 valH c1a with
                                    | err => rw [hannV] at h; subst h; exact nomatch hok
                                    | ok valA c2 =>
                                      rw [hannV] at h; dsimp only at h
                                      by_cases hvalAL : (!hAllLevelParamsDefined cvRaw.levelParams valA) = true
                                      · rw [ite_eq_left hvalAL] at h; subst h; exact nomatch hok
                                      rw [ite_eq_right hvalAL] at h
                                      have hvalALT : hAllLevelParamsDefined cvRaw.levelParams valA = true := by
                                        cases hb : hAllLevelParamsDefined cvRaw.levelParams valA with
                                        | true => rfl
                                        | false => rw [hb] at hvalAL; exact absurd rfl hvalAL
                                      rcases hu1 : hUnliftIfChanged cvRaw.type tyH tyA uc with ⟨tyRawA, uc1⟩
                                      rcases hu2 : hUnliftIfChanged valRaw valH valA uc1 with ⟨valRawA, uc2⟩
                                      rw [hu1, hu2] at h; dsimp only at h; subst h
                                      exact ⟨.defnDecl cvRaw valRaw hintVal,
                                        .mode2Defn _ cvRaw valRaw hintVal tyH valH tyA valA tyRawA valRawA
                                          false false c1 c2 uc1 uc2 hlim hancD hct hnatD hfresh hres hproj hnd
                                          htyW hvalW htyE hvalE htyB htyF htyL hvalB hvalF hvalL
                                          (.full true cvRaw.type tyH tyA tyRawA cache c0a c1 uc uc1 hcrT hannT htyALT hu1)
                                          (.full false valRaw valH valA valRawA c1 c1a c2 uc1 uc2 hcrV hannV hvalALT hu2)⟩
                    | false =>
                      have hk0 : Nat.beq kind 0 = false := hisD
                      rw [hk0] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
                      have hancND : declAnchorOkFO
                          (if isThm = true then Declaration.thmDecl cvRaw valRaw
                           else Declaration.opaqueDecl cvRaw valRaw) = true := by
                        dsimp only [d] at hanc; rw [hk0] at hanc; exact hanc
                      cases hbt : HExpr.hasBLP tyH with
                      | false =>
                        rw [hbt] at h; simp only [Bool.not_false, ↓reduceIte] at h; subst h
                        exact ⟨if isThm = true then .thmDecl cvRaw valRaw else .opaqueDecl cvRaw valRaw,
                          by
                            have hs := PhaseAStep.mode2NonDefn
                              (PhaseAGhost.ofWork ⟨ok, ctx, limit, natOpCount, indTrie, tasks, cache, lc, uc, pos⟩)
                              isThm cvRaw valRaw tyH valH tyH cvRaw.type
                              true cache uc hlim hancND hct hfresh hres hproj hnd htyW hvalW htyE hvalE
                              htyB htyF htyL (.noBLP true cvRaw.type tyH cache uc hbt)
                            simp only [hisT, ↓reduceIte, Bool.false_eq_true] at hs ⊢; exact hs⟩
                      | true =>
                        rw [hbt] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                        cases hcrT : hConstsResolveAtC ctx limit tyH cache.bumpIntern with
                        | mk tyResOk c0a =>
                          rw [hcrT] at h; dsimp only at h
                          cases tyResOk with
                          | false => subst h; exact nomatch hok
                          | true =>
                            cases hannT : annotateCached cfPhaseAFuel ctx false 0 tyH c0a with
                            | err => rw [hannT] at h; subst h; exact nomatch hok
                            | ok tyA c1 =>
                              rw [hannT] at h; dsimp only at h
                              by_cases htyAL : (!hAllLevelParamsDefined cvRaw.levelParams tyA) = true
                              · rw [ite_eq_left htyAL] at h; subst h; exact nomatch hok
                              rw [ite_eq_right htyAL] at h
                              have htyALT : hAllLevelParamsDefined cvRaw.levelParams tyA = true := by
                                cases hb : hAllLevelParamsDefined cvRaw.levelParams tyA with
                                | true => rfl
                                | false => rw [hb] at htyAL; exact absurd rfl htyAL
                              rcases hu1 : hUnliftIfChanged cvRaw.type tyH tyA uc with ⟨tyRawA, uc1⟩
                              rw [hu1] at h; dsimp only at h; subst h
                              exact ⟨if isThm = true then .thmDecl cvRaw valRaw else .opaqueDecl cvRaw valRaw,
                                by
                                  have hs := PhaseAStep.mode2NonDefn
                                    (PhaseAGhost.ofWork ⟨ok, ctx, limit, natOpCount, indTrie, tasks, cache, lc, uc, pos⟩)
                                    isThm cvRaw valRaw tyH valH tyA tyRawA
                                    false c1 uc1 hlim hancND hct hfresh hres hproj hnd htyW hvalW htyE hvalE
                                    htyB htyF htyL (.full true cvRaw.type tyH tyA tyRawA cache c0a c1 uc uc1 hcrT hannT htyALT hu1)
                                  simp only [hisT, ↓reduceIte, Bool.false_eq_true] at hs ⊢; exact hs⟩
                · rw [ite_eq_right hm2] at h; subst h; exact nomatch hok

private theorem cfkProcessDeclsGo_trace (ws : Array UInt32) (nWords : Nat)
    (lvls : Array Level) (tbl : CfkExprTables) (ev : Evidences .anon)
    (htbl : CfkExprTablesOk tbl) :
    ∀ (rem : Nat) (w w' : CfkPhaseAWork),
      w.ok = true →
      cfkProcessDeclsGo ws nWords lvls tbl ev rem w = w' →
      w'.ok = true →
      ∃ ds : List (Declaration .anon),
        ds.length = rem ∧
        PhaseATrace (PhaseAGhost.ofWork w) ds (PhaseAGhost.ofWork w')
  | 0, w, w', _, h, _ => by
    subst h
    exact ⟨[], rfl, .nil _⟩
  | rem + 1, w, w', hwok, h, hw'ok => by
    rcases w with ⟨ok, ctx, limit, natOpCount, indTrie, tasks, cache, lc, uc, pos⟩
    have hokT : ok = true := hwok
    subst hokT
    unfold cfkProcessDeclsGo at h
    dsimp only at h
    cases hTag : cfkReadNat ws nWords pos with
    | mk tOk tagVal tPos =>
      rw [hTag] at h; dsimp only at h
      cases tOk with
      | false => subst h; exact nomatch hw'ok
      | true =>
        let w0 : CfkPhaseAWork := ⟨true, ctx, limit, natOpCount, indTrie, tasks, cache, lc, uc, tPos⟩
        have hstep_ok : ∀ (w1 : CfkPhaseAWork),
            cfkProcessDeclsGo ws nWords lvls tbl ev rem w1 = w' → w1.ok = true := by
          intro w1 hr
          cases rem with
          | zero => unfold cfkProcessDeclsGo at hr; rw [hr]; exact hw'ok
          | succ r' =>
            rcases w1 with ⟨ok1, _, _, _, _, _, _, _, _, _⟩
            cases ok1 with
            | true => rfl
            | false =>
              unfold cfkProcessDeclsGo at hr
              dsimp only at hr
              subst hr; exact nomatch hw'ok
        have hgo : ∀ (d : Declaration .anon) (w1 : CfkPhaseAWork),
            PhaseAStep (PhaseAGhost.ofWork w0) d (PhaseAGhost.ofWork w1) →
            cfkProcessDeclsGo ws nWords lvls tbl ev rem w1 = w' →
            ∃ ds, ds.length = rem + 1 ∧
              PhaseATrace (PhaseAGhost.ofWork w0) ds (PhaseAGhost.ofWork w') := by
          intro d w1 hs hr
          obtain ⟨ds, hlen, htr⟩ := cfkProcessDeclsGo_trace ws nWords lvls tbl ev htbl rem w1 w'
            (hstep_ok w1 hr) hr hw'ok
          exact ⟨d :: ds, by simp [hlen], by
            simpa using (PhaseATrace.single hs).trans htr⟩
        match tagVal, h with
        | 0, h =>
          have h1ok := hstep_ok _ h
          obtain ⟨d, hs⟩ := cfkProcessValDecl_trace ws nWords tbl ev 0 w0 _ htbl rfl h1ok
          exact hgo d _ hs h
        | 1, h =>
          have h1ok := hstep_ok _ h
          obtain ⟨d, hs⟩ := cfkProcessValDecl_trace ws nWords tbl ev 1 w0 _ htbl rfl h1ok
          exact hgo d _ hs h
        | 2, h =>
          have h1ok := hstep_ok _ h
          obtain ⟨d, hs⟩ := cfkProcessValDecl_trace ws nWords tbl ev 2 w0 _ htbl rfl h1ok
          exact hgo d _ hs h
        | 3, h =>
          cases hCv : cfkReadRawConstVal ws nWords tbl.rawExprs tPos with
          | mk cvOk cv cvPos =>
            rw [hCv] at h; dsimp only at h
            cases cvOk with
            | false => subst h; exact nomatch hw'ok
            | true =>
              have h1ok := hstep_ok _ h
              exact hgo (.axiomDecl cv) _ (cfkRunSyncDecl_trace ev w0 (.axiomDecl cv) cvPos _ rfl h1ok) h
        | 4, h =>
          cases hBk : cfkReadBasisKind ws nWords tPos with
          | mk bkOk bk bkPos =>
            rw [hBk] at h; dsimp only at h
            cases bkOk with
            | false => subst h; exact nomatch hw'ok
            | true =>
              have h1ok := hstep_ok _ h
              exact hgo (.basisDecl bk) _ (cfkRunSyncDecl_trace ev w0 (.basisDecl bk) bkPos _ rfl h1ok) h
        | 5, h =>
          cases hNP : cfkReadNat ws nWords tPos with
          | mk npOk nP npPos =>
            rw [hNP] at h; dsimp only at h
            cases hBL : cfkReadNat ws nWords npPos with
            | mk blOk bLen blPos =>
              rw [hBL] at h; dsimp only at h
              by_cases hbad : (!npOk || !blOk || !Nat.ble bLen (nWords - blPos)) = true
              · rw [ite_eq_left hbad] at h; subst h; exact nomatch hw'ok
              rw [ite_eq_right hbad] at h
              cases hBlk : cfkReadIndBlockGo ws nWords lvls tbl.rawExprs bLen blPos [] with
              | mk blkOk blk blkPos =>
                rw [hBlk] at h; dsimp only at h
                cases blkOk with
                | false => subst h; exact nomatch hw'ok
                | true =>
                  have h1ok := hstep_ok _ h
                  exact hgo (.indDecl blk nP) _
                    (cfkRunSyncDecl_trace ev w0 (.indDecl blk nP) blkPos _ rfl h1ok) h
        | 6, h =>
          cases hQk : cfkReadQuotKind ws nWords tPos with
          | mk qkOk qk qkPos =>
            rw [hQk] at h; dsimp only at h
            cases qkOk with
            | false => subst h; exact nomatch hw'ok
            | true =>
              cases hCv : cfkReadRawConstVal ws nWords tbl.rawExprs qkPos with
              | mk cvOk cv cvPos =>
                rw [hCv] at h; dsimp only at h
                cases cvOk with
                | false => subst h; exact nomatch hw'ok
                | true =>
                  have h1ok := hstep_ok _ h
                  exact hgo (.quotDecl qk cv) _
                    (cfkRunSyncDecl_trace ev w0 (.quotDecl qk cv) cvPos _ rfl h1ok) h
        | 7, h =>
          have h : (let rNP := cfkReadNat ws nWords tPos
            let rBL := cfkReadNat ws nWords rNP.pos
            if !rNP.ok || !rBL.ok || !Nat.ble rBL.val (nWords - rBL.pos) then
              cfkFailWork rBL.pos
            else
              let rBlk := cfkReadIndBlockGo ws nWords lvls tbl.rawExprs rBL.val rBL.pos []
              if !rBlk.ok then cfkFailWork rBlk.pos
              else
                let rPL := cfkReadNat ws nWords rBlk.pos
                if !rPL.ok || !Nat.ble rPL.val (nWords - rPL.pos) then
                  cfkFailWork rPL.pos
                else
                  let rPlan := cfkReadPlannedListGo ws nWords lvls tbl.rawExprs rPL.val rPL.pos []
                  if !rPlan.ok then cfkFailWork rPlan.pos
                  else cfkProcessDeclsGo ws nWords lvls tbl ev rem
                    (cfkRunParIndDecl w0 rBlk.val rNP.val rPlan.val rPlan.pos)) = w' := h
          dsimp only at h
          cases hNP : cfkReadNat ws nWords tPos with
          | mk npOk nP npPos =>
            rw [hNP] at h; dsimp only at h
            cases hBL : cfkReadNat ws nWords npPos with
            | mk blOk bLen blPos =>
              rw [hBL] at h; dsimp only at h
              by_cases hbad : (!npOk || !blOk || !Nat.ble bLen (nWords - blPos)) = true
              · rw [ite_eq_left hbad] at h; subst h; exact nomatch hw'ok
              rw [ite_eq_right hbad] at h
              cases hBlk : cfkReadIndBlockGo ws nWords lvls tbl.rawExprs bLen blPos [] with
              | mk blkOk blk blkPos =>
                rw [hBlk] at h; dsimp only at h
                cases blkOk with
                | false => subst h; exact nomatch hw'ok
                | true =>
                  cases hPL : cfkReadNat ws nWords blkPos with
                  | mk plOk pLen plPos =>
                    rw [hPL] at h; dsimp only at h
                    by_cases hbad2 : (!plOk || !Nat.ble pLen (nWords - plPos)) = true
                    · rw [ite_eq_left hbad2] at h; subst h; exact nomatch hw'ok
                    rw [ite_eq_right hbad2] at h
                    cases hPlan : cfkReadPlannedListGo ws nWords lvls tbl.rawExprs pLen plPos [] with
                    | mk planOk planned planPos =>
                      rw [hPlan] at h; dsimp only at h
                      cases planOk with
                      | false => subst h; exact nomatch hw'ok
                      | true =>
                        have h1ok := hstep_ok _ h
                        exact hgo (.indDecl blk nP) _
                          (cfkRunParIndDecl_trace w0 blk nP planned planPos _ rfl h1ok) h
        | _ + 8, h => subst h; exact nomatch hw'ok

/-- Single-chunk preservation of `PhaseATrace`: every accepted `CFK1` chunk decodes
to `declCount` genuine `Declaration .anon`s forming a `PhaseATrace`. -/
theorem nativeEnvAddBatch_trace {env env' : PhaseAEnv} {words : Array UInt32} {byteLen : Nat}
    (h : nativeEnvAddBatch env words byteLen = env')
    (hok : env'.failed = false) :
    env.failed = false ∧
    ∃ ds : List (Declaration .anon),
      ds.length = (words.getD 1 0).toNat ∧
      PhaseATrace (PhaseAGhost.ofEnv env) ds (PhaseAGhost.ofEnv env') := by
  rcases env with ⟨ctx, limit, natOpCount, indTrie, ev, tasks, indCache, lc, uc, failed⟩
  unfold nativeEnvAddBatch at h
  dsimp only at h
  cases failed with
  | true => subst h; exact nomatch hok
  | false =>
    refine ⟨rfl, ?_⟩
    by_cases h1 : (Nat.blt (byteLen / 4) 3 || !Nat.beq (byteLen % 4) 0 ||
        Nat.blt words.size (byteLen / 4)) = true
    · rw [ite_eq_left h1] at h; subst h; exact nomatch hok
    rw [ite_eq_right h1] at h
    by_cases h2 : (words.getD 0 (0 : UInt32) != cfk1Magic) = true
    · rw [ite_eq_left h2] at h; subst h; exact nomatch hok
    rw [ite_eq_right h2] at h
    split at h; · subst h; exact nomatch hok
    split at h; · subst h; exact nomatch hok
    cases hLvls : cfkReadLevelTableGo words (byteLen / 4) _ _ _ with
    | mk lOk lvls lPos =>
      rw [hLvls] at h; dsimp only at h
      cases lOk with
      | false => subst h; exact nomatch hok
      | true =>
        by_cases hneBad : (!(cfkReadNat words (byteLen / 4) lPos).ok ||
            !Nat.ble (cfkReadNat words (byteLen / 4) lPos).val (byteLen / 4 - (cfkReadNat words (byteLen / 4) lPos).pos)) = true
        · rw [ite_eq_left hneBad] at h; subst h; exact nomatch hok
        rw [ite_eq_right hneBad] at h
        cases hTbl : cfkReadExprTablesGo ctx words (byteLen / 4) lvls _ _ _ _ with
        | mk tOk tbl tPos =>
          rw [hTbl] at h; dsimp only at h
          cases tOk with
          | false => rw [show (!false) = true from rfl] at h; subst h; exact Bool.noConfusion hok
          | true =>
            have htblOk : CfkExprTablesOk tbl :=
              cfkReadExprTablesGo_spec ctx words (byteLen / 4) lvls _ _ _ _ tbl tPos rfl
                (fun _ hi => by simp at hi) hTbl
            by_cases hevBad : (!(cfkReadNat words (byteLen / 4) tPos).ok ||
                !Nat.ble (cfkReadNat words (byteLen / 4) tPos).val (byteLen / 4 - (cfkReadNat words (byteLen / 4) tPos).pos)) = true
            · rw [ite_eq_left hevBad] at h; subst h; exact nomatch hok
            rw [ite_eq_right hevBad] at h
            cases hEv : cfkReadEvidencesGo words (byteLen / 4) tbl.rawExprs _ _ ev with
            | mk evOk ev' evPos =>
              rw [hEv] at h; dsimp only at h
              cases evOk with
              | false => subst h; exact Bool.noConfusion hok
              | true =>
                cases hProc : cfkProcessDeclsGo words (byteLen / 4) lvls tbl ev'
                    (words.getD 1 0).toNat
                    ⟨true, ctx, limit, natOpCount, indTrie, tasks, indCache, lc, uc, evPos⟩ with
                | mk ok1 ctx1 limit1 natOpCount1 indTrie1 tasks1 cache1 lc1 uc1 pos1 =>
                  rw [hProc] at h; dsimp only at h
                  by_cases hbad : (!ok1 || !Nat.beq pos1 (byteLen / 4) ||
                      !Nat.beq (tasks1.size - tasks.size) (words.getD 2 0).toNat) = true
                  · rw [ite_eq_left hbad] at h; subst h; exact Bool.noConfusion hok
                  rw [ite_eq_right hbad] at h
                  subst h
                  have hok1 : ok1 = true := by cases ok1 <;> simp_all
                  obtain ⟨ds, hlen, htr⟩ := cfkProcessDeclsGo_trace words (byteLen / 4) lvls tbl ev'
                    htblOk (words.getD 1 0).toNat _ _ rfl hProc hok1
                  exact ⟨ds, hlen, .refresh htr⟩

/-- Oversized `byteLen` (beyond `words.size * 4`) fails closed in `nativeEnvAddBatch`. -/
theorem nativeEnvAddBatch_oversized_byteLen (env : PhaseAEnv) (words : Array UInt32)
    (byteLen : Nat) (hover : words.size * 4 < byteLen) :
    (nativeEnvAddBatch env words byteLen).failed = true := by
  rcases env with ⟨ctx, limit, natOpCount, indTrie, ev, tasks, indCache, lc, uc, failed⟩
  unfold nativeEnvAddBatch
  dsimp only
  cases failed with
  | true => rfl
  | false =>
    have hcond : (Nat.blt (byteLen / 4) 3 || !Nat.beq (byteLen % 4) 0 ||
        Nat.blt words.size (byteLen / 4)) = true := by
      by_cases hmod : byteLen % 4 = 0
      · have hlt : words.size < byteLen / 4 := by omega
        have hblt : Nat.blt words.size (byteLen / 4) = true := by
          simpa [Nat.blt_eq] using hlt
        simp [hblt]
      · have hneq : Nat.beq (byteLen % 4) 0 = false := by
          cases h : Nat.beq (byteLen % 4) 0
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true h) hmod
        simp [hneq]
    rw [ite_eq_left hcond]
    rfl

/-! ## Section 7: `PhaseA` invariant & forward replay into `EnvModelT` / `StrongModel` -/

/-- Exact count of installed `natOp`/`natDivMod` definitions in `env`. -/
def natOpDefnCount (env : Env .anon) : Nat :=
  (env.consts.filter fun c =>
    match c with
    | .defnInfo cv _ _ => keyListContainsFO natOpNames cv.name || keyListContainsFO natDivModNames cv.name
    | _ => false).length

theorem natOpDefnCount_empty : natOpDefnCount Env.empty = 0 := by
  simp [natOpDefnCount, Env.empty]

private theorem basisDeclsA_not_natOp (kind : BasisKind) :
    ∀ c ∈ (kind.declsA (md := .anon)),
      (match c with
       | .defnInfo cv _ _ => keyListContainsFO natOpNames cv.name || keyListContainsFO natDivModNames cv.name
       | _ => false) = false := by
  cases kind <;> decide

private theorem list_filter_append_len {α : Type} (p : α → Bool) (a b : List α) :
    ((a ++ b).filter p).length = (a.filter p).length + (b.filter p).length := by
  simp [List.filter_append, List.length_append]

/-- Monotone extension of `FinalHEnv` from a prefix `ctx₁` (at ceiling `limit₁`)
to a later `ctx₂`: every slot `≤ limit₁` is identical, no fresh key lands `≤ limit₁`,
`natOps` is unchanged, and no auxiliary projection table/fn is added for any `T` already
in `ctx₁`. -/
structure FinalHEnvPrefix (ctx₁ : FinalHEnv .anon) (limit₁ : Nat)
    (ctx₂ : FinalHEnv .anon) : Prop where
  findSlot_eq : ∀ k p, ctx₁.findSlot? k = some p → ctx₂.findSlot? k = some p
  findSlot_new_gt : ∀ k p, ctx₁.findSlot? k = none → ctx₂.findSlot? k = some p →
    limit₁ < p.1.toNat
  natOps_eq : ctx₂.natOps = ctx₁.natOps
  noLateAux : HNoLateAux ctx₂ limit₁

theorem FinalHEnvPrefix.refl {ctx : FinalHEnv .anon} {limit : Nat}
    (hbd : ∀ k p, ctx.findSlot? k = some p → p.1.toNat ≤ limit) :
    FinalHEnvPrefix ctx limit ctx where
  findSlot_eq := fun _ _ h => h
  findSlot_new_gt := fun k _ hn hs => by rw [hn] at hs; exact nomatch hs
  natOps_eq := rfl
  noLateAux := HNoLateAux.of_bound hbd

theorem FinalHEnvPrefix.trans {ctx₁ ctx₂ ctx₃ : FinalHEnv .anon} {lim₁ lim₂ : Nat}
    (_hbd₁ : ∀ k p, ctx₁.findSlot? k = some p → p.1.toNat ≤ lim₁)
    (hle : lim₁ ≤ lim₂)
    (h₁₂ : FinalHEnvPrefix ctx₁ lim₁ ctx₂)
    (h₂₃ : FinalHEnvPrefix ctx₂ lim₂ ctx₃) :
    FinalHEnvPrefix ctx₁ lim₁ ctx₃ where
  findSlot_eq := fun k p hp => h₂₃.findSlot_eq k p (h₁₂.findSlot_eq k p hp)
  findSlot_new_gt := fun k p h1 h3 => by
    cases h2 : ctx₂.findSlot? k with
    | none => exact Nat.lt_of_le_of_lt hle (h₂₃.findSlot_new_gt k p h2 h3)
    | some q =>
      have hq : ctx₃.findSlot? k = some q := h₂₃.findSlot_eq k q h2
      rw [hq] at h3; obtain rfl := Option.some.inj h3
      exact h₁₂.findSlot_new_gt k q h1 h2
  natOps_eq := h₂₃.natOps_eq.trans h₁₂.natOps_eq
  noLateAux := fun T hT => by
    have hT2 : (ctx₂.indexedFind? lim₂ T).isSome = true := by
      unfold FinalHEnv.indexedFind? at hT ⊢
      cases h3 : ctx₃.findSlot? T with
      | none => rw [h3] at hT; exact nomatch hT
      | some p =>
        rw [h3] at hT; dsimp only at hT
        split at hT
        · next hp =>
          have hple : p.1.toNat ≤ lim₁ := Nat.le_of_ble_eq_true hp
          cases h2 : ctx₂.findSlot? T with
          | none => have := h₂₃.findSlot_new_gt T p h2 h3; omega
          | some q =>
            have hq := h₂₃.findSlot_eq T q h2; rw [hq] at h3; cases h3
            simp [Nat.ble_eq_true_of_le (Nat.le_trans hple hle)]
        · exact nomatch hT
    have hT3 : (ctx₃.indexedFind? lim₂ T).isSome = true := by
      unfold FinalHEnv.indexedFind? at hT2 ⊢
      cases h2' : ctx₂.findSlot? T with
      | none => rw [h2'] at hT2; exact nomatch hT2
      | some q => rw [h₂₃.findSlot_eq T q h2']; rw [h2'] at hT2; exact hT2
    constructor
    · intro p hp
      cases h2 : ctx₂.findSlot? (projTableName T) with
      | some q =>
        have hq := h₂₃.findSlot_eq _ q h2; rw [hq] at hp; obtain rfl := Option.some.inj hp
        exact (h₁₂.noLateAux T (by
          unfold FinalHEnv.indexedFind? at hT ⊢
          cases h2' : ctx₂.findSlot? T with
          | none =>
            cases h3' : ctx₃.findSlot? T with
            | none => rw [h3'] at hT; exact nomatch hT
            | some r =>
              rw [h3'] at hT; dsimp only at hT
              split at hT
              · next hr => have := Nat.le_of_ble_eq_true hr; have := h₂₃.findSlot_new_gt T r h2' h3'; omega
              · exact nomatch hT
          | some s =>
            have hs := h₂₃.findSlot_eq T s h2'; rw [hs] at hT; dsimp only at hT
            split at hT
            · next hsle =>
              have hle' := Nat.le_of_ble_eq_true hsle
              cases h1 : ctx₁.findSlot? T with
              | none => have := h₁₂.findSlot_new_gt T s h1 h2'; omega
              | some r =>
                have hr := h₁₂.findSlot_eq T r h1; rw [hr] at h2'; obtain rfl := Option.some.inj h2'
                dsimp only; rw [ite_eq_left (Nat.ble_eq_true_of_le hle')]; rfl
            · exact nomatch hT)).1 q h2
      | none =>
        have hgt := h₂₃.findSlot_new_gt _ p h2 hp
        have hle2 := (h₂₃.noLateAux T hT3).1 p hp
        omega
    · intro i p hp
      cases h2 : ctx₂.findSlot? (projFnName T i) with
      | some q =>
        have hq := h₂₃.findSlot_eq _ q h2; rw [hq] at hp; obtain rfl := Option.some.inj hp
        exact (h₁₂.noLateAux T (by
          unfold FinalHEnv.indexedFind? at hT ⊢
          cases h2' : ctx₂.findSlot? T with
          | none =>
            cases h3' : ctx₃.findSlot? T with
            | none => rw [h3'] at hT; exact nomatch hT
            | some r =>
              rw [h3'] at hT; dsimp only at hT
              split at hT
              · next hr => have := Nat.le_of_ble_eq_true hr; have := h₂₃.findSlot_new_gt T r h2' h3'; omega
              · exact nomatch hT
          | some s =>
            have hs := h₂₃.findSlot_eq T s h2'; rw [hs] at hT; dsimp only at hT
            split at hT
            · next hsle =>
              have hle' := Nat.le_of_ble_eq_true hsle
              cases h1 : ctx₁.findSlot? T with
              | none => have := h₁₂.findSlot_new_gt T s h1 h2'; omega
              | some r =>
                have hr := h₁₂.findSlot_eq T r h1; rw [hr] at h2'; obtain rfl := Option.some.inj h2'
                dsimp only; rw [ite_eq_left (Nat.ble_eq_true_of_le hle')]; rfl
            · exact nomatch hT)).2 i q h2
      | none =>
        have hgt := h₂₃.findSlot_new_gt _ p h2 hp
        have hle2 := (h₂₃.noLateAux T hT3).2 i p hp
        omega

theorem FinalHEnvPrefix.indexedFind?_eq {ctx₁ ctx₂ : FinalHEnv .anon} {limit₁ : Nat}
    (hp : FinalHEnvPrefix ctx₁ limit₁ ctx₂)
    (_hbd : ∀ k p, ctx₁.findSlot? k = some p → p.1.toNat ≤ limit₁) (k : Key .anon) :
    ctx₂.indexedFind? limit₁ k = ctx₁.indexedFind? limit₁ k := by
  unfold FinalHEnv.indexedFind?
  cases h1 : ctx₁.findSlot? k with
  | none =>
    cases h2 : ctx₂.findSlot? k with
    | none => rfl
    | some p =>
      have hgt := hp.findSlot_new_gt k p h1 h2
      have hb : Nat.ble p.1.toNat limit₁ = false := by
        cases h0 : Nat.ble p.1.toNat limit₁ with
        | false => rfl
        | true => have := Nat.le_of_ble_eq_true h0; omega
      simp [hb]
  | some p =>
    rw [hp.findSlot_eq k p h1]

theorem FinalHEnvPrefix.find?_of_findSlot_eq {ctx₁ ctx₂ : FinalHEnv .anon} {limit₁ : Nat}
    (hp : FinalHEnvPrefix ctx₁ limit₁ ctx₂) {k : Key .anon} {hci : HConstInfo .anon}
    (h : ctx₁.find? k = some hci) : ctx₂.find? k = some hci := by
  rw [FinalHEnv.find?_eq] at h ⊢
  cases hs : ctx₁.findSlot? k with
  | none => rw [hs] at h; exact nomatch h
  | some p =>
    rw [hs] at h; simp only [Option.map_some, Option.some.injEq] at h
    rw [hp.findSlot_eq k p hs]; simp [h]

theorem FinalHEnvPrefix.refresh_right {ctx₁ ctx₂ : FinalHEnv .anon} {limit₁ limit₂ : Nat}
    (hp : FinalHEnvPrefix ctx₁ limit₁ ctx₂) :
    FinalHEnvPrefix ctx₁ limit₁ (ctx₂.refreshCaps limit₂) where
  findSlot_eq := fun k p h => by rw [FinalHEnv.refreshCaps_findSlot?]; exact hp.findSlot_eq k p h
  findSlot_new_gt := fun k p h1 h2 => by
    rw [FinalHEnv.refreshCaps_findSlot?] at h2; exact hp.findSlot_new_gt k p h1 h2
  natOps_eq := by rw [FinalHEnv.refreshCaps_natOps]; exact hp.natOps_eq
  noLateAux := fun T hT => by
    have hT' : (ctx₂.indexedFind? limit₁ T).isSome = true := by
      unfold FinalHEnv.indexedFind? at hT ⊢
      rwa [FinalHEnv.refreshCaps_findSlot?] at hT
    exact ⟨fun p hp0 => (hp.noLateAux T hT').1 p (by rwa [← FinalHEnv.refreshCaps_findSlot? ctx₂ limit₂]),
           fun i p hp0 => (hp.noLateAux T hT').2 i p (by rwa [← FinalHEnv.refreshCaps_findSlot? ctx₂ limit₂])⟩

private theorem hConstsResolveAtFlags_congr_idx {md : Mode} {ctx₁ ctx₂ : FinalHEnv md}
    {limit : Nat} (natOk strOk : Bool)
    (hidx : ∀ k, ctx₁.indexedFind? limit k = ctx₂.indexedFind? limit k) :
    ∀ e : HExpr md,
      hConstsResolveAtFlags ctx₁ limit natOk strOk e =
      hConstsResolveAtFlags ctx₂ limit natOk strOk e
  | .bvar _ _ _ => rfl
  | .fvar _ _ _ ty => hConstsResolveAtFlags_congr_idx natOk strOk hidx ty
  | .sort _ _ _ => rfl
  | .const _ _ k _ => by simp only [hConstsResolveAtFlags, FinalHEnv.hasAt_eq, hidx k]
  | .app _ _ f a => by
    simp only [hConstsResolveAtFlags, hConstsResolveAtFlags_congr_idx natOk strOk hidx f,
      hConstsResolveAtFlags_congr_idx natOk strOk hidx a]
  | .lam _ _ ty b _ => by
    simp only [hConstsResolveAtFlags, hConstsResolveAtFlags_congr_idx natOk strOk hidx ty,
      hConstsResolveAtFlags_congr_idx natOk strOk hidx b]
  | .forallE _ _ ty b _ => by
    simp only [hConstsResolveAtFlags, hConstsResolveAtFlags_congr_idx natOk strOk hidx ty,
      hConstsResolveAtFlags_congr_idx natOk strOk hidx b]
  | .letE _ _ ty v b _ => by
    simp only [hConstsResolveAtFlags, hConstsResolveAtFlags_congr_idx natOk strOk hidx ty,
      hConstsResolveAtFlags_congr_idx natOk strOk hidx v,
      hConstsResolveAtFlags_congr_idx natOk strOk hidx b]
  | .lit _ _ l => by cases l <;> rfl
  | .proj _ _ sn _ sub => by
    simp only [hConstsResolveAtFlags, FinalHEnv.hasAt_eq, hidx sn,
      hConstsResolveAtFlags_congr_idx natOk strOk hidx sub]

private theorem hConstsResolveAtMemoGo_congr_idx {md : Mode} {ctx₁ ctx₂ : FinalHEnv md}
    {limit tag : Nat} (natOk strOk : Bool)
    (hidx : ∀ k, ctx₁.indexedFind? limit k = ctx₂.indexedFind? limit k) :
    ∀ (e : HExpr md) (sm : SubstMemo md),
      hConstsResolveAtMemoGo ctx₁ limit tag natOk strOk e sm =
      hConstsResolveAtMemoGo ctx₂ limit tag natOk strOk e sm
  | .bvar _ _ _, sm => by
    unfold hConstsResolveAtMemoGo; dsimp only; split <;> rfl
  | .sort _ _ _, sm => by
    unfold hConstsResolveAtMemoGo; dsimp only; split <;> rfl
  | .const _ _ k _, sm => by
    unfold hConstsResolveAtMemoGo; dsimp only
    split
    · simp only [hConstsResolveAtFlags, FinalHEnv.hasAt_eq, hidx k]
    · simp only [FinalHEnv.hasAt_eq, hidx k]
  | .lit _ _ l, sm => by
    unfold hConstsResolveAtMemoGo
    split <;> cases l <;> rfl
  | .fvar _ _ _ ty, sm => by
    unfold hConstsResolveAtMemoGo; dsimp only
    split
    · simp only [hConstsResolveAtFlags, hConstsResolveAtFlags_congr_idx natOk strOk hidx ty]
    · split
      · rfl
      · rw [hConstsResolveAtMemoGo_congr_idx natOk strOk hidx ty sm]
  | .app _ _ f a, sm => by
    unfold hConstsResolveAtMemoGo; dsimp only
    split
    · simp only [hConstsResolveAtFlags, hConstsResolveAtFlags_congr_idx natOk strOk hidx f,
        hConstsResolveAtFlags_congr_idx natOk strOk hidx a]
    · split
      · rfl
      · rw [hConstsResolveAtMemoGo_congr_idx natOk strOk hidx f]
        cases h1 : hConstsResolveAtMemoGo ctx₂ limit tag natOk strOk f sm with
        | mk ok1 sm1 =>
          cases ok1 with
          | false => rfl
          | true => dsimp only; rw [hConstsResolveAtMemoGo_congr_idx natOk strOk hidx a sm1]
  | .lam _ _ ty b _, sm => by
    unfold hConstsResolveAtMemoGo; dsimp only
    split
    · simp only [hConstsResolveAtFlags, hConstsResolveAtFlags_congr_idx natOk strOk hidx ty,
        hConstsResolveAtFlags_congr_idx natOk strOk hidx b]
    · split
      · rfl
      · rw [hConstsResolveAtMemoGo_congr_idx natOk strOk hidx ty]
        cases h1 : hConstsResolveAtMemoGo ctx₂ limit tag natOk strOk ty sm with
        | mk ok1 sm1 =>
          cases ok1 with
          | false => rfl
          | true => dsimp only; rw [hConstsResolveAtMemoGo_congr_idx natOk strOk hidx b sm1]
  | .forallE _ _ ty b _, sm => by
    unfold hConstsResolveAtMemoGo; dsimp only
    split
    · simp only [hConstsResolveAtFlags, hConstsResolveAtFlags_congr_idx natOk strOk hidx ty,
        hConstsResolveAtFlags_congr_idx natOk strOk hidx b]
    · split
      · rfl
      · rw [hConstsResolveAtMemoGo_congr_idx natOk strOk hidx ty]
        cases h1 : hConstsResolveAtMemoGo ctx₂ limit tag natOk strOk ty sm with
        | mk ok1 sm1 =>
          cases ok1 with
          | false => rfl
          | true => dsimp only; rw [hConstsResolveAtMemoGo_congr_idx natOk strOk hidx b sm1]
  | .letE _ _ ty v b _, sm => by
    unfold hConstsResolveAtMemoGo; dsimp only
    split
    · simp only [hConstsResolveAtFlags, hConstsResolveAtFlags_congr_idx natOk strOk hidx ty,
        hConstsResolveAtFlags_congr_idx natOk strOk hidx v,
        hConstsResolveAtFlags_congr_idx natOk strOk hidx b]
    · split
      · rfl
      · rw [hConstsResolveAtMemoGo_congr_idx natOk strOk hidx ty]
        cases h1 : hConstsResolveAtMemoGo ctx₂ limit tag natOk strOk ty sm with
        | mk ok1 sm1 =>
          cases ok1
          · rfl
          · dsimp only; rw [hConstsResolveAtMemoGo_congr_idx natOk strOk hidx v]
            cases h2 : hConstsResolveAtMemoGo ctx₂ limit tag natOk strOk v sm1 with
            | mk ok2 sm2 =>
              cases ok2 with
              | false => rfl
              | true => dsimp only; rw [hConstsResolveAtMemoGo_congr_idx natOk strOk hidx b sm2]
  | .proj _ _ sn _ sub, sm => by
    unfold hConstsResolveAtMemoGo; dsimp only
    split
    · simp only [hConstsResolveAtFlags, FinalHEnv.hasAt_eq, hidx sn,
        hConstsResolveAtFlags_congr_idx natOk strOk hidx sub]
    · split
      · rfl
      · simp only [FinalHEnv.hasAt_eq, hidx sn]
        cases ctx₂.indexedFind? limit sn with
        | none => rfl
        | some _ => rw [hConstsResolveAtMemoGo_congr_idx natOk strOk hidx sub sm]

private theorem hConstsResolveAtC_congr_idx {md : Mode} {ctx₁ ctx₂ : FinalHEnv md}
    {limit : Nat} (hidx : ∀ k, ctx₁.indexedFind? limit k = ctx₂.indexedFind? limit k)
    (hnat : ctx₁.hasNat = ctx₂.hasNat) (hstr : ctx₁.hasStr = ctx₂.hasStr)
    (e : HExpr md) (c : CheckCache md) :
    hConstsResolveAtC ctx₁ limit e c = hConstsResolveAtC ctx₂ limit e c := by
  unfold hConstsResolveAtC
  dsimp only
  rw [hnat, hstr, hConstsResolveAtFlags_congr_idx _ _ hidx e]
  cases c; dsimp only
  rw [hConstsResolveAtMemoGo_congr_idx _ _ hidx e]

private theorem hIndShapeHas_congr_idx {md : Mode} {ctx₁ ctx₂ : FinalHEnv md}
    {limit : Nat} (hidx : ∀ k, ctx₁.indexedFind? limit k = ctx₂.indexedFind? limit k)
    (formers : List (Key md)) (k : Key md) :
    hIndShapeHas ctx₁ limit formers k = hIndShapeHas ctx₂ limit formers k := by
  unfold hIndShapeHas; rw [hidx k]

private theorem hIndShapeCtorsFresh_congr_idx {md : Mode} {ctx₁ ctx₂ : FinalHEnv md}
    {limit : Nat} (hidx : ∀ k, ctx₁.indexedFind? limit k = ctx₂.indexedFind? limit k)
    (formers : List (Key md)) :
    ∀ ctors, hIndShapeCtorsFresh ctx₁ limit formers ctors = hIndShapeCtorsFresh ctx₂ limit formers ctors
  | [] => rfl
  | c :: rest => by
    unfold hIndShapeCtorsFresh
    rw [hidx c, hIndShapeCtorsFresh_congr_idx hidx formers rest]

private theorem hConstsResolveShapeMemoGo_congr_idx {md : Mode} {ctx₁ ctx₂ : FinalHEnv md}
    {limit tag : Nat} (hidx : ∀ k, ctx₁.indexedFind? limit k = ctx₂.indexedFind? limit k)
    (formers : List (Key md)) :
    ∀ (e : HExpr md) (sm : SubstMemo md),
      hConstsResolveShapeMemoGo ctx₁ limit tag formers e sm =
      hConstsResolveShapeMemoGo ctx₂ limit tag formers e sm
  | .bvar _ _ _, _ | .sort _ _ _, _ => rfl
  | .lit _ _ l, _ => by
    unfold hConstsResolveShapeMemoGo
    cases l <;> simp only [hIndShapeHas_congr_idx hidx]
  | .const _ _ k _, _ => by
    unfold hConstsResolveShapeMemoGo; simp only [hIndShapeHas_congr_idx hidx]
  | .fvar _ _ _ ty, sm => by
    unfold hConstsResolveShapeMemoGo
    split
    · rfl
    · rw [hConstsResolveShapeMemoGo_congr_idx hidx formers ty sm]
  | .app _ _ f a, sm => by
    unfold hConstsResolveShapeMemoGo
    split
    · rfl
    · rw [hConstsResolveShapeMemoGo_congr_idx hidx formers f sm]
      cases h1 : hConstsResolveShapeMemoGo ctx₂ limit tag formers f sm with
      | mk ok1 sm1 =>
        cases ok1 with
        | false => rfl
        | true => dsimp only; rw [hConstsResolveShapeMemoGo_congr_idx hidx formers a sm1]
  | .lam _ _ ty b _, sm | .forallE _ _ ty b _, sm => by
    unfold hConstsResolveShapeMemoGo
    split
    · rfl
    · rw [hConstsResolveShapeMemoGo_congr_idx hidx formers ty sm]
      cases h1 : hConstsResolveShapeMemoGo ctx₂ limit tag formers ty sm with
      | mk ok1 sm1 =>
        cases ok1 with
        | false => rfl
        | true => dsimp only; rw [hConstsResolveShapeMemoGo_congr_idx hidx formers b sm1]
  | .letE _ _ ty v b _, sm => by
    unfold hConstsResolveShapeMemoGo
    split
    · rfl
    · rw [hConstsResolveShapeMemoGo_congr_idx hidx formers ty sm]
      cases h1 : hConstsResolveShapeMemoGo ctx₂ limit tag formers ty sm with
      | mk ok1 sm1 =>
        cases ok1 with
        | false => rfl
        | true =>
          dsimp only; rw [hConstsResolveShapeMemoGo_congr_idx hidx formers v sm1]
          cases h2 : hConstsResolveShapeMemoGo ctx₂ limit tag formers v sm1 with
          | mk ok2 sm2 =>
            cases ok2 with
            | false => rfl
            | true => dsimp only; rw [hConstsResolveShapeMemoGo_congr_idx hidx formers b sm2]
  | .proj _ _ sn _ sub, sm => by
    unfold hConstsResolveShapeMemoGo
    rw [hIndShapeHas_congr_idx hidx formers sn]
    split
    · rfl
    · split
      · rfl
      · rw [hConstsResolveShapeMemoGo_congr_idx hidx formers sub sm]

private theorem hIndShapeBlockResolveC_congr_idx {md : Mode} {ctx₁ ctx₂ : FinalHEnv md}
    {limit : Nat} (hidx : ∀ k, ctx₁.indexedFind? limit k = ctx₂.indexedFind? limit k)
    (formers : List (Key md)) :
    ∀ (block : List (ConstantInfo md)) (c : CheckCache md) (lc : LiftCache md),
      hIndShapeBlockResolveC ctx₁ limit formers block c lc =
      hIndShapeBlockResolveC ctx₂ limit formers block c lc
  | [], _, _ => rfl
  | ci :: rest, c, lc => by
    unfold hIndShapeBlockResolveC
    cases ci with
    | indInfo cv _ | ctorInfo cv _ _ =>
      dsimp only
      cases (hLiftExprIC cv.type lc c).2.2; dsimp only
      rw [hConstsResolveShapeMemoGo_congr_idx hidx formers]
      cases h1 : hConstsResolveShapeMemoGo ctx₂ limit 0 formers _ _ with
      | mk ok1 sm1 =>
        cases ok1 with
        | false => rfl
        | true => exact hIndShapeBlockResolveC_congr_idx hidx formers rest _ _
    | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | recInfo _ _ _ _ | projInfo _ =>
      exact hIndShapeBlockResolveC_congr_idx hidx formers rest c lc

private theorem hIndShapeOkC_congr_idx {md : Mode} {ctx₁ ctx₂ : FinalHEnv md}
    {limit : Nat} (hidx : ∀ k, ctx₁.indexedFind? limit k = ctx₂.indexedFind? limit k)
    (block : List (ConstantInfo md)) (c : CheckCache md) (lc : LiftCache md) :
    hIndShapeOkC ctx₁ limit block c lc = hIndShapeOkC ctx₂ limit block c lc := by
  unfold hIndShapeOkC; dsimp only
  rw [hIndShapeCtorsFresh_congr_idx hidx, hIndShapeBlockResolveC_congr_idx hidx]

private theorem array_getD_eq_getElem {α : Type} (a : Array α) {i : Nat}
    (hi : i < a.size) (d : α) : a.getD i d = a[i] := by
  simp [Array.getD, hi]

private theorem array_getD_of_ge {α : Type} (a : Array α) {i : Nat}
    (hi : a.size ≤ i) (d : α) : a.getD i d = d := by
  have hlt : ¬ (i < a.size) := Nat.not_lt.mpr hi
  simp [Array.getD, hlt]

private theorem u32_toNat_ofNat_of_lt {n : Nat} (h : n < 2 ^ 32) :
    (UInt32.ofNat n).toNat = n := by
  show (BitVec.ofNat 32 n).toNat = n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem hProjTable_toProjTableLoop_eq {md : Mode} (src : Array (HExpr md)) :
    ∀ (fuel i : Nat) (acc : Array (Expr md)),
      i + fuel = src.size → acc.size = i →
      (∀ j, j < i → acc.getD j (.bvar 0) = (src.getD j HExpr.dummy).toExpr) →
      HProjTable.toProjTableLoop src fuel i acc = src.map HExpr.toExpr
  | 0, i, acc, hsum, hsz, heq => by
    unfold HProjTable.toProjTableLoop
    have hi : i = src.size := by omega
    subst hi
    apply Array.ext
    · simp [hsz]
    · intro j hj1 hj2
      have hjLt : j < src.size := by simp at hj2; exact hj2
      have h0 := heq j hjLt
      rw [array_getD_eq_getElem acc (hsz ▸ hjLt), array_getD_eq_getElem src hjLt] at h0
      rw [Array.getElem_map]; exact h0
  | fuel + 1, i, acc, hsum, hsz, heq => by
    unfold HProjTable.toProjTableLoop
    rw [ite_eq_right (fun h => by have := Nat.le_of_ble_eq_true h; omega)]
    apply hProjTable_toProjTableLoop_eq src fuel (i + 1) (acc.push (src.getD i HExpr.dummy).toExpr)
      (by omega) (by simp [hsz])
    intro j hj
    by_cases hlt : j < i
    · have hlt' : j < acc.size := by omega
      have hlt1 : j < (acc.push (src.getD i HExpr.dummy).toExpr).size := by rw [Array.size_push]; omega
      rw [array_getD_eq_getElem _ hlt1, Array.getElem_push_lt hlt', ← array_getD_eq_getElem acc hlt' (.bvar 0)]
      exact heq j hlt
    · have hje : j = i := by omega
      subst hje; subst hsz
      have hlt1 : acc.size < (acc.push (src.getD acc.size HExpr.dummy).toExpr).size := by
        rw [Array.size_push]; exact Nat.lt_succ_self _
      rw [array_getD_eq_getElem _ hlt1, Array.getElem_push_eq]

private theorem hProjTable_toProjTable_bodies_eq {md : Mode} (tbl : HProjTable md) :
    tbl.toProjTable.bodies = tbl.bodies.map HExpr.toExpr := by
  unfold HProjTable.toProjTable; dsimp only
  exact hProjTable_toProjTableLoop_eq tbl.bodies tbl.bodies.size 0 _
    (Nat.zero_add _) (by simp) (fun _ h => by omega)

private theorem basisDeclsA_not_projFnShape {md : Mode} (kind : BasisKind) :
    (kind.declsA (md := md)).all (fun c => !c.name.isProjFnShape) = true := by
  cases kind <;> cases md <;> decide

private theorem nextPow2Loop_le_31 {target : Nat} (ht : target ≤ 2147483648) :
    ∃ m, FinalHEnv.nextPow2Loop 26 target 256 = 2 ^ m ∧ 8 ≤ m ∧ m ≤ 31 := by
  have hgo : ∀ fuel cur m, cur = 2 ^ m → cur ≤ 2 ^ 31 → target ≤ 2 ^ 31 →
      ∃ m', FinalHEnv.nextPow2Loop fuel target cur = 2 ^ m' ∧ m ≤ m' ∧ m' ≤ 31 := by
    intro fuel
    induction fuel with
    | zero =>
      intro cur m hcur hle _
      have hm31 : m ≤ 31 := by
        by_cases h31 : m ≤ 31
        · exact h31
        · exfalso
          have : 2 ^ 32 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
          have : 2 ^ 31 < 2 ^ 32 := by decide
          omega
      exact ⟨m, hcur, Nat.le_refl _, hm31⟩
    | succ fuel ih =>
      intro cur m hcur hle ht'
      unfold FinalHEnv.nextPow2Loop
      by_cases hleC : Nat.ble target cur = true
      · rw [ite_eq_left hleC]
        have hm31 : m ≤ 31 := by
          by_cases h31 : m ≤ 31
          · exact h31
          · exfalso
            have : 2 ^ 32 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
            have : 2 ^ 31 < 2 ^ 32 := by decide
            omega
        exact ⟨m, hcur, Nat.le_refl _, hm31⟩
      · rw [ite_eq_right hleC]
        have hlt : cur < target := by
          by_cases hlt' : cur < target
          · exact hlt'
          · exfalso; exact hleC (Nat.ble_eq_true_of_le (by omega))
        have hcur2 : cur * 2 ≤ 2 ^ 31 := by
          have hm30 : m ≤ 30 := by
            by_cases h30 : m ≤ 30
            · exact h30
            · exfalso
              have : 2 ^ 31 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
              omega
          rw [hcur, ← Nat.pow_succ]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        obtain ⟨m', hm', h1, h2⟩ := ih (cur * 2) (m + 1) (by rw [hcur, Nat.pow_succ]) hcur2 ht'
        exact ⟨m', hm', by omega, h2⟩
  have h231 : 2 ^ 31 = 2147483648 := by decide
  exact hgo 26 256 8 (by decide) (by decide) (by omega)

/-- Structural shape invariant of `FinalHEnv` without `HConstInfo.Wf` (for Phase-A prefix monotonicity). -/
structure FinalHEnvShapeInv {md : Mode} (ctx : FinalHEnv md) : Prop where
  rolesSize : ctx.roles.size = 128
  tableInv : ctx.table.Inv
  pos : ∀ k p, ctx.findSlot? k = some p → 1 ≤ p.1.toNat
  unique : ∀ k₁ k₂ p₁ p₂, ctx.findSlot? k₁ = some p₁ → ctx.findSlot? k₂ = some p₂ →
    p₁.1 = p₂.1 → k₁ = k₂

private theorem FinalHEnvInv.toShape {md : Mode} {ctx : FinalHEnv md}
    (hinv : FinalHEnvInv ctx) : FinalHEnvShapeInv ctx :=
  ⟨hinv.rolesSize, hinv.tableInv, hinv.pos, hinv.unique⟩

private theorem FinalHEnv.refreshCaps_shape_inv {md : Mode} {ctx : FinalHEnv md}
    (hinv : FinalHEnvShapeInv ctx) (limit : Nat) : FinalHEnvShapeInv (ctx.refreshCaps limit) where
  rolesSize := by rw [FinalHEnv.refreshCaps_roles]; exact hinv.rolesSize
  tableInv := by rw [FinalHEnv.refreshCaps_table]; exact hinv.tableInv
  pos := fun k p h => hinv.pos k p (by rw [FinalHEnv.refreshCaps_findSlot?] at h; exact h)
  unique := fun k₁ k₂ p₁ p₂ h1 h2 hs =>
    hinv.unique k₁ k₂ p₁ p₂ (by rw [FinalHEnv.refreshCaps_findSlot?] at h1; exact h1)
      (by rw [FinalHEnv.refreshCaps_findSlot?] at h2; exact h2) hs

private theorem FinalHEnv.insertSlot_shape_spec {md : Mode} {ctx : FinalHEnv md}
    (hinv : FinalHEnvShapeInv ctx)
    (hlim : ctx.table.len.toNat < 1073741823)
    {slot : Nat} (hsPos : 1 ≤ slot) (hsLt : slot < 2 ^ 32)
    (hsFresh : ∀ k p, ctx.findSlot? k = some p → p.1.toNat ≠ slot)
    (hci : HConstInfo md) :
    let ctx' := ctx.insertSlot (UInt32.ofNat slot) hci
    FinalHEnvShapeInv ctx' ∧
    ctx'.natOps = ctx.natOps ∧
    ctx'.table.len.toNat ≤ ctx.table.len.toNat + 1 ∧
    ctx'.findSlot? hci.name = some (UInt32.ofNat slot, hci) ∧
    ∀ k', k' ≠ hci.name → ctx'.findSlot? k' = ctx.findSlot? k' := by
  have hslotNat : (UInt32.ofNat slot).toNat = slot := u32_toNat_ofNat_of_lt hsLt
  rcases ctx with ⟨rs, tbl, hN, hS, hP, nO⟩
  have hrSz : rs.size = 128 := hinv.rolesSize
  have htInv : tbl.Inv := hinv.tableInv
  unfold FinalHEnv.insertSlot
  cases hk : hci.name with
  | role r =>
    dsimp only
    have hfindSelf : (FinalHEnv.mk (rs.setIfInBounds r.toIdx (some (UInt32.ofNat slot, hci)))
        tbl hN hS hP nO).findSlot? (.role r) = some (UInt32.ofNat slot, hci) := by
      unfold FinalHEnv.findSlot?; dsimp only
      rw [array_getD_setIfInBounds_eq rs (hrSz ▸ r.toIdx_lt)]
    have hfindOther : ∀ k', k' ≠ .role r →
        (FinalHEnv.mk (rs.setIfInBounds r.toIdx (some (UInt32.ofNat slot, hci)))
          tbl hN hS hP nO).findSlot? k' = (FinalHEnv.mk rs tbl hN hS hP nO).findSlot? k' := by
      intro k' hne
      cases k' with
      | role r' =>
        unfold FinalHEnv.findSlot?; dsimp only
        have hidxNe : r'.toIdx ≠ r.toIdx := fun h => hne (congrArg Key.role (Role.toIdx_inj h))
        rw [array_getD_setIfInBounds_ne rs hidxNe]
      | id _ | aux _ _ => rfl
    refine ⟨{
      rolesSize := by rw [Array.size_setIfInBounds]; exact hrSz
      tableInv := htInv
      pos := fun k p hp => by
        by_cases heq : k = .role r
        · subst heq; rw [hfindSelf] at hp; obtain rfl := Option.some.inj hp; rw [hslotNat]; exact hsPos
        · rw [hfindOther k heq] at hp; exact hinv.pos k p hp
      unique := fun k₁ k₂ p₁ p₂ h1 h2 hs => by
        by_cases he1 : k₁ = .role r
        · subst he1; rw [hfindSelf] at h1; obtain rfl := Option.some.inj h1
          by_cases he2 : k₂ = .role r
          · exact he2.symm
          · rw [hfindOther k₂ he2] at h2
            exact absurd (by rw [← hs, hslotNat]) (hsFresh k₂ p₂ h2)
        · rw [hfindOther k₁ he1] at h1
          by_cases he2 : k₂ = .role r
          · subst he2; rw [hfindSelf] at h2; obtain rfl := Option.some.inj h2
            exact absurd (by rw [hs, hslotNat]) (hsFresh k₁ p₁ h1)
          · rw [hfindOther k₂ he2] at h2; exact hinv.unique k₁ k₂ p₁ p₂ h1 h2 hs
    }, rfl, Nat.le_succ _, hfindSelf, hfindOther⟩
  | id a =>
    dsimp only
    obtain ⟨htInv', htLen', hhit, hother⟩ :=
      KeyTable.insert_spec htInv hlim (.id a) (UInt32.ofNat slot) hci
    have hfindSelf : (FinalHEnv.mk rs (tbl.insert (.id a) (UInt32.ofNat slot) hci)
        hN hS hP nO).findSlot? (.id a) = some (UInt32.ofNat slot, hci) := by
      unfold FinalHEnv.findSlot?; dsimp only; exact hhit
    have hfindOther : ∀ k', k' ≠ .id a →
        (FinalHEnv.mk rs (tbl.insert (.id a) (UInt32.ofNat slot) hci)
          hN hS hP nO).findSlot? k' = (FinalHEnv.mk rs tbl hN hS hP nO).findSlot? k' := by
      intro k' hne
      cases k' with
      | role _ => rfl
      | id _ | aux _ _ => unfold FinalHEnv.findSlot?; dsimp only; exact hother _ hne
    refine ⟨{
      rolesSize := hrSz
      tableInv := htInv'
      pos := fun k p hp => by
        by_cases heq : k = .id a
        · subst heq; rw [hfindSelf] at hp; obtain rfl := Option.some.inj hp; rw [hslotNat]; exact hsPos
        · rw [hfindOther k heq] at hp; exact hinv.pos k p hp
      unique := fun k₁ k₂ p₁ p₂ h1 h2 hs => by
        by_cases he1 : k₁ = .id a
        · subst he1; rw [hfindSelf] at h1; obtain rfl := Option.some.inj h1
          by_cases he2 : k₂ = .id a
          · exact he2.symm
          · rw [hfindOther k₂ he2] at h2
            exact absurd (by rw [← hs, hslotNat]) (hsFresh k₂ p₂ h2)
        · rw [hfindOther k₁ he1] at h1
          by_cases he2 : k₂ = .id a
          · subst he2; rw [hfindSelf] at h2; obtain rfl := Option.some.inj h2
            exact absurd (by rw [hs, hslotNat]) (hsFresh k₁ p₁ h1)
          · rw [hfindOther k₂ he2] at h2; exact hinv.unique k₁ k₂ p₁ p₂ h1 h2 hs
    }, rfl, htLen', hfindSelf, hfindOther⟩
  | aux b t =>
    dsimp only
    obtain ⟨htInv', htLen', hhit, hother⟩ :=
      KeyTable.insert_spec htInv hlim (.aux b t) (UInt32.ofNat slot) hci
    have hfindSelf : (FinalHEnv.mk rs (tbl.insert (.aux b t) (UInt32.ofNat slot) hci)
        hN hS hP nO).findSlot? (.aux b t) = some (UInt32.ofNat slot, hci) := by
      unfold FinalHEnv.findSlot?; dsimp only; exact hhit
    have hfindOther : ∀ k', k' ≠ .aux b t →
        (FinalHEnv.mk rs (tbl.insert (.aux b t) (UInt32.ofNat slot) hci)
          hN hS hP nO).findSlot? k' = (FinalHEnv.mk rs tbl hN hS hP nO).findSlot? k' := by
      intro k' hne
      cases k' with
      | role _ => rfl
      | id _ | aux _ _ => unfold FinalHEnv.findSlot?; dsimp only; exact hother _ hne
    refine ⟨{
      rolesSize := hrSz
      tableInv := htInv'
      pos := fun k p hp => by
        by_cases heq : k = .aux b t
        · subst heq; rw [hfindSelf] at hp; obtain rfl := Option.some.inj hp; rw [hslotNat]; exact hsPos
        · rw [hfindOther k heq] at hp; exact hinv.pos k p hp
      unique := fun k₁ k₂ p₁ p₂ h1 h2 hs => by
        by_cases he1 : k₁ = .aux b t
        · subst he1; rw [hfindSelf] at h1; obtain rfl := Option.some.inj h1
          by_cases he2 : k₂ = .aux b t
          · exact he2.symm
          · rw [hfindOther k₂ he2] at h2
            exact absurd (by rw [← hs, hslotNat]) (hsFresh k₂ p₂ h2)
        · rw [hfindOther k₁ he1] at h1
          by_cases he2 : k₂ = .aux b t
          · subst he2; rw [hfindSelf] at h2; obtain rfl := Option.some.inj h2
            exact absurd (by rw [hs, hslotNat]) (hsFresh k₁ p₁ h1)
          · rw [hfindOther k₂ he2] at h2; exact hinv.unique k₁ k₂ p₁ p₂ h1 h2 hs
    }, rfl, htLen', hfindSelf, hfindOther⟩

private theorem FinalHEnv.insertSlot_overwrite_shape_spec {md : Mode} {ctx : FinalHEnv md}
    (hinv : FinalHEnvShapeInv ctx)
    (hlim : ctx.table.len.toNat < 1073741823)
    {slot : Nat} (hsPos : 1 ≤ slot) (hsLt : slot < 2 ^ 32)
    (hci : HConstInfo md)
    (hex : ∃ v₀, ctx.findSlot? hci.name = some (UInt32.ofNat slot, v₀)) :
    let ctx' := ctx.insertSlot (UInt32.ofNat slot) hci
    FinalHEnvShapeInv ctx' ∧
    ctx'.natOps = ctx.natOps ∧
    ctx'.table.len.toNat = ctx.table.len.toNat ∧
    ctx'.findSlot? hci.name = some (UInt32.ofNat slot, hci) ∧
    ∀ k', k' ≠ hci.name → ctx'.findSlot? k' = ctx.findSlot? k' := by
  have hslotNat : (UInt32.ofNat slot).toNat = slot := u32_toNat_ofNat_of_lt hsLt
  obtain ⟨v₀, hv₀⟩ := hex
  have hsOther : ∀ k' p', k' ≠ hci.name → ctx.findSlot? k' = some p' → p'.1 ≠ UInt32.ofNat slot :=
    fun k' p' hne hp hs => hne (hinv.unique k' hci.name p' (UInt32.ofNat slot, v₀) hp hv₀ hs)
  rcases ctx with ⟨rs, tbl, hN, hS, hP, nO⟩
  have hrSz : rs.size = 128 := hinv.rolesSize
  have htInv : tbl.Inv := hinv.tableInv
  unfold FinalHEnv.insertSlot
  cases hk : hci.name with
  | role r =>
    dsimp only
    have hfindSelf : (FinalHEnv.mk (rs.setIfInBounds r.toIdx (some (UInt32.ofNat slot, hci)))
        tbl hN hS hP nO).findSlot? (.role r) = some (UInt32.ofNat slot, hci) := by
      unfold FinalHEnv.findSlot?; dsimp only
      rw [array_getD_setIfInBounds_eq rs (hrSz ▸ r.toIdx_lt)]
    have hfindOther : ∀ k', k' ≠ .role r →
        (FinalHEnv.mk (rs.setIfInBounds r.toIdx (some (UInt32.ofNat slot, hci)))
          tbl hN hS hP nO).findSlot? k' = (FinalHEnv.mk rs tbl hN hS hP nO).findSlot? k' := by
      intro k' hne
      cases k' with
      | role r' =>
        unfold FinalHEnv.findSlot?; dsimp only
        have hidxNe : r'.toIdx ≠ r.toIdx := fun h => hne (congrArg Key.role (Role.toIdx_inj h))
        rw [array_getD_setIfInBounds_ne rs hidxNe]
      | id _ | aux _ _ => rfl
    refine ⟨{
      rolesSize := by rw [Array.size_setIfInBounds]; exact hrSz
      tableInv := htInv
      pos := fun k p hp => by
        by_cases heq : k = .role r
        · subst heq; rw [hfindSelf] at hp; obtain rfl := Option.some.inj hp; rw [hslotNat]; exact hsPos
        · rw [hfindOther k heq] at hp; exact hinv.pos k p hp
      unique := fun k₁ k₂ p₁ p₂ h1 h2 hs => by
        by_cases he1 : k₁ = .role r
        · subst he1; rw [hfindSelf] at h1; obtain rfl := Option.some.inj h1
          by_cases he2 : k₂ = .role r
          · exact he2.symm
          · rw [hfindOther k₂ he2] at h2; exact absurd hs.symm (hsOther k₂ p₂ (hk ▸ he2) h2)
        · rw [hfindOther k₁ he1] at h1
          by_cases he2 : k₂ = .role r
          · subst he2; rw [hfindSelf] at h2; obtain rfl := Option.some.inj h2
            exact absurd hs (hsOther k₁ p₁ (hk ▸ he1) h1)
          · rw [hfindOther k₂ he2] at h2; exact hinv.unique k₁ k₂ p₁ p₂ h1 h2 hs
    }, rfl, rfl, hfindSelf, hfindOther⟩
  | id a =>
    dsimp only
    have htblEx : tbl.findSlot? (.id a) ≠ none := by
      rw [hk] at hv₀; unfold FinalHEnv.findSlot? at hv₀; dsimp only at hv₀; rw [hv₀]; exact fun h => nomatch h
    obtain ⟨htInv', htLen', hhit, hother⟩ :=
      KeyTable.insert_overwrite_spec htInv hlim htblEx (UInt32.ofNat slot) hci
    have hfindSelf : (FinalHEnv.mk rs (tbl.insert (.id a) (UInt32.ofNat slot) hci)
        hN hS hP nO).findSlot? (.id a) = some (UInt32.ofNat slot, hci) := by
      unfold FinalHEnv.findSlot?; dsimp only; exact hhit
    have hfindOther : ∀ k', k' ≠ .id a →
        (FinalHEnv.mk rs (tbl.insert (.id a) (UInt32.ofNat slot) hci)
          hN hS hP nO).findSlot? k' = (FinalHEnv.mk rs tbl hN hS hP nO).findSlot? k' := by
      intro k' hne
      cases k' with
      | role _ => rfl
      | id _ | aux _ _ => unfold FinalHEnv.findSlot?; dsimp only; exact hother _ hne
    refine ⟨{
      rolesSize := hrSz
      tableInv := htInv'
      pos := fun k p hp => by
        by_cases heq : k = .id a
        · subst heq; rw [hfindSelf] at hp; obtain rfl := Option.some.inj hp; rw [hslotNat]; exact hsPos
        · rw [hfindOther k heq] at hp; exact hinv.pos k p hp
      unique := fun k₁ k₂ p₁ p₂ h1 h2 hs => by
        by_cases he1 : k₁ = .id a
        · subst he1; rw [hfindSelf] at h1; obtain rfl := Option.some.inj h1
          by_cases he2 : k₂ = .id a
          · exact he2.symm
          · rw [hfindOther k₂ he2] at h2; exact absurd hs.symm (hsOther k₂ p₂ (hk ▸ he2) h2)
        · rw [hfindOther k₁ he1] at h1
          by_cases he2 : k₂ = .id a
          · subst he2; rw [hfindSelf] at h2; obtain rfl := Option.some.inj h2
            exact absurd hs (hsOther k₁ p₁ (hk ▸ he1) h1)
          · rw [hfindOther k₂ he2] at h2; exact hinv.unique k₁ k₂ p₁ p₂ h1 h2 hs
    }, rfl, htLen', hfindSelf, hfindOther⟩
  | aux b t =>
    dsimp only
    have htblEx : tbl.findSlot? (.aux b t) ≠ none := by
      rw [hk] at hv₀; unfold FinalHEnv.findSlot? at hv₀; dsimp only at hv₀; rw [hv₀]; exact fun h => nomatch h
    obtain ⟨htInv', htLen', hhit, hother⟩ :=
      KeyTable.insert_overwrite_spec htInv hlim htblEx (UInt32.ofNat slot) hci
    have hfindSelf : (FinalHEnv.mk rs (tbl.insert (.aux b t) (UInt32.ofNat slot) hci)
        hN hS hP nO).findSlot? (.aux b t) = some (UInt32.ofNat slot, hci) := by
      unfold FinalHEnv.findSlot?; dsimp only; exact hhit
    have hfindOther : ∀ k', k' ≠ .aux b t →
        (FinalHEnv.mk rs (tbl.insert (.aux b t) (UInt32.ofNat slot) hci)
          hN hS hP nO).findSlot? k' = (FinalHEnv.mk rs tbl hN hS hP nO).findSlot? k' := by
      intro k' hne
      cases k' with
      | role _ => rfl
      | id _ | aux _ _ => unfold FinalHEnv.findSlot?; dsimp only; exact hother _ hne
    refine ⟨{
      rolesSize := hrSz
      tableInv := htInv'
      pos := fun k p hp => by
        by_cases heq : k = .aux b t
        · subst heq; rw [hfindSelf] at hp; obtain rfl := Option.some.inj hp; rw [hslotNat]; exact hsPos
        · rw [hfindOther k heq] at hp; exact hinv.pos k p hp
      unique := fun k₁ k₂ p₁ p₂ h1 h2 hs => by
        by_cases he1 : k₁ = .aux b t
        · subst he1; rw [hfindSelf] at h1; obtain rfl := Option.some.inj h1
          by_cases he2 : k₂ = .aux b t
          · exact he2.symm
          · rw [hfindOther k₂ he2] at h2; exact absurd hs.symm (hsOther k₂ p₂ (hk ▸ he2) h2)
        · rw [hfindOther k₁ he1] at h1
          by_cases he2 : k₂ = .aux b t
          · subst he2; rw [hfindSelf] at h2; obtain rfl := Option.some.inj h2
            exact absurd hs (hsOther k₁ p₁ (hk ▸ he1) h1)
          · rw [hfindOther k₂ he2] at h2; exact hinv.unique k₁ k₂ p₁ p₂ h1 h2 hs
    }, rfl, htLen', hfindSelf, hfindOther⟩

/-- Prefix-to-final `FinalHEnvAgree` for `cfTaskCtx`: holds for ANY intermediate prefix `envCtx`
at `limit` as soon as `ctxFinal` extends `ctx` via `FinalHEnvPrefix` (ZERO future-slot `Wf`!). -/
private theorem finalHEnvAgree_of_prefix {ctx ctxFinal : FinalHEnv .anon}
    {limit envNatOpCount : Nat} {envCtx : Env .anon}
    (hag : HEnvAgree ctx limit envCtx)
    (hbd : ∀ k p, ctx.findSlot? k = some p → p.1.toNat ≤ limit)
    (hcaps : FinalHCapsMatch ctx envCtx)
    (hpref : FinalHEnvPrefix ctx limit ctxFinal)
    (t : HDeclTask .anon)
    (hn : t.hasNat = ctx.hasNat) (hs : t.hasStr = ctx.hasStr) (hp : t.hasPUnit = ctx.hasPUnit) :
    let taskCtx := cfTaskCtx ctxFinal envNatOpCount t
    FinalHEnvAgree envCtx taskCtx ∧
    ∀ k, taskCtx.indexedFind? limit k = ctx.indexedFind? limit k := by
  intro taskCtx
  have hslot_eq : ∀ k, taskCtx.findSlot? k = ctxFinal.findSlot? k := fun k => by
    simp only [taskCtx, cfTaskCtx]; split <;> rfl
  have hfind_eq : ∀ k, taskCtx.find? k = ctxFinal.find? k := fun k => by
    rw [FinalHEnv.find?_eq, FinalHEnv.find?_eq, hslot_eq k]
  have hidx_eq : ∀ k, taskCtx.indexedFind? limit k = ctx.indexedFind? limit k := fun k => by
    unfold FinalHEnv.indexedFind?; rw [hslot_eq k]; exact hpref.indexedFind?_eq hbd k
  have hhasNat : taskCtx.hasNat = ctx.hasNat := by
    simp only [taskCtx, cfTaskCtx]; split
    · next heq =>
      simp only [Bool.and_eq_true, boolEqFO_eq, beq_iff_eq] at heq; exact heq.1.1.1.trans hn
    · exact hn
  have hhasStr : taskCtx.hasStr = ctx.hasStr := by
    simp only [taskCtx, cfTaskCtx]; split
    · next heq =>
      simp only [Bool.and_eq_true, boolEqFO_eq, beq_iff_eq] at heq; exact heq.1.1.2.trans hs
    · exact hs
  have hhasPU : taskCtx.hasPUnit = ctx.hasPUnit := by
    unfold taskCtx cfTaskCtx; dsimp only; split
    · next heq =>
      simp only [Bool.and_eq_true, boolEqFO_eq, beq_iff_eq] at heq; exact heq.1.2.trans hp
    · exact hp
  have hfind_isSome_eq : ∀ {k : Key .anon}, (envCtx.find? k).isSome = true →
      ∃ hci, ctx.find? k = some hci ∧ taskCtx.find? k = some hci ∧ hci.Wf ∧
        hci.toConstInfo = (envCtx.find? k).get! := by
    intro k his
    have hidx := hag.1 k
    cases h1 : ctx.indexedFind? limit k with
    | none => rw [h1] at hidx; rw [← hidx] at his; exact nomatch his
    | some hci =>
      have hcf : ctx.find? k = some hci := by
        unfold FinalHEnv.indexedFind? at h1; rw [FinalHEnv.find?_eq]
        cases hfs : ctx.findSlot? k with
        | none => rw [hfs] at h1; exact nomatch h1
        | some q =>
          rw [hfs] at h1; dsimp only at h1; split at h1
          · obtain rfl := Option.some.inj h1; rfl
          · exact nomatch h1
      have hcfF : taskCtx.find? k = some hci := by rw [hfind_eq]; exact hpref.find?_of_findSlot_eq hcf
      rw [h1, Option.map_some] at hidx
      exact ⟨hci, hcf, hcfF, hag.2 k hci hcf, by rw [← hidx]; rfl⟩
  have hpt_eq : ∀ {T : Key .anon}, (envCtx.find? T).isSome = true →
      taskCtx.find? (projTableName T) = ctx.indexedFind? limit (projTableName T) := by
    intro T his
    have hisT : (ctx.indexedFind? limit T).isSome = true := by
      have h1 := hag.1 T
      cases h0 : ctx.indexedFind? limit T with
      | none => rw [h0] at h1; rw [← h1] at his; exact nomatch his
      | some _ => rfl
    have hisTF : (ctxFinal.indexedFind? limit T).isSome = true := by
      rw [hpref.indexedFind?_eq hbd T]; exact hisT
    rw [hfind_eq]
    cases hfs : ctxFinal.findSlot? (projTableName T) with
    | none =>
      have he := hpref.indexedFind?_eq hbd (projTableName T)
      rw [← he, FinalHEnv.find?_eq, hfs]; unfold FinalHEnv.indexedFind?; rw [hfs]; rfl
    | some q =>
      have hle := (hpref.noLateAux T hisTF).1 q hfs
      have he := hpref.indexedFind?_eq hbd (projTableName T)
      rw [← he, FinalHEnv.find?_eq, hfs]; unfold FinalHEnv.indexedFind?; rw [hfs]; dsimp only
      rw [ite_eq_left (Nat.ble_eq_true_of_le hle)]; rfl
  have hpf_eq : ∀ {T : Key .anon} (j : Nat), (envCtx.find? T).isSome = true →
      taskCtx.find? (projFnName T j) = ctx.indexedFind? limit (projFnName T j) := by
    intro T j his
    have hisT : (ctx.indexedFind? limit T).isSome = true := by
      have h1 := hag.1 T
      cases h0 : ctx.indexedFind? limit T with
      | none => rw [h0] at h1; rw [← h1] at his; exact nomatch his
      | some _ => rfl
    have hisTF : (ctxFinal.indexedFind? limit T).isSome = true := by
      rw [hpref.indexedFind?_eq hbd T]; exact hisT
    rw [hfind_eq]
    cases hfs : ctxFinal.findSlot? (projFnName T j) with
    | none =>
      have he := hpref.indexedFind?_eq hbd (projFnName T j)
      rw [← he, FinalHEnv.find?_eq, hfs]; unfold FinalHEnv.indexedFind?; rw [hfs]; rfl
    | some q =>
      have hle := (hpref.noLateAux T hisTF).2 j q hfs
      have he := hpref.indexedFind?_eq hbd (projFnName T j)
      rw [← he, FinalHEnv.find?_eq, hfs]; unfold FinalHEnv.indexedFind?; rw [hfs]; dsimp only
      rw [ite_eq_left (Nat.ble_eq_true_of_le hle)]; rfl
  refine ⟨⟨fun {k} his => ?_, fun {k hci} his hf => ?_,
    fun {T} i his => ?_, fun {T i e} his hfp => ?_,
    fun {T} j his => ?_,
    ⟨hhasNat.trans hcaps.1, hhasStr.trans hcaps.2.1, hhasPU.trans hcaps.2.2⟩⟩, hidx_eq⟩
  · obtain ⟨hci, _, hcfF, hw, hto⟩ := hfind_isSome_eq his
    exact ⟨hci, hcfF, hw, hto⟩
  · obtain ⟨hci', _, hcfF, hw, _⟩ := hfind_isSome_eq his
    rw [hcfF] at hf; obtain rfl := Option.some.inj hf; exact hw
  · unfold FinalHEnv.findProj? Env.findProj?
    rw [hpt_eq his, ← hag.1 (projTableName T)]
    cases h0 : ctx.indexedFind? limit (projTableName T) with
    | none => rfl
    | some hci =>
      cases hci with
      | projInfo tbl =>
        dsimp only [Option.map_some, HConstInfo.toConstInfo]
        rw [HProjTable.entry?_toProjEntry]
        unfold ProjTable.entry
        have hbodEq : tbl.toProjTable.bodies = tbl.bodies.map HExpr.toExpr := hProjTable_toProjTable_bodies_eq tbl
        change _ = if i < tbl.numFields then _ else none
        rw [hbodEq]
        by_cases hlt : i < tbl.numFields
        · simp only [hlt, ↓reduceIte]; congr 1
          have hbody : (tbl.bodies.getD i HExpr.dummy).toExpr = (tbl.bodies.map HExpr.toExpr).getD i default := by
            by_cases hib : i < tbl.bodies.size
            · have hib' : i < (tbl.bodies.map HExpr.toExpr).size := by rw [Array.size_map]; exact hib
              rw [array_getD_eq_getElem tbl.bodies hib, array_getD_eq_getElem (tbl.bodies.map HExpr.toExpr) hib']
              simp only [Array.getElem_map]
            · have hge : tbl.bodies.size ≤ i := Nat.le_of_not_lt hib
              rw [array_getD_of_ge tbl.bodies hge,
                  array_getD_of_ge (tbl.bodies.map HExpr.toExpr) (by rw [Array.size_map]; exact hge)]
              rfl
          cases tbl; simp only [HProjTable.toProjTable, ProjEntry.mk.injEq, true_and, and_true]; exact hbody
        · simp only [hlt, ↓reduceIte]
      | _ => rfl
  · unfold FinalHEnv.findProj? at hfp
    rw [hpt_eq his] at hfp
    cases h0 : ctx.indexedFind? limit (projTableName T) with
    | none => rw [h0] at hfp; exact nomatch hfp
    | some hci =>
      rw [h0] at hfp
      have hcf : ctx.find? (projTableName T) = some hci := by
        unfold FinalHEnv.indexedFind? at h0; rw [FinalHEnv.find?_eq]
        cases hfs : ctx.findSlot? (projTableName T) with
        | none => rw [hfs] at h0; exact nomatch h0
        | some q => rw [hfs] at h0; dsimp only at h0; split at h0; · obtain rfl := Option.some.inj h0; rfl
                    · exact nomatch h0
      have hw := hag.2 (projTableName T) hci hcf
      cases hci with
      | projInfo tbl =>
        dsimp only at hfp; unfold HProjTable.entry? at hfp
        split at hfp
        · next hi =>
          cases hfp
          by_cases hib : i < tbl.bodies.size
          · exact hw i
          · rw [array_getD_of_ge tbl.bodies (Nat.le_of_not_lt hib)]; exact .dummy
        · exact nomatch hfp
      | _ => exact nomatch hfp
  · rw [hpf_eq j his]; exact hag.1 (projFnName T j)

/-- Helper: single-key fresh `insertSlot` + `refreshCaps` preserves `FinalHEnvShapeInv`, bounds, and `FinalHEnvPrefix`. -/
private theorem insertSlot_refresh_prefix {ctx : FinalHEnv .anon} {limit : Nat}
    {hci : HConstInfo .anon}
    (hinv : FinalHEnvShapeInv ctx)
    (hbd : ∀ k p, ctx.findSlot? k = some p → p.1.toNat ≤ limit)
    (hlen : ctx.table.len.toNat ≤ limit)
    (hlim : limit < 1073741823)
    (hfresh : (ctx.indexedFind? limit hci.name).isNone = true)
    (hproj : keyIsProjFnShapeFO hci.name = false) :
    let limit' := limit + 1
    let ctx' := (ctx.insertSlot (UInt32.ofNat limit') hci).refreshCaps limit'
    FinalHEnvShapeInv ctx' ∧
    (∀ k p, ctx'.findSlot? k = some p → p.1.toNat ≤ limit') ∧
    ctx'.table.len.toNat ≤ limit' ∧
    FinalHEnvPrefix ctx limit ctx' := by
  have hnone : ctx.findSlot? hci.name = none := by
    unfold FinalHEnv.indexedFind? at hfresh
    cases hs : ctx.findSlot? hci.name with
    | none => rfl
    | some p =>
      have hb := hbd hci.name p hs
      rw [hs] at hfresh; dsimp only at hfresh
      rw [Nat.ble_eq_true_of_le hb] at hfresh; exact nomatch hfresh
  have hsFresh : ∀ k p, ctx.findSlot? k = some p → p.1.toNat ≠ limit + 1 :=
    fun k p hp => by have := hbd k p hp; omega
  obtain ⟨hinv2, hnat2, hlen2, hfindSelf, hfindOther⟩ :=
    FinalHEnv.insertSlot_shape_spec hinv (by omega) (slot := limit + 1) (by omega) (by omega) hsFresh hci
  have hslot_val : (UInt32.ofNat (limit + 1)).toNat = limit + 1 :=
    u32_toNat_ofNat_of_lt (by omega)
  have hrf_fs := FinalHEnv.refreshCaps_findSlot? (ctx.insertSlot (UInt32.ofNat (limit + 1)) hci) (limit + 1)
  refine ⟨FinalHEnv.refreshCaps_shape_inv hinv2 (limit + 1), ?_, ?_, ?_⟩
  · intro k p hp
    rw [hrf_fs] at hp
    by_cases hk : k = hci.name
    · subst hk; rw [hfindSelf] at hp; obtain rfl := Option.some.inj hp; rw [hslot_val]; exact Nat.le_refl _
    · rw [hfindOther k hk] at hp; exact Nat.le_trans (hbd k p hp) (Nat.le_succ _)
  · rw [FinalHEnv.refreshCaps_table]; omega
  · refine ⟨?_, ?_, by rw [FinalHEnv.refreshCaps_natOps]; exact hnat2, ?_⟩
    · intro k p hp
      rw [hrf_fs]
      by_cases hk : k = hci.name
      · subst hk; rw [hnone] at hp; exact nomatch hp
      · rw [hfindOther k hk]; exact hp
    · intro k p hn hp
      rw [hrf_fs] at hp
      by_cases hk : k = hci.name
      · subst hk; rw [hfindSelf] at hp; cases hp; rw [hslot_val]; omega
      · rw [hfindOther k hk] at hp; rw [hn] at hp; exact nomatch hp
    · intro T _
      refine ⟨fun p hp => ?_, fun i p hp => ?_⟩
      · rw [hrf_fs] at hp
        by_cases hk : projTableName T = hci.name
        · have : keyIsProjFnShapeFO hci.name = true := by rw [← hk]; rfl
          rw [hproj] at this; exact nomatch this
        · rw [hfindOther _ hk] at hp; exact hbd _ p hp
      · rw [hrf_fs] at hp
        by_cases hk : projFnName T i = hci.name
        · have : keyIsProjFnShapeFO hci.name = true := by rw [← hk]; rfl
          rw [hproj] at this; exact nomatch this
        · rw [hfindOther _ hk] at hp; exact hbd _ p hp

/-! ## Section 7b: Phase-A prefix monotonicity, replay into `EnvModelT`, and headline theorems -/

private theorem checkConstantValCached_name_props {md : Mode} {fuel : Nat} {pre : Bool}
    {ctx : FinalHEnv md} {limit : Nat} {cv : ConstantVal md}
    {cache : CheckCache md} {lc : LiftCache md} {uc : UnliftCache md} {res : CheckValRes md}
    (h : checkConstantValCached fuel pre ctx limit cv cache lc uc = .ok res) :
    res.cv.name = cv.name ∧
    (ctx.indexedFind? limit cv.name).isNone = true ∧
    keyIsProjFnShapeFO cv.name = false := by
  unfold checkConstantValCached at h
  by_cases h1 : (ctx.indexedFind? limit cv.name).isSome = true
  · rw [ite_eq_left h1] at h; exact nomatch h
  rw [ite_eq_right h1] at h
  by_cases h2 : keyListContainsFO reservedBasisNames cv.name = true
  · rw [ite_eq_left h2] at h; exact nomatch h
  rw [ite_eq_right h2] at h
  by_cases h3 : keyIsProjFnShapeFO cv.name = true
  · rw [ite_eq_left h3] at h; exact nomatch h
  rw [ite_eq_right h3] at h
  by_cases h4 : (!natListNodupFO cv.levelParams) = true
  · rw [ite_eq_left h4] at h; exact nomatch h
  rw [ite_eq_right h4] at h; dsimp only at h
  by_cases h5 : (!HExpr.looseBVarsBounded 0 (hLiftExprIC cv.type lc cache).1) = true
  · rw [ite_eq_left h5] at h; exact nomatch h
  rw [ite_eq_right h5] at h
  by_cases h6 : HExpr.hasFvar (hLiftExprIC cv.type lc cache).1 = true
  · rw [ite_eq_left h6] at h; exact nomatch h
  rw [ite_eq_right h6] at h
  by_cases h7 : (!(hConstsResolveAtC ctx limit (hLiftExprIC cv.type lc cache).1 (hLiftExprIC cv.type lc cache).2.2).1) = true
  · rw [ite_eq_left h7] at h; exact nomatch h
  rw [ite_eq_right h7] at h
  cases hann : annotateCached fuel ctx pre 0 (hLiftExprIC cv.type lc cache).1 (hConstsResolveAtC ctx limit (hLiftExprIC cv.type lc cache).1 (hLiftExprIC cv.type lc cache).2.2).cache with
  | err => rw [hann] at h; exact nomatch h
  | ok type' c1 =>
    rw [hann] at h; dsimp only at h
    by_cases h8 : (!(hAllLevelParamsDefined cv.levelParams type' && Bool.casesOn (motive := fun _ => Bool) pre (hAllLevelParamsDefined cv.levelParams (hLiftExprIC cv.type lc cache).1) true)) = true
    · rw [ite_eq_left h8] at h; exact nomatch h
    rw [ite_eq_right h8] at h
    cases hinf : inferCached fuel ctx 0 type' c1 with
    | err => rw [hinf] at h; exact nomatch h
    | ok stype c2 =>
      rw [hinf] at h; dsimp only at h
      cases hso : ensureSortCached fuel ctx 0 stype c2 with
      | err => rw [hso] at h; exact nomatch h
      | ok _ c3 =>
        rw [hso] at h; obtain rfl := SilentM.ok.inj h
        exact ⟨rfl, by cases h0 : ctx.indexedFind? limit cv.name with | none => rfl | some _ => rw [h0] at h1; exact absurd rfl h1,
          by cases h0 : keyIsProjFnShapeFO cv.name with | false => rfl | true => exact absurd h0 h3⟩

private theorem hLiftConstInfoMemo_name {md : Mode} (ci : ConstantInfo md) (lc : LiftCache md) :
    (hLiftConstInfoMemo ci lc).1.name = ci.name := by
  cases ci with
  | axiomInfo cv => unfold hLiftConstInfoMemo; dsimp only; rfl
  | defnInfo cv v h => unfold hLiftConstInfoMemo; dsimp only; rfl
  | thmInfo cv v => unfold hLiftConstInfoMemo; dsimp only; rfl
  | indInfo cv c => unfold hLiftConstInfoMemo; dsimp only; rfl
  | ctorInfo cv nP nF => unfold hLiftConstInfoMemo; dsimp only; rfl
  | recInfo cv mI rP rs => unfold hLiftConstInfoMemo; dsimp only; rfl
  | projInfo t => unfold hLiftConstInfoMemo; dsimp only; rfl

private theorem seqInstallList_prefix {cs : List (ConstantInfo .anon)}
    {ctx : FinalHEnv .anon} {limit : Nat} {env : Env .anon} {indTrie : FinalTrie .anon}
    {lc : LiftCache .anon}
    {ctx' : FinalHEnv .anon} {limit' : Nat} {env' : Env .anon} {indTrie' : FinalTrie .anon}
    {lc' : LiftCache .anon}
    (hinv : FinalHEnvShapeInv ctx)
    (hbd : ∀ k p, ctx.findSlot? k = some p → p.1.toNat ≤ limit)
    (hlen : ctx.table.len.toNat ≤ limit)
    (hnoProj : ∀ ci ∈ cs, keyIsProjFnShapeFO ci.name = false)
    (h : seqInstallList ctx limit env indTrie lc cs = .ok (ctx', limit', env', indTrie', lc')) :
    FinalHEnvShapeInv ctx' ∧ limit ≤ limit' ∧
    (∀ k p, ctx'.findSlot? k = some p → p.1.toNat ≤ limit') ∧
    ctx'.table.len.toNat ≤ limit' ∧
    FinalHEnvPrefix ctx limit ctx' := by
  induction cs generalizing ctx limit env indTrie lc with
  | nil =>
    unfold seqInstallList at h
    cases h
    exact ⟨FinalHEnv.refreshCaps_shape_inv hinv limit', Nat.le_refl _,
      fun k p hp => hbd k p (by rwa [FinalHEnv.refreshCaps_findSlot?] at hp),
      by rw [FinalHEnv.refreshCaps_table]; exact hlen,
      (FinalHEnvPrefix.refl hbd).refresh_right⟩
  | cons ci rest ih =>
    unfold seqInstallList at h
    by_cases hlim : Nat.ble 1073741823 limit = true
    · rw [ite_eq_left hlim] at h; exact nomatch h
    rw [ite_eq_right hlim] at h
    by_cases hdup : (ctx.indexedFind? limit ci.name).isSome = true
    · rw [ite_eq_left hdup] at h; exact nomatch h
    rw [ite_eq_right hdup] at h
    have hlt : limit < 1073741823 := by
      have : ¬ (1073741823 ≤ limit) := fun h1 => hlim (Nat.ble_eq_true_of_le h1)
      omega
    have hfresh : (ctx.indexedFind? limit ci.name).isNone = true := by
      cases h0 : ctx.indexedFind? limit ci.name with
      | none => rfl
      | some _ => rw [h0] at hdup; exact absurd rfl hdup
    have hnone : ctx.findSlot? ci.name = none := by
      unfold FinalHEnv.indexedFind? at hfresh
      cases hs : ctx.findSlot? ci.name with
      | none => rfl
      | some p =>
        rw [hs] at hfresh; dsimp only at hfresh
        rw [Nat.ble_eq_true_of_le (hbd ci.name p hs)] at hfresh; exact nomatch hfresh
    have hproj : keyIsProjFnShapeFO ci.name = false := hnoProj ci List.mem_cons_self
    let hci := (hLiftConstInfoMemo ci lc).1
    have hname : hci.name = ci.name := hLiftConstInfoMemo_name ci lc
    have hsFresh : ∀ k p, ctx.findSlot? k = some p → p.1.toNat ≠ limit + 1 :=
      fun k p hp => by have := hbd k p hp; omega
    obtain ⟨hinv1, hnat1, hlen1, hself1, hother1⟩ :=
      FinalHEnv.insertSlot_shape_spec hinv (by omega) (slot := limit + 1) (by omega) (by omega) hsFresh hci
    have hslot_val : (UInt32.ofNat (limit + 1)).toNat = limit + 1 :=
      u32_toNat_ofNat_of_lt (by omega)
    have hbd1 : ∀ k p, (ctx.insertSlot (UInt32.ofNat (limit + 1)) hci).findSlot? k = some p →
        p.1.toNat ≤ limit + 1 := by
      intro k p hp
      by_cases hk : k = hci.name
      · subst hk; rw [hself1] at hp; obtain rfl := Option.some.inj hp; rw [hslot_val]; exact Nat.le_refl _
      · rw [hother1 k hk] at hp; exact Nat.le_trans (hbd k p hp) (Nat.le_succ _)
    have hp1 : FinalHEnvPrefix ctx limit (ctx.insertSlot (UInt32.ofNat (limit + 1)) hci) := by
      refine ⟨fun k p hp => ?_, fun k p hn hp => ?_, hnat1, fun T _ => ⟨fun p hp => ?_, fun i p hp => ?_⟩⟩
      · by_cases hk : k = hci.name
        · subst hk; rw [hname] at hp; rw [hnone] at hp; exact nomatch hp
        · rw [hother1 k hk]; exact hp
      · by_cases hk : k = hci.name
        · subst hk; rw [hself1] at hp; obtain rfl := Option.some.inj hp; rw [hslot_val]; omega
        · rw [hother1 k hk] at hp; rw [hn] at hp; exact nomatch hp
      · by_cases hk : projTableName T = hci.name
        · rw [hname] at hk; have : keyIsProjFnShapeFO ci.name = true := by rw [← hk]; rfl
          rw [hproj] at this; exact nomatch this
        · rw [hother1 _ hk] at hp; exact hbd _ p hp
      · by_cases hk : projFnName T i = hci.name
        · rw [hname] at hk; have : keyIsProjFnShapeFO ci.name = true := by rw [← hk]; rfl
          rw [hproj] at this; exact nomatch this
        · rw [hother1 _ hk] at hp; exact hbd _ p hp
    obtain ⟨hinv', hle', hbd', hlen', hp'⟩ := ih hinv1 hbd1 (by omega)
      (fun x hx => hnoProj x (List.mem_cons_of_mem _ hx)) h
    exact ⟨hinv', Nat.le_trans (Nat.le_succ _) hle', hbd', hlen',
      FinalHEnvPrefix.trans hbd (Nat.le_succ _) hp1 hp'⟩

private theorem seqInstallBasis_prefix {st st' : CachedCheckState .anon} {kind : BasisKind}
    (hinv : FinalHEnvShapeInv st.ctx)
    (hbd : ∀ k p, st.ctx.findSlot? k = some p → p.1.toNat ≤ st.limit)
    (hlen : st.ctx.table.len.toNat ≤ st.limit)
    (h : seqInstallBasis st kind = .ok st') :
    FinalHEnvShapeInv st'.ctx ∧ st.limit ≤ st'.limit ∧
    (∀ k p, st'.ctx.findSlot? k = some p → p.1.toNat ≤ st'.limit) ∧
    st'.ctx.table.len.toNat ≤ st'.limit ∧
    FinalHEnvPrefix st.ctx st.limit st'.ctx := by
  rcases st with ⟨ctx, limit, env, indTrie, cache, lc, uc, arena⟩
  unfold seqInstallBasis at h; dsimp only at h
  split at h; · exact nomatch h
  cases hs : seqInstallList ctx limit env indTrie lc kind.declsA with
  | error _ => rw [hs] at h; exact nomatch h
  | ok r =>
    rw [hs] at h; rcases r with ⟨ctx', limit', env', indTrie', lc'⟩
    obtain rfl := SilentM.ok.inj h
    have hnoProj : ∀ ci ∈ kind.declsA (md := .anon), keyIsProjFnShapeFO ci.name = false := by
      intro ci hci
      rw [keyIsProjFnShapeFO_eq]
      have h1 := List.all_eq_true.mp (basisDeclsA_not_projFnShape (md := .anon) kind) ci hci
      cases h0 : ci.name.isProjFnShape with
      | false => rfl
      | true => rw [h0] at h1; exact nomatch h1
    exact seqInstallList_prefix hinv hbd hlen hnoProj hs

private theorem seqInstallList_prefix_of_noBackAux_go {cs : List (ConstantInfo .anon)}
    {ctx₀ ctx : FinalHEnv .anon} {limit₀ limit : Nat} {env : Env .anon} {indTrie : FinalTrie .anon}
    {lc : LiftCache .anon}
    {ctx' : FinalHEnv .anon} {limit' : Nat} {env' : Env .anon} {indTrie' : FinalTrie .anon}
    {lc' : LiftCache .anon}
    (hinv : FinalHEnvShapeInv ctx)
    (_hbd₀ : ∀ k p, ctx₀.findSlot? k = some p → p.1.toNat ≤ limit₀)
    (hbd : ∀ k p, ctx.findSlot? k = some p → p.1.toNat ≤ limit)
    (hlen : ctx.table.len.toNat ≤ limit)
    (hle₀ : limit₀ ≤ limit)
    (hp₀ : FinalHEnvPrefix ctx₀ limit₀ ctx)
    (hnb : ∀ ci ∈ cs, hAddedNoBackAuxOne ctx₀ limit₀ ci = true)
    (h : seqInstallList ctx limit env indTrie lc cs = .ok (ctx', limit', env', indTrie', lc')) :
    FinalHEnvShapeInv ctx' ∧ limit ≤ limit' ∧
    (∀ k p, ctx'.findSlot? k = some p → p.1.toNat ≤ limit') ∧
    ctx'.table.len.toNat ≤ limit' ∧
    FinalHEnvPrefix ctx₀ limit₀ ctx' := by
  induction cs generalizing ctx limit env indTrie lc with
  | nil =>
    unfold seqInstallList at h
    cases h
    exact ⟨FinalHEnv.refreshCaps_shape_inv hinv limit', Nat.le_refl _,
      fun k p hp => hbd k p (by rwa [FinalHEnv.refreshCaps_findSlot?] at hp),
      by rw [FinalHEnv.refreshCaps_table]; exact hlen,
      hp₀.refresh_right⟩
  | cons ci rest ih =>
    unfold seqInstallList at h
    by_cases hlim : Nat.ble 1073741823 limit = true
    · rw [ite_eq_left hlim] at h; exact nomatch h
    rw [ite_eq_right hlim] at h
    by_cases hdup : (ctx.indexedFind? limit ci.name).isSome = true
    · rw [ite_eq_left hdup] at h; exact nomatch h
    rw [ite_eq_right hdup] at h
    have hlt : limit < 1073741823 := by
      have : ¬ (1073741823 ≤ limit) := fun h1 => hlim (Nat.ble_eq_true_of_le h1)
      omega
    have hfresh : (ctx.indexedFind? limit ci.name).isNone = true := by
      cases h0 : ctx.indexedFind? limit ci.name with
      | none => rfl
      | some _ => rw [h0] at hdup; exact absurd rfl hdup
    have hnone : ctx.findSlot? ci.name = none := by
      unfold FinalHEnv.indexedFind? at hfresh
      cases hs : ctx.findSlot? ci.name with
      | none => rfl
      | some p =>
        rw [hs] at hfresh; dsimp only at hfresh
        rw [Nat.ble_eq_true_of_le (hbd ci.name p hs)] at hfresh; exact nomatch hfresh
    let hci := (hLiftConstInfoMemo ci lc).1
    have hname : hci.name = ci.name := hLiftConstInfoMemo_name ci lc
    have hsFresh : ∀ k p, ctx.findSlot? k = some p → p.1.toNat ≠ limit + 1 :=
      fun k p hp => by have := hbd k p hp; omega
    obtain ⟨hinv1, hnat1, hlen1, hself1, hother1⟩ :=
      FinalHEnv.insertSlot_shape_spec hinv (by omega) (slot := limit + 1) (by omega) (by omega) hsFresh hci
    have hslot_val : (UInt32.ofNat (limit + 1)).toNat = limit + 1 :=
      u32_toNat_ofNat_of_lt (by omega)
    have hbd1 : ∀ k p, (ctx.insertSlot (UInt32.ofNat (limit + 1)) hci).findSlot? k = some p →
        p.1.toNat ≤ limit + 1 := by
      intro k p hp
      by_cases hk : k = hci.name
      · subst hk; rw [hself1] at hp; obtain rfl := Option.some.inj hp; rw [hslot_val]; exact Nat.le_refl _
      · rw [hother1 k hk] at hp; exact Nat.le_trans (hbd k p hp) (Nat.le_succ _)
    have hnb_ci := hnb ci List.mem_cons_self
    have hidx0 : ∀ K, (ctx.insertSlot (UInt32.ofNat (limit + 1)) hci).indexedFind? limit₀ K =
        ctx₀.indexedFind? limit₀ K := by
      intro K; unfold FinalHEnv.indexedFind?
      by_cases hK : K = hci.name
      · subst hK; rw [hself1]; dsimp only; rw [hslot_val]
        have hgt : ¬ (limit + 1 ≤ limit₀) := by omega
        have hbf : (limit + 1).ble limit₀ = false := by
          cases hb : (limit + 1).ble limit₀ with
          | false => rfl
          | true => exact absurd (Nat.le_of_ble_eq_true hb) hgt
        rw [hbf]
        cases h0 : ctx₀.findSlot? hci.name with
        | none => rfl
        | some q =>
          have := hp₀.findSlot_eq _ _ h0
          rw [hname] at this; rw [hnone] at this; exact nomatch this
      · rw [hother1 K hK]
        cases h0 : ctx₀.findSlot? K with
        | none =>
          cases h1 : ctx.findSlot? K with
          | none => rfl
          | some q =>
            have hgt := hp₀.findSlot_new_gt K q h0 h1
            have hbf : q.1.toNat.ble limit₀ = false := by
              cases hb : q.1.toNat.ble limit₀ with
              | false => rfl
              | true => have := Nat.le_of_ble_eq_true hb; omega
            simp [hbf]
        | some q =>
          rw [hp₀.findSlot_eq K q h0]
    have hp1 : FinalHEnvPrefix ctx₀ limit₀ (ctx.insertSlot (UInt32.ofNat (limit + 1)) hci) := by
      refine ⟨fun k p hp => ?_, fun k p hn hp => ?_, hnat1.trans hp₀.natOps_eq,
        fun T hT => ⟨fun p hp => ?_, fun i p hp => ?_⟩⟩
      · have hcp := hp₀.findSlot_eq k p hp
        by_cases hk : k = hci.name
        · subst hk; rw [hname] at hcp; rw [hnone] at hcp; exact nomatch hcp
        · rw [hother1 k hk]; exact hcp
      · by_cases hk : k = hci.name
        · subst hk; rw [hself1] at hp; obtain rfl := Option.some.inj hp; rw [hslot_val]; omega
        · rw [hother1 k hk] at hp; exact hp₀.findSlot_new_gt k p hn hp
      · by_cases hk : projTableName T = hci.name
        · rw [hname] at hk
          cases ci with
          | projInfo tbl =>
            dsimp only [hAddedNoBackAuxOne] at hnb_ci
            have hTeq : tbl.structName = T := projTableName_inj hk.symm
            rw [hTeq] at hnb_ci
            rw [hidx0 T] at hT
            cases h0 : ctx₀.indexedFind? limit₀ T with
            | none => rw [h0] at hT; exact nomatch hT
            | some _ => rw [h0] at hnb_ci; exact nomatch hnb_ci
          | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ =>
            dsimp only [hAddedNoBackAuxOne] at hnb_ci
            have hpf : keyIsProjFnShapeFO (projTableName T) = true := rfl
            rw [hk] at hpf; rw [hpf] at hnb_ci; exact nomatch hnb_ci
        · rw [hother1 _ hk] at hp
          exact (hp₀.noLateAux T (by
            have hctxT : ctx.indexedFind? limit₀ T = ctx₀.indexedFind? limit₀ T := by
              unfold FinalHEnv.indexedFind?
              cases h0 : ctx₀.findSlot? T with
              | none =>
                cases h1 : ctx.findSlot? T with
                | none => rfl
                | some q =>
                  have hgt := hp₀.findSlot_new_gt T q h0 h1
                  have hbf : q.1.toNat.ble limit₀ = false := by
                    cases hb : q.1.toNat.ble limit₀ with
                    | false => rfl
                    | true => have := Nat.le_of_ble_eq_true hb; omega
                  simp [hbf]
              | some q => rw [hp₀.findSlot_eq T q h0]
            rw [hctxT]; rwa [hidx0 T] at hT)).1 p hp
      · by_cases hk : projFnName T i = hci.name
        · rw [hname] at hk
          cases ci with
          | projInfo _ => exact nomatch hk
          | axiomInfo _ | defnInfo _ _ _ | thmInfo _ _ | indInfo _ _ | ctorInfo _ _ _ | recInfo _ _ _ _ =>
            dsimp only [hAddedNoBackAuxOne] at hnb_ci
            have hpf : keyIsProjFnShapeFO (projFnName T i) = true := rfl
            rw [hk] at hpf; rw [hpf] at hnb_ci; exact nomatch hnb_ci
        · rw [hother1 _ hk] at hp
          exact (hp₀.noLateAux T (by
            have hctxT : ctx.indexedFind? limit₀ T = ctx₀.indexedFind? limit₀ T := by
              unfold FinalHEnv.indexedFind?
              cases h0 : ctx₀.findSlot? T with
              | none =>
                cases h1 : ctx.findSlot? T with
                | none => rfl
                | some q =>
                  have hgt := hp₀.findSlot_new_gt T q h0 h1
                  have hbf : q.1.toNat.ble limit₀ = false := by
                    cases hb : q.1.toNat.ble limit₀ with
                    | false => rfl
                    | true => have := Nat.le_of_ble_eq_true hb; omega
                  simp [hbf]
              | some q => rw [hp₀.findSlot_eq T q h0]
            rw [hctxT]; rwa [hidx0 T] at hT)).2 i p hp
    obtain ⟨hinv', hle', hbd', hlen', hp'⟩ :=
      ih hinv1 hbd1 (by omega) (by omega) hp1 (fun x hx => hnb x (List.mem_cons_of_mem _ hx)) h
    exact ⟨hinv', Nat.le_trans (Nat.le_succ _) hle', hbd', hlen', hp'⟩

private theorem seqInstallList_prefix_of_noBackAux {cs : List (ConstantInfo .anon)}
    {ctx : FinalHEnv .anon} {limit : Nat} {env : Env .anon} {indTrie : FinalTrie .anon}
    {lc : LiftCache .anon}
    {ctx' : FinalHEnv .anon} {limit' : Nat} {env' : Env .anon} {indTrie' : FinalTrie .anon}
    {lc' : LiftCache .anon}
    (hinv : FinalHEnvShapeInv ctx)
    (hbd : ∀ k p, ctx.findSlot? k = some p → p.1.toNat ≤ limit)
    (hlen : ctx.table.len.toNat ≤ limit)
    (hnb : ∀ ci ∈ cs, hAddedNoBackAuxOne ctx limit ci = true)
    (h : seqInstallList ctx limit env indTrie lc cs = .ok (ctx', limit', env', indTrie', lc')) :
    FinalHEnvShapeInv ctx' ∧ limit ≤ limit' ∧
    (∀ k p, ctx'.findSlot? k = some p → p.1.toNat ≤ limit') ∧
    ctx'.table.len.toNat ≤ limit' ∧
    FinalHEnvPrefix ctx limit ctx' :=
  seqInstallList_prefix_of_noBackAux_go hinv hbd hbd hlen (Nat.le_refl _)
    (FinalHEnvPrefix.refl hbd) hnb h

private theorem phaseAStep_sync_prefix {ev : Evidences .anon} {d : Declaration .anon}
    {ctx : FinalHEnv .anon} {limit : Nat} {env : Env .anon} {indTrie : FinalTrie .anon}
    {cache : CheckCache .anon} {lc : LiftCache .anon} {uc : UnliftCache .anon}
    {arena : DualArena .anon}
    {st' : CachedCheckState .anon}
    (hinv : FinalHEnvShapeInv ctx)
    (hbd : ∀ k q, ctx.findSlot? k = some q → q.1.toNat ≤ limit)
    (hlen : ctx.table.len.toNat ≤ limit)
    (h : checkDeclNativeSeq cfPhaseAFuel false ev ⟨ctx, limit, env, indTrie, cache, lc, uc, arena⟩ d = .ok st') :
    FinalHEnvShapeInv st'.ctx ∧ limit ≤ st'.limit ∧
    (∀ k q, st'.ctx.findSlot? k = some q → q.1.toNat ≤ st'.limit) ∧
    st'.ctx.table.len.toNat ≤ st'.limit ∧
    FinalHEnvPrefix ctx limit st'.ctx := by
  have hrefl : st'.ctx = ctx ∧ st'.limit = limit →
      FinalHEnvShapeInv st'.ctx ∧ limit ≤ st'.limit ∧
      (∀ k q, st'.ctx.findSlot? k = some q → q.1.toNat ≤ st'.limit) ∧
      st'.ctx.table.len.toNat ≤ st'.limit ∧
      FinalHEnvPrefix ctx limit st'.ctx := by
    rintro ⟨hc, hl⟩; rw [hc, hl]
    exact ⟨hinv, Nat.le_refl _, hbd, hlen, FinalHEnvPrefix.refl hbd⟩
  unfold checkDeclNativeSeq at h
  by_cases hlim : Nat.ble 1073741823 limit = true
  · rw [ite_eq_left hlim] at h; exact nomatch h
  rw [ite_eq_right hlim] at h
  have hlt : limit < 1073741823 := by
    have : ¬ (1073741823 ≤ limit) := fun h1 => hlim (Nat.ble_eq_true_of_le h1)
    omega
  by_cases hanc : (!declAnchorOkFO d) = true
  · rw [ite_eq_left hanc] at h; exact nomatch h
  rw [ite_eq_right hanc] at h
  cases d with
  | defnDecl cv value hint =>
    dsimp only at h
    by_cases hct : keyIsCompilerTrustFO cv.name = true
    · rw [ite_eq_left hct] at h; exact nomatch h
    rw [ite_eq_right hct] at h
    cases hcv : checkConstantValCached cfPhaseAFuel false ctx limit cv cache.bumpIntern lc uc with
    | error _ => rw [hcv] at h; exact nomatch h
    | ok rcv =>
      rcases rcv with ⟨cv', tyH', c1, lc1, uc1⟩
      rw [hcv] at h; dsimp only at h
      obtain ⟨hnm, hfr, hproj⟩ := checkConstantValCached_name_props hcv
      by_cases hlb : (!HExpr.looseBVarsBounded 0 (hLiftExprIC value lc1 c1).1) = true
      · rw [ite_eq_left hlb] at h; exact nomatch h
      rw [ite_eq_right hlb] at h
      by_cases hfv : HExpr.hasFvar (hLiftExprIC value lc1 c1).1 = true
      · rw [ite_eq_left hfv] at h; exact nomatch h
      rw [ite_eq_right hfv] at h
      by_cases hres : (!(hConstsResolveAtC ctx limit (hLiftExprIC value lc1 c1).1 (hLiftExprIC value lc1 c1).2.2).1) = true
      · rw [ite_eq_left hres] at h; exact nomatch h
      rw [ite_eq_right hres] at h
      cases hann : annotateCached cfPhaseAFuel ctx false 0 (hLiftExprIC value lc1 c1).1 (hConstsResolveAtC ctx limit (hLiftExprIC value lc1 c1).1 (hLiftExprIC value lc1 c1).2.2).cache with
      | err => rw [hann] at h; exact nomatch h
      | ok jvH c2 =>
        rw [hann] at h; dsimp only at h
        by_cases hlp : (!(hAllLevelParamsDefined cv'.levelParams jvH &&
            hAllLevelParamsDefined cv'.levelParams (hLiftExprIC value lc1 c1).1)) = true
        · rw [ite_eq_left hlp] at h; exact nomatch h
        rw [ite_eq_right hlp] at h
        cases hinf : inferCached cfPhaseAFuel ctx 0 jvH c2 with
        | err => rw [hinf] at h; exact nomatch h
        | ok vtype c3 =>
          rw [hinf] at h; dsimp only at h
          cases hde : isDefEqCached cfPhaseAFuel ctx 0 vtype tyH' c3 with
          | err => rw [hde] at h; exact nomatch h
          | ok b c4 =>
            rw [hde] at h; cases b with
            | false => exact nomatch h
            | true =>
              dsimp only at h
              have hfin : ∀ (c5 : CheckCache .anon),
                  let jv := (hUnliftIfChanged value (hLiftExprIC value lc1 c1).1 jvH uc1).1
                  let ci : ConstantInfo .anon := .defnInfo cv' jv hint
                  let hci : HConstInfo .anon := .defnInfo ⟨cv'.name, cv'.levelParams, tyH'⟩ jvH hint
                  let ctx2 := (ctx.insertSlot (UInt32.ofNat (limit + 1)) hci).refreshCaps (limit + 1)
                  st' = ⟨ctx2, limit + 1, ⟨ci :: env.consts⟩, indTrie.overlay ci, c5, (hLiftExprIC value lc1 c1).2.1, (hUnliftIfChanged value (hLiftExprIC value lc1 c1).1 jvH uc1).2, arena.resetLocal.cycleDeclScratch tyH'⟩ →
                  FinalHEnvShapeInv st'.ctx ∧ limit ≤ st'.limit ∧
                  (∀ k q, st'.ctx.findSlot? k = some q → q.1.toNat ≤ st'.limit) ∧
                  st'.ctx.table.len.toNat ≤ st'.limit ∧
                  FinalHEnvPrefix ctx limit st'.ctx := by
                intro c5 _ _ _ _ heq; subst heq
                obtain ⟨hinv', hbd', hlen', hp'⟩ := insertSlot_refresh_prefix hinv hbd hlen hlt
                  (hci := .defnInfo ⟨cv'.name, cv'.levelParams, tyH'⟩ jvH hint)
                  (by show (ctx.indexedFind? limit cv'.name).isNone = true; rw [show cv'.name = cv.name from hnm]; exact hfr)
                  (by show keyIsProjFnShapeFO cv'.name = false; rw [show cv'.name = cv.name from hnm]; exact hproj)
                exact ⟨hinv', Nat.le_succ _, hbd', hlen', hp'⟩
              by_cases hfp : (!(keyListContainsFO natOpNames cv'.name || keyListContainsFO natDivModNames cv'.name)) = true
              · rw [ite_eq_left hfp] at h; exact hfin _ (SilentM.ok.inj h).symm
              rw [ite_eq_right hfp] at h
              let jv := (hUnliftIfChanged value (hLiftExprIC value lc1 c1).1 jvH uc1).1
              let ci : ConstantInfo .anon := .defnInfo cv' jv hint
              let hci : HConstInfo .anon := .defnInfo ⟨cv'.name, cv'.levelParams, tyH'⟩ jvH hint
              let ctx2 := (ctx.insertSlot (UInt32.ofNat (limit + 1)) hci).refreshCaps (limit + 1)
              by_cases hno : keyListContainsFO natOpNames cv'.name = true
              · rw [ite_eq_left hno] at h
                by_cases hev : (!evidenceDefeqOkFO ev cv'.name) = true
                · rw [ite_eq_left hev] at h; exact nomatch h
                rw [ite_eq_right hev] at h
                by_cases hg : (!(hNatOpGuard ((ctx.insertSlot (UInt32.ofNat (limit + 1)) (HConstInfo.defnInfo ⟨cv'.name, cv'.levelParams, tyH'⟩ jvH hint)).refreshCaps (limit + 1)) (limit + 1) cv'.name &&
                    hAllNatOpStoredOk ((ctx.insertSlot (UInt32.ofNat (limit + 1)) (HConstInfo.defnInfo ⟨cv'.name, cv'.levelParams, tyH'⟩ jvH hint)).refreshCaps (limit + 1)) (limit + 1) (natOpDepsFO cv'.name))) = true
                · rw [ite_eq_left hg] at h; exact nomatch h
                rw [ite_eq_right hg] at h
                by_cases heqr : (!hAllNatOpEqsResolveAt ctx limit ((substNatOpEqs cv'.name jv (natOpEquationsFO 0 cv'.name)).map fun p => (hLiftExpr p.1, hLiftExpr p.2))) = true
                · rw [ite_eq_left heqr] at h; exact nomatch h
                rw [ite_eq_right heqr] at h
                cases hc0 : certifyNatEqsCached cfPhaseAFuel ctx ((substNatOpEqs cv'.name jv (natOpEquationsFO 0 cv'.name)).map fun p => (hLiftExpr p.1, hLiftExpr p.2)) c4 with
                | err => rw [hc0] at h; exact nomatch h
                | ok okB c5 =>
                  rw [hc0] at h; cases okB with
                  | false => exact nomatch h
                  | true =>
                    dsimp only at h
                    by_cases hdm : keyListContainsFO natDivModNames cv'.name = true
                    · rw [ite_eq_left hdm] at h
                      cases hdv : checkDivModEvidenceCached cfPhaseAFuel false ev ctx
                          ((ctx.insertSlot (UInt32.ofNat (limit + 1)) (HConstInfo.defnInfo ⟨cv'.name, cv'.levelParams, tyH'⟩ jvH hint)).refreshCaps (limit + 1))
                          indTrie limit (limit + 1) cv'.name jv c5 with
                      | error _ => rw [hdv] at h; exact nomatch h
                      | ok c6 => rw [hdv] at h; exact hfin c6 (SilentM.ok.inj h).symm
                    · rw [ite_eq_right hdm] at h; exact hfin c5 (SilentM.ok.inj h).symm
              · rw [ite_eq_right hno] at h; dsimp only at h
                by_cases hdm : keyListContainsFO natDivModNames cv'.name = true
                · rw [ite_eq_left hdm] at h
                  cases hdv : checkDivModEvidenceCached cfPhaseAFuel false ev ctx
                      ((ctx.insertSlot (UInt32.ofNat (limit + 1)) (HConstInfo.defnInfo ⟨cv'.name, cv'.levelParams, tyH'⟩ jvH hint)).refreshCaps (limit + 1))
                      indTrie limit (limit + 1) cv'.name jv c4 with
                  | error _ => rw [hdv] at h; exact nomatch h
                  | ok c6 => rw [hdv] at h; exact hfin c6 (SilentM.ok.inj h).symm
                · rw [ite_eq_right hdm] at h; exact hfin c4 (SilentM.ok.inj h).symm
  | thmDecl cv value =>
    dsimp only at h
    by_cases hct : keyIsCompilerTrustFO cv.name = true
    · rw [ite_eq_left hct] at h; exact nomatch h
    rw [ite_eq_right hct] at h
    cases hcv : checkConstantValCached cfPhaseAFuel false ctx limit cv cache.bumpIntern lc uc with
    | error _ => rw [hcv] at h; exact nomatch h
    | ok rcv =>
      rcases rcv with ⟨cv', tyH', c1, lc1, uc1⟩
      rw [hcv] at h; dsimp only at h
      obtain ⟨hnm, hfr, hproj⟩ := checkConstantValCached_name_props hcv
      cases hst : inferCached cfPhaseAFuel ctx 0 tyH' c1 with
      | err => rw [hst] at h; exact nomatch h
      | ok stype c2 =>
        rw [hst] at h; dsimp only at h
        cases hso : ensureSortCached cfPhaseAFuel ctx 0 stype c2 with
        | err => rw [hso] at h; exact nomatch h
        | ok u c3 =>
          rw [hso] at h; dsimp only at h
          by_cases hz : (!Level.isAlwaysZero u) = true
          · rw [ite_eq_left hz] at h; exact nomatch h
          rw [ite_eq_right hz] at h
          by_cases hlb : (!HExpr.looseBVarsBounded 0 (hLiftExprIC value lc1 c3).1) = true
          · rw [ite_eq_left hlb] at h; exact nomatch h
          rw [ite_eq_right hlb] at h
          by_cases hfv : HExpr.hasFvar (hLiftExprIC value lc1 c3).1 = true
          · rw [ite_eq_left hfv] at h; exact nomatch h
          rw [ite_eq_right hfv] at h
          by_cases hres : (!(hConstsResolveAtC ctx limit (hLiftExprIC value lc1 c3).1 (hLiftExprIC value lc1 c3).2.2).1) = true
          · rw [ite_eq_left hres] at h; exact nomatch h
          rw [ite_eq_right hres] at h
          cases hann : annotateCached cfPhaseAFuel ctx false 0 (hLiftExprIC value lc1 c3).1 (hConstsResolveAtC ctx limit (hLiftExprIC value lc1 c3).1 (hLiftExprIC value lc1 c3).2.2).cache with
          | err => rw [hann] at h; exact nomatch h
          | ok jvH c4 =>
            rw [hann] at h; dsimp only at h
            by_cases hlp : (!(hAllLevelParamsDefined cv'.levelParams jvH &&
                hAllLevelParamsDefined cv'.levelParams (hLiftExprIC value lc1 c3).1)) = true
            · rw [ite_eq_left hlp] at h; exact nomatch h
            rw [ite_eq_right hlp] at h
            cases hinf : inferCached cfPhaseAFuel ctx 0 jvH c4 with
            | err => rw [hinf] at h; exact nomatch h
            | ok vtype c5 =>
              rw [hinf] at h; dsimp only at h
              cases hde : isDefEqCached cfPhaseAFuel ctx 0 vtype tyH' c5 with
              | err => rw [hde] at h; exact nomatch h
              | ok b c6 =>
                rw [hde] at h; cases b with
                | false => exact nomatch h
                | true =>
                  obtain rfl := SilentM.ok.inj h
                  obtain ⟨hinv', hbd', hlen', hp'⟩ := insertSlot_refresh_prefix hinv hbd hlen hlt
                    (hci := .thmInfo ⟨cv'.name, cv'.levelParams, tyH'⟩ jvH)
                    (by show (ctx.indexedFind? limit cv'.name).isNone = true; rw [show cv'.name = cv.name from hnm]; exact hfr)
                    (by show keyIsProjFnShapeFO cv'.name = false; rw [show cv'.name = cv.name from hnm]; exact hproj)
                  exact ⟨hinv', Nat.le_succ _, hbd', hlen', hp'⟩
  | opaqueDecl cv value =>
    dsimp only at h
    by_cases hct : keyIsCompilerTrustOpaqueFO cv.name = true
    · rw [ite_eq_left hct] at h
      by_cases ham : (anchorMismatch?FO cv).isNone = true
      · rw [ite_eq_left ham] at h
        by_cases hso : (ctx.indexedFind? limit cv.name).isSome = true
        · rw [ite_eq_left hso] at h; exact nomatch h
        rw [ite_eq_right hso] at h
        by_cases hlb : (!HExpr.looseBVarsBounded 0 (hOfExprMemo value lc).1) = true
        · rw [ite_eq_left hlb] at h; exact nomatch h
        rw [ite_eq_right hlb] at h
        by_cases hfv : HExpr.hasFvar (hOfExprMemo value lc).1 = true
        · rw [ite_eq_left hfv] at h; exact nomatch h
        rw [ite_eq_right hfv] at h
        by_cases hlp : (!hAllLevelParamsDefined cv.levelParams (hOfExprMemo value lc).1) = true
        · rw [ite_eq_left hlp] at h; exact nomatch h
        rw [ite_eq_right hlp] at h
        cases hcv : checkConstantValCached cfPhaseAFuel false ctx limit cv cache.bumpIntern (hOfExprMemo value lc).2 uc with
        | error _ => rw [hcv] at h; exact nomatch h
        | ok rcv => rw [hcv] at h; obtain rfl := SilentM.ok.inj h; exact hrefl ⟨rfl, rfl⟩
      · rw [ite_eq_right ham] at h; exact nomatch h
    · rw [ite_eq_right hct] at h
      by_cases hax : keyIsCompilerTrustAxiomFO cv.name = true
      · rw [ite_eq_left hax] at h; exact nomatch h
      rw [ite_eq_right hax] at h
      cases hcv : checkConstantValCached cfPhaseAFuel false ctx limit cv cache.bumpIntern lc uc with
      | error _ => rw [hcv] at h; exact nomatch h
      | ok rcv =>
        rcases rcv with ⟨cv', tyH', c1, lc1, uc1⟩
        rw [hcv] at h; dsimp only at h
        obtain ⟨hnm, hfr, hproj⟩ := checkConstantValCached_name_props hcv
        by_cases hlb : (!HExpr.looseBVarsBounded 0 (hLiftExprIC value lc1 c1).1) = true
        · rw [ite_eq_left hlb] at h; exact nomatch h
        rw [ite_eq_right hlb] at h
        by_cases hfv : HExpr.hasFvar (hLiftExprIC value lc1 c1).1 = true
        · rw [ite_eq_left hfv] at h; exact nomatch h
        rw [ite_eq_right hfv] at h
        by_cases hres : (!(hConstsResolveAtC ctx limit (hLiftExprIC value lc1 c1).1 (hLiftExprIC value lc1 c1).2.2).1) = true
        · rw [ite_eq_left hres] at h; exact nomatch h
        rw [ite_eq_right hres] at h
        cases hann : annotateCached cfPhaseAFuel ctx false 0 (hLiftExprIC value lc1 c1).1 (hConstsResolveAtC ctx limit (hLiftExprIC value lc1 c1).1 (hLiftExprIC value lc1 c1).2.2).cache with
        | err => rw [hann] at h; exact nomatch h
        | ok jvH c2 =>
          rw [hann] at h; dsimp only at h
          by_cases hlp : (!(hAllLevelParamsDefined cv'.levelParams jvH &&
              hAllLevelParamsDefined cv'.levelParams (hLiftExprIC value lc1 c1).1)) = true
          · rw [ite_eq_left hlp] at h; exact nomatch h
          rw [ite_eq_right hlp] at h
          cases hinf : inferCached cfPhaseAFuel ctx 0 jvH c2 with
          | err => rw [hinf] at h; exact nomatch h
          | ok vtype c3 =>
            rw [hinf] at h; dsimp only at h
            cases hde : isDefEqCached cfPhaseAFuel ctx 0 vtype tyH' c3 with
            | err => rw [hde] at h; exact nomatch h
            | ok b c4 =>
              rw [hde] at h; cases b with
              | false => exact nomatch h
              | true =>
                obtain rfl := SilentM.ok.inj h
                obtain ⟨hinv', hbd', hlen', hp'⟩ := insertSlot_refresh_prefix hinv hbd hlen hlt
                  (hci := .axiomInfo ⟨cv'.name, cv'.levelParams, tyH'⟩)
                  (by show (ctx.indexedFind? limit cv'.name).isNone = true; rw [show cv'.name = cv.name from hnm]; exact hfr)
                  (by show keyIsProjFnShapeFO cv'.name = false; rw [show cv'.name = cv.name from hnm]; exact hproj)
                exact ⟨hinv', Nat.le_succ _, hbd', hlen', hp'⟩
  | axiomDecl cv =>
    dsimp only at h
    by_cases hqs : keyEqArr cv.name quotSoundName = true
    · rw [ite_eq_left hqs] at h
      by_cases hcan : quotSoundAxiomCanonEqFO cv = true
      · rw [ite_eq_left hcan] at h; obtain rfl := SilentM.ok.inj h; exact hrefl ⟨rfl, rfl⟩
      · rw [ite_eq_right hcan] at h; exact nomatch h
    · rw [ite_eq_right hqs] at h
      by_cases hax : keyIsCompilerTrustAxiomFO cv.name = true
      · rw [ite_eq_left hax] at h
        by_cases ham : (anchorMismatch?FO cv).isNone = true
        · rw [ite_eq_left ham] at h
          by_cases hso : (ctx.indexedFind? limit cv.name).isSome = true
          · rw [ite_eq_left hso] at h; exact nomatch h
          rw [ite_eq_right hso] at h
          by_cases htc : keyIsTrustCompilerFO cv.name = true
          · rw [ite_eq_left htc] at h
            cases hcv : checkConstantValCached cfPhaseAFuel false ctx limit cv cache.bumpIntern lc uc with
            | error _ => rw [hcv] at h; exact nomatch h
            | ok rcv => rw [hcv] at h; obtain rfl := SilentM.ok.inj h; exact hrefl ⟨rfl, rfl⟩
          · rw [ite_eq_right htc] at h
            by_cases hnd : (!natListNodupFO cv.levelParams) = true
            · rw [ite_eq_left hnd] at h; exact nomatch h
            rw [ite_eq_right hnd] at h
            by_cases hlb : (!HExpr.looseBVarsBounded 0 (hOfExprMemo cv.type lc).1) = true
            · rw [ite_eq_left hlb] at h; exact nomatch h
            rw [ite_eq_right hlb] at h
            by_cases hfv : HExpr.hasFvar (hOfExprMemo cv.type lc).1 = true
            · rw [ite_eq_left hfv] at h; exact nomatch h
            rw [ite_eq_right hfv] at h
            by_cases hlp : (!hAllLevelParamsDefined cv.levelParams (hOfExprMemo cv.type lc).1) = true
            · rw [ite_eq_left hlp] at h; exact nomatch h
            rw [ite_eq_right hlp] at h; obtain rfl := SilentM.ok.inj h; exact hrefl ⟨rfl, rfl⟩
        · rw [ite_eq_right ham] at h; exact nomatch h
      · rw [ite_eq_right hax] at h
        by_cases hct : keyIsCompilerTrustOpaqueFO cv.name = true
        · rw [ite_eq_left hct] at h; exact nomatch h
        rw [ite_eq_right hct] at h
        cases hcv : checkConstantValCached cfPhaseAFuel false ctx limit cv cache.bumpIntern lc uc with
        | error _ => rw [hcv] at h; exact nomatch h
        | ok rcv =>
          rcases rcv with ⟨cvA, tyH', c1, lc1, uc1⟩
          rw [hcv] at h; dsimp only at h
          obtain ⟨hnm, hfr, hproj⟩ := checkConstantValCached_name_props hcv
          by_cases hstd : hStdAxiomOk ctx limit cvA = true
          · rw [ite_eq_left hstd] at h; obtain rfl := SilentM.ok.inj h
            obtain ⟨hinv', hbd', hlen', hp'⟩ := insertSlot_refresh_prefix hinv hbd hlen hlt
              (hci := .axiomInfo ⟨cvA.name, cvA.levelParams, tyH'⟩)
              (by show (ctx.indexedFind? limit cvA.name).isNone = true; rw [show cvA.name = cv.name from hnm]; exact hfr)
              (by show keyIsProjFnShapeFO cvA.name = false; rw [show cvA.name = cv.name from hnm]; exact hproj)
            exact ⟨hinv', Nat.le_succ _, hbd', hlen', hp'⟩
          rw [ite_eq_right hstd] at h
          by_cases hpc : (keyEqArr cvA.name propextName || keyEqArr cvA.name choiceName) = true
          · rw [ite_eq_left hpc] at h; exact nomatch h
          rw [ite_eq_right hpc] at h
          by_cases hsa : keyEqArr cvA.name sorryAxName = true
          · rw [ite_eq_left hsa] at h; obtain rfl := SilentM.ok.inj h; exact hrefl ⟨rfl, rfl⟩
          · rw [ite_eq_right hsa] at h; exact nomatch h
  | basisDecl kind => exact seqInstallBasis_prefix hinv hbd hlen h
  | indDecl block nP =>
    dsimp only at h
    cases hsh : hIndShapeOkC ctx limit block cache.bumpIntern lc with
    | mk shapeOk r =>
      rcases r with ⟨c0, lc0⟩; rw [hsh] at h; dsimp only at h
      split at h; · exact nomatch h
      cases hpin : basisPinHitFO block with
      | some kind => rw [hpin] at h; exact seqInstallBasis_prefix hinv hbd hlen h
      | none =>
        rw [hpin] at h; dsimp only at h
        split at h
        · cases hparts : blockParts?FO nP block with
          | none => rw [hparts] at h; exact nomatch h
          | some p =>
            rw [hparts] at h; dsimp only at h
            cases hblk : checkBlockWithTrie indTrie block p ctx.natOps with
            | error _ => rw [hblk] at h; exact nomatch h
            | ok added =>
              rw [hblk] at h; dsimp only at h
              by_cases hnb : hAddedNoBackAux ctx limit added = true
              case neg => simp [hnb] at h
              simp only [hnb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              cases hseq : seqInstallList ctx limit env indTrie lc0 added.reverse with
              | error _ => rw [hseq] at h; exact nomatch h
              | ok r =>
                obtain ⟨ctx', limit', env', indTrie', lc'⟩ := r
                rw [hseq] at h; dsimp only at h
                by_cases hrc : hAddedRecCtorsOk ctx' limit' added = true
                case neg => rw [ite_eq_right hrc] at h; exact nomatch h
                rw [ite_eq_left hrc] at h
                obtain rfl := SilentM.ok.inj h
                exact seqInstallList_prefix_of_noBackAux hinv hbd hlen
                  (fun ci hci => hAddedNoBackAux_spec hnb ci (List.mem_reverse.mp hci)) hseq
        · exact nomatch h
  | quotDecl k cv =>
    dsimp only at h
    split at h
    · cases k with
      | type => exact seqInstallBasis_prefix hinv hbd hlen h
      | ctor | lift | ind | sound => obtain rfl := SilentM.ok.inj h; exact hrefl ⟨rfl, rfl⟩
    · exact nomatch h

private theorem phaseAStep_prefix_props {g₁ g₂ : PhaseAGhost} {d : Declaration .anon}
    (hs : PhaseAStep g₁ d g₂)
    (hinv₁ : FinalHEnvShapeInv g₁.ctx)
    (hbd₁ : ∀ k p, g₁.ctx.findSlot? k = some p → p.1.toNat ≤ g₁.limit)
    (hlen₁ : g₁.ctx.table.len.toNat ≤ g₁.limit) :
    FinalHEnvShapeInv g₂.ctx ∧
    g₁.limit ≤ g₂.limit ∧
    g₁.natOpCount ≤ g₂.natOpCount ∧
    (∀ k p, g₂.ctx.findSlot? k = some p → p.1.toNat ≤ g₂.limit) ∧
    g₂.ctx.table.len.toNat ≤ g₂.limit ∧
    FinalHEnvPrefix g₁.ctx g₁.limit g₂.ctx ∧
    g₁.tasks.size ≤ g₂.tasks.size ∧
    (∀ i, i < g₁.tasks.size → g₂.tasks.getD i default = g₁.tasks.getD i default) ∧
    (∀ i, g₁.tasks.size ≤ i → i < g₂.tasks.size → (g₂.tasks.getD i default).limit = g₁.limit) := by
  cases hs with
  | sync ev d' _ st' hrun =>
    dsimp only
    obtain ⟨hinv', hle', hbd', hlen', hp'⟩ := phaseAStep_sync_prefix hinv₁ hbd₁ hlen₁ hrun
    exact ⟨hinv', hle', by split <;> omega, hbd', hlen', hp',
      Nat.le_refl _, fun _ _ => rfl, fun _ h1 h2 => by omega⟩
  | mode1 _ isDefn isThm cv val hint tyH valH pTyH pValH hlim _ _ _ _ hfresh _ hproj _ _ _ _ _ _ _ _ _ _ _ =>
    dsimp only
    let hci : HConstInfo .anon :=
      if isDefn then .defnInfo ⟨cv.name, cv.levelParams, pTyH⟩ pValH hint
      else if isThm then .thmInfo ⟨cv.name, cv.levelParams, pTyH⟩ (HExpr.mkBVar 0)
      else .axiomInfo ⟨cv.name, cv.levelParams, pTyH⟩
    have hname : hci.name = cv.name := by cases isDefn <;> cases isThm <;> rfl
    obtain ⟨hinv', hbd', hlen', hp'⟩ := insertSlot_refresh_prefix hinv₁ hbd₁ hlen₁ hlim
      (hci := hci) (by rw [hname]; exact hfresh) (by rw [hname]; exact hproj)
    refine ⟨hinv', Nat.le_succ _, Nat.le_refl _, hbd', hlen', hp', by simp, ?_, ?_⟩
    · intro i hi; rw [array_getD_push_spec g₁.tasks _ default i (by omega), ite_eq_left hi]
    · intro i h1 h2; simp only [Array.size_push] at h2
      have heq : i = g₁.tasks.size := by omega
      subst heq; rw [array_getD_push_spec g₁.tasks _ default _ (by omega), ite_eq_right (Nat.lt_irrefl _)]; rfl
  | mode2Defn _ cv val hint tyH valH tyA valA _ _ _ _ _ _ _ _ hlim _ _ _ hfresh _ hproj _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    dsimp only
    obtain ⟨hinv', hbd', hlen', hp'⟩ := insertSlot_refresh_prefix hinv₁ hbd₁ hlen₁ hlim
      (hci := .defnInfo ⟨cv.name, cv.levelParams, tyA⟩ valA hint) hfresh hproj
    refine ⟨hinv', Nat.le_succ _, Nat.le_refl _, hbd', hlen', hp', by simp, ?_, ?_⟩
    · intro i hi; rw [array_getD_push_spec g₁.tasks _ default i (by omega), ite_eq_left hi]
    · intro i h1 h2; simp only [Array.size_push] at h2
      have heq : i = g₁.tasks.size := by omega
      subst heq; rw [array_getD_push_spec g₁.tasks _ default _ (by omega), ite_eq_right (Nat.lt_irrefl _)]; rfl
  | mode2NonDefn _ isThm cv val tyH valH tyA _ _ _ _ hlim _ _ hfresh _ hproj _ _ _ _ _ _ _ _ _ =>
    dsimp only
    let hci : HConstInfo .anon :=
      if isThm then .thmInfo ⟨cv.name, cv.levelParams, tyA⟩ (HExpr.mkBVar 0)
      else .axiomInfo ⟨cv.name, cv.levelParams, tyA⟩
    have hname : hci.name = cv.name := by cases isThm <;> rfl
    obtain ⟨hinv', hbd', hlen', hp'⟩ := insertSlot_refresh_prefix hinv₁ hbd₁ hlen₁ hlim
      (hci := hci) (by rw [hname]; exact hfresh) (by rw [hname]; exact hproj)
    refine ⟨hinv', Nat.le_succ _, Nat.le_refl _, hbd', hlen', hp', by simp, ?_, ?_⟩
    · intro i hi; rw [array_getD_push_spec g₁.tasks _ default i (by omega), ite_eq_left hi]
    · intro i h1 h2; simp only [Array.size_push] at h2
      have heq : i = g₁.tasks.size := by omega
      subst heq; rw [array_getD_push_spec g₁.tasks _ default _ (by omega), ite_eq_right (Nat.lt_irrefl _)]; rfl
  | indPar _ block nP plannedAdded ctx' limit' env' indTrie' lc'
      _ _ _ _ _ _ hnb hseq _ =>
    dsimp only
    obtain ⟨hinv', hle', hbd', hlen', hp'⟩ := seqInstallList_prefix_of_noBackAux hinv₁ hbd₁ hlen₁
      (fun ci hci => hAddedNoBackAux_spec hnb ci (List.mem_reverse.mp hci)) hseq
    refine ⟨hinv', hle', Nat.le_refl _, hbd', hlen', hp', by simp, ?_, ?_⟩
    · intro i hi; rw [array_getD_push_spec g₁.tasks _ default i (by omega), ite_eq_left hi]
    · intro i h1 h2; simp only [Array.size_push] at h2
      have heq : i = g₁.tasks.size := by omega
      subst heq; rw [array_getD_push_spec g₁.tasks _ default _ (by omega), ite_eq_right (Nat.lt_irrefl _)]; rfl

private theorem phaseATrace_prefix_props {g₀ g₁ : PhaseAGhost} {ds : List (Declaration .anon)}
    (htr : PhaseATrace g₀ ds g₁)
    (hinv₀ : FinalHEnvShapeInv g₀.ctx)
    (hbd₀ : ∀ k p, g₀.ctx.findSlot? k = some p → p.1.toNat ≤ g₀.limit)
    (hlen₀ : g₀.ctx.table.len.toNat ≤ g₀.limit) :
    FinalHEnvShapeInv g₁.ctx ∧
    g₀.limit ≤ g₁.limit ∧
    g₀.natOpCount ≤ g₁.natOpCount ∧
    (∀ k p, g₁.ctx.findSlot? k = some p → p.1.toNat ≤ g₁.limit) ∧
    g₁.ctx.table.len.toNat ≤ g₁.limit ∧
    FinalHEnvPrefix g₀.ctx g₀.limit g₁.ctx ∧
    g₀.tasks.size ≤ g₁.tasks.size ∧
    (∀ i, i < g₀.tasks.size → g₁.tasks.getD i default = g₀.tasks.getD i default) := by
  induction htr with
  | nil =>
    exact ⟨hinv₀, Nat.le_refl _, Nat.le_refl _, hbd₀, hlen₀,
      FinalHEnvPrefix.refl hbd₀, Nat.le_refl _, fun _ _ => rfl⟩
  | refresh _ ih =>
    obtain ⟨hinv', hle', hcn', hbd', hlen', hp', hts', hget'⟩ := ih
    exact ⟨FinalHEnv.refreshCaps_shape_inv hinv' _, hle', hcn',
      fun k p hp => hbd' k p (by rwa [FinalHEnv.refreshCaps_findSlot?] at hp),
      by rw [FinalHEnv.refreshCaps_table]; exact hlen', hp'.refresh_right, hts', hget'⟩
  | snoc _ hs ih =>
    obtain ⟨hinv1, hle1, hcn1, hbd1, hlen1, hp1, hts1, hget1⟩ := ih
    obtain ⟨hinv2, hle2, hcn2, hbd2, hlen2, hp2, hts2, hget2, _⟩ :=
      phaseAStep_prefix_props hs hinv1 hbd1 hlen1
    exact ⟨hinv2, Nat.le_trans hle1 hle2, Nat.le_trans hcn1 hcn2, hbd2, hlen2,
      FinalHEnvPrefix.trans hbd₀ hle1 hp1 hp2, Nat.le_trans hts1 hts2,
      fun i hi => (hget2 i (Nat.lt_of_lt_of_le hi hts1)).trans (hget1 i hi)⟩

/-- Soundness of `checkHDeclPairCachedExpected` on `taskCtx` using `ctxOrig`'s `HEnvAgree`
and `indexedFind?` agreement (no future-slot `Wf` required). -/
private theorem checkHDeclPairCachedExpected_sound_prefix
    {env : Env .anon} {ctxOrig taskCtx : FinalHEnv .anon} {limit : Nat}
    (hfa : FinalHEnvAgree env taskCtx)
    (hag : HEnvAgree ctxOrig limit env)
    (hcaps : FinalHCapsMatch ctxOrig env)
    (hidx : ∀ k, taskCtx.indexedFind? limit k = ctxOrig.indexedFind? limit k)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env)
    (hnop : taskCtx.natOps = true → NatOpGuardInv env)
    {fuel : Nat} {preAnnotated valPreAnnotated checkTyResolve checkValResolve isThm checkValEq : Bool}
    {lps : List LevelParam} {tyH valH expectedTyH expectedValH : HExpr .anon}
    {cache cache' : CheckCache .anon}
    (htyW : tyH.Wf) (hvalW : valH.Wf) (hexpTW : expectedTyH.Wf) (hexpVW : expectedValH.Wf)
    (hpreTyRes : preAnnotated = true → checkTyResolve = false → tyH.toExpr.constsResolve env = true)
    (hpreValRes : valPreAnnotated = true → checkValResolve = false → valH.toExpr.constsResolve env = true)
    (hc : cache.Ok env)
    (h : checkHDeclPairCachedExpected fuel preAnnotated valPreAnnotated checkTyResolve checkValResolve isThm checkValEq
          taskCtx limit lps tyH valH expectedTyH expectedValH cache = .ok true cache') :
    cache'.Ok env ∧
    ∃ tyA : HExpr .anon, ∃ stype : Expr .anon, ∃ u : Level,
      tyA.Wf ∧
      (preAnnotated = true → tyA = tyH) ∧
      (preAnnotated = false →
        LevelParam.nodup lps = true ∧
        tyH.toExpr.looseBVarsBounded 0 = true ∧
        tyH.toExpr.hasFvar = false ∧
        tyH.toExpr.allLevelParamsDefined lps = true ∧
        tyH.toExpr.constsResolve env = true ∧
        tyA.toExpr.allLevelParamsDefined lps = true ∧
        Rules.Annot 0 tyH.toExpr tyA.toExpr ∧
        tyA = expectedTyH) ∧
      tyA.toExpr.constsResolve env = true ∧
      Rules.Infer env .full 0 tyA.toExpr stype ∧
      Rules.Red env 0 stype (.sort u) ∧
      (isThm = true → ∀ φ, Level.eval φ u = 0) ∧
      ∃ valA : HExpr .anon, ∃ vtype : Expr .anon,
        valA.Wf ∧
        (valPreAnnotated = true → valA = valH) ∧
        (valPreAnnotated = false →
          valH.toExpr.looseBVarsBounded 0 = true ∧
          valH.toExpr.hasFvar = false ∧
          valH.toExpr.allLevelParamsDefined lps = true ∧
          valH.toExpr.constsResolve env = true ∧
          valA.toExpr.allLevelParamsDefined lps = true ∧
          Rules.Annot 0 valH.toExpr valA.toExpr ∧
          (checkValEq = true → valA = expectedValH)) ∧
        valA.toExpr.constsResolve env = true ∧
        Rules.Infer env .full 0 valA.toExpr vtype ∧
        Rules.DefEq env 0 vtype tyA.toExpr := by
  have hnatEq : taskCtx.hasNat = ctxOrig.hasNat := hfa.caps.1.trans hcaps.1.symm
  have hstrEq : taskCtx.hasStr = ctxOrig.hasStr := hfa.caps.2.1.trans hcaps.2.1.symm
  have hval_sound : ∀ {tyA : HExpr .anon} {c c' : CheckCache .anon},
      tyA.Wf → tyA.toExpr.constsResolve env = true → c.Ok env →
      checkHDeclValExpected fuel valPreAnnotated checkValResolve checkValEq taskCtx limit lps tyA valH expectedValH c = .ok true c' →
      c'.Ok env ∧
      ∃ valA : HExpr .anon, ∃ vtype : Expr .anon,
        valA.Wf ∧ (valPreAnnotated = true → valA = valH) ∧
        (valPreAnnotated = false →
          valH.toExpr.looseBVarsBounded 0 = true ∧ valH.toExpr.hasFvar = false ∧
          valH.toExpr.allLevelParamsDefined lps = true ∧ valH.toExpr.constsResolve env = true ∧
          valA.toExpr.allLevelParamsDefined lps = true ∧ Rules.Annot 0 valH.toExpr valA.toExpr ∧
          (checkValEq = true → valA = expectedValH)) ∧
        valA.toExpr.constsResolve env = true ∧
        Rules.Infer env .full 0 valA.toExpr vtype ∧
        Rules.DefEq env 0 vtype tyA.toExpr := by
    intro tyA c c' htyAW htyARes hc0 hv
    have hv' : checkHDeclValExpected fuel valPreAnnotated checkValResolve checkValEq taskCtx limit lps tyA valH expectedValH c = .ok true c' := hv
    unfold checkHDeclValExpected at hv'
    cases valPreAnnotated with
    | true =>
      dsimp only at hv'
      cases checkValResolve with
      | true =>
        rw [hConstsResolveAtC_congr_idx hidx hnatEq hstrEq valH c] at hv'
        obtain ⟨himp, hc3a⟩ := hConstsResolveAtC_sound hag hcaps hvalW hc0
        rcases hcr : hConstsResolveAtC ctxOrig limit valH c with ⟨valOk, c3a⟩
        simp only [hcr] at himp hc3a hv'
        by_cases hok : valOk = true
        case neg => simp [hok] at hv'
        simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv'
        have hres := himp hok
        cases hinf : inferCached fuel taskCtx 0 valH c3a with
        | err => rw [hinf] at hv'; exact nomatch hv'
        | ok vtype c5 =>
          rw [hinf] at hv'; dsimp only at hv'
          obtain ⟨hvtyW, hvtyRes, hInfV, hc5⟩ := inferCached_sound hfa hwf hrc hnop hvalW hres hc3a hinf
          obtain ⟨hc', hDef⟩ := isDefEqCached_sound hfa hwf hrc hnop hvtyW htyAW hvtyRes htyARes hc5 hv'
          exact ⟨hc', valH, vtype.toExpr, hvalW, fun _ => rfl,
            fun hf => False.elim (Bool.noConfusion hf), hres, hInfV, hDef rfl⟩
      | false =>
        cases hinf : inferCached fuel taskCtx 0 valH c with
        | err => rw [hinf] at hv'; exact nomatch hv'
        | ok vtype c5 =>
          rw [hinf] at hv'; dsimp only at hv'
          obtain ⟨hvtyW, hvtyRes, hInfV, hc5⟩ := inferCached_sound hfa hwf hrc hnop hvalW (hpreValRes rfl rfl) hc0 hinf
          obtain ⟨hc', hDef⟩ := isDefEqCached_sound hfa hwf hrc hnop hvtyW htyAW hvtyRes htyARes hc5 hv'
          exact ⟨hc', valH, vtype.toExpr, hvalW, fun _ => rfl,
            fun hf => False.elim (Bool.noConfusion hf), hpreValRes rfl rfl, hInfV, hDef rfl⟩
    | false =>
      dsimp only at hv'
      have hcongr := hConstsResolveAtC_congr_idx hidx hnatEq hstrEq valH c
      rw [hcongr] at hv'
      rw [hvalW.looseBVarsBounded_eq 0, hvalW.hasFvar_eq, hAllLevelParamsDefined_eq lps hvalW] at hv'
      by_cases hg : (!valH.toExpr.looseBVarsBounded 0 || valH.toExpr.hasFvar ||
          !valH.toExpr.allLevelParamsDefined lps) = true
      · rw [ite_eq_left hg] at hv'; exact nomatch hv'
      rw [ite_eq_right hg] at hv'
      have hgF : (!valH.toExpr.looseBVarsBounded 0 || valH.toExpr.hasFvar ||
          !valH.toExpr.allLevelParamsDefined lps) = false := by
        cases hb : (!valH.toExpr.looseBVarsBounded 0 || valH.toExpr.hasFvar ||
            !valH.toExpr.allLevelParamsDefined lps) <;> simp_all
      obtain ⟨h12, hlp0⟩ := Bool.or_eq_false_iff.mp hgF
      obtain ⟨hlb0, hfv⟩ := Bool.or_eq_false_iff.mp h12
      have hlb : valH.toExpr.looseBVarsBounded 0 = true := by cases hb : valH.toExpr.looseBVarsBounded 0 <;> simp_all
      have hlp : valH.toExpr.allLevelParamsDefined lps = true := by cases hb : valH.toExpr.allLevelParamsDefined lps <;> simp_all
      obtain ⟨himp, hc3a⟩ := hConstsResolveAtC_sound hag hcaps hvalW hc0
      rcases hcr : hConstsResolveAtC ctxOrig limit valH c with ⟨valOk, c3a⟩
      simp only [hcr] at himp hc3a hv'
      by_cases hok : valOk = true
      case neg => simp [hok] at hv'
      simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv'
      have hres := himp hok
      cases hann : annotateCached fuel taskCtx false 0 valH c3a with
      | err => rw [hann] at hv'; exact nomatch hv'
      | ok valA c4 =>
        rw [hann] at hv'; dsimp only at hv'
        obtain ⟨hvalAW, hvalARes, hAnnV, hc4⟩ := annotateCached_sound hfa hwf hrc hnop hvalW hres hc3a hann
        rw [hAllLevelParamsDefined_eq lps hvalAW] at hv'
        by_cases hfail : (!valA.toExpr.allLevelParamsDefined lps ||
            (checkValEq && !hexprEqFO valA expectedValH)) = true
        · rw [ite_eq_left hfail] at hv'; exact nomatch hv'
        rw [ite_eq_right hfail] at hv'
        have hfailF : (!valA.toExpr.allLevelParamsDefined lps ||
            (checkValEq && !hexprEqFO valA expectedValH)) = false := by
          cases hb : (!valA.toExpr.allLevelParamsDefined lps ||
              (checkValEq && !hexprEqFO valA expectedValH)) <;> simp_all
        obtain ⟨hlpA0, heqC0⟩ := Bool.or_eq_false_iff.mp hfailF
        have hlpA : valA.toExpr.allLevelParamsDefined lps = true := by cases hb : valA.toExpr.allLevelParamsDefined lps <;> simp_all
        have heqVal : checkValEq = true → valA = expectedValH := by
          intro hcv; rw [hcv, Bool.true_and] at heqC0
          exact HExpr.Wf.eq_of_hexprEqFO hvalAW hexpVW (by cases hb : hexprEqFO valA expectedValH <;> simp_all)
        cases hinf : inferCached fuel taskCtx 0 valA c4 with
        | err => rw [hinf] at hv'; exact nomatch hv'
        | ok vtype c5 =>
          rw [hinf] at hv'; dsimp only at hv'
          obtain ⟨hvtyW, hvtyRes, hInfV, hc5⟩ := inferCached_sound hfa hwf hrc hnop hvalAW hvalARes hc4 hinf
          obtain ⟨hc', hDef⟩ := isDefEqCached_sound hfa hwf hrc hnop hvtyW htyAW hvtyRes htyARes hc5 hv'
          exact ⟨hc', valA, vtype.toExpr, hvalAW, fun ht => False.elim (Bool.noConfusion ht),
            fun _ => ⟨hlb, hfv, hlp, hres, hlpA, hAnnV, heqVal⟩, hvalARes, hInfV, hDef rfl⟩
  have hpost_sound : ∀ {tyA : HExpr .anon} {c c' : CheckCache .anon},
      tyA.Wf → tyA.toExpr.constsResolve env = true → c.Ok env →
      checkHDeclTyPostExpected fuel valPreAnnotated checkValResolve isThm checkValEq taskCtx limit lps tyA valH expectedValH c = .ok true c' →
      c'.Ok env ∧
      (∃ stype : Expr .anon, ∃ u : Level,
        Rules.Infer env .full 0 tyA.toExpr stype ∧
        Rules.Red env 0 stype (.sort u) ∧
        (isThm = true → ∀ φ, Level.eval φ u = 0)) ∧
      ∃ valA : HExpr .anon, ∃ vtype : Expr .anon,
        valA.Wf ∧ (valPreAnnotated = true → valA = valH) ∧
        (valPreAnnotated = false →
          valH.toExpr.looseBVarsBounded 0 = true ∧ valH.toExpr.hasFvar = false ∧
          valH.toExpr.allLevelParamsDefined lps = true ∧ valH.toExpr.constsResolve env = true ∧
          valA.toExpr.allLevelParamsDefined lps = true ∧ Rules.Annot 0 valH.toExpr valA.toExpr ∧
          (checkValEq = true → valA = expectedValH)) ∧
        valA.toExpr.constsResolve env = true ∧
        Rules.Infer env .full 0 valA.toExpr vtype ∧
        Rules.DefEq env 0 vtype tyA.toExpr := by
    intro tyA c c' htyAW htyARes hc0 hp
    unfold checkHDeclTyPostExpected at hp
    cases hinf : inferCached fuel taskCtx 0 tyA c with
    | err => rw [hinf] at hp; exact nomatch hp
    | ok stype c2 =>
      rw [hinf] at hp; dsimp only at hp
      obtain ⟨hstyW, hstyRes, hInfT, hc2⟩ := inferCached_sound hfa hwf hrc hnop htyAW htyARes hc0 hinf
      cases hso : ensureSortCached fuel taskCtx 0 stype c2 with
      | err => rw [hso] at hp; exact nomatch hp
      | ok u c3 =>
        rw [hso] at hp; dsimp only at hp
        obtain ⟨hSortT, hc3⟩ := ensureSortCached_sound hfa hwf hrc hnop hstyW hstyRes hc2 hso
        by_cases hthm : (isThm && !Level.isAlwaysZero u) = true
        · rw [ite_eq_left hthm] at hp; exact nomatch hp
        rw [ite_eq_right hthm] at hp
        have hthmZ : isThm = true → ∀ φ, Level.eval φ u = 0 := fun his =>
          Level.isAlwaysZero_sound (by cases hb : Level.isAlwaysZero u with | true => rfl | false => exact absurd (by simp [his, hb]) hthm)
        obtain ⟨hc', hv⟩ := hval_sound htyAW htyARes hc3 hp
        exact ⟨hc', ⟨stype.toExpr, u, hInfT, hSortT, hthmZ⟩, hv⟩
  unfold checkHDeclPairCachedExpected at h; dsimp only at h
  have hcB : cache.bumpIntern.Ok env := hc.bumpIntern
  cases preAnnotated with
  | true =>
    cases checkTyResolve with
    | true =>
      rw [hConstsResolveAtC_congr_idx hidx hnatEq hstrEq tyH cache.bumpIntern] at h
      obtain ⟨himp, hc0⟩ := hConstsResolveAtC_sound hag hcaps htyW hcB
      rcases hcr : hConstsResolveAtC ctxOrig limit tyH cache.bumpIntern with ⟨tyOk, c0⟩
      simp only [hcr] at himp hc0 h
      by_cases hok : tyOk = true
      case neg => simp [hok] at h
      simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hres := himp hok
      obtain ⟨hc', ⟨stype, u, hInfT, hSortT, hthmZ⟩, hv⟩ := hpost_sound htyW hres hc0 h
      exact ⟨hc', tyH, stype, u, htyW, fun _ => rfl, fun hf => False.elim (Bool.noConfusion hf), hres, hInfT, hSortT, hthmZ, hv⟩
    | false =>
      obtain ⟨hc', ⟨stype, u, hInfT, hSortT, hthmZ⟩, hv⟩ := hpost_sound htyW (hpreTyRes rfl rfl) hcB h
      exact ⟨hc', tyH, stype, u, htyW, fun _ => rfl, fun hf => False.elim (Bool.noConfusion hf), hpreTyRes rfl rfl, hInfT, hSortT, hthmZ, hv⟩
  | false =>
    rw [hConstsResolveAtC_congr_idx hidx hnatEq hstrEq tyH cache.bumpIntern] at h
    rw [natListNodupFO_eq, htyW.looseBVarsBounded_eq 0, htyW.hasFvar_eq, hAllLevelParamsDefined_eq lps htyW] at h
    by_cases hg : (!LevelParam.nodup lps || !tyH.toExpr.looseBVarsBounded 0 ||
        tyH.toExpr.hasFvar || !tyH.toExpr.allLevelParamsDefined lps) = true
    · rw [ite_eq_left hg] at h; exact nomatch h
    rw [ite_eq_right hg] at h
    have hgF : (!LevelParam.nodup lps || !tyH.toExpr.looseBVarsBounded 0 ||
        tyH.toExpr.hasFvar || !tyH.toExpr.allLevelParamsDefined lps) = false := by
      cases hb : (!LevelParam.nodup lps || !tyH.toExpr.looseBVarsBounded 0 ||
          tyH.toExpr.hasFvar || !tyH.toExpr.allLevelParamsDefined lps) <;> simp_all
    obtain ⟨h123, hlp0⟩ := Bool.or_eq_false_iff.mp hgF
    obtain ⟨h12, hfv⟩ := Bool.or_eq_false_iff.mp h123
    obtain ⟨hnd0, hlb0⟩ := Bool.or_eq_false_iff.mp h12
    have hnd : LevelParam.nodup lps = true := by cases hb : LevelParam.nodup lps <;> simp_all
    have hlb : tyH.toExpr.looseBVarsBounded 0 = true := by cases hb : tyH.toExpr.looseBVarsBounded 0 <;> simp_all
    have hlp : tyH.toExpr.allLevelParamsDefined lps = true := by cases hb : tyH.toExpr.allLevelParamsDefined lps <;> simp_all
    obtain ⟨himp, hc0⟩ := hConstsResolveAtC_sound hag hcaps htyW hcB
    rcases hcr : hConstsResolveAtC ctxOrig limit tyH cache.bumpIntern with ⟨tyOk, c0⟩
    simp only [hcr] at himp hc0 h
    by_cases hok : tyOk = true
    case neg => simp [hok] at h
    simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have hres := himp hok
    cases hann : annotateCached fuel taskCtx false 0 tyH c0 with
    | err => rw [hann] at h; exact nomatch h
    | ok tyA c1 =>
      rw [hann] at h; dsimp only at h
      obtain ⟨htyAW, htyARes, hAnnT, hc1⟩ := annotateCached_sound hfa hwf hrc hnop htyW hres hc0 hann
      rw [hAllLevelParamsDefined_eq lps htyAW] at h
      by_cases hfail : (!tyA.toExpr.allLevelParamsDefined lps || !hexprEqFO tyA expectedTyH) = true
      · rw [ite_eq_left hfail] at h; exact nomatch h
      rw [ite_eq_right hfail] at h
      have hfailF : (!tyA.toExpr.allLevelParamsDefined lps || !hexprEqFO tyA expectedTyH) = false := by
        cases hb : (!tyA.toExpr.allLevelParamsDefined lps || !hexprEqFO tyA expectedTyH) <;> simp_all
      obtain ⟨hlpA0, heqT0⟩ := Bool.or_eq_false_iff.mp hfailF
      have hlpA : tyA.toExpr.allLevelParamsDefined lps = true := by cases hb : tyA.toExpr.allLevelParamsDefined lps <;> simp_all
      have heqT : tyA = expectedTyH := HExpr.Wf.eq_of_hexprEqFO htyAW hexpTW (by cases hb : hexprEqFO tyA expectedTyH <;> simp_all)
      obtain ⟨hc', ⟨stype, u, hInfT, hSortT, hthmZ⟩, hv⟩ := hpost_sound htyAW htyARes hc1 h
      exact ⟨hc', tyA, stype, u, htyAW, fun ht => False.elim (Bool.noConfusion ht),
        fun _ => ⟨hnd, hlb, hfv, hlp, hres, hlpA, hAnnT, heqT⟩,
        htyARes, hInfT, hSortT, hthmZ, hv⟩

/-- Soundness of `checkIndBlockTaskCached` on `taskCtx` using `ctxOrig`'s `HEnvAgree`,
`indexedFind?` agreement, and the O(1) persistent `indTrie` snapshot captured at `limit`. -/
private theorem checkIndBlockTaskCached_sound_prefix
    {env : Env .anon} {ctxOrig taskCtx : FinalHEnv .anon} {limit nP : Nat}
    {indTrie : FinalTrie .anon} {block plannedAdded : List (ConstantInfo .anon)}
    {cache cache' : CheckCache .anon}
    (hag : HEnvAgree ctxOrig limit env)
    (hidx : ∀ k, taskCtx.indexedFind? limit k = ctxOrig.indexedFind? limit k)
    (htrie : indTrie = mkTrieOfEnv env)
    (hwf : EnvWF env) (hc : cache.Ok env)
    (h : checkIndBlockTaskCached taskCtx limit nP indTrie block plannedAdded cache = .ok true cache') :
    cache'.Ok env ∧
    DeclUniformRunJ Semantics.rulesJND Rules.RedND env block nP ⟨plannedAdded ++ env.consts⟩ := by
  unfold checkIndBlockTaskCached at h
  rw [hIndShapeOkC_congr_idx hidx] at h
  obtain ⟨_, hc0, _⟩ := hIndShapeOkC_sound hag block hc.bumpIntern (LiftCache.empty_sound 64)
  rcases hsh : hIndShapeOkC ctxOrig limit block cache.bumpIntern (LiftCache.empty 64) with ⟨shapeOk, c0, lc0⟩
  simp only [hsh] at hc0 h
  cases shapeOk with
  | false => exact nomatch h
  | true =>
    cases hparts : blockParts?FO nP block with
    | none => rw [hparts] at h; exact nomatch h
    | some p =>
      rw [hparts] at h; dsimp only at h
      rw [htrie] at h
      cases hblk : checkBlockWithTrie (mkTrieOfEnv env) block p taskCtx.natOps with
      | error _ => rw [hblk] at h; exact nomatch h
      | ok added =>
        rw [hblk] at h; dsimp only at h
        injection h with hokEq hcEq
        rw [constantInfoListEqFO_eq] at hokEq
        have haddEq : added = plannedAdded := eq_of_beq hokEq
        subst hcEq haddEq
        exact ⟨hc0, (checkBlockWithTrie_rulesJND (StoreClosed.of_envWF hwf) hparts hblk).1⟩

private theorem Mode2AnnotStep.sound {env : Env .anon} {ctx : FinalHEnv .anon} {limit : Nat}
    {lps : List LevelParam} {bump chkRes : Bool}
    {raw rawA : Expr .anon} {eH eA : HExpr .anon}
    {c c' : CheckCache .anon} {uc uc' : UnliftCache .anon}
    (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx limit env)
    (hcaps : FinalHCapsMatch ctx env) (hwf : EnvWF env) (hrc : RecCtorsResolved env)
    (hnop : ctx.natOps = true → NatOpGuardInv env)
    (heW : eH.Wf) (heE : eH.toExpr = raw)
    (heB : eH.toExpr.looseBVarsBounded 0 = true)
    (heF : eH.toExpr.hasFvar = false)
    (heL : eH.toExpr.allLevelParamsDefined lps = true)
    (hc : c.Ok env) (huc : uc.Sound)
    (hs : Mode2AnnotStep ctx limit lps bump raw eH c uc chkRes eA rawA c' uc') :
    eA.Wf ∧
    eA.toExpr = rawA ∧
    Rules.Annot 0 eH.toExpr eA.toExpr ∧
    eA.toExpr.allLevelParamsDefined lps = true ∧
    (chkRes = false → eA.toExpr.constsResolve env = true) ∧
    c'.Ok env ∧
    uc'.Sound := by
  match hs with
  | .noBLP _ _ _ _ _ hblp =>
    have hblpE : exprHasBLP eH.toExpr = false := by rw [← heW.hasBLP_eq]; exact hblp
    exact ⟨heW, heE, annot_refl_no_blp_zero hblpE heF, heL,
      fun hf => False.elim (Bool.noConfusion hf), hc, huc⟩
  | .thmFast _ _ _ _ _ _ hfast =>
    obtain ⟨heAW, heAE, hAnn, _, _, hlpA⟩ := hThmFastAnnot?_spec heW hfast
    exact ⟨heAW, by rw [heAE, heE], hAnn heF heB, hlpA lps heL,
      fun hf => False.elim (Bool.noConfusion hf), hc, huc⟩
  | .full _ _ _ _ _ _ c0a _ _ _ hcr hann hlpA hu =>
    have hcIn : (if bump then c.bumpIntern else c).Ok env := by
      cases bump with
      | true => exact hc.bumpIntern
      | false => exact hc
    obtain ⟨himp, hc0a⟩ := hConstsResolveAtC_sound hag hcaps heW hcIn
    rw [hcr] at himp hc0a
    have hres0 : eH.toExpr.constsResolve env = true := himp rfl
    obtain ⟨heAW, heARes, hAnn, hc1⟩ := annotateCached_sound hfa hwf hrc hnop heW hres0 hc0a hann
    obtain ⟨hrawE, huc1⟩ := hUnliftIfChanged_spec heW heE heAW huc
    rw [hu] at hrawE huc1
    exact ⟨heAW, hrawE.symm, hAnn,
      by rw [← hAllLevelParamsDefined_eq lps heAW]; exact hlpA,
      fun _ => heARes, hc1, huc1⟩

private theorem seqInstallList_limit_eq {md : Mode} :
    ∀ {cis : List (ConstantInfo md)} {ctx ctx' : FinalHEnv md} {limit limit' : Nat}
      {env env' : Env md} {tr tr' : FinalTrie md} {lc lc' : LiftCache md},
      seqInstallList ctx limit env tr lc cis = .ok (ctx', limit', env', tr', lc') →
      limit' = limit + cis.length
  | [], _, _, _, _, _, _, _, _, _, _, h => by
    unfold seqInstallList at h
    have hl := congrArg (fun x => x.2.1) (SilentM.ok.inj h)
    dsimp only at hl; simp only [List.length_nil]; omega
  | ci :: rest, _, _, _, _, _, _, _, _, _, _, h => by
    unfold seqInstallList at h
    split at h; · exact nomatch h
    split at h; · exact nomatch h
    have ih := seqInstallList_limit_eq h
    simp only [List.length_cons]; omega

/-! ## Transfer of `DeclRunJ rulesJ` across `EnvThmSub` -/

private theorem constantValRunJ_rulesJ_of_thmSub {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂)
    {cv : ConstantVal md} {type' : Expr md}
    (hr : ConstantValRunJ rulesJ env₁ cv type') : ConstantValRunJ rulesJ env₂ cv type' := by
  have heq := EnvCohEquiv.of_thmEquiv h.equiv
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, stype, u, h10, h11⟩ := hr
  exact ⟨by rw [← heq.find?_isNone]; exact h1, h2, h3, h4, h5, h6, h7, h8,
    by rw [← heq.constsResolve_eq]; exact h9, stype, u,
    infer_of_thmSub h h10, red_of_thmSub h h11⟩

private theorem valueFrontRunJ_rulesJ_of_thmSub {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂)
    {cv : ConstantVal md} {value type' value' : Expr md}
    (hr : ValueFrontRunJ rulesJ env₁ cv value type' value') :
    ValueFrontRunJ rulesJ env₂ cv value type' value' := by
  have heq := EnvCohEquiv.of_thmEquiv h.equiv
  obtain ⟨h1, h2, h3, h4, h5, vtype, h6, h7⟩ := hr
  exact ⟨h1, h2, h3, h4, by rw [← heq.constsResolve_eq]; exact h5, vtype,
    infer_of_thmSub h h6, defEq_of_thmSub h h7⟩

private theorem divModCertsJ_rulesJ_of_thmSub {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂)
    {c : Key md} {annVal : Expr md} :
    ∀ {stmts : List (List (Expr md) × Expr md)} {proofs : List (Expr md)},
      DivModCertsJ rulesJ env₁ c annVal stmts proofs →
      DivModCertsJ rulesJ env₂ c annVal stmts proofs
  | _, _, .nil => .nil
  | _, _, .cons hg ha hi hd rest =>
    .cons (by rw [← (EnvCohEquiv.of_thmEquiv h.equiv).divModCertGuard_eq]; exact hg) ha
      (infer_of_thmSub h hi) (defEq_of_thmSub h hd)
      (divModCertsJ_rulesJ_of_thmSub h rest)

private theorem defEqListJ_rulesJ_of_thmSub {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂)
    {d : Nat} : ∀ {as bs : List (Expr md)},
      DefEqListJ rulesJ env₁ d as bs → DefEqListJ rulesJ env₂ d as bs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ =>
    ⟨defEq_of_thmSub h h1, defEqListJ_rulesJ_of_thmSub h h2⟩

private theorem iotaRunsJ_rulesJ_of_thmSub {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂)
    {depth : Nat} {idxL idxR domL domR preL preR lamL lamR : List (Expr md)}
    {rhsS rhsApplied alphaS lhsS : Expr md}
    (hr : IotaRunsJ rulesJ env₁ depth idxL idxR domL domR preL preR lamL lamR rhsS rhsApplied alphaS lhsS) :
    IotaRunsJ rulesJ env₂ depth idxL idxR domL domR preL preR lamL lamR rhsS rhsApplied alphaS lhsS := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨tl, h6a, h6b⟩, ⟨tr, h7a, h7b⟩⟩ := hr
  exact ⟨defEqListJ_rulesJ_of_thmSub h h1, defEqListJ_rulesJ_of_thmSub h h2,
    defEqListJ_rulesJ_of_thmSub h h3, defEqListJ_rulesJ_of_thmSub h h4,
    defEq_of_thmSub h h5,
    ⟨tl, infer_of_thmSub h h6a, defEq_of_thmSub h h6b⟩,
    ⟨tr, infer_of_thmSub h h7a, defEq_of_thmSub h h7b⟩⟩

/-! ### Theorem-value-blind transport of `DeclUniformRunJ` across `EnvThmEquiv` -/

private theorem EnvThmEquiv.find?_indInfo_eq {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂)
    (k : Key md) :
    (match env₁.find? k with | some (.indInfo cv c) => some (cv, c) | _ => none) =
    (match env₂.find? k with | some (.indInfo cv c) => some (cv, c) | _ => none) := by
  have he := h k
  cases h1 : env₁.find? k <;> cases h2 : env₂.find? k <;> simp_all
  rename_i a b
  cases a <;> cases b <;> simp_all [ConstantInfo.eraseThmVal]

private theorem EnvThmEquiv.find?_ctorInfo_eq {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂)
    (k : Key md) :
    (match env₁.find? k with | some (.ctorInfo cv nP nF) => some (cv, nP, nF) | _ => none) =
    (match env₂.find? k with | some (.ctorInfo cv nP nF) => some (cv, nP, nF) | _ => none) := by
  have he := h k
  cases h1 : env₁.find? k <;> cases h2 : env₂.find? k <;> simp_all
  rename_i a b
  cases a <;> cases b <;> simp_all [ConstantInfo.eraseThmVal]

private theorem EnvThmEquiv.find?_ind_match_eq {α : Type} {env₁ env₂ : Env md}
    (h : EnvThmEquiv env₁ env₂) (k : Key md) (f : ConstantVal md → IndCaps md → α) (d : α) :
    (match env₁.find? k with | some (.indInfo cv c) => f cv c | _ => d) =
    (match env₂.find? k with | some (.indInfo cv c) => f cv c | _ => d) := by
  have hi := h.find?_indInfo_eq k
  cases h1 : env₁.find? k with
  | none =>
    cases h2 : env₂.find? k with
    | none => rfl
    | some b => rw [h1, h2] at hi; cases b <;> simp_all
  | some a =>
    cases h2 : env₂.find? k with
    | none => rw [h1, h2] at hi; cases a <;> simp_all
    | some b => rw [h1, h2] at hi; cases a <;> cases b <;> simp_all

private theorem EnvThmEquiv.consBlockInds_thmEquiv {env₁ env₂ : Env md}
    (p₁ : BlockShape md) (isRec : Bool) :
    ∀ (cvTas : List (ConstantVal md)) (i : Nat),
      EnvThmEquiv env₁ env₂ →
      EnvThmEquiv (consBlockInds p₁ isRec cvTas i env₁) (consBlockInds p₁ isRec cvTas i env₂)
  | [], _, h => h
  | _cvTa :: rest, i, h =>
    EnvThmEquiv.consBlockInds_thmEquiv p₁ isRec rest (i + 1) (h.cons_same _)

private theorem EnvThmEquiv.consSumCtors_thmEquiv {env₁ env₂ : Env md} (nP : Nat) :
    ∀ (cs : List (ConstantVal md × Nat)),
      EnvThmEquiv env₁ env₂ →
      EnvThmEquiv (consSumCtors nP cs env₁) (consSumCtors nP cs env₂)
  | [], h => h
  | _c :: rest, h => EnvThmEquiv.consSumCtors_thmEquiv nP rest (h.cons_same _)

private theorem EnvThmEquiv.consBlockCtors_thmEquiv {env₁ env₂ : Env md} (nP : Nat) :
    ∀ (css : List (List (ConstantVal md × Nat))),
      EnvThmEquiv env₁ env₂ →
      EnvThmEquiv (consBlockCtors nP css env₁) (consBlockCtors nP css env₂)
  | [], h => h
  | cs :: rest, h =>
    EnvThmEquiv.consBlockCtors_thmEquiv nP rest (EnvThmEquiv.consSumCtors_thmEquiv nP cs h)

private theorem EnvThmEquiv.consBlockRecsBare_thmEquiv {env₁ env₂ : Env md} (p : BlockShape md) :
    ∀ (m : Nat) (xs : List (ConstantVal md × Nat)),
      EnvThmEquiv env₁ env₂ →
      EnvThmEquiv (consBlockRecsBare p m xs env₁) (consBlockRecsBare p m xs env₂)
  | _, [], h => h
  | m, _q :: rest, h =>
    EnvThmEquiv.consBlockRecsBare_thmEquiv p (m + 1) rest (h.cons_same _)

private theorem EnvThmEquiv.nestHoles_eq {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂)
    (p : BlockShape md) (params : List (Expr md)) :
    nestHoles (p.nestCtx params env₁.find?) = nestHoles (p.nestCtx params env₂.find?) := by
  unfold nestHoles BlockShape.nestCtx
  dsimp only
  congr 1; funext mm
  exact h.find?_ind_match_eq (p.memberNames.getD mm default)
    (fun cv _ => (instPisWith params cv.type).map (fun t => Expr.fvar (p.nP + mm) t)) none

private theorem EnvThmEquiv.nestUniformOk_eq {env₁ env₂ : Env md} (_h : EnvThmEquiv env₁ env₂)
    (p : BlockShape md) (params : List (Expr md)) (cv : ConstantVal md) :
    nestUniformOk (p.nestCtx params env₁.find?) cv =
      nestUniformOk (p.nestCtx params env₂.find?) cv := rfl

private theorem EnvThmEquiv.nestGroupJ_iff {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂)
    {ctxJ : PosCtxJ md} {bound : Nat} {us : List Level} {ds : List (Expr md)}
    {grp : List (Key md × Expr md)} :
    NestGroupJ env₁ ctxJ bound us ds grp ↔ NestGroupJ env₂ ctxJ bound us ds grp := by
  unfold NestGroupJ
  constructor <;> rintro ⟨⟨C₀, cv₀, caps₀, hf₀, hg₀⟩, hall⟩
  · refine ⟨⟨C₀, cv₀, caps₀, h.find?_nonThm_mp hf₀ rfl, hg₀⟩, fun i hi => ?_⟩
    obtain ⟨cvM, capsM, sM, ibs, hfM, hl, hinst, hpib, hbbs, hs⟩ := hall i hi
    exact ⟨cvM, capsM, sM, ibs, h.find?_nonThm_mp hfM rfl, hl, hinst, hpib, hbbs, hs⟩
  · refine ⟨⟨C₀, cv₀, caps₀, h.find?_nonThm_mpr hf₀ rfl, hg₀⟩, fun i hi => ?_⟩
    obtain ⟨cvM, capsM, sM, ibs, hfM, hl, hinst, hpib, hbbs, hs⟩ := hall i hi
    exact ⟨cvM, capsM, sM, ibs, h.find?_nonThm_mpr hfM rfl, hl, hinst, hpib, hbbs, hs⟩

private theorem EnvThmEquiv.nestCtorsCoverJ_iff {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂)
    {nPc : Nat} {grp : List (Key md × Expr md)} {ctors : List (ConstantVal md × Nat)} :
    NestCtorsCoverJ env₁ nPc grp ctors ↔ NestCtorsCoverJ env₂ nPc grp ctors := by
  unfold NestCtorsCoverJ
  constructor <;> intro hc g hg cn hcn cvCj nFj hfC he
  · have hi := h.find?_indInfo_eq g.1
    cases h1 : env₁.find? g.1 with
    | none =>
      cases h2 : env₂.find? g.1 with
      | none => rw [h2] at hcn; simp at hcn
      | some b => rw [h1, h2] at hi; rw [h2] at hcn; cases b <;> simp_all
    | some a =>
      cases h2 : env₂.find? g.1 with
      | none => rw [h2] at hcn; simp at hcn
      | some b =>
        rw [h1, h2] at hi; rw [h2] at hcn
        cases a <;> cases b <;> simp_all
        exact hc g.1 g.2 hg cn (by rw [h1]; exact hcn) cvCj nFj (h.find?_nonThm_mpr hfC rfl) he
  · have hi := h.find?_indInfo_eq g.1
    cases h1 : env₁.find? g.1 with
    | none => rw [h1] at hcn; simp at hcn
    | some a =>
      cases h2 : env₂.find? g.1 with
      | none => rw [h1, h2] at hi; rw [h1] at hcn; cases a <;> simp_all
      | some b =>
        rw [h1, h2] at hi; rw [h1] at hcn
        cases a <;> cases b <;> simp_all
        exact hc g.1 g.2 hg cn (by rw [h2]; exact hcn) cvCj nFj (h.find?_nonThm_mp hfC rfl) he

private theorem EnvThmEquiv.nestCtorOriginJ_iff {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂)
    {grp : List (Key md × Expr md)} {c : ConstantVal md × Nat} :
    NestCtorOriginJ env₁ grp c ↔ NestCtorOriginJ env₂ grp c := by
  unfold NestCtorOriginJ
  constructor <;> rintro ⟨g, hg, cvG, capsG, hfG, cn, hcn, nPc', hfC, he⟩
  · exact ⟨g, hg, cvG, capsG, h.find?_nonThm_mp hfG rfl,
      cn, hcn, nPc', h.find?_nonThm_mp hfC rfl, he⟩
  · exact ⟨g, hg, cvG, capsG, h.find?_nonThm_mpr hfG rfl,
      cn, hcn, nPc', h.find?_nonThm_mpr hfC rfl, he⟩

private theorem EnvThmEquiv.auxNestedOcc?_eq {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂)
    (names : List (Key md)) (e : Expr md) :
    auxNestedOcc? env₁.find? names e = auxNestedOcc? env₂.find? names e := by
  unfold auxNestedOcc?
  cases e.getAppFn <;> try rfl
  rename_i I us
  dsimp only
  split
  · rfl
  · exact h.find?_ind_match_eq I _ none

private theorem EnvThmEquiv.auxNestedScan_eq {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂)
    (names : List (Key md)) :
    ∀ (e : Expr md) (acc : Option (List (AuxClassEntry md))),
      auxNestedScan env₁.find? names e acc = auxNestedScan env₂.find? names e acc := by
  intro e
  induction e with
  | app g a ihg iha =>
    intro acc
    cases acc with
    | none => rfl
    | some acc =>
      unfold auxNestedScan
      by_cases hm : (Expr.app g a).mentionsAnyConstMemo names = true
      · rw [if_pos hm, if_pos hm, h.auxNestedOcc?_eq names (.app g a)]
        cases auxNestedOcc? env₂.find? names (.app g a) with
        | some _ => rfl
        | none => rw [ihg (some acc), iha (auxNestedScan env₂.find? names g (some acc))]
      · rw [if_neg hm, if_neg hm]
  | lam t b _ iht ihb =>
    intro acc
    cases acc with
    | none => rfl
    | some acc =>
      unfold auxNestedScan
      split
      · rw [iht (some acc), ihb (auxNestedScan env₂.find? names t (some acc))]
      · rfl
  | forallE t b _ iht ihb =>
    intro acc
    cases acc with
    | none => rfl
    | some acc =>
      unfold auxNestedScan
      split
      · rw [iht (some acc), ihb (auxNestedScan env₂.find? names t (some acc))]
      · rfl
  | letE t v b _ iht ihv ihb =>
    intro acc
    cases acc with
    | none => rfl
    | some acc =>
      unfold auxNestedScan
      split
      · rw [iht (some acc), ihv (auxNestedScan env₂.find? names t (some acc)),
            ihb (auxNestedScan env₂.find? names v (auxNestedScan env₂.find? names t (some acc)))]
      · rfl
  | proj _ _ x ihx =>
    intro acc
    cases acc with
    | none => rfl
    | some acc =>
      unfold auxNestedScan
      split
      · exact ihx (some acc)
      · rfl
  | bvar _ | fvar _ _ | sort _ | const _ _ | lit _ =>
    intro acc; cases acc <;> rfl

private theorem EnvThmEquiv.auxNestedScanList_eq {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂)
    (names : List (Key md)) (bodies : List (Expr md)) (acc : Option (List (AuxClassEntry md))) :
    auxNestedScanList env₁.find? names bodies acc = auxNestedScanList env₂.find? names bodies acc := by
  induction bodies generalizing acc with
  | nil => rfl
  | cons b rest ih =>
    unfold auxNestedScanList
    rw [h.auxNestedScan_eq names b acc, ih]

private theorem EnvThmEquiv.auxNestedWalk_eq {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂)
    (names : List (Key md)) :
    ∀ (fuel i : Nat) (acc : List (AuxClassEntry md)),
      auxNestedWalk env₁.find? names fuel i acc = auxNestedWalk env₂.find? names fuel i acc
  | 0, _, _ => rfl
  | fuel + 1, i, acc => by
    unfold auxNestedWalk
    cases hget : acc[i]? with
    | none => rfl
    | some e =>
      dsimp only
      have hcb : auxEntryCtorBodies env₁.find? e = auxEntryCtorBodies env₂.find? e := by
        unfold auxEntryCtorBodies
        have hgo : ∀ (cvIlps : List LevelParam) (cs : List (Key md)),
            cs.mapM (fun cn => match env₁.find? cn with
              | some (.ctorInfo cvC _ _) => instPisWith e.ds (cvC.type.instantiateLevelParams cvIlps e.lvls)
              | _ => none) =
            cs.mapM (fun cn => match env₂.find? cn with
              | some (.ctorInfo cvC _ _) => instPisWith e.ds (cvC.type.instantiateLevelParams cvIlps e.lvls)
              | _ => none) := by
          intro cvIlps cs
          induction cs with
          | nil => rfl
          | cons cn rest ih =>
            simp only [List.mapM_cons]
            have hc : (match env₁.find? cn with
                | some (.ctorInfo cvC _ _) => instPisWith e.ds (cvC.type.instantiateLevelParams cvIlps e.lvls)
                | _ => none) =
              (match env₂.find? cn with
                | some (.ctorInfo cvC _ _) => instPisWith e.ds (cvC.type.instantiateLevelParams cvIlps e.lvls)
                | _ => none) := by
              have hci := h.find?_ctorInfo_eq cn
              cases h1 : env₁.find? cn with
              | none =>
                cases h2 : env₂.find? cn with
                | none => rfl
                | some b => rw [h1, h2] at hci; cases b <;> simp_all
              | some a =>
                cases h2 : env₂.find? cn with
                | none => rw [h1, h2] at hci; cases a <;> simp_all
                | some b => rw [h1, h2] at hci; cases a <;> cases b <;> simp_all
            rw [hc, ih]
        have hi := h.find?_indInfo_eq e.ind
        cases h1 : env₁.find? e.ind with
        | none =>
          cases h2 : env₂.find? e.ind with
          | none => rfl
          | some b => rw [h1, h2] at hi; cases b <;> simp_all
        | some a =>
          cases h2 : env₂.find? e.ind with
          | none => rw [h1, h2] at hi; cases a <;> simp_all
          | some b =>
            rw [h1, h2] at hi
            cases a <;> cases b <;> simp_all
            exact hgo _ _
      rw [hcb]
      cases auxEntryCtorBodies env₂.find? e with
      | none => rfl
      | some bs =>
        dsimp only
        rw [h.auxNestedScanList_eq names bs (some acc)]
        cases auxNestedScanList env₂.find? names bs (some acc) with
        | none => rfl
        | some acc' => exact h.auxNestedWalk_eq names fuel (i + 1) acc'

private theorem EnvThmEquiv.targetCtorsOf_eq {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂)
    (I : Key md) : targetCtorsOf (mkFEnv env₁) I = targetCtorsOf (mkFEnv env₂) I := by
  unfold targetCtorsOf
  have hc : ∀ (cs : List (Key md)),
      cs.mapM (fun cn => (env₁.find? cn).bind (nestCtorEntry I)) =
      cs.mapM (fun cn => (env₂.find? cn).bind (nestCtorEntry I)) := by
    intro cs
    induction cs with
    | nil => rfl
    | cons cn rest ih =>
      simp only [List.mapM_cons]
      have h1 : (env₁.find? cn).bind (nestCtorEntry I) =
          (env₂.find? cn).bind (nestCtorEntry I) := by
        have hci := h.find?_ctorInfo_eq cn
        cases hf1 : env₁.find? cn with
        | none =>
          cases hf2 : env₂.find? cn with
          | none => rfl
          | some b => rw [hf1, hf2] at hci; cases b <;> simp_all [nestCtorEntry]
        | some a =>
          cases hf2 : env₂.find? cn with
          | none => rw [hf1, hf2] at hci; cases a <;> simp_all [nestCtorEntry]
          | some b =>
            rw [hf1, hf2] at hci
            cases a <;> cases b <;> simp_all [nestCtorEntry]
      rw [h1, ih]
  have hi := h.find?_indInfo_eq I
  rw [mkFEnv_find?_fun, mkFEnv_find?_fun]
  cases hf1 : env₁.find? I with
  | none =>
    cases hf2 : env₂.find? I with
    | none => rfl
    | some b => rw [hf1, hf2] at hi; cases b <;> simp_all
  | some a =>
    cases hf2 : env₂.find? I with
    | none => rw [hf1, hf2] at hi; cases a <;> simp_all
    | some b =>
      rw [hf1, hf2] at hi
      cases a <;> cases b <;> simp_all

private theorem EnvThmEquiv.sumRules_eq {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂)
    (recName : Key md) (nP mI rP : Nat) (recTy : Expr md) :
    ∀ (cs : List (ConstantVal md × Nat)) (rhss : List (Expr md)),
      sumRules env₁.find? recName nP mI rP recTy cs rhss =
        sumRules env₂.find? recName nP mI rP recTy cs rhss := by
  have hk : ∀ ctor, recRuleKOf env₁.find? ctor = recRuleKOf env₂.find? ctor := by
    intro ctor; unfold recRuleKOf
    have hc := h.find?_ctorInfo_eq ctor
    cases h1 : env₁.find? ctor with
    | none =>
      cases h2 : env₂.find? ctor with
      | none => rfl
      | some b => rw [h1, h2] at hc; cases b <;> simp_all
    | some a =>
      cases h2 : env₂.find? ctor with
      | none => rw [h1, h2] at hc; cases a <;> simp_all
      | some b =>
        rw [h1, h2] at hc
        cases a <;> cases b <;> simp_all
        obtain ⟨rfl, rfl, rfl⟩ := hc
        rename_i cvj _ _
        cases hfn : (cvj.type.piResult).getAppFn with
        | const T _ =>
          have hi := h.find?_indInfo_eq T
          cases hi1 : env₁.find? T with
          | none =>
            cases hi2 : env₂.find? T with
            | none => simp only [hi1, hi2]
            | some d => rw [hi1, hi2] at hi; cases d <;> simp_all
          | some c =>
            cases hi2 : env₂.find? T with
            | none => rw [hi1, hi2] at hi; cases c <;> simp_all
            | some d => rw [hi1, hi2] at hi; cases c <;> cases d <;> simp_all
        | _ => simp only
  have heta : ∀ T ctor, recRuleEtaOf env₁.find? T ctor = recRuleEtaOf env₂.find? T ctor := by
    intro T ctor; unfold recRuleEtaOf
    have hc := h.find?_ctorInfo_eq ctor
    cases h1 : env₁.find? ctor with
    | none =>
      cases h2 : env₂.find? ctor with
      | none => rfl
      | some b => rw [h1, h2] at hc; cases b <;> simp_all
    | some a =>
      cases h2 : env₂.find? ctor with
      | none => rw [h1, h2] at hc; cases a <;> simp_all
      | some b =>
        rw [h1, h2] at hc
        cases a <;> cases b <;> simp_all
        obtain ⟨rfl, rfl, rfl⟩ := hc
        rename_i cvj _ _
        cases hfn : (cvj.type.piResult).getAppFn with
        | const T' _ =>
          have hi := h.find?_indInfo_eq T'
          cases hi1 : env₁.find? T' with
          | none =>
            cases hi2 : env₂.find? T' with
            | none => simp only [hi1, hi2]
            | some d => rw [hi1, hi2] at hi; cases d <;> simp_all
          | some c =>
            cases hi2 : env₂.find? T' with
            | none => rw [hi1, hi2] at hi; cases c <;> simp_all
            | some d => rw [hi1, hi2] at hi; cases c <;> cases d <;> simp_all
        | _ => simp only
  intro cs rhss
  induction cs generalizing rhss with
  | nil => rfl
  | cons c rest ih =>
    cases rhss with
    | nil => rfl
    | cons rhs rrest =>
      unfold sumRules recRuleBits
      rw [hk c.1.name, heta recName c.1.name, ih rrest]

private theorem EnvThmEquiv.tgtStoredRules_eq {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂)
    {res₁ res₂ : Expr md → Bool} (hres : res₁ = res₂)
    (cv : ConstantVal md) (mI rP : Nat) (M : TargetMajor md) (rhss : List (Expr md)) :
    tgtStoredRules env₁.find? res₁ cv mI rP M rhss =
      tgtStoredRules env₂.find? res₂ cv mI rP M rhss := by
  unfold tgtStoredRules
  rw [h.sumRules_eq cv.name M.nPc mI rP cv.type M.ctors rhss, hres]

private theorem EnvThmEquiv.consBlockRecsT_eq {envF₁ envF₂ env₁ env₂ : Env md}
    (hF : EnvThmEquiv envF₁ envF₂) (p : BlockShape md) :
    ∀ (m : Nat) (out : List (ConstantVal md × TargetMajor md × List (Expr md)))
      (a : List (ConstantInfo md)),
      consBlockRecsT envF₁.find? (fun e => e.constsResolve envF₁) p m out ⟨a ++ env₁.consts⟩ =
        ⟨(consBlockRecsT envF₁.find? (fun e => e.constsResolve envF₁) p m out ⟨a⟩).consts ++ env₁.consts⟩ ∧
      consBlockRecsT envF₂.find? (fun e => e.constsResolve envF₂) p m out ⟨a ++ env₂.consts⟩ =
        ⟨(consBlockRecsT envF₁.find? (fun e => e.constsResolve envF₁) p m out ⟨a⟩).consts ++ env₂.consts⟩
  | _, [], _ => ⟨rfl, rfl⟩
  | m, (cv, M, rhss) :: rest, a => by
    have h2 : (fun e : Expr md => e.constsResolve envF₁) = (fun e : Expr md => e.constsResolve envF₂) :=
      funext (fun e => hF.constsResolve_eq e)
    have h1 := hF.tgtStoredRules_eq h2 cv (p.majorIdxAt m) (p.rulePrefixAt m) M rhss
    unfold consBlockRecsT
    have hrec := hF.consBlockRecsT_eq (env₁ := env₁) (env₂ := env₂) p (m + 1) rest
      (.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m)
        (tgtStoredRules envF₁.find? (fun e => e.constsResolve envF₁) cv (p.majorIdxAt m) (p.rulePrefixAt m) M rhss) :: a)
    refine ⟨hrec.1, ?_⟩
    rw [← h1]
    exact hrec.2

private theorem EnvThmEquiv.blockTablesRunJ_of {env₁ env₂ : Env md} (p : BlockShape md)
    {xs : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level))}
    {e₁ e₁' : Env md} (h : EnvThmEquiv env₁ env₂)
    (hr : BlockTablesRunJ p xs e₁ e₁') :
    ∀ {a : List (ConstantInfo md)}, e₁ = ⟨a ++ env₁.consts⟩ →
      ∃ added, e₁' = ⟨added ++ env₁.consts⟩ ∧
        BlockTablesRunJ p xs ⟨a ++ env₂.consts⟩ ⟨added ++ env₂.consts⟩ := by
  induction hr with
  | nil =>
    intro a ha; exact ⟨a, ha, .nil⟩
  | @cons_table ms cA sorts rest env env' bodies hn hb hsz hall hfn htb hrest ih =>
    intro a ha; subst ha
    have heqA := h.append_same a
    obtain ⟨added, hadded, hrest2⟩ := ih (a := .projInfo _ :: a) rfl
    refine ⟨added, hadded,
      .cons_table hn hb hsz
        (fun b hb' => let ⟨x1, x2, x3, x4⟩ := hall b hb';
          ⟨x1, x2, (heqA.constsResolve_eq b).symm.trans x3, x4⟩)
        (fun j hj => (heqA.find?_eq_none_iff _).mp (hfn j hj))
        ((heqA.find?_eq_none_iff _).mp htb)
        hrest2⟩
  | cons_skip hne _ ih =>
    intro a ha
    obtain ⟨added, hadded, hrest2⟩ := ih ha
    exact ⟨added, hadded, .cons_skip hne hrest2⟩

private theorem nestHoleImg_find_irrel {md : Mode} (p : BlockShape md) (params : List (Expr md))
    (f₁ f₂ : Key md → Option (ConstantInfo md)) :
    ∀ (prog : List (NestHole md)) (i : Nat),
      nestHoleImg (p.nestCtx params f₁) prog i = nestHoleImg (p.nestCtx params f₂) prog i
  | [], _ => rfl
  | _ :: rest, i => by
    unfold nestHoleImg
    have ihfun : nestHoleImg (p.nestCtx params f₁) rest = nestHoleImg (p.nestCtx params f₂) rest :=
      funext (nestHoleImg_find_irrel p params f₁ f₂ rest)
    rw [ihfun]; rfl

private theorem nestCtorNf_find_irrel {md : Mode} (p : BlockShape md) (params : List (Expr md))
    (f₁ f₂ : Key md → Option (ConstantInfo md)) (prog : List (NestHole md)) (hi : Nat)
    (us : List Level) (ds : List (Expr md)) (cv : ConstantVal md)
    (nds : List (Expr md × BinderMeta)) (cur : Expr md) :
    nestCtorNf (p.nestCtx params f₁) prog hi us ds cv nds cur =
      nestCtorNf (p.nestCtx params f₂) prog hi us ds cv nds cur := by
  unfold nestCtorNf
  have hf : nestHoleImg (p.nestCtx params f₁) prog = nestHoleImg (p.nestCtx params f₂) prog :=
    funext (nestHoleImg_find_irrel p params f₁ f₂ prog)
  rw [hf]

private theorem posRunJ_rulesJND_of_thmEquiv {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂)
    {ctx : PosCtxJ md} {rootImgs : List (Expr md)} {inTbl : NestCtorNf md → Prop} :
    (∀ {holeKeys holeImgs dep e nf}
      (_ : PosFieldRunJ Semantics.rulesJND Rules.RedND env₁ ctx rootImgs inTbl holeKeys holeImgs dep e nf),
      PosFieldRunJ rulesJ Rules.Red env₂ ctx rootImgs inTbl holeKeys holeImgs dep e nf) ∧
    (∀ {wpKeys wpImgs nPc us pArgs grp c}
      (_ : PosContCtorRunJ Semantics.rulesJND Rules.RedND env₁ ctx rootImgs inTbl wpKeys wpImgs nPc us pArgs grp c),
      PosContCtorRunJ rulesJ Rules.Red env₂ ctx rootImgs inTbl wpKeys wpImgs nPc us pArgs grp c) ∧
    (∀ {holeKeys holeImgs base nF j cur ords domNfs i hty resArgs}
      (_ : PosTeleRunJ Semantics.rulesJND Rules.RedND env₁ ctx rootImgs inTbl holeKeys holeImgs base nF j cur ords domNfs i hty resArgs),
      PosTeleRunJ rulesJ Rules.Red env₂ ctx rootImgs inTbl holeKeys holeImgs base nF j cur ords domNfs i hty resArgs) := by
  have hx := EnvExtThmBlind.of_thmEquiv h
  have hmeq : ∀ (C : Key md) (cs : List (Key md)),
      cs.mapM (fun n => (env₁.find? n).bind (nestCtorEntry C)) =
      cs.mapM (fun n => (env₂.find? n).bind (nestCtorEntry C)) := by
    intro C cs; induction cs with
    | nil => rfl
    | cons cn rest ihc =>
      simp only [List.mapM_cons, ihc]
      have hci := h.find?_ctorInfo_eq cn
      have hbind : (env₁.find? cn).bind (nestCtorEntry C) =
          (env₂.find? cn).bind (nestCtorEntry C) := by
        cases h1 : env₁.find? cn with
        | none =>
          cases h2 : env₂.find? cn with
          | none => rfl
          | some b => rw [h1, h2] at hci; cases b <;> simp [nestCtorEntry] at hci ⊢
        | some a =>
          cases h2 : env₂.find? cn with
          | none => rw [h1, h2] at hci; cases a <;> simp [nestCtorEntry] at hci ⊢
          | some b =>
            rw [h1, h2] at hci
            cases a <;> cases b <;> simp [nestCtorEntry] at hci ⊢
            obtain ⟨rfl, rfl, rfl⟩ := hci; rfl
      rw [hbind]
  have hcm_tr : ∀ {grp ctors nPc},
      NestCtorsCoverJ env₁ nPc grp ctors → NestCtorsCoverJ env₂ nPc grp ctors :=
    fun hcm => h.nestCtorsCoverJ_iff.mp hcm
  have hlen_tr : ∀ (C : Key md) {n : Nat},
      n = (match env₁.find? C with | some (.indInfo cv _) => cv.type.piBinders.1.length | _ => 0) →
      n = (match env₂.find? C with | some (.indInfo cv _) => cv.type.piBinders.1.length | _ => 0) := by
    intro C n hn
    have hi := h.find?_indInfo_eq C
    cases h1 : env₁.find? C with
    | none =>
      cases h2 : env₂.find? C with
      | none => rw [h1] at hn; exact hn
      | some b => rw [h1, h2] at hi; rw [h1] at hn; cases b <;> simp_all
    | some a =>
      cases h2 : env₂.find? C with
      | none => rw [h1, h2] at hi; rw [h1] at hn; cases a <;> simp_all
      | some b => rw [h1, h2] at hi; rw [h1] at hn; cases a <;> cases b <;> simp_all
  let mf := fun (holeKeys : List (Key md × Nat)) (holeImgs : List (Expr md)) (dep : Nat) (e nf : Expr md)
      (_ : PosFieldRunJ Semantics.rulesJND Rules.RedND env₁ ctx rootImgs inTbl holeKeys holeImgs dep e nf) =>
    PosFieldRunJ rulesJ Rules.Red env₂ ctx rootImgs inTbl holeKeys holeImgs dep e nf
  let mc := fun (wpKeys : List (Key md × Nat)) (wpImgs : List (Expr md)) (nPc : Nat)
      (us : List Level) (pArgs : List (Expr md)) (grp : List (Key md × Expr md)) (c : ConstantVal md × Nat)
      (_ : PosContCtorRunJ Semantics.rulesJND Rules.RedND env₁ ctx rootImgs inTbl wpKeys wpImgs nPc us pArgs grp c) =>
    PosContCtorRunJ rulesJ Rules.Red env₂ ctx rootImgs inTbl wpKeys wpImgs nPc us pArgs grp c
  let mt := fun (holeKeys : List (Key md × Nat)) (holeImgs : List (Expr md)) (base nF j : Nat)
      (cur : Expr md) (ords : List Bool) (domNfs : List (Expr md)) (i : Nat) (hty : Expr md) (resArgs : List (Expr md))
      (_ : PosTeleRunJ Semantics.rulesJND Rules.RedND env₁ ctx rootImgs inTbl holeKeys holeImgs base nF j cur ords domNfs i hty resArgs) =>
    PosTeleRunJ rulesJ Rules.Red env₂ ctx rootImgs inTbl holeKeys holeImgs base nF j cur ords domNfs i hty resArgs
  refine ⟨?_, ?_, ?_⟩
  · intro holeKeys holeImgs dep e nf hr
    exact @PosFieldRunJ.rec md Semantics.rulesJND Rules.RedND env₁ ctx rootImgs inTbl mf mc mt
      (fun hw hmf hnf => .const (hw.elim Or.inl (fun w => Or.inr (Rules.redND_to_red hx w))) hmf hnf)
      (fun hw hmf hnf _ ih => .pi (Rules.redND_to_red hx hw) hmf hnf ih)
      (fun hw hlo hmem hlen hargs =>
        .hole (Rules.redND_to_red hx hw) hlo hmem (hlen_tr _ hlen) hargs)
      (fun hw hf hnq hnc hnp hl hiargs hpargs hwp hpf hgrp hgm hcm _ hnpc har hinf ih =>
        .cont (Rules.redND_to_red hx hw)
          (h.find?_nonThm_mp hf rfl) hnq hnc hnp hl hiargs hpargs hwp hpf
          (let ⟨C₀, cv₀, caps₀, hf₀, hm, hg⟩ := hgrp;
            ⟨C₀, cv₀, caps₀, h.find?_nonThm_mp hf₀ rfl, hm, hg⟩)
          (fun i hi =>
            let ⟨cvM, capsM, sM, ibs, hfM, hl', hinst, hpib, hbbs, hs⟩ := hgm i hi;
            ⟨cvM, capsM, sM, ibs, h.find?_nonThm_mp hfM rfl, hl', hinst, hpib, hbbs, hs⟩)
          (hcm_tr hcm) ih
          (by
            obtain ⟨csC, hmap, hnp', hall⟩ := hnpc
            refine ⟨csC, by rw [← hmeq]; exact hmap, hnp', fun g hg cvM capsM hfM cn hcn => ?_⟩
            obtain ⟨cvCj, nPc', nFj, hfC, he⟩ :=
              hall g hg cvM capsM (h.find?_nonThm_mpr hfM rfl) cn hcn
            exact ⟨cvCj, nPc', nFj, h.find?_nonThm_mp hfC rfl, he⟩)
          har
          (let ⟨t, ht⟩ := hinf; ⟨t, Rules.inferND_to_infer hx ht⟩))
      (fun hcr hinf hsr _ hdm hrm hbl htbl ih =>
        .mk hcr (Rules.inferND_to_infer hx hinf) (Rules.redND_to_red hx hsr) ih hdm hrm hbl htbl)
      (fun heq hargs => .nil heq hargs)
      (fun hcur _ hord hnu _ ihf iht => .cons hcur ihf hord hnu iht)
      holeKeys holeImgs dep e nf hr
  · intro wpKeys wpImgs nPc us pArgs grp c hr
    exact @PosContCtorRunJ.rec md Semantics.rulesJND Rules.RedND env₁ ctx rootImgs inTbl mf mc mt
      (fun hw hmf hnf => .const (hw.elim Or.inl (fun w => Or.inr (Rules.redND_to_red hx w))) hmf hnf)
      (fun hw hmf hnf _ ih => .pi (Rules.redND_to_red hx hw) hmf hnf ih)
      (fun hw hlo hmem hlen hargs =>
        .hole (Rules.redND_to_red hx hw) hlo hmem (hlen_tr _ hlen) hargs)
      (fun hw hf hnq hnc hnp hl hiargs hpargs hwp hpf hgrp hgm hcm _ hnpc har hinf ih =>
        .cont (Rules.redND_to_red hx hw)
          (h.find?_nonThm_mp hf rfl) hnq hnc hnp hl hiargs hpargs hwp hpf
          (let ⟨C₀, cv₀, caps₀, hf₀, hm, hg⟩ := hgrp;
            ⟨C₀, cv₀, caps₀, h.find?_nonThm_mp hf₀ rfl, hm, hg⟩)
          (fun i hi =>
            let ⟨cvM, capsM, sM, ibs, hfM, hl', hinst, hpib, hbbs, hs⟩ := hgm i hi;
            ⟨cvM, capsM, sM, ibs, h.find?_nonThm_mp hfM rfl, hl', hinst, hpib, hbbs, hs⟩)
          (hcm_tr hcm) ih
          (by
            obtain ⟨csC, hmap, hnp', hall⟩ := hnpc
            refine ⟨csC, by rw [← hmeq]; exact hmap, hnp', fun g hg cvM capsM hfM cn hcn => ?_⟩
            obtain ⟨cvCj, nPc', nFj, hfC, he⟩ :=
              hall g hg cvM capsM (h.find?_nonThm_mpr hfM rfl) cn hcn
            exact ⟨cvCj, nPc', nFj, h.find?_nonThm_mp hfC rfl, he⟩)
          har
          (let ⟨t, ht⟩ := hinf; ⟨t, Rules.inferND_to_infer hx ht⟩))
      (fun hcr hinf hsr _ hdm hrm hbl htbl ih =>
        .mk hcr (Rules.inferND_to_infer hx hinf) (Rules.redND_to_red hx hsr) ih hdm hrm hbl htbl)
      (fun heq hargs => .nil heq hargs)
      (fun hcur _ hord hnu _ ihf iht => .cons hcur ihf hord hnu iht)
      wpKeys wpImgs nPc us pArgs grp c hr
  · intro holeKeys holeImgs base nF j cur ords domNfs i hty resArgs hr
    exact @PosTeleRunJ.rec md Semantics.rulesJND Rules.RedND env₁ ctx rootImgs inTbl mf mc mt
      (fun hw hmf hnf => .const (hw.elim Or.inl (fun w => Or.inr (Rules.redND_to_red hx w))) hmf hnf)
      (fun hw hmf hnf _ ih => .pi (Rules.redND_to_red hx hw) hmf hnf ih)
      (fun hw hlo hmem hlen hargs =>
        .hole (Rules.redND_to_red hx hw) hlo hmem (hlen_tr _ hlen) hargs)
      (fun hw hf hnq hnc hnp hl hiargs hpargs hwp hpf hgrp hgm hcm _ hnpc har hinf ih =>
        .cont (Rules.redND_to_red hx hw)
          (h.find?_nonThm_mp hf rfl) hnq hnc hnp hl hiargs hpargs hwp hpf
          (let ⟨C₀, cv₀, caps₀, hf₀, hm, hg⟩ := hgrp;
            ⟨C₀, cv₀, caps₀, h.find?_nonThm_mp hf₀ rfl, hm, hg⟩)
          (fun i hi =>
            let ⟨cvM, capsM, sM, ibs, hfM, hl', hinst, hpib, hbbs, hs⟩ := hgm i hi;
            ⟨cvM, capsM, sM, ibs, h.find?_nonThm_mp hfM rfl, hl', hinst, hpib, hbbs, hs⟩)
          (hcm_tr hcm) ih
          (by
            obtain ⟨csC, hmap, hnp', hall⟩ := hnpc
            refine ⟨csC, by rw [← hmeq]; exact hmap, hnp', fun g hg cvM capsM hfM cn hcn => ?_⟩
            obtain ⟨cvCj, nPc', nFj, hfC, he⟩ :=
              hall g hg cvM capsM (h.find?_nonThm_mpr hfM rfl) cn hcn
            exact ⟨cvCj, nPc', nFj, h.find?_nonThm_mp hfC rfl, he⟩)
          har
          (let ⟨t, ht⟩ := hinf; ⟨t, Rules.inferND_to_infer hx ht⟩))
      (fun hcr hinf hsr _ hdm hrm hbl htbl ih =>
        .mk hcr (Rules.inferND_to_infer hx hinf) (Rules.redND_to_red hx hsr) ih hdm hrm hbl htbl)
      (fun heq hargs => .nil heq hargs)
      (fun hcur _ hord hnu _ ihf iht => .cons hcur ihf hord hnu iht)
      holeKeys holeImgs base nF j cur ords domNfs i hty resArgs hr

private theorem posContCtorRunJ_rulesJND_of_thmEquiv {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂)
    {ctx : PosCtxJ md} {rootImgs : List (Expr md)} {inTbl : NestCtorNf md → Prop}
    {wpKeys : List (Key md × Nat)} {wpImgs : List (Expr md)} {nPc : Nat}
    {us : List Level} {pArgs : List (Expr md)} {grp : List (Key md × Expr md)}
    {c : ConstantVal md × Nat}
    (hr : PosContCtorRunJ Semantics.rulesJND Rules.RedND env₁ ctx rootImgs inTbl wpKeys wpImgs nPc us pArgs grp c) :
    PosContCtorRunJ rulesJ Rules.Red env₂ ctx rootImgs inTbl wpKeys wpImgs nPc us pArgs grp c :=
  (posRunJ_rulesJND_of_thmEquiv h).2.1 hr

private theorem posTeleRunJ_rulesJND_of_thmEquiv {env₁ env₂ : Env md} (h : EnvThmEquiv env₁ env₂)
    {ctx : PosCtxJ md} {rootImgs : List (Expr md)} {inTbl : NestCtorNf md → Prop}
    {holeKeys : List (Key md × Nat)} {holeImgs : List (Expr md)} {base nF j i : Nat}
    {cur hty : Expr md} {ords : List Bool} {domNfs resArgs : List (Expr md)}
    (hr : PosTeleRunJ Semantics.rulesJND Rules.RedND env₁ ctx rootImgs inTbl holeKeys holeImgs base nF j cur ords domNfs i hty resArgs) :
    PosTeleRunJ rulesJ Rules.Red env₂ ctx rootImgs inTbl holeKeys holeImgs base nF j cur ords domNfs i hty resArgs :=
  (posRunJ_rulesJND_of_thmEquiv h).2.2 hr

private theorem constantValCheckJ_rulesJND_of_thmEquiv {env₁ env₂ : Env md}
    (h : EnvThmEquiv env₁ env₂) {cv cv' : ConstantVal md}
    (hr : ConstantValCheckJ Semantics.rulesJND env₁ cv cv') :
    ConstantValCheckJ rulesJ env₂ cv cv' := by
  have hx := EnvExtThmBlind.of_thmEquiv h
  obtain ⟨ty, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, st, u, hi, hs⟩, rfl⟩ := hr
  exact ⟨ty, ⟨by rw [← h.find?_isNone]; exact h1, h2, h3, h4, h5, h6, h7, h8,
    by rw [← h.constsResolve_eq]; exact h9, st, u, Rules.inferND_to_infer hx hi, Rules.redND_to_red hx hs⟩, rfl⟩

private theorem structDomsJ_rulesJND_of_thmEquiv {env₁ env₂ : Env md}
    (h : EnvThmEquiv env₁ env₂) {off : Nat} {fvs doms : List (Expr md)} {n : Nat}
    (hr : StructDomsJ Semantics.rulesJND env₁ off fvs doms n) :
    StructDomsJ rulesJ env₂ off fvs doms n := fun i hi =>
  let ⟨a, b, ha, hb, hd⟩ := hr i hi
  ⟨a, b, ha, hb, Rules.defEqND_to_defEq (EnvExtThmBlind.of_thmEquiv h) hd⟩

private theorem fieldSortsJ_rulesJND_of_thmEquiv {env₁ env₂ : Env md}
    (h : EnvThmEquiv env₁ env₂) {isProp large : Bool} {s : Level} {nP : Nat}
    {fvs idxArgs : List (Expr md)} {n : Nat} {sorts : List Level}
    (hr : FieldSortsJ Semantics.rulesJND env₁ isProp large s nP fvs idxArgs n sorts) :
    FieldSortsJ rulesJ env₂ isProp large s nP fvs idxArgs n sorts := by
  have hx := EnvExtThmBlind.of_thmEquiv h
  refine ⟨hr.1, fun i hi => ?_⟩
  obtain ⟨fv, ty, u, hfv, hs, hinf, hsr, hle, hsub⟩ := hr.2 i hi
  exact ⟨fv, ty, u, hfv, hs, Rules.inferND_to_infer hx hinf, Rules.redND_to_red hx hsr, hle, hsub⟩

private theorem blockFieldSortsJ_rulesJND_of_thmEquiv {env₁ env₂ : Env md}
    (h : EnvThmEquiv env₁ env₂) {isProp : Bool} {s : Level} {nP : Nat}
    {fvs idxArgs : List (Expr md)} {n : Nat} {sorts : List Level} {sub : Bool}
    (hr : BlockFieldSortsJ Semantics.rulesJND env₁ isProp s nP fvs idxArgs n sorts sub) :
    BlockFieldSortsJ rulesJ env₂ isProp s nP fvs idxArgs n sorts sub := by
  have hx := EnvExtThmBlind.of_thmEquiv h
  refine ⟨hr.1, fun i hi => ?_⟩
  obtain ⟨fv, ty, u, hfv, hs, hinf, hsr, hle, hsub⟩ := hr.2 i hi
  exact ⟨fv, ty, u, hfv, hs, Rules.inferND_to_infer hx hinf, Rules.redND_to_red hx hsr, hle, hsub⟩

private theorem nestProgOk_rulesJND_of_thmEquiv {env₁ env₂ : Env md}
    (h : EnvThmEquiv env₁ env₂) {ctx : NestCtx md} {prog : List (NestHole md)}
    (hr : NestProgOk Semantics.rulesJND env₁ ctx prog) :
    NestProgOk rulesJ env₂ ctx prog := by
  induction hr with
  | nil => exact .nil
  | frame _ hds hg hinf ih =>
    exact .frame ih hds (h.nestGroupJ_iff.mp hg) (Rules.inferND_to_infer (EnvExtThmBlind.of_thmEquiv h) hinf)

private theorem fa2_imp_local {α β : Type} {R S : α → β → Prop} (f : ∀ a b, R a b → S a b) :
    ∀ {xs : List α} {ys : List β}, Forall₂ R xs ys → Forall₂ S xs ys
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (f _ _ h) (fa2_imp_local f t)

/-- Transfer any theorem-blind `DeclUniformRunJ rulesJND Rules.RedND` across `EnvThmEquiv`
into full `(rulesJ, Rules.Red)` with the exact same `added` constant prefix! -/
private theorem declUniformRunJ_rulesJND_of_thmEquiv {env₁ env₂ : Env md}
    (h : EnvThmEquiv env₁ env₂) {block : List (ConstantInfo md)} {nP : Nat}
    {added : List (ConstantInfo md)}
    (hr : DeclUniformRunJ Semantics.rulesJND Rules.RedND env₁ block nP ⟨added ++ env₁.consts⟩) :
    DeclUniformRunJ rulesJ Rules.Red env₂ block nP ⟨added ++ env₂.consts⟩ := by
  obtain ⟨w, hw⟩ := hr
  have hI_eq : EnvThmEquiv w.env₁ (consBlockInds w.p₁ (blockRawRec w.p₀) w.cvTas 0 env₂) := by
    rw [hw.inds_ok.env_eq]
    exact EnvThmEquiv.consBlockInds_thmEquiv w.p₁ (blockRawRec w.p₀) w.cvTas 0 h
  have hxI := EnvExtThmBlind.of_thmEquiv hI_eq
  let envI₂ := consBlockInds w.p₁ (blockRawRec w.p₀) w.cvTas 0 env₂
  let envC₁ := consBlockCtors w.p₁.nP w.ctorsAs w.env₁
  let envC₂ := consBlockCtors w.p₁.nP w.ctorsAs envI₂
  have hC_eq : EnvThmEquiv envC₁ envC₂ :=
    EnvThmEquiv.consBlockCtors_thmEquiv w.p₁.nP w.ctorsAs hI_eq
  have hxC := EnvExtThmBlind.of_thmEquiv hC_eq
  let envR₁ := genRecEnvR w.p₁ w.g.cls w.cvGs w.rd.recCls envC₁
  let envR₂ := genRecEnvR w.p₁ w.g.cls w.cvGs w.rd.recCls envC₂
  have hR_eq : EnvThmEquiv envR₁ envR₂ :=
    EnvThmEquiv.consBlockRecsBare_thmEquiv w.p₁ 0 _ hC_eq
  have hxR := EnvExtThmBlind.of_thmEquiv hR_eq
  have hI_app : ∃ aI, w.env₁ = ⟨aI ++ env₁.consts⟩ ∧ envI₂ = ⟨aI ++ env₂.consts⟩ := by
    have hgo : ∀ (cvTas : List (ConstantVal md)) (i : Nat) (a : List (ConstantInfo md)),
        ∃ a', consBlockInds w.p₁ (blockRawRec w.p₀) cvTas i ⟨a ++ env₁.consts⟩ = ⟨a' ++ env₁.consts⟩ ∧
              consBlockInds w.p₁ (blockRawRec w.p₀) cvTas i ⟨a ++ env₂.consts⟩ = ⟨a' ++ env₂.consts⟩ := by
      intro cvTas; induction cvTas with
      | nil => intro i a; exact ⟨a, rfl, rfl⟩
      | cons cvTa rest ih =>
        intro i a; unfold consBlockInds
        exact ih (i + 1) (.indInfo cvTa (blockCapsAt w.p₁ i (blockRawRec w.p₀)) :: a)
    rw [hw.inds_ok.env_eq]
    simpa only [List.nil_append] using hgo w.cvTas 0 []
  obtain ⟨aI, haI1, haI2⟩ := hI_app
  have hC_app : ∃ aC, envC₁ = ⟨aC ++ env₁.consts⟩ ∧ envC₂ = ⟨aC ++ env₂.consts⟩ := by
    have hgs : ∀ (cs : List (ConstantVal md × Nat)) (a : List (ConstantInfo md)),
        ∃ a', consSumCtors w.p₁.nP cs ⟨a ++ env₁.consts⟩ = ⟨a' ++ env₁.consts⟩ ∧
              consSumCtors w.p₁.nP cs ⟨a ++ env₂.consts⟩ = ⟨a' ++ env₂.consts⟩ := by
      intro cs; induction cs with
      | nil => intro a; exact ⟨a, rfl, rfl⟩
      | cons c rest ih =>
        intro a; unfold consSumCtors
        exact ih (.ctorInfo c.1 w.p₁.nP c.2 :: a)
    have hgb : ∀ (css : List (List (ConstantVal md × Nat))) (a : List (ConstantInfo md)),
        ∃ a', consBlockCtors w.p₁.nP css ⟨a ++ env₁.consts⟩ = ⟨a' ++ env₁.consts⟩ ∧
              consBlockCtors w.p₁.nP css ⟨a ++ env₂.consts⟩ = ⟨a' ++ env₂.consts⟩ := by
      intro css; induction css with
      | nil => intro a; exact ⟨a, rfl, rfl⟩
      | cons cs rest ih =>
        intro a; obtain ⟨a1, h1, h2⟩ := hgs cs a
        unfold consBlockCtors; rw [h1, h2]; exact ih a1
    dsimp only [envC₁, envC₂]; rw [haI1, haI2]; exact hgb w.ctorsAs aI
  obtain ⟨aC, haC1, haC2⟩ := hC_app
  obtain ⟨hrc1, hrc2⟩ := hC_eq.consBlockRecsT_eq (env₁ := env₁) (env₂ := env₂) w.p₁ 0 w.out aC
  rw [← haC1] at hrc1; rw [← haC2] at hrc2
  refine ⟨{ w with env₁ := envI₂ }, ?_⟩
  refine {
    parts_ok := hw.parts_ok
    ctors_nodup := hw.ctors_nodup
    members_nodup := hw.members_nodup
    no_bool_true := hw.no_bool_true
    no_bool_false := hw.no_bool_false
    inds_ok := {
      k_pos := hw.inds_ok.k_pos
      len_eq := hw.inds_ok.len_eq
      sorts_len := hw.inds_ok.sorts_len
      head_sort := hw.inds_ok.head_sort
      members_ok := fun i ms cvTa s h1 h2 h3 =>
        let ⟨rawTy, bs, hccv, hst, hev⟩ := hw.inds_ok.members_ok i ms cvTa s h1 h2 h3
        ⟨rawTy, bs, constantValCheckJ_rulesJND_of_thmEquiv h hccv, hst, hev⟩
      agree_doms := fun i cvTa0 cvTa h0 hi hpos =>
        let ⟨tq0, tq, hq0, hq, hlen, hdoms⟩ := hw.inds_ok.agree_doms i cvTa0 cvTa h0 hi hpos
        ⟨tq0, tq, hq0, hq, hlen, structDomsJ_rulesJND_of_thmEquiv h hdoms⟩
      env_eq := rfl
    }
    ctors_ok := by
      refine ⟨hw.ctors_ok.1, hw.ctors_ok.2.1, fun mi ms cvTa csA ss h1 h2 h3 h4 => ?_⟩
      obtain ⟨hl1, hl2, hall⟩ := hw.ctors_ok.2.2 mi ms cvTa csA ss h1 h2 h3 h4
      refine ⟨hl1, hl2, fun ci c cA sorts hmc hcc hsc => ?_⟩
      obtain ⟨hnf, sub, hsub, hccv, hres, cq, tq, xq, hcq, htq, hdoms, hxq, hfn, htk, hlen, hfd, hidx, hsorts⟩ :=
        hall ci c cA sorts hmc hcc hsc
      exact ⟨hnf, sub, hsub,
        constantValCheckJ_rulesJND_of_thmEquiv hI_eq hccv, hres,
        cq, tq, xq, hcq, htq, structDomsJ_rulesJND_of_thmEquiv hI_eq hdoms, hxq, hfn, htk, hlen,
        fun x hx => by rw [← hI_eq.constsResolve_eq]; exact hfd x hx,
        fun e he => ⟨by rw [← h.constsResolve_eq]; exact (hidx e he).1, (hidx e he).2⟩,
        blockFieldSortsJ_rulesJND_of_thmEquiv hI_eq hsorts⟩
    params_ok := hw.params_ok
    holes_ok := by rw [← hI_eq.nestHoles_eq]; exact hw.holes_ok
    nest_raw_ok := fun ms hms c hc => by
      have := hw.nest_raw_ok ms hms c hc
      rwa [hI_eq.nestUniformOk_eq] at this
    nest_ann_ok := fun csA hcs cA hc => by
      have := hw.nest_ann_ok csA hcs cA hc
      rwa [hI_eq.nestUniformOk_eq] at this
    posCtx_eq := hw.posCtx_eq
    ctors_pos := fun mi csA hcs ci cA hc => by
      obtain ⟨openedCur, tyC, sC, ords, domNfs, idx, hty, resArgs, hcr, hinf, hsr, hpt, hdm, hrm,
        absBms, xqAbs, absSorts, hbl, hop, hbfs⟩ := hw.ctors_pos mi csA hcs ci cA hc
      exact ⟨openedCur, tyC, sC, ords, domNfs, idx, hty, resArgs, hcr,
        Rules.inferND_to_infer hxI hinf, Rules.redND_to_red hxI hsr,
        posTeleRunJ_rulesJND_of_thmEquiv hI_eq hpt, hdm, hrm,
        absBms, xqAbs, absSorts, hbl, hop, blockFieldSortsJ_rulesJND_of_thmEquiv hI_eq hbfs⟩
    idxSorts_ok := by
      refine ⟨hw.idxSorts_ok.1, fun mi ms cvTa isorts hm ht hi => ?_⟩
      obtain ⟨tq, hq, hfs⟩ := hw.idxSorts_ok.2 mi ms cvTa isorts hm ht hi
      exact ⟨tq, hq, fieldSortsJ_rulesJND_of_thmEquiv hI_eq hfs⟩
    recs_ok := {
      classes := {
        read_ok := by
          have hnp : classNPcOf w.p₁ (mkFEnv w.env₁) = classNPcOf w.p₁ (mkFEnv envI₂) := by
            funext I; unfold classNPcOf
            rw [mkFEnv_find?, mkFEnv_find?]
            split
            · rfl
            · exact hI_eq.find?_ind_match_eq I _ 0
          rw [← hnp]; exact hw.recs_ok.classes.read_ok
        majors_len := hw.recs_ok.classes.majors_len
        majors_ok := fun c key M hk hM => by
          obtain ⟨key', hkj, htm, hpin⟩ := hw.recs_ok.classes.majors_ok c key M hk hM
          refine ⟨key',
            ⟨hkj.1, hkj.2.1, hkj.2.2⟩,
            ?_,
            fun hn => let ⟨h1, t, h2⟩ := hpin hn;
              ⟨fun x hx => let ⟨t', ht'⟩ := h1 x hx; ⟨t', Rules.inferND_to_infer hxI ht'⟩,
               t, Rules.inferND_to_infer hxI h2⟩⟩
          obtain ⟨I, us, hfn, hcase⟩ := htm
          refine ⟨I, us, hfn, hcase.imp id ?_⟩
          rintro ⟨h1, h2, nPc, ctors, nIdx, sI, htc, ha, hb, ⟨cvI, capsI, ty, hfI, hl, hsp, hin, hpib, hn⟩, hle, hMeq⟩
          exact ⟨h1, h2, nPc, ctors, nIdx, sI, (hI_eq.targetCtorsOf_eq I).symm.trans htc, ha, hb,
            ⟨cvI, capsI, ty, hI_eq.find?_nonThm_mp hfI rfl,
             hl, hsp, hin, hpib, hn⟩, hle, hMeq⟩
        members_ok := hw.recs_ok.classes.members_ok
        aux_none := hw.recs_ok.classes.aux_none
        aux_ok := by
          obtain ⟨hp, bodies, seed, hbm, hsc, hwk⟩ := hw.recs_ok.classes.aux_ok
          exact ⟨hp, bodies, seed, hbm,
            (hI_eq.auxNestedScanList_eq w.p₁.memberNames bodies (some [])).symm.trans hsc,
            (hI_eq.auxNestedWalk_eq w.p₁.memberNames (w.p₁.recs.length + 1) 0 seed).symm.trans hwk⟩
        aux_match := hw.recs_ok.classes.aux_match
        aux_mates_agree := hw.recs_ok.classes.aux_mates_agree
        recs_one := hw.recs_ok.classes.recs_one
      }
      gen := {
        lps_ok := hw.recs_ok.gen.lps_ok
        names_unreserved := hw.recs_ok.gen.names_unreserved
        names_nodup := hw.recs_ok.gen.names_nodup
        split_ok := hw.recs_ok.gen.split_ok
        cvRis_len := hw.recs_ok.gen.cvRis_len
        cvRis_ok := fun i rc cvRi h1 h2 =>
          constantValCheckJ_rulesJND_of_thmEquiv hC_eq (hw.recs_ok.gen.cvRis_ok i rc cvRi h1 h2)
        k_pos := hw.recs_ok.gen.k_pos
        elim_gate := hw.recs_ok.gen.elim_gate
        cls_len := hw.recs_ok.gen.cls_len
        cls_ok := fun c M M' h1 h2 => by
          obtain ⟨heq, hall, hseed⟩ := hw.recs_ok.gen.cls_ok c M M' h1 h2
          refine ⟨heq, fun e he => ?_, hseed⟩
          obtain ⟨a, b, hcm⟩ := hall e he
          exact ⟨a, b, hcm.1, fa2_imp_local (fun _ _ hd => Rules.defEqND_to_defEq hxC hd) hcm.2⟩
        ctors_len := hw.recs_ok.gen.ctors_len
        ctors_ok := fun c M xs h1 h2 => by
          obtain ⟨hl, hall⟩ := hw.recs_ok.gen.ctors_ok c M xs h1 h2
          refine ⟨hl, fun j cA x h3 h4 => ?_⟩
          obtain ⟨s, ihs, e0, rest, fvs, body, hm1, hm2, hm3, hm4, hm5, hm6, hfa, hm8, hm9⟩ :=
            hall j cA x h3 h4
          refine ⟨s, ihs, e0, rest, fvs, body, hm1, hm2, hm3, hm4, hm5, hm6, ?_, hm8, hm9⟩
          intro i t tl hk
          obtain ⟨hl', hE⟩ := hfa i t tl hk
          refine ⟨hl', fun e he => ?_⟩
          obtain ⟨ws, hws, tw, lw, I', us', I, us, s1, s2, s3, s4, s5, ⟨cm1, cm2⟩, s7⟩ := hE e he
          exact ⟨ws, hws, tw, lw, I', us', I, us, s1, s2, s3, s4, s5,
            ⟨cm1, fa2_imp_local (fun _ _ hd => Rules.defEqND_to_defEq hxC hd) cm2⟩, s7⟩
        minors_count := hw.recs_ok.gen.minors_count
        formerTys_len := hw.recs_ok.gen.formerTys_len
        formerTys_ok := fun c M fT h1 h2 => by
          rcases hw.recs_ok.gen.formerTys_ok c M fT h1 h2 with hmem | ⟨hn, cv, caps, hf, hft⟩
          · exact Or.inl hmem
          · exact Or.inr ⟨hn, cv, caps, hC_eq.find?_nonThm_mp hf rfl, hft⟩
        g_nP := hw.recs_ok.gen.g_nP
        g_params := hw.recs_ok.gen.g_params
        g_slots := hw.recs_ok.gen.g_slots
        g_elim := hw.recs_ok.gen.g_elim
        pre_ok := hw.recs_ok.gen.pre_ok
        cvGs_len := hw.recs_ok.gen.cvGs_len
        recCls_len := hw.recs_ok.gen.recCls_len
        recTys_ok := fun i rc cvRi c cvG h1 h2 h3 h4 =>
          let ⟨e1, e2, e3, gty, e4, hccv, e6, e7, hdeq⟩ := hw.recs_ok.gen.recTys_ok i rc cvRi c cvG h1 h2 h3 h4
          ⟨e1, e2, e3, gty, e4, constantValCheckJ_rulesJND_of_thmEquiv hC_eq hccv, e6, e7, Rules.defEqND_to_defEq hxC hdeq⟩
        out_len := hw.recs_ok.gen.out_len
        out_ok := fun i cvG c entry h1 h2 h3 => by
          obtain ⟨e1, e2, e3, hall⟩ := hw.recs_ok.gen.out_ok i cvG c entry h1 h2 h3
          refine ⟨e1, e2, e3, fun j x rhs h4 h5 => ?_⟩
          obtain ⟨gen, g1, g2, g3, g4, g5, g6, g7, ⟨ty, g8⟩, ⟨rbs, rbody, g9a, g9b, g9c⟩, g10⟩ :=
            hall j x rhs h4 h5
          exact ⟨gen, g1, g2, g3, g4, g5, g6,
            (hR_eq.constsResolve_eq rhs).symm.trans g7,
            ⟨ty, Rules.inferND_to_infer hxR g8⟩,
            ⟨rbs, rbody, g9a, fun b hb => (hC_eq.constsResolve_eq b.1).symm.trans (g9b b hb), g9c⟩,
            g10⟩
      }
      stream := {
        len_eq := hw.recs_ok.stream.len_eq
        recs_ok := fun i rc entry h1 h2 => by
          obtain ⟨l1, l2, hk, hall⟩ := hw.recs_ok.stream.recs_ok i rc entry h1 h2
          refine ⟨l1, l2, hk, fun j rl cA gen h3 h4 h5 => ?_⟩
          obtain ⟨a, b, hra⟩ := hall j rl cA gen h3 h4 h5
          refine ⟨a, b, ?_⟩
          rcases hra with hge | ⟨r1, r2, r3, sA, st, gt, r4, r5, r6, r7, r8, r9, r10⟩
          · exact Or.inl hge
          · exact Or.inr ⟨r1, r2, r3, sA, st, gt, r4, r5,
              (hR_eq.constsResolve_eq sA).symm.trans r6,
              Rules.inferND_to_infer hxR r7, Rules.inferND_to_infer hxR r8,
              Rules.defEqND_to_defEq hxR r9, Rules.defEqND_to_defEq hxR r10⟩
      }
    }
    tbl_ok := fun e he => by
      obtain ⟨prog, us, ds, names, holes, c, crest, tyC, sC, ords, nds, idx, hty, resArgs,
        hprog, hfr, ⟨hcr, hinf, hsr, hpt, hdm, hrm⟩, heq⟩ := hw.tbl_ok e he
      have hphi : progHoleImgs (w.p₁.nestCtx w.params w.env₁.find?) prog =
          progHoleImgs (w.p₁.nestCtx w.params envI₂.find?) prog := by
        unfold progHoleImgs
        congr 1; funext k
        rw [nestHoleImg_find_irrel w.p₁ w.params w.env₁.find? envI₂.find? prog]
        rfl
      have hprog2 : NestProgOk rulesJ envI₂ (w.p₁.nestCtx w.params envI₂.find?) prog := by
        clear hphi hfr hcr hinf hsr hpt hdm hrm heq
        induction hprog with
        | nil => exact .nil
        | frame _ hds hg hinf ih =>
          exact .frame ih hds (hI_eq.nestGroupJ_iff.mp hg)
            (Rules.inferND_to_infer hxI hinf)
      refine ⟨prog, us, ds, names, holes, c, crest, tyC, sC, ords, nds, idx, hty, resArgs,
        hprog2, ?_,
        ⟨hcr, Rules.inferND_to_infer hxI hinf, Rules.redND_to_red hxI hsr,
         by dsimp only; rw [← hphi]; exact posTeleRunJ_rulesJND_of_thmEquiv hI_eq hpt,
         hdm, hrm⟩,
        by dsimp only; rw [← nestCtorNf_find_irrel w.p₁ w.params w.env₁.find? envI₂.find? prog]; exact heq⟩
      rcases hfr with hroot | ⟨wp, grp, hp, hn, hh, hg, hor⟩
      · exact Or.inl hroot
      · exact Or.inr ⟨wp, grp, hp, hn, hh, hI_eq.nestGroupJ_iff.mp hg, hI_eq.nestCtorOriginJ_iff.mp hor⟩
    keys_ok := fun M hM hn => by
      obtain ⟨hds, grp, ctors, hmem, hg, hcc, hct, ⟨tyF, hinf⟩, hcov⟩ := hw.keys_ok M hM hn
      refine ⟨hds, grp, ctors, hmem, hI_eq.nestGroupJ_iff.mp hg, hI_eq.nestCtorsCoverJ_iff.mp hcc,
        fun c hc => posContCtorRunJ_rulesJND_of_thmEquiv hI_eq (hct c hc),
        ⟨tyF, Rules.inferND_to_infer hxI hinf⟩,
        fun g hg' cvM capsM hfM cn hcn => ?_⟩
      obtain ⟨cvCj, nPc', nFj, hfC, he⟩ :=
        hcov g hg' cvM capsM (hI_eq.find?_nonThm_mpr hfM rfl) cn hcn
      exact ⟨cvCj, nPc', nFj, hI_eq.find?_nonThm_mp hfC rfl, he⟩
    tables_ok := by
      have ht := hw.tables_ok
      change BlockTablesRunJ w.p₁ _ (consBlockRecsT envC₁.find? (fun e => e.constsResolve envC₁) w.p₁ 0 w.out envC₁) _ at ht
      rw [hrc1] at ht
      change BlockTablesRunJ w.p₁ _ (consBlockRecsT envC₂.find? (fun e => e.constsResolve envC₂) w.p₁ 0 w.out envC₂) _
      rw [hrc2]
      obtain ⟨added', haddEq, ht2⟩ := h.blockTablesRunJ_of w.p₁ ht rfl
      have hlen : added' = added := by
        have := congrArg Env.consts haddEq
        dsimp only at this
        exact List.append_cancel_right this.symm
      subst hlen
      exact ht2
  }

private theorem seqInstallList_env_eq {md : Mode} :
    ∀ {cis : List (ConstantInfo md)} {ctx ctx' : FinalHEnv md} {limit limit' : Nat}
      {env env' : Env md} {tr tr' : FinalTrie md} {lc lc' : LiftCache md},
      seqInstallList ctx limit env tr lc cis = .ok (ctx', limit', env', tr', lc') →
      env'.consts = cis.reverse ++ env.consts
  | [], _, _, _, _, env, _, _, _, _, _, h => by
    unfold seqInstallList at h
    have he := congrArg (fun x => x.2.2.1) (SilentM.ok.inj h)
    dsimp only at he; rw [← he]; simp
  | ci :: rest, _, _, _, _, env, _, _, _, _, _, h => by
    unfold seqInstallList at h
    split at h; · exact nomatch h
    split at h; · exact nomatch h
    have ih := seqInstallList_env_eq h
    rw [ih]; simp [List.append_assoc]

/-- Extract `DeclUniformRunJ rulesJND Rules.RedND` directly from an accepted unpinned
`.indDecl` call to `checkDeclNativeSeq`. -/
private theorem checkDeclNativeSeq_indDecl_rulesJND {md : Mode}
    {fuel : Nat} {pre : Bool} {ev : Evidences md}
    {st st' : CachedCheckState md} {block : List (ConstantInfo md)} {nP : Nat}
    (htrie : st.indTrie = mkTrieOfEnv st.env)
    (hSC : StoreClosed st.env) (hpin : basisPinHit block = none)
    (h : checkDeclNativeSeq fuel pre ev st (.indDecl block nP) = .ok st') :
    ∃ added, st'.env = ⟨added ++ st.env.consts⟩ ∧
      DeclUniformRunJ Semantics.rulesJND Rules.RedND st.env block nP ⟨added ++ st.env.consts⟩ := by
  rcases st with ⟨ctx, limit, env, indTrie, cache, lc, uc, arena⟩
  dsimp only at htrie hSC ⊢
  unfold checkDeclNativeSeq at h; dsimp only at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  cases hsh : hIndShapeOkC ctx limit block cache.bumpIntern lc with
  | mk shapeOk r =>
    rcases r with ⟨cache0, lc0⟩
    rw [hsh] at h; dsimp only at h
    split at h; · exact nomatch h
    rw [basisPinHitFO_eq, hpin] at h; dsimp only at h
    split at h
    · cases hparts : blockParts?FO nP block with
      | none => rw [hparts] at h; exact nomatch h
      | some p =>
        rw [hparts, htrie] at h; dsimp only at h
        cases hblk : checkBlockWithTrie (mkTrieOfEnv env) block p ctx.natOps with
        | error _ => rw [hblk] at h; exact nomatch h
        | ok added =>
          rw [hblk] at h; dsimp only at h
          split at h; · exact nomatch h
          cases hseq : seqInstallList ctx limit env (mkTrieOfEnv env) lc0 added.reverse with
          | error _ => rw [hseq] at h; exact nomatch h
          | ok r2 =>
            obtain ⟨ctx', limit', env', indTrie', lc'⟩ := r2
            rw [hseq] at h; dsimp only at h
            split at h
            · obtain rfl := SilentM.ok.inj h
              have hconstEq : env'.consts = added ++ env.consts := by
                have := seqInstallList_env_eq hseq
                rwa [List.reverse_reverse] at this
              have h1 := (checkBlockWithTrie_rulesJND hSC hparts hblk).1
              have henvEq : env' = ⟨added ++ env.consts⟩ := by
                cases env'; simpa using hconstEq
              exact ⟨added, henvEq, h1⟩
            · exact nomatch h
    · exact nomatch h

private theorem declRunJ_rulesJ_of_thmSub {env₁ env₁' env₂ : Env md} (h : EnvThmSub env₁ env₂)
    {d : Declaration md}
    (hr : DeclRunJ rulesJ (DeclUniformRunJ rulesJ Rules.Red env₁) env₁ d env₁')
    (hU_nd : ∀ {block nP}, d = .indDecl block nP → basisPinHit block = none →
      ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
        DeclUniformRunJ Semantics.rulesJND Rules.RedND env₁ block nP ⟨added ++ env₁.consts⟩) :
    (env₁' = env₁ ∧ DeclRunJ rulesJ (DeclUniformRunJ rulesJ Rules.Red env₂) env₂ d env₂) ∨
    ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
      DeclRunJ rulesJ (DeclUniformRunJ rulesJ Rules.Red env₂) env₂ d ⟨added ++ env₂.consts⟩ := by
  have heq := EnvCohEquiv.of_thmEquiv h.equiv
  cases d with
  | defnDecl cv value hint =>
    obtain ⟨type', value', hcv, hvf, rfl, hnat, hdm⟩ := hr
    let ci : ConstantInfo md := .defnInfo ⟨cv.name, cv.levelParams, type'⟩ value' hint
    have heq' := heq.cons_same ci
    refine Or.inr ⟨[ci], rfl, type', value', constantValRunJ_rulesJ_of_thmSub h hcv,
      valueFrontRunJ_rulesJ_of_thmSub h hvf, rfl, ?_, ?_⟩
    · intro hn
      obtain ⟨g1, g2, g3⟩ := hnat hn
      have hall : ∀ (l : List (Key md)),
          l.all (natOpStoredOk ⟨ci :: env₂.consts⟩) = l.all (natOpStoredOk ⟨ci :: env₁.consts⟩) := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih => simp only [List.all_cons, ih, heq'.natOpStoredOk_eq]
      exact ⟨by simp only [List.cons_append, List.nil_append]; rw [← heq'.natOpGuard_eq]; exact g1,
        by simp only [List.cons_append, List.nil_append]; rw [hall]; exact g2,
        fun eq hmem => defEq_of_thmSub h (g3 eq hmem)⟩
    · intro hd
      obtain ⟨hg, proofs, hpg, hcs⟩ := hdm hd
      exact ⟨by simp only [List.cons_append, List.nil_append]; rw [← heq'.divModEnvGuard_eq]; exact hg, proofs,
        by rw [← heq.divModCertsGuard_eq]; exact hpg,
        divModCertsJ_rulesJ_of_thmSub h hcs⟩
  | thmDecl cv value =>
    obtain ⟨type', value', hcv, ⟨stype, u, hiT, hsT, hz⟩, hvf, rfl⟩ := hr
    let ci : ConstantInfo md := .thmInfo ⟨cv.name, cv.levelParams, type'⟩ value'
    exact Or.inr ⟨[ci], rfl, type', value', constantValRunJ_rulesJ_of_thmSub h hcv,
      ⟨stype, u, infer_of_thmSub h hiT, red_of_thmSub h hsT, hz⟩,
      valueFrontRunJ_rulesJ_of_thmSub h hvf, rfl⟩
  | opaqueDecl cv value =>
    obtain ⟨type', value', hcv, hvf, rfl⟩ := hr
    exact Or.inr ⟨[.axiomInfo ⟨cv.name, cv.levelParams, type'⟩], rfl,
      type', value', constantValRunJ_rulesJ_of_thmSub h hcv,
      valueFrontRunJ_rulesJ_of_thmSub h hvf, rfl⟩
  | axiomDecl cv =>
    rcases hr with ⟨hqs, rfl⟩ | ⟨type', hcv, harm⟩
    · exact Or.inl ⟨rfl, Or.inl ⟨hqs, rfl⟩⟩
    · rcases harm with ⟨hok, rfl⟩ | ⟨hok, hne1, hne2, hsr, rfl⟩
      · exact Or.inr ⟨[.axiomInfo ⟨cv.name, cv.levelParams, type'⟩], rfl,
          Or.inr ⟨type', constantValRunJ_rulesJ_of_thmSub h hcv,
            Or.inl ⟨by rw [← heq.stdAxiomOk_eq]; exact hok, rfl⟩⟩⟩
      · exact Or.inl ⟨rfl, Or.inr ⟨type', constantValRunJ_rulesJ_of_thmSub h hcv,
          Or.inr ⟨by rw [← heq.stdAxiomOk_eq]; exact hok, hne1, hne2, hsr, rfl⟩⟩⟩
  | basisDecl kind =>
    obtain ⟨added, rfl, hb₂⟩ := DeclBasisRun.congr_cohEquiv heq hr
    exact Or.inr ⟨added, rfl, hb₂⟩
  | quotDecl k cv =>
    cases k with
    | type =>
      obtain ⟨added, rfl, hb₂⟩ := DeclBasisRun.congr_cohEquiv heq hr
      exact Or.inr ⟨added, rfl, hb₂⟩
    | ctor | lift | ind | sound =>
      obtain rfl : env₁' = env₁ := hr
      exact Or.inl ⟨rfl, rfl⟩
  | indDecl block nP =>
    simp only [DeclRunJ] at hr ⊢
    cases hpin : basisPinHit block with
    | some kind =>
      rw [hpin] at hr
      obtain ⟨added, rfl, hb₂⟩ := DeclBasisRun.congr_cohEquiv heq hr
      exact Or.inr ⟨added, rfl, hb₂⟩
    | none =>
      rw [hpin] at hr
      obtain ⟨added, rfl, hnd⟩ := hU_nd rfl hpin
      exact Or.inr ⟨added, rfl, declUniformRunJ_rulesJND_of_thmEquiv h.equiv hnd⟩

/-- Main forward replay over any `PhaseATrace`: given Phase-B acceptance of every
task `i < gFinal.tasks.size`, yields certified `envCtx envMod : Env .anon` with
`EnvThmSub envCtx envMod` and `EnvModelT V .verified envMod`. -/
theorem phaseATrace_replay_envModelT {V : Type w} [SetTheory V]
    {g₀ gFinal : PhaseAGhost} {ds : List (Declaration .anon)} {fuel : Nat}
    (htr : PhaseATrace g₀ ds gFinal)
    (hinv₀ : FinalHEnvInv g₀.ctx)
    (hbd₀ : ∀ k p, g₀.ctx.findSlot? k = some p → p.1.toNat ≤ g₀.limit)
    (hlen₀ : g₀.ctx.table.len.toNat ≤ g₀.limit)
    (hlim₀ : g₀.limit = 0)
    (hnone₀ : ∀ k, g₀.ctx.findSlot? k = none)
    (htrie₀ : g₀.indTrie = KeyTrie.empty)
    (hcaps₀ : g₀.ctx.hasNat = false ∧ g₀.ctx.hasStr = false ∧ g₀.ctx.hasPUnit = false)
    (htasks₀ : g₀.tasks = #[])
    (hc₀ : g₀.cache.Ok Env.empty)
    (hlc₀ : g₀.lc.Sound) (huc₀ : g₀.uc.Sound)
    (htasks_acc : ∀ i, i < gFinal.tasks.size →
      TaskAccepted gFinal.ctx gFinal.natOpCount gFinal.tasks fuel i) :
    ∃ envCtx envMod : Env .anon,
      (∀ k, (gFinal.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
      HEnvAgree gFinal.ctx gFinal.limit envCtx ∧
      FinalHCapsMatch gFinal.ctx envCtx ∧
      gFinal.indTrie = mkTrieOfEnv envCtx ∧
      EnvThmSub envCtx envMod ∧
      EnvModelT V .verified envMod := by
  have hgo : ∀ {g : PhaseAGhost} {ds' : List (Declaration .anon)},
      PhaseATrace g₀ ds' g →
      FinalHEnvPrefix g.ctx g.limit gFinal.ctx →
      g.tasks.size ≤ gFinal.tasks.size →
      (∀ i, i < g.tasks.size → gFinal.tasks.getD i default = g.tasks.getD i default) →
      (∀ i, g.tasks.size ≤ i → i < gFinal.tasks.size → g.limit ≤ (gFinal.tasks.getD i default).limit) →
      ∃ envCtx envMod : Env .anon,
        FinalHEnvInv g.ctx ∧
        (∀ k p, g.ctx.findSlot? k = some p → p.1.toNat ≤ g.limit) ∧
        g.ctx.table.len.toNat ≤ g.limit ∧
        HEnvAgree g.ctx g.limit envCtx ∧
        g.indTrie = mkTrieOfEnv envCtx ∧
        FinalHCapsMatch g.ctx envCtx ∧
        RecCtorsResolved envCtx ∧
        EnvThmSub envCtx envMod ∧
        EnvModelTU V .verified envMod ∧
        g.cache.Ok envCtx ∧ g.lc.Sound ∧ g.uc.Sound ∧
        (∀ i, i < g.tasks.size → (g.tasks.getD i default).limit < g.limit) ∧
        (∀ b c, b < g.limit →
          CacheProv gFinal.ctx gFinal.natOpCount gFinal.tasks fuel b c → c.Ok envCtx) := by
    intro g ds' htr'
    induction htr' with
    | nil =>
      intro _ _ _ _
      have hag₀ : HEnvAgree g₀.ctx g₀.limit Env.empty :=
        ⟨fun k => by unfold FinalHEnv.indexedFind?; rw [hnone₀ k]; rfl,
         fun k _ hf => by rw [FinalHEnv.find?_eq, hnone₀ k] at hf; exact nomatch hf⟩
      refine ⟨Env.empty, Env.empty, hinv₀, hbd₀, hlen₀, hag₀, htrie₀,
        ⟨hcaps₀.1, hcaps₀.2.1, hcaps₀.2.2⟩, RecCtorsResolved.empty,
        EnvThmSub.refl _, EnvModelTU.empty, hc₀, hlc₀, huc₀,
        (by intro i hi; rw [htasks₀] at hi; exact nomatch hi),
        (by intro b c hb _; omega)⟩
    | @refresh g1 ds1 htr1 ih =>
      intro hpref htle hteq htge
      dsimp only at hpref htle hteq htge
      have hpref1 : FinalHEnvPrefix g1.ctx g1.limit gFinal.ctx := by
        refine ⟨fun k p hp => hpref.findSlot_eq k p (by rw [FinalHEnv.refreshCaps_findSlot?]; exact hp),
          fun k p hn hp => hpref.findSlot_new_gt k p (by rw [FinalHEnv.refreshCaps_findSlot?]; exact hn) hp,
          by rw [hpref.natOps_eq, FinalHEnv.refreshCaps_natOps],
          fun T hT => hpref.noLateAux T hT⟩
      obtain ⟨envCtx, envMod, hinv1, hbd1, hlen1, hag1, htrie1, hcaps1, hrc1, hsub1, hm1,
        hc1, hlc1, huc1, htlim1, hcp1⟩ := ih hpref1 htle hteq htge
      have hag1' : HEnvAgree (g1.ctx.refreshCaps g1.limit) g1.limit envCtx := hag1.refreshCaps g1.limit
      have hcaps1' : FinalHCapsMatch (g1.ctx.refreshCaps g1.limit) envCtx := by
        refine ⟨?_, ?_, ?_⟩
        · unfold FinalHEnv.refreshCaps; dsimp only; split
          · exact hcaps1.1
          · split
            · exact hcaps1.1
            · rw [hcaps1.1, natLitSupportedAt_eq hag1]; simp
        · unfold FinalHEnv.refreshCaps; dsimp only; split
          · exact hcaps1.2.1
          · split
            · exact hcaps1.2.1
            · rw [hcaps1.2.1, strLitSupportedAt_eq hag1]; simp
        · unfold FinalHEnv.refreshCaps; dsimp only; split
          · exact hcaps1.2.2
          · split
            · exact hcaps1.2.2
            · rw [hcaps1.2.2, punitReadyAt_eq hag1]; simp
      exact ⟨envCtx, envMod, FinalHEnv.refreshCaps_inv hinv1 _,
        fun k p hp => hbd1 k p (by rwa [FinalHEnv.refreshCaps_findSlot?] at hp),
        by rw [FinalHEnv.refreshCaps_table]; exact hlen1,
        hag1', htrie1, hcaps1', hrc1, hsub1, hm1, hc1, hlc1, huc1, htlim1, hcp1⟩
    | @snoc g1 g2 ds1 d htr1 hs ih =>
      intro hpref2 htle2 hteq2 htge2
      have hpr1 := phaseATrace_prefix_props htr1 hinv₀.toShape hbd₀ hlen₀
      obtain ⟨hinv2p, hle12, _, hbd2p, hlen2p, hp12, hts12, hget12, hlim12⟩ :=
        phaseAStep_prefix_props hs hpr1.1 hpr1.2.2.2.1 hpr1.2.2.2.2.1
      have hpref1 : FinalHEnvPrefix g1.ctx g1.limit gFinal.ctx :=
        FinalHEnvPrefix.trans hpr1.2.2.2.1 hle12 hp12 hpref2
      have htle1 : g1.tasks.size ≤ gFinal.tasks.size := Nat.le_trans hts12 htle2
      have hteq1 : ∀ i, i < g1.tasks.size → gFinal.tasks.getD i default = g1.tasks.getD i default :=
        fun i hi => (hteq2 i (Nat.lt_of_lt_of_le hi hts12)).trans (hget12 i hi)
      have htge1 : ∀ i, g1.tasks.size ≤ i → i < gFinal.tasks.size →
          g1.limit ≤ (gFinal.tasks.getD i default).limit := by
        intro i h1 h2
        by_cases hlt : i < g2.tasks.size
        · rw [hteq2 i hlt, hlim12 i h1 hlt]; exact Nat.le_refl _
        · exact Nat.le_trans hle12 (htge2 i (by omega) h2)
      obtain ⟨envCtx1, envMod1, hinv1, hbd1, hlen1, hag1, htrie1, hcaps1, hrc1, hsub1, hm1,
        hc1, hlc1, huc1, htlim1, hcp1⟩ := ih hpref1 htle1 hteq1 htge1
      obtain ⟨⟨u1, hT1⟩, hE1⟩ := hm1
      have hwf1 : EnvWF envCtx1 := hsub1.envWF u1.mp.base2.wf
      have hnop1 : NatOpGuardInv envCtx1 := hsub1.natOpGuardInv u1.mp.toEnvFacts.nat_op_guard
      have hnoLate1 : HNoLateAux g1.ctx g1.limit := HNoLateAux.of_bound hbd1
      have hfa1 : FinalHEnvAgree envCtx1 g1.ctx := FinalHEnvAgree.of_caps hag1 hnoLate1 hcaps1
      cases hs with
      | sync ev d _ st' hrun =>
        dsimp only at *
        obtain ⟨added, _, hrunCtx⟩ := checkDeclNativeSeq_env_irrel cfPhaseAFuel false ev
          g1.ctx g1.limit Env.empty envCtx1 g1.indTrie g1.cache g1.lc g1.uc (DualArena.ofEmpty 128) d st' hrun
        obtain ⟨hinv', _, hle', hbd', hlen', hag', htrie', hcaps', hrc', hc', hlc', huc', hstep⟩ :=
          checkDeclNativeSeq_step rulesPack_rulesJ hinv1 hbd1 hlen1 hag1 htrie1 hcaps1
            hwf1 hrc1 (fun _ => hnop1) hc1 hlc1 huc1 hrunCtx
        have hcp_sync : ∀ b c, b < st'.limit →
            CacheProv gFinal.ctx gFinal.natOpCount gFinal.tasks fuel b c → c.Ok envCtx1 := by
          intro b c hb hcp
          cases hcp with
          | emptySmall _ => exact CheckCache.Ok.empty _
          | emptyFull _ => exact CheckCache.Ok.empty _
          | @stepVal _ j cPrev cNext _ _ _ _ _ _ tLim _ _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ =>
            have hjlt : j < g1.tasks.size := by
              cases Classical.em (j < g1.tasks.size) with
              | inl h => exact h
              | inr hge =>
                have hge' : g1.tasks.size ≤ j := Nat.le_of_not_lt hge
                have := htge2 j hge' hj
                rw [ht] at this; dsimp only [HDeclTask.limit] at this
                change st'.limit ≤ tLim at this
                omega
            have hlimj : tLim < g1.limit := by
              have h0 := htlim1 j hjlt
              rw [← hteq1 j hjlt, ht] at h0; exact h0
            exact hcp1 _ _ hlimj (.stepVal hj ht (Nat.le_refl _) hprev hrunJ)
          | @stepInd _ j cPrev cNext tLim _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ =>
            have hjlt : j < g1.tasks.size := by
              cases Classical.em (j < g1.tasks.size) with
              | inl h => exact h
              | inr hge =>
                have hge' : g1.tasks.size ≤ j := Nat.le_of_not_lt hge
                have := htge2 j hge' hj
                rw [ht] at this; dsimp only [HDeclTask.limit] at this
                change st'.limit ≤ tLim at this
                omega
            have hlimj : tLim < g1.limit := by
              have h0 := htlim1 j hjlt
              rw [← hteq1 j hjlt, ht] at h0; exact h0
            exact hcp1 _ _ hlimj (.stepInd hj ht (Nat.le_refl _) hprev hrunJ)
        have htlim_sync : ∀ i, i < g1.tasks.size → (g1.tasks.getD i default).limit < st'.limit :=
          fun i hi => Nat.lt_of_lt_of_le (htlim1 i hi) hle'
        rcases hstep with heq | hrunJ
        · rw [heq] at hag' htrie' hcaps' hrc' hc'
          exact ⟨envCtx1, envMod1, hinv', hbd', hlen', hag', htrie', hcaps',
            hrc', hsub1, ⟨⟨u1, hT1⟩, hE1⟩, hc', hlc', huc', htlim_sync, hcp_sync⟩
        · have hU_nd : ∀ {block nP}, d = .indDecl block nP → basisPinHit block = none →
              ∃ added', ({ consts := added ++ envCtx1.consts } : Env .anon) = ⟨added' ++ envCtx1.consts⟩ ∧
                DeclUniformRunJ Semantics.rulesJND Rules.RedND envCtx1 block nP ⟨added' ++ envCtx1.consts⟩ := by
            intro block nP hd hpin
            subst hd
            have hseq' := checkDeclNativeSeq_indDecl_rulesJND htrie1
              (StoreClosed.of_envWF hwf1) hpin hrunCtx
            dsimp only at hseq'
            exact hseq'
          rcases declRunJ_rulesJ_of_thmSub hsub1 hrunJ hU_nd with ⟨heq0, _⟩ | ⟨added', haddEq, hrunMod⟩
          · rw [heq0] at hag' htrie' hcaps' hrc' hc'
            exact ⟨envCtx1, envMod1, hinv', hbd', hlen', hag', htrie', hcaps',
              hrc', hsub1, ⟨⟨u1, hT1⟩, hE1⟩, hc', hlc', huc', htlim_sync, hcp_sync⟩
          · have hsub2 : EnvThmSub ⟨added' ++ envCtx1.consts⟩ ⟨added' ++ envMod1.consts⟩ :=
              hsub1.append_same added'
            have hm2 : EnvModelTU V .verified ⟨added' ++ envMod1.consts⟩ :=
              declStep_preservesTU rulesJ_thmValue u1 hT1 (judgeSound_rulesJ_of u1.mp)
                (axiomBits_rulesJ envMod1) hE1
                (fun hI => uniformStepOk V .anon u1 hT1 hE1 hI)
                hrunMod
            have hext : EnvExt envCtx1 ⟨added' ++ envCtx1.consts⟩ :=
              declRunJ_envExt (fun hb => basisRun_envExt hb)
                (fun hI => DeclUniformRunJ.envExt hI)
                (haddEq ▸ hrunJ)
            rw [haddEq] at hag' htrie' hcaps' hrc' hc'
            exact ⟨⟨added' ++ envCtx1.consts⟩, ⟨added' ++ envMod1.consts⟩,
              hinv', hbd', hlen', hag', htrie', hcaps', hrc', hsub2, hm2, hc', hlc', huc',
              htlim_sync, fun b c hb hcp => (hcp_sync b c hb hcp).weaken hext⟩
      | mode1 _ isDefn isThm cv val hint tyH valH pTyH pValH hlim hnotBoth hanc hct hnat
          hfresh hres hproj hnd htyW hvalW hpTyW hpValW htyE hvalE hpTyB hpTyF hpValB hpValF =>
        dsimp only at *
        let tidx := g1.tasks.size
        have htidx_lt : tidx < gFinal.tasks.size := Nat.lt_of_lt_of_le (by simp [tidx]) htle2
        let tVal : HDeclTask .anon :=
          .valTask isThm isDefn false false false false g1.limit
            g1.ctx.hasNat g1.ctx.hasStr g1.ctx.hasPUnit g1.natOpCount
            cv.levelParams tyH valH pTyH (if isDefn then pValH else valH)
        have hteq_t : gFinal.tasks.getD tidx default = tVal := by
          rw [hteq2 tidx (by simp [tidx]), array_getD_push_spec g1.tasks _ default tidx (by simp [tidx]),
              ite_eq_right (Nat.lt_irrefl _)]
        have haccI := htasks_acc tidx htidx_lt
        dsimp only [TaskAccepted] at haccI
        rw [hteq_t] at haccI
        obtain ⟨cIn, cOut, hprovIn, hrunT⟩ := haccI
        obtain ⟨hfaT, hidxT⟩ := finalHEnvAgree_of_prefix (envNatOpCount := gFinal.natOpCount) hag1 hbd1 hcaps1 hpref1
          tVal rfl rfl rfl
        have hexpVW : (if isDefn then pValH else valH).Wf := by cases isDefn <;> assumption
        have hcp_le : ∀ b c, b ≤ g1.limit →
            CacheProv gFinal.ctx gFinal.natOpCount gFinal.tasks fuel b c → c.Ok envCtx1 := by
          intro b c hb hcp
          induction hcp with
          | emptySmall _ => exact CheckCache.Ok.empty _
          | emptyFull _ => exact CheckCache.Ok.empty _
          | @stepVal _ j cPrev cNext _ _ _ _ _ _ tLim _ _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ ihc =>
            by_cases hjlt : j < tidx
            · have hlimj : tLim < g1.limit := by
                have h0 := htlim1 j hjlt
                rw [← hteq1 j hjlt, ht] at h0; exact h0
              exact hcp1 _ cNext hlimj (.stepVal hj ht (Nat.le_refl _) hprev hrunJ)
            · have hjeq : j = tidx := by
                cases Classical.em (j = tidx) with
                | inl h => exact h
                | inr hne =>
                  have hge : (g1.tasks.push tVal).size ≤ j := by
                    rw [Array.size_push]; simp only [tidx] at hjlt; omega
                  have := htge2 j hge hj
                  rw [ht] at this; dsimp only [HDeclTask.limit] at this
                  change g1.limit + 1 ≤ tLim at this
                  omega
              subst hjeq
              rw [hteq_t] at ht; dsimp only [tVal] at ht; cases ht
              have hcPrev_ok : cPrev.Ok envCtx1 := ihc (Nat.le_refl _)
              rw [hteq_t] at hrunJ
              exact (checkHDeclPairCachedExpected_sound_prefix hfaT hag1 hcaps1 hidxT hwf1 hrc1 (fun _ => hnop1)
                htyW hvalW hpTyW hexpVW (fun hf _ => False.elim (Bool.noConfusion hf))
                (fun hf _ => False.elim (Bool.noConfusion hf)) hcPrev_ok hrunJ).1
          | @stepInd _ j cPrev cNext tLim _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ _ =>
            by_cases hjlt : j < tidx
            · have hlimj : tLim < g1.limit := by
                have h0 := htlim1 j hjlt
                rw [← hteq1 j hjlt, ht] at h0; exact h0
              exact hcp1 _ cNext hlimj (.stepInd hj ht (Nat.le_refl _) hprev hrunJ)
            · have hjeq : j = tidx := by
                cases Classical.em (j = tidx) with
                | inl h => exact h
                | inr hne =>
                  have hge : (g1.tasks.push tVal).size ≤ j := by
                    rw [Array.size_push]; simp only [tidx] at hjlt; omega
                  have := htge2 j hge hj
                  rw [ht] at this; dsimp only [HDeclTask.limit] at this
                  change g1.limit + 1 ≤ tLim at this
                  omega
              subst hjeq
              rw [hteq_t] at ht; dsimp only [tVal] at ht; cases ht
        have hcIn_ok : cIn.Ok envCtx1 := hcp_le g1.limit cIn (Nat.le_refl _) hprovIn
        obtain ⟨_, tyA, stype, u, htyAW, _, htyPre, htyARes, hInfT, hSortT, hthmZ,
          valA, vtype, hvalAW, _, hvalPre, hvalARes, hInfV, hDefV⟩ :=
          checkHDeclPairCachedExpected_sound_prefix hfaT hag1 hcaps1 hidxT hwf1 hrc1 (fun _ => hnop1)
            htyW hvalW hpTyW hexpVW (fun hf _ => False.elim (Bool.noConfusion hf))
            (fun hf _ => False.elim (Bool.noConfusion hf)) hcIn_ok hrunT
        obtain ⟨_, hlbT, hfvT, _, _, hlpTA, hAnnT, htyEq⟩ := htyPre rfl
        obtain ⟨hlbV, hfvV, _, _, hlpVA, hAnnV, hvalEq⟩ := hvalPre rfl
        have hnoneE : (envCtx1.find? cv.name).isNone = true := by
          have := hag1.1 cv.name; rw [Option.isNone_iff_eq_none.mp hfresh] at this; rw [← this]; rfl
        have hnoneM : (envMod1.find? cv.name).isNone = true := by
          rw [← hsub1.equiv.find?_isNone cv.name]; exact hnoneE
        have hcvJ : ConstantValRunJ rulesJ envMod1 cv tyA.toExpr :=
          ⟨hnoneM, by rw [keyListContainsFO_eq] at hres; exact hres,
           by rw [keyIsProjFnShapeFO_eq] at hproj; exact hproj,
           hnd, htyE ▸ hlbT, htyE ▸ hfvT, htyE ▸ hAnnT, hlpTA,
           hsub1.equiv.constsResolve_eq _ |>.symm ▸ htyARes,
           stype, u, infer_of_thmSub hsub1 hInfT, red_of_thmSub hsub1 hSortT⟩
        have hvfJ : ValueFrontRunJ rulesJ envMod1 cv val tyA.toExpr valA.toExpr :=
          ⟨hvalE ▸ hlbV, hvalE ▸ hfvV, hvalE ▸ hAnnV, hlpVA,
           hsub1.equiv.constsResolve_eq _ |>.symm ▸ hvalARes,
           vtype, infer_of_thmSub hsub1 hInfV, defEq_of_thmSub hsub1 hDefV⟩
        have htyEqE : pTyH.toExpr = tyA.toExpr := by rw [← htyEq]
        let hci : HConstInfo .anon :=
          if isDefn then .defnInfo ⟨cv.name, cv.levelParams, pTyH⟩ pValH hint
          else if isThm then .thmInfo ⟨cv.name, cv.levelParams, pTyH⟩ (HExpr.mkBVar 0)
          else .axiomInfo ⟨cv.name, cv.levelParams, pTyH⟩
        let ciCtx : ConstantInfo .anon :=
          if isDefn then .defnInfo ⟨cv.name, cv.levelParams, pTyH.toExpr⟩ pValH.toExpr hint
          else if isThm then .thmInfo ⟨cv.name, cv.levelParams, pTyH.toExpr⟩ (.bvar 0)
          else .axiomInfo ⟨cv.name, cv.levelParams, pTyH.toExpr⟩
        let ciMod : ConstantInfo .anon :=
          if isDefn then .defnInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩ valA.toExpr hint
          else if isThm then .thmInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩ valA.toExpr
          else .axiomInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩
        have hciW : hci.Wf := by
          cases isDefn <;> cases isThm
          · exact hpTyW
          · exact ⟨hpTyW, .bvar 0⟩
          · exact ⟨hpTyW, hpValW⟩
          · exact ⟨hpTyW, hpValW⟩
        have hciTo : hci.toConstInfo = ciCtx := by cases isDefn <;> cases isThm <;> rfl
        have hname : ciCtx.name = cv.name := by cases isDefn <;> cases isThm <;> rfl
        have hextCtx : EnvExt envCtx1 ⟨ciCtx :: envCtx1.consts⟩ :=
          EnvExt.cons (by rw [hname]; exact Option.isNone_iff_eq_none.mp hnoneE)
            (fun _ => ne_projTableName_of_shape (by rw [hname, ← keyIsProjFnShapeFO_eq]; exact hproj) _)
        obtain ⟨hinv', _, hbd', hlen', hag', hcaps'⟩ :=
          FinalHCapsMatch.refresh_of_insertSlot hinv1 hag1 hbd1 (by omega) (by omega)
            (by rw [hname]; exact hnoneE) hciW hciTo hcaps1
        have hsub' : EnvThmSub ⟨ciCtx :: envCtx1.consts⟩ ⟨ciMod :: envMod1.consts⟩ := by
          cases isDefn with
          | true =>
            have hve := hvalEq rfl
            simp only [↓reduceIte] at hve
            simp only [ciCtx, ciMod, ↓reduceIte, htyEqE, hve]
            exact hsub1.cons_same _
          | false =>
            cases isThm with
            | true =>
              simp only [ciCtx, ciMod, ↓reduceIte, Bool.false_eq_true, htyEqE]
              exact hsub1.cons_thm_bvar _ _
            | false =>
              simp only [ciCtx, ciMod, ↓reduceIte, Bool.false_eq_true, htyEqE]
              exact hsub1.cons_same _
        have hrunM : DeclRunJ rulesJ (DeclUniformRunJ rulesJ Rules.Red envMod1)
            envMod1
            (if isDefn then .defnDecl cv val hint else if isThm then .thmDecl cv val else .opaqueDecl cv val)
            ⟨ciMod :: envMod1.consts⟩ := by
          cases isDefn with
          | true =>
            obtain ⟨hnoF, hdmF⟩ := hnat rfl
            simp only [ciMod, ↓reduceIte]
            exact ⟨tyA.toExpr, valA.toExpr, hcvJ, hvfJ, rfl,
              (fun hc0 => by rw [keyListContainsFO_eq] at hnoF; rw [hnoF] at hc0; exact nomatch hc0),
              (fun hc0 => by rw [keyListContainsFO_eq] at hdmF; rw [hdmF] at hc0; exact nomatch hc0)⟩
          | false =>
            cases isThm with
            | true =>
              simp only [ciMod, ↓reduceIte, Bool.false_eq_true]
              exact ⟨tyA.toExpr, valA.toExpr, hcvJ,
                ⟨stype, u, infer_of_thmSub hsub1 hInfT, red_of_thmSub hsub1 hSortT, hthmZ rfl⟩,
                hvfJ, by simp [rulesJ_thmValue]⟩
            | false =>
              simp only [ciMod, ↓reduceIte, Bool.false_eq_true]
              exact ⟨tyA.toExpr, valA.toExpr, hcvJ, hvfJ, rfl⟩
        have hm' : EnvModelTU V .verified ⟨ciMod :: envMod1.consts⟩ :=
          declStep_preservesTU rulesJ_thmValue u1 hT1 (judgeSound_rulesJ_of u1.mp)
            (axiomBits_rulesJ envMod1) hE1
            (fun hI => uniformStepOk V .anon u1 hT1 hE1 hI)
            hrunM
        have hrc' : RecCtorsResolved ⟨ciCtx :: envCtx1.consts⟩ :=
          hrc1.cons_nonRec (by cases isDefn <;> cases isThm <;> simp [ciCtx])
        exact ⟨⟨ciCtx :: envCtx1.consts⟩, ⟨ciMod :: envMod1.consts⟩,
          hinv', hbd', Nat.le_trans hlen' (Nat.succ_le_succ hlen1), hag', by rw [htrie1]; rfl, hcaps', hrc', hsub', hm',
          hc1.weaken hextCtx, hlc1, huc1,
          fun i hi => by
            by_cases hlt : i < g1.tasks.size
            · rw [array_getD_push_spec g1.tasks _ default i (by omega), ite_eq_left hlt]
              exact Nat.lt_trans (htlim1 i hlt) (Nat.lt_succ_self _)
            · have heqi : i = g1.tasks.size := by rw [Array.size_push] at hi; omega
              subst heqi
              rw [array_getD_push_spec g1.tasks _ default _ (Nat.lt_succ_self _), ite_eq_right (Nat.lt_irrefl _)]
              exact Nat.lt_succ_self _,
          fun b c hb hcp => (hcp_le b c (Nat.le_of_lt_succ hb) hcp).weaken hextCtx⟩
      | mode2Defn _ cv val hint tyH valH tyA valA tyRawA valRawA chkTyRes chkValRes
          c1' c2 uc1 uc2 hlim hanc hct hnat hfresh hres hproj hnd htyW hvalW htyE hvalE
          htyB htyF htyL hvalB hvalF hvalL hTyStep hValStep =>
        dsimp only at *
        obtain ⟨htyAW, htyRawE, hAnnT, htyAL, htyResPre, hc1_ok, huc1_ok⟩ :=
          hTyStep.sound hfa1 hag1 hcaps1 hwf1 hrc1 (fun _ => hnop1) htyW htyE htyB htyF htyL hc1 huc1
        obtain ⟨hvalAW, hvalRawE, hAnnV, hvalAL, hvalResPre, hc2_ok, huc2_ok⟩ :=
          hValStep.sound hfa1 hag1 hcaps1 hwf1 hrc1 (fun _ => hnop1) hvalW hvalE hvalB hvalF hvalL hc1_ok huc1_ok
        let tidx := g1.tasks.size
        have htidx_lt : tidx < gFinal.tasks.size := Nat.lt_of_lt_of_le (by simp [tidx]) htle2
        let tVal : HDeclTask .anon :=
          .valTask false false true true chkTyRes chkValRes g1.limit
            g1.ctx.hasNat g1.ctx.hasStr g1.ctx.hasPUnit g1.natOpCount
            cv.levelParams tyA valA tyA valA
        have hteq_t : gFinal.tasks.getD tidx default = tVal := by
          rw [hteq2 tidx (by simp [tidx]), array_getD_push_spec g1.tasks _ default tidx (by simp [tidx]),
              ite_eq_right (Nat.lt_irrefl _)]
        have haccI := htasks_acc tidx htidx_lt
        dsimp only [TaskAccepted] at haccI
        rw [hteq_t] at haccI
        obtain ⟨cIn, cOut, hprovIn, hrunT⟩ := haccI
        obtain ⟨hfaT, hidxT⟩ := finalHEnvAgree_of_prefix (envNatOpCount := gFinal.natOpCount) hag1 hbd1 hcaps1 hpref1
          tVal rfl rfl rfl
        have hcp_le : ∀ b c, b ≤ g1.limit →
            CacheProv gFinal.ctx gFinal.natOpCount gFinal.tasks fuel b c → c.Ok envCtx1 := by
          intro b c hb hcp
          induction hcp with
          | emptySmall _ => exact CheckCache.Ok.empty _
          | emptyFull _ => exact CheckCache.Ok.empty _
          | @stepVal _ j cPrev cNext _ _ _ _ _ _ tLim _ _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ ihc =>
            by_cases hjlt : j < tidx
            · have hlimj : tLim < g1.limit := by
                have h0 := htlim1 j hjlt
                rw [← hteq1 j hjlt, ht] at h0; exact h0
              exact hcp1 _ cNext hlimj (.stepVal hj ht (Nat.le_refl _) hprev hrunJ)
            · have hjeq : j = tidx := by
                cases Classical.em (j = tidx) with
                | inl h => exact h
                | inr hne =>
                  have hge : (g1.tasks.push tVal).size ≤ j := by
                    rw [Array.size_push]; simp only [tidx] at hjlt; omega
                  have := htge2 j hge hj
                  rw [ht] at this; dsimp only [HDeclTask.limit] at this
                  change g1.limit + 1 ≤ tLim at this
                  omega
              subst hjeq
              rw [hteq_t] at ht; dsimp only [tVal] at ht; cases ht
              have hcPrev_ok : cPrev.Ok envCtx1 := ihc (Nat.le_refl _)
              rw [hteq_t] at hrunJ
              exact (checkHDeclPairCachedExpected_sound_prefix hfaT hag1 hcaps1 hidxT hwf1 hrc1 (fun _ => hnop1)
                htyAW hvalAW htyAW hvalAW (fun _ h => htyResPre h) (fun _ h => hvalResPre h) hcPrev_ok hrunJ).1
          | @stepInd _ j cPrev cNext tLim _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ _ =>
            by_cases hjlt : j < tidx
            · have hlimj : tLim < g1.limit := by
                have h0 := htlim1 j hjlt
                rw [← hteq1 j hjlt, ht] at h0; exact h0
              exact hcp1 _ cNext hlimj (.stepInd hj ht (Nat.le_refl _) hprev hrunJ)
            · have hjeq : j = tidx := by
                cases Classical.em (j = tidx) with
                | inl h => exact h
                | inr hne =>
                  have hge : (g1.tasks.push tVal).size ≤ j := by
                    rw [Array.size_push]; simp only [tidx] at hjlt; omega
                  have := htge2 j hge hj
                  rw [ht] at this; dsimp only [HDeclTask.limit] at this
                  change g1.limit + 1 ≤ tLim at this
                  omega
              subst hjeq
              rw [hteq_t] at ht; dsimp only [tVal] at ht; cases ht
        have hcIn_ok : cIn.Ok envCtx1 := hcp_le g1.limit cIn (Nat.le_refl _) hprovIn
        obtain ⟨_, tyA', stype, u, _, htyEq, _, htyARes, hInfT, hSortT, _,
          valA', vtype, _, hvalEq, _, hvalARes, hInfV, hDefV⟩ :=
          checkHDeclPairCachedExpected_sound_prefix hfaT hag1 hcaps1 hidxT hwf1 hrc1 (fun _ => hnop1)
            htyAW hvalAW htyAW hvalAW (fun _ h => htyResPre h) (fun _ h => hvalResPre h) hcIn_ok hrunT
        have htyA'eq : tyA' = tyA := htyEq rfl
        have hvalA'eq : valA' = valA := hvalEq rfl
        subst tyA' valA'
        have hnoneE : (envCtx1.find? cv.name).isNone = true := by
          have := hag1.1 cv.name; rw [Option.isNone_iff_eq_none.mp hfresh] at this; rw [← this]; rfl
        have hnoneM : (envMod1.find? cv.name).isNone = true := by
          rw [← hsub1.equiv.find?_isNone cv.name]; exact hnoneE
        have hcvJ : ConstantValRunJ rulesJ envMod1 cv tyA.toExpr :=
          ⟨hnoneM, by rw [keyListContainsFO_eq] at hres; exact hres,
           by rw [keyIsProjFnShapeFO_eq] at hproj; exact hproj,
           hnd, htyE ▸ htyB, htyE ▸ htyF, htyE ▸ hAnnT, htyAL,
           hsub1.equiv.constsResolve_eq _ |>.symm ▸ htyARes,
           stype, u, infer_of_thmSub hsub1 hInfT, red_of_thmSub hsub1 hSortT⟩
        have hvfJ : ValueFrontRunJ rulesJ envMod1 cv val tyA.toExpr valA.toExpr :=
          ⟨hvalE ▸ hvalB, hvalE ▸ hvalF, hvalE ▸ hAnnV, hvalAL,
           hsub1.equiv.constsResolve_eq _ |>.symm ▸ hvalARes,
           vtype, infer_of_thmSub hsub1 hInfV, defEq_of_thmSub hsub1 hDefV⟩
        let ci : ConstantInfo .anon := .defnInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩ valA.toExpr hint
        let hci : HConstInfo .anon := .defnInfo ⟨cv.name, cv.levelParams, tyA⟩ valA hint
        have hextCtx : EnvExt envCtx1 ⟨ci :: envCtx1.consts⟩ :=
          EnvExt.cons (Option.isNone_iff_eq_none.mp hnoneE)
            (fun _ => ne_projTableName_of_shape (by rw [← keyIsProjFnShapeFO_eq]; exact hproj) _)
        obtain ⟨hinv', _, hbd', hlen', hag', hcaps'⟩ :=
          FinalHCapsMatch.refresh_of_insertSlot hinv1 hag1 hbd1 (by omega) (by omega)
            (ci := ci) (hci := hci) hnoneE ⟨htyAW, hvalAW⟩ rfl hcaps1
        have hrunM : DeclRunJ rulesJ (DeclUniformRunJ rulesJ Rules.Red envMod1)
            envMod1 (.defnDecl cv val hint) ⟨ci :: envMod1.consts⟩ :=
          ⟨tyA.toExpr, valA.toExpr, hcvJ, hvfJ, rfl,
           (fun hc0 => by have h1 := hnat.1; rw [keyListContainsFO_eq] at h1; rw [h1] at hc0; exact nomatch hc0),
           (fun hc0 => by have h2 := hnat.2; rw [keyListContainsFO_eq] at h2; rw [h2] at hc0; exact nomatch hc0)⟩
        have hm' : EnvModelTU V .verified ⟨ci :: envMod1.consts⟩ :=
          declStep_preservesTU rulesJ_thmValue u1 hT1 (judgeSound_rulesJ_of u1.mp)
            (axiomBits_rulesJ envMod1) hE1
            (fun hI => uniformStepOk V .anon u1 hT1 hE1 hI)
            hrunM
        have hrc' : RecCtorsResolved ⟨ci :: envCtx1.consts⟩ :=
          hrc1.cons_nonRec (by simp [ci])
        refine ⟨⟨ci :: envCtx1.consts⟩, ⟨ci :: envMod1.consts⟩,
          hinv', hbd', (Nat.le_trans hlen' (Nat.succ_le_succ hlen1)), hag', ?_, hcaps', hrc', hsub1.cons_same ci, hm',
          hc2_ok.weaken hextCtx, hlc1, huc2_ok,
          fun i hi => by
            by_cases hlt : i < g1.tasks.size
            · rw [array_getD_push_spec g1.tasks _ default i (by omega), ite_eq_left hlt]
              exact Nat.lt_trans (htlim1 i hlt) (Nat.lt_succ_self _)
            · have heqi : i = g1.tasks.size := by rw [Array.size_push] at hi; omega
              subst heqi
              rw [array_getD_push_spec g1.tasks _ default _ (Nat.lt_succ_self _), ite_eq_right (Nat.lt_irrefl _)]
              exact Nat.lt_succ_self _,
          fun b c hb hcp => (hcp_le b c (Nat.le_of_lt_succ hb) hcp).weaken hextCtx⟩
        rw [htrie1]
        change (mkTrieOfEnv envCtx1).overlay (.defnInfo ⟨cv.name, cv.levelParams, tyRawA⟩ valRawA hint) =
          mkTrieOfEnv ⟨.defnInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩ valA.toExpr hint :: envCtx1.consts⟩
        rw [← htyRawE, ← hvalRawE]; rfl
      | mode2NonDefn _ isThm cv val tyH valH tyA tyRawA chkTyRes c1' uc1
          hlim hanc hct hfresh hres hproj hnd htyW hvalW htyE hvalE htyB htyF htyL hTyStep =>
        dsimp only at *
        obtain ⟨htyAW, htyRawE, hAnnT, htyAL, htyResPre, hc1_ok, huc1_ok⟩ :=
          hTyStep.sound hfa1 hag1 hcaps1 hwf1 hrc1 (fun _ => hnop1) htyW htyE htyB htyF htyL hc1 huc1
        let tidx := g1.tasks.size
        have htidx_lt : tidx < gFinal.tasks.size := Nat.lt_of_lt_of_le (by simp [tidx]) htle2
        let tVal : HDeclTask .anon :=
          .valTask isThm false true false chkTyRes false g1.limit
            g1.ctx.hasNat g1.ctx.hasStr g1.ctx.hasPUnit g1.natOpCount
            cv.levelParams tyA valH tyA valH
        have hteq_t : gFinal.tasks.getD tidx default = tVal := by
          rw [hteq2 tidx (by simp [tidx]), array_getD_push_spec g1.tasks _ default tidx (by simp [tidx]),
              ite_eq_right (Nat.lt_irrefl _)]
        have haccI := htasks_acc tidx htidx_lt
        dsimp only [TaskAccepted] at haccI
        rw [hteq_t] at haccI
        obtain ⟨cIn, cOut, hprovIn, hrunT⟩ := haccI
        obtain ⟨hfaT, hidxT⟩ := finalHEnvAgree_of_prefix (envNatOpCount := gFinal.natOpCount) hag1 hbd1 hcaps1 hpref1
          tVal rfl rfl rfl
        have hcp_le : ∀ b c, b ≤ g1.limit →
            CacheProv gFinal.ctx gFinal.natOpCount gFinal.tasks fuel b c → c.Ok envCtx1 := by
          intro b c hb hcp
          induction hcp with
          | emptySmall _ => exact CheckCache.Ok.empty _
          | emptyFull _ => exact CheckCache.Ok.empty _
          | @stepVal _ j cPrev cNext _ _ _ _ _ _ tLim _ _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ ihc =>
            by_cases hjlt : j < tidx
            · have hlimj : tLim < g1.limit := by
                have h0 := htlim1 j hjlt
                rw [← hteq1 j hjlt, ht] at h0; exact h0
              exact hcp1 _ cNext hlimj (.stepVal hj ht (Nat.le_refl _) hprev hrunJ)
            · have hjeq : j = tidx := by
                cases Classical.em (j = tidx) with
                | inl h => exact h
                | inr hne =>
                  have hge : (g1.tasks.push tVal).size ≤ j := by
                    rw [Array.size_push]; simp only [tidx] at hjlt; omega
                  have := htge2 j hge hj
                  rw [ht] at this; dsimp only [HDeclTask.limit] at this
                  change g1.limit + 1 ≤ tLim at this
                  omega
              subst hjeq
              rw [hteq_t] at ht; dsimp only [tVal] at ht; cases ht
              have hcPrev_ok : cPrev.Ok envCtx1 := ihc (Nat.le_refl _)
              rw [hteq_t] at hrunJ
              exact (checkHDeclPairCachedExpected_sound_prefix hfaT hag1 hcaps1 hidxT hwf1 hrc1 (fun _ => hnop1)
                htyAW hvalW htyAW hvalW (fun _ h => htyResPre h)
                (fun hf _ => False.elim (Bool.noConfusion hf)) hcPrev_ok hrunJ).1
          | @stepInd _ j cPrev cNext tLim _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ _ =>
            by_cases hjlt : j < tidx
            · have hlimj : tLim < g1.limit := by
                have h0 := htlim1 j hjlt
                rw [← hteq1 j hjlt, ht] at h0; exact h0
              exact hcp1 _ cNext hlimj (.stepInd hj ht (Nat.le_refl _) hprev hrunJ)
            · have hjeq : j = tidx := by
                cases Classical.em (j = tidx) with
                | inl h => exact h
                | inr hne =>
                  have hge : (g1.tasks.push tVal).size ≤ j := by
                    rw [Array.size_push]; simp only [tidx] at hjlt; omega
                  have := htge2 j hge hj
                  rw [ht] at this; dsimp only [HDeclTask.limit] at this
                  change g1.limit + 1 ≤ tLim at this
                  omega
              subst hjeq
              rw [hteq_t] at ht; dsimp only [tVal] at ht; cases ht
        have hcIn_ok : cIn.Ok envCtx1 := hcp_le g1.limit cIn (Nat.le_refl _) hprovIn
        obtain ⟨_, tyA', stype, u, _, htyEq, _, htyARes, hInfT, hSortT, hthmZ,
          valA, vtype, hvalAW, _, hvalPre, hvalARes, hInfV, hDefV⟩ :=
          checkHDeclPairCachedExpected_sound_prefix hfaT hag1 hcaps1 hidxT hwf1 hrc1 (fun _ => hnop1)
            htyAW hvalW htyAW hvalW (fun _ h => htyResPre h)
            (fun hf _ => False.elim (Bool.noConfusion hf)) hcIn_ok hrunT
        have htyA'eq : tyA' = tyA := htyEq rfl
        subst tyA'
        obtain ⟨hlbV, hfvV, _, _, hlpVA, hAnnV, _⟩ := hvalPre rfl
        have hnoneE : (envCtx1.find? cv.name).isNone = true := by
          have := hag1.1 cv.name; rw [Option.isNone_iff_eq_none.mp hfresh] at this; rw [← this]; rfl
        have hnoneM : (envMod1.find? cv.name).isNone = true := by
          rw [← hsub1.equiv.find?_isNone cv.name]; exact hnoneE
        have hcvJ : ConstantValRunJ rulesJ envMod1 cv tyA.toExpr :=
          ⟨hnoneM, by rw [keyListContainsFO_eq] at hres; exact hres,
           by rw [keyIsProjFnShapeFO_eq] at hproj; exact hproj,
           hnd, htyE ▸ htyB, htyE ▸ htyF, htyE ▸ hAnnT, htyAL,
           hsub1.equiv.constsResolve_eq _ |>.symm ▸ htyARes,
           stype, u, infer_of_thmSub hsub1 hInfT, red_of_thmSub hsub1 hSortT⟩
        have hvfJ : ValueFrontRunJ rulesJ envMod1 cv val tyA.toExpr valA.toExpr :=
          ⟨hvalE ▸ hlbV, hvalE ▸ hfvV, hvalE ▸ hAnnV, hlpVA,
           hsub1.equiv.constsResolve_eq _ |>.symm ▸ hvalARes,
           vtype, infer_of_thmSub hsub1 hInfV, defEq_of_thmSub hsub1 hDefV⟩
        let hci : HConstInfo .anon :=
          if isThm then .thmInfo ⟨cv.name, cv.levelParams, tyA⟩ (HExpr.mkBVar 0)
          else .axiomInfo ⟨cv.name, cv.levelParams, tyA⟩
        let ciCtx : ConstantInfo .anon :=
          if isThm then .thmInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩ (.bvar 0)
          else .axiomInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩
        let ciMod : ConstantInfo .anon :=
          if isThm then .thmInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩ valA.toExpr
          else .axiomInfo ⟨cv.name, cv.levelParams, tyA.toExpr⟩
        have hciW : hci.Wf := by
          cases isThm
          · exact htyAW
          · exact ⟨htyAW, .bvar 0⟩
        have hciTo : hci.toConstInfo = ciCtx := by cases isThm <;> rfl
        have hname : ciCtx.name = cv.name := by cases isThm <;> rfl
        have hextCtx : EnvExt envCtx1 ⟨ciCtx :: envCtx1.consts⟩ :=
          EnvExt.cons (by rw [hname]; exact Option.isNone_iff_eq_none.mp hnoneE)
            (fun _ => ne_projTableName_of_shape (by rw [hname, ← keyIsProjFnShapeFO_eq]; exact hproj) _)
        obtain ⟨hinv', _, hbd', hlen', hag', hcaps'⟩ :=
          FinalHCapsMatch.refresh_of_insertSlot hinv1 hag1 hbd1 (by omega) (by omega)
            (by rw [hname]; exact hnoneE) hciW hciTo hcaps1
        have hsub' : EnvThmSub ⟨ciCtx :: envCtx1.consts⟩ ⟨ciMod :: envMod1.consts⟩ := by
          cases isThm with
          | true => exact hsub1.cons_thm_bvar _ _
          | false => exact hsub1.cons_same _
        have hrunM : DeclRunJ rulesJ (DeclUniformRunJ rulesJ Rules.Red envMod1)
            envMod1
            (if isThm then .thmDecl cv val else .opaqueDecl cv val)
            ⟨ciMod :: envMod1.consts⟩ := by
          cases isThm with
          | true =>
            exact ⟨tyA.toExpr, valA.toExpr, hcvJ,
              ⟨stype, u, infer_of_thmSub hsub1 hInfT, red_of_thmSub hsub1 hSortT, hthmZ rfl⟩,
              hvfJ, by simp [ciMod, rulesJ_thmValue]⟩
          | false => exact ⟨tyA.toExpr, valA.toExpr, hcvJ, hvfJ, rfl⟩
        have hm' : EnvModelTU V .verified ⟨ciMod :: envMod1.consts⟩ :=
          declStep_preservesTU rulesJ_thmValue u1 hT1 (judgeSound_rulesJ_of u1.mp)
            (axiomBits_rulesJ envMod1) hE1
            (fun hI => uniformStepOk V .anon u1 hT1 hE1 hI)
            hrunM
        have hrc' : RecCtorsResolved ⟨ciCtx :: envCtx1.consts⟩ :=
          hrc1.cons_nonRec (by cases isThm <;> simp [ciCtx])
        refine ⟨⟨ciCtx :: envCtx1.consts⟩, ⟨ciMod :: envMod1.consts⟩,
          hinv', hbd', Nat.le_trans hlen' (Nat.succ_le_succ hlen1), hag', ?_, hcaps', hrc', hsub', hm',
          hc1_ok.weaken hextCtx, hlc1, huc1_ok,
          fun i hi => by
            by_cases hlt : i < g1.tasks.size
            · rw [array_getD_push_spec g1.tasks _ default i (by omega), ite_eq_left hlt]
              exact Nat.lt_trans (htlim1 i hlt) (Nat.lt_succ_self _)
            · have heqi : i = g1.tasks.size := by rw [Array.size_push] at hi; omega
              subst heqi
              rw [array_getD_push_spec g1.tasks _ default _ (Nat.lt_succ_self _), ite_eq_right (Nat.lt_irrefl _)]
              exact Nat.lt_succ_self _,
          fun b c hb hcp => (hcp_le b c (Nat.le_of_lt_succ hb) hcp).weaken hextCtx⟩
        rw [htrie1]
        cases isThm <;> simp only [ciCtx, ↓reduceIte, Bool.false_eq_true] <;> rw [← htyRawE] <;> rfl
      | indPar _ block nP plannedAdded ctx' limit' env' indTrie' lc'
          hlim hanc hpin hpOk hparts hne hnb hseq hrcOk =>
        dsimp only at *
        have hlimGt : g1.limit < limit' := by
          have hleLen := seqInstallList_limit_eq hseq
          have hpos : 0 < plannedAdded.reverse.length := by
            cases plannedAdded with
            | nil => exact nomatch hne
            | cons _ _ => simp
          omega
        let tidx := g1.tasks.size
        have htidx_lt : tidx < gFinal.tasks.size := Nat.lt_of_lt_of_le (by simp [tidx]) htle2
        let tInd : HDeclTask .anon :=
          .indTask g1.limit g1.ctx.hasNat g1.ctx.hasStr g1.ctx.hasPUnit g1.natOpCount
            nP g1.indTrie block plannedAdded
        have hteq_t : gFinal.tasks.getD tidx default = tInd := by
          rw [hteq2 tidx (by simp [tidx]), array_getD_push_spec g1.tasks _ default tidx (by simp [tidx]),
              ite_eq_right (Nat.lt_irrefl _)]
        have haccI := htasks_acc tidx htidx_lt
        dsimp only [TaskAccepted] at haccI
        rw [hteq_t] at haccI
        obtain ⟨cIn, cOut, hprovIn, hrunT⟩ := haccI
        obtain ⟨hfaT, hidxT⟩ := finalHEnvAgree_of_prefix (envNatOpCount := gFinal.natOpCount) hag1 hbd1 hcaps1 hpref1
          tInd rfl rfl rfl
        have hcp_le : ∀ b c, b ≤ g1.limit →
            CacheProv gFinal.ctx gFinal.natOpCount gFinal.tasks fuel b c → c.Ok envCtx1 := by
          intro b c hb hcp
          induction hcp with
          | emptySmall _ => exact CheckCache.Ok.empty _
          | emptyFull _ => exact CheckCache.Ok.empty _
          | @stepVal _ j cPrev cNext _ _ _ _ _ _ tLim _ _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ _ =>
            by_cases hjlt : j < tidx
            · have hlimj : tLim < g1.limit := by
                have h0 := htlim1 j hjlt
                rw [← hteq1 j hjlt, ht] at h0; exact h0
              exact hcp1 _ cNext hlimj (.stepVal hj ht (Nat.le_refl _) hprev hrunJ)
            · have hjeq : j = tidx := by
                cases Classical.em (j = tidx) with
                | inl h => exact h
                | inr hne =>
                  have hge : (g1.tasks.push tInd).size ≤ j := by
                    rw [Array.size_push]; simp only [tidx] at hjlt; omega
                  have := htge2 j hge hj
                  rw [ht] at this; dsimp only [HDeclTask.limit] at this
                  change limit' ≤ tLim at this
                  omega
              subst hjeq
              rw [hteq_t] at ht; dsimp only [tInd] at ht; cases ht
          | @stepInd _ j cPrev cNext tLim _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ ihc =>
            by_cases hjlt : j < tidx
            · have hlimj : tLim < g1.limit := by
                have h0 := htlim1 j hjlt
                rw [← hteq1 j hjlt, ht] at h0; exact h0
              exact hcp1 _ cNext hlimj (.stepInd hj ht (Nat.le_refl _) hprev hrunJ)
            · have hjeq : j = tidx := by
                cases Classical.em (j = tidx) with
                | inl h => exact h
                | inr hne =>
                  have hge : (g1.tasks.push tInd).size ≤ j := by
                    rw [Array.size_push]; simp only [tidx] at hjlt; omega
                  have := htge2 j hge hj
                  rw [ht] at this; dsimp only [HDeclTask.limit] at this
                  change limit' ≤ tLim at this
                  omega
              subst hjeq
              rw [hteq_t] at ht; dsimp only [tInd] at ht; cases ht
              have hcPrev_ok : cPrev.Ok envCtx1 := ihc (Nat.le_refl _)
              rw [hteq_t] at hrunJ
              exact (checkIndBlockTaskCached_sound_prefix hag1 hidxT htrie1 hwf1 hcPrev_ok hrunJ).1
        have hcIn_ok : cIn.Ok envCtx1 := hcp_le g1.limit cIn (Nat.le_refl _) hprovIn
        have hU_nd : DeclUniformRunJ Semantics.rulesJND Rules.RedND envCtx1 block nP
            ⟨plannedAdded ++ envCtx1.consts⟩ :=
          (checkIndBlockTaskCached_sound_prefix hag1 hidxT htrie1 hwf1 hcIn_ok hrunT).2
        obtain ⟨added', hrevE, hseqCtx⟩ := seqInstallList_env_irrel plannedAdded.reverse
          g1.ctx g1.limit Env.empty envCtx1 g1.indTrie g1.lc ctx' limit' env' indTrie' lc' hseq
        obtain ⟨hinv', _, _, hbd', hlen', hag', htr', hcaps', hlc', hrev, hkeepV, _⟩ :=
          seqInstallList_spec hinv1 hbd1 hlen1 hag1 htrie1 hcaps1 hlc1 hseqCtx
        have hconstEq : ({ consts := added' ++ envCtx1.consts } : Env .anon).consts =
            plannedAdded ++ envCtx1.consts := by
          rw [hrev, List.reverse_reverse]
        have henvEq : ({ consts := added' ++ envCtx1.consts } : Env .anon) =
            ⟨plannedAdded ++ envCtx1.consts⟩ := by
          simpa using congrArg Env.mk hconstEq
        rw [henvEq] at hag' htr' hcaps' hkeepV
        have hkeep : ∀ k, (envCtx1.find? k).isSome = true →
            (({ consts := plannedAdded ++ envCtx1.consts } : Env .anon).find? k).isSome = true := by
          intro k hk
          cases hf : envCtx1.find? k with
          | none => rw [hf] at hk; exact nomatch hk
          | some ci => rw [hkeepV hf]; rfl
        have hrc' : RecCtorsResolved ⟨plannedAdded ++ envCtx1.consts⟩ :=
          RecCtorsResolved.of_hAdded hag' hrc1 rfl hkeep hrcOk
        have hU_mod : DeclUniformRunJ rulesJ Rules.Red envMod1 block nP
            ⟨plannedAdded ++ envMod1.consts⟩ :=
          declUniformRunJ_rulesJND_of_thmEquiv hsub1.equiv hU_nd
        have hrunM : DeclRunJ rulesJ (DeclUniformRunJ rulesJ Rules.Red envMod1)
            envMod1 (.indDecl block nP) ⟨plannedAdded ++ envMod1.consts⟩ := by
          simp only [DeclRunJ]
          rw [basisPinHitFO_eq] at hpin
          rw [Option.isNone_iff_eq_none.mp hpin]
          exact hU_mod
        have hm' : EnvModelTU V .verified ⟨plannedAdded ++ envMod1.consts⟩ :=
          declStep_preservesTU rulesJ_thmValue u1 hT1 (judgeSound_rulesJ_of u1.mp)
            (axiomBits_rulesJ envMod1) hE1
            (fun hI => uniformStepOk V .anon u1 hT1 hE1 hI)
            hrunM
        have hextCtx : EnvExt envCtx1 ⟨plannedAdded ++ envCtx1.consts⟩ :=
          DeclUniformRunJ.envExt hU_nd
        have hcp_lt : ∀ b c, b < limit' →
            CacheProv gFinal.ctx gFinal.natOpCount gFinal.tasks fuel b c → c.Ok envCtx1 := by
          intro b c hb hcp
          cases hcp with
          | emptySmall _ => exact CheckCache.Ok.empty _
          | emptyFull _ => exact CheckCache.Ok.empty _
          | @stepVal _ j cPrev _ _ _ _ _ _ _ tLim _ _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ =>
            have hjle : j ≤ tidx := by
              cases Classical.em (j ≤ tidx) with
              | inl h => exact h
              | inr hgt =>
                have hge : (g1.tasks.push tInd).size ≤ j := by
                  rw [Array.size_push]; simp only [tidx] at hgt; omega
                have := htge2 j hge hj
                rw [ht] at this; dsimp only [HDeclTask.limit] at this
                change limit' ≤ tLim at this
                omega
            have htLimLe : tLim ≤ g1.limit := by
              by_cases hjlt : j < tidx
              · have h0 := htlim1 j hjlt
                rw [← hteq1 j hjlt, ht] at h0; exact Nat.le_of_lt h0
              · have hjeq : j = tidx := by omega
                subst hjeq; rw [hteq_t] at ht; dsimp only [tInd] at ht; cases ht
            exact hcp_le g1.limit c (Nat.le_refl _) (.stepVal hj ht htLimLe hprev hrunJ)
          | @stepInd _ j cPrev _ tLim _ _ _ _ _ _ _ _ hj ht hjl hprev hrunJ =>
            have hjle : j ≤ tidx := by
              cases Classical.em (j ≤ tidx) with
              | inl h => exact h
              | inr hgt =>
                have hge : (g1.tasks.push tInd).size ≤ j := by
                  rw [Array.size_push]; simp only [tidx] at hgt; omega
                have := htge2 j hge hj
                rw [ht] at this; dsimp only [HDeclTask.limit] at this
                change limit' ≤ tLim at this
                omega
            have htLimLe : tLim ≤ g1.limit := by
              by_cases hjlt : j < tidx
              · have h0 := htlim1 j hjlt
                rw [← hteq1 j hjlt, ht] at h0; exact Nat.le_of_lt h0
              · have hjeq : j = tidx := by omega
                subst hjeq; rw [hteq_t] at ht; dsimp only [tInd] at ht; cases ht; exact Nat.le_refl _
            exact hcp_le g1.limit c (Nat.le_refl _) (.stepInd hj ht htLimLe hprev hrunJ)
        exact ⟨⟨plannedAdded ++ envCtx1.consts⟩, ⟨plannedAdded ++ envMod1.consts⟩,
          hinv', hbd', hlen', hag', htr', hcaps', hrc', hsub1.append_same plannedAdded, hm',
          hc1.weaken hextCtx, hlc', huc1,
          fun i hi => by
            by_cases hlt : i < g1.tasks.size
            · rw [array_getD_push_spec g1.tasks _ default i (by omega), ite_eq_left hlt]
              exact Nat.lt_trans (htlim1 i hlt) hlimGt
            · have heqi : i = g1.tasks.size := by rw [Array.size_push] at hi; omega
              subst heqi
              rw [array_getD_push_spec g1.tasks _ default _ (Nat.lt_succ_self _), ite_eq_right (Nat.lt_irrefl _)]
              exact hlimGt,
          fun b c hb hcp => (hcp_lt b c hb hcp).weaken hextCtx⟩
  obtain ⟨envCtx, envMod, _, hbd, _, hag, htrie, hcaps, _, hsub, hm, _, _, _, _, _⟩ :=
    hgo htr (FinalHEnvPrefix.refl (phaseATrace_prefix_props htr hinv₀.toShape hbd₀ hlen₀).2.2.2.1)
      (Nat.le_refl _) (fun _ _ => rfl) (fun _ h1 h2 => by omega)
  have hfind_eq : ∀ k, (gFinal.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k := by
    intro k
    rw [FinalHEnv.find?_eq, ← hag.1 k]
    unfold FinalHEnv.indexedFind?
    cases hs : gFinal.ctx.findSlot? k with
    | none => rfl
    | some p =>
      dsimp only
      rw [ite_eq_left (Nat.ble_eq_true_of_le (hbd k p hs))]
      rfl
  exact ⟨envCtx, envMod, hfind_eq, hag, hcaps, htrie, hsub, hm.toT⟩

/-! ## Section 8: Headline end-to-end `StrongModel` & consistency theorems for `NativeABI` -/

/-- Fold a list of `(words, byteLen)` `CFK1` chunks through `nativeEnvAddBatch`
starting from `env`. -/
def nativeLoadChunks (env : PhaseAEnv) : List (Array UInt32 × Nat) → PhaseAEnv
  | [] => env
  | (ws, len) :: rest => nativeLoadChunks (nativeEnvAddBatch env ws len) rest

theorem nativeLoadChunks_trace :
    ∀ (chunks : List (Array UInt32 × Nat)) (env env' : PhaseAEnv),
      nativeLoadChunks env chunks = env' →
      env'.failed = false →
      env.failed = false ∧
      ∃ ds : List (Declaration .anon),
        PhaseATrace (PhaseAGhost.ofEnv env) ds (PhaseAGhost.ofEnv env')
  | [], env, env', h, hok => by subst h; exact ⟨hok, [], .nil _⟩
  | (ws, len) :: rest, env, env', h, hok => by
    unfold nativeLoadChunks at h
    have h1ok : (nativeEnvAddBatch env ws len).failed = false :=
      (nativeLoadChunks_trace rest _ env' h hok).1
    obtain ⟨h0ok, ds1, _, htr1⟩ := nativeEnvAddBatch_trace rfl h1ok
    obtain ⟨_, ds2, htr2⟩ := nativeLoadChunks_trace rest _ env' h hok
    exact ⟨h0ok, ds1 ++ ds2, htr1.trans htr2⟩

private theorem find?_same_cv_of_thmEquiv {md : Mode} {envCtx envMod : Env md}
    (heq : EnvThmEquiv envCtx envMod) {k : Key md} {c : ConstantInfo md}
    (hf : envCtx.find? k = some c) :
    ∃ c', envMod.find? k = some c' ∧ c'.toConstantVal = c.toConstantVal := by
  have he := heq k
  rw [hf] at he
  cases h2 : envMod.find? k with
  | none => rw [h2] at he; exact nomatch he
  | some c' =>
    rw [h2] at he
    have he' : c.eraseThmVal = c'.eraseThmVal := Option.some.inj he
    refine ⟨c', rfl, ?_⟩
    cases c <;> cases c' <;>
      simp_all [ConstantInfo.eraseThmVal, ConstantInfo.toConstantVal]

/-- **End-to-end `EnvModelT` for any `CFK1` chunk load whose tasks are all accepted.**
Links `env.ctx` directly to the modeled `envCtx`/`envMod` via `find?`, `HEnvAgree`,
`FinalHCapsMatch`, and `EnvThmEquiv`, allowing multi-worker slice covers (via
`nativeCheckBatchCached_sound`) to connect directly. -/
theorem nativeABI_of_tasksAccepted (V : Type w) [SetTheory V]
    {capHint fuel : Nat} {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv}
    (hcap : capHint ≤ 1073741816)
    (hload : nativeLoadChunks (nativeEnvEmpty capHint) chunks = env)
    (hf : env.failed = false)
    (hacc : ∀ i, i < env.tasks.size →
      TaskAccepted env.ctx env.natOpCount env.tasks fuel i) :
    env.failed = false ∧
    ∃ envCtx envMod : Env .anon,
      (∀ k, (env.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
      HEnvAgree env.ctx env.limit envCtx ∧
      FinalHCapsMatch env.ctx envCtx ∧
      EnvThmEquiv envCtx envMod ∧
      EnvModelT V .verified envMod := by
  obtain ⟨_, ds, htr⟩ := nativeLoadChunks_trace chunks _ env hload hf
  obtain ⟨m, hpow, _, hm⟩ := nextPow2Loop_le_31 (target := capHint * 2 + 16) (by omega)
  obtain ⟨hinv₀, hlen₀, hnone₀⟩ := FinalHEnv.empty_inv (md := .anon) hpow hm true
  obtain ⟨envCtx, envMod, hfind_eq, hag, hcaps, _, hsub, hmod⟩ :=
    phaseATrace_replay_envModelT (V := V) htr hinv₀
      (fun k p hp => nomatch (hnone₀ k ▸ hp))
      (Nat.le_of_eq hlen₀) rfl hnone₀ rfl ⟨rfl, rfl, rfl⟩ rfl
      (by unfold nativeEnvEmpty; dsimp only; split <;> exact CheckCache.Ok.empty _)
      (LiftCache.empty_sound _) (UnliftCache.empty_sound _)
      hacc
  exact ⟨hf, envCtx, envMod, hfind_eq, hag, hcaps, hsub.equiv, hmod⟩

/-- **End-to-end `EnvModelT` for `NativeABI` (Root 3 `nativeCheckBatch`).**
Covers `mode = 0`, `mode = 1`, and `mode = 2` for any list of `CFK1` chunks. -/
theorem nativeABI_envModelT (V : Type w) [SetTheory V]
    {capHint fuel : Nat} {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv}
    (hcap : capHint ≤ 1073741816)
    (hload : nativeLoadChunks (nativeEnvEmpty capHint) chunks = env)
    (hchk : env.tasks.size < cfCheckErrBit)
    (hpass : nativeCheckBatch env 0 env.tasks.size fuel = env.tasks.size) :
    env.failed = false ∧
    ∃ envCtx envMod : Env .anon,
      (∀ k, (env.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
      HEnvAgree env.ctx env.limit envCtx ∧
      FinalHCapsMatch env.ctx envCtx ∧
      EnvThmEquiv envCtx envMod ∧
      EnvModelT V .verified envMod := by
  obtain ⟨hf, hacc⟩ := nativeCheckBatch_sound (Nat.zero_le _) (Nat.le_refl _)
    (by rw [Nat.sub_zero]; exact hchk) (by rw [Nat.sub_zero]; exact hpass)
  exact nativeABI_of_tasksAccepted V hcap hload hf (fun i hi => hacc i (Nat.zero_le _) hi)

/-- **End-to-end consistency (`False`) for `NativeABI` (Root 3 `nativeCheckBatch`).**
Quantifies directly over `env.ctx`: no entry stored in `env.ctx` has type `False`. -/
theorem nativeABI_no_proof_of_False (V : Type w) [SetTheory V]
    {capHint fuel : Nat} {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv}
    (hcap : capHint ≤ 1073741816)
    (hload : nativeLoadChunks (nativeEnvEmpty capHint) chunks = env)
    (hchk : env.tasks.size < cfCheckErrBit)
    (hpass : nativeCheckBatch env 0 env.tasks.size fuel = env.tasks.size) :
    env.failed = false ∧
    ∀ (k : Key .anon) (hci : HConstInfo .anon),
      env.ctx.find? k = some hci →
      hci.toConstInfo.toConstantVal.type = .const falseName [] → False := by
  obtain ⟨hf, envCtx, _, hfind_eq, _, _, heq, ⟨⟨mp, _⟩, _⟩⟩ :=
    nativeABI_envModelT V hcap hload hchk hpass
  refine ⟨hf, fun k hci hfk hty => ?_⟩
  have hfc : envCtx.find? k = some hci.toConstInfo := by rw [← hfind_eq k, hfk]; rfl
  obtain ⟨c', hc', hcv⟩ := find?_same_cv_of_thmEquiv heq hfc
  exact no_constant_of_False mp c' (find?_mem hc') (by rw [hcv]; exact hty)

/-- **End-to-end consistency (`Empty`) for `NativeABI` (Root 3 `nativeCheckBatch`).**
Quantifies directly over `env.ctx`: no entry stored in `env.ctx` has type `Empty`. -/
theorem nativeABI_no_proof_of_Empty (V : Type w) [SetTheory V]
    {capHint fuel : Nat} {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv}
    (hcap : capHint ≤ 1073741816)
    (hload : nativeLoadChunks (nativeEnvEmpty capHint) chunks = env)
    (hchk : env.tasks.size < cfCheckErrBit)
    (hpass : nativeCheckBatch env 0 env.tasks.size fuel = env.tasks.size) :
    env.failed = false ∧
    ∀ (k : Key .anon) (hci : HConstInfo .anon),
      env.ctx.find? k = some hci →
      hci.toConstInfo.toConstantVal.type = .const emptyName [] → False := by
  obtain ⟨hf, envCtx, _, hfind_eq, _, _, heq, ⟨⟨mp, _⟩, _⟩⟩ :=
    nativeABI_envModelT V hcap hload hchk hpass
  refine ⟨hf, fun k hci hfk hty => ?_⟩
  have hfc : envCtx.find? k = some hci.toConstInfo := by rw [← hfind_eq k, hfk]; rfl
  obtain ⟨c', hc', hcv⟩ := find?_same_cv_of_thmEquiv heq hfc
  exact no_constant_of_Empty mp c' (find?_mem hc') (by rw [hcv]; exact hty)

/-- **End-to-end `EnvModelT` for persistent-cache `NativeABI` (Root 6 `nativeCheckBatchCached`).** -/
theorem nativeABICached_envModelT (V : Type w) [SetTheory V]
    {capHint fuel small : Nat} {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv}
    {wc' : WorkerCache .anon}
    (hcap : capHint ≤ 1073741816)
    (hload : nativeLoadChunks (nativeEnvEmpty capHint) chunks = env)
    (hchk : env.tasks.size < cfCheckErrBit)
    (hpass : nativeCheckBatchCached env (nativeWorkerCacheEmpty small) 0 env.tasks.size fuel =
      ⟨env.tasks.size, wc'⟩) :
    env.failed = false ∧
    ∃ envCtx envMod : Env .anon,
      (∀ k, (env.ctx.find? k).map HConstInfo.toConstInfo = envCtx.find? k) ∧
      HEnvAgree env.ctx env.limit envCtx ∧
      FinalHCapsMatch env.ctx envCtx ∧
      EnvThmEquiv envCtx envMod ∧
      EnvModelT V .verified envMod := by
  obtain ⟨hf, _, hacc⟩ := nativeCheckBatchCached_sound
    (nativeWorkerCacheEmpty_prov env.ctx env.natOpCount env.tasks fuel small)
    (Nat.zero_le _) (Nat.le_refl _) (by rw [Nat.sub_zero]; exact hchk) (by rw [Nat.sub_zero]; exact hpass)
  exact nativeABI_of_tasksAccepted V hcap hload hf (fun i hi => hacc i (Nat.zero_le _) hi)

/-- **End-to-end consistency (`False`) for persistent-cache `NativeABI` (Root 6).**
Quantifies directly over `env.ctx`: no entry stored in `env.ctx` has type `False`. -/
theorem nativeABICached_no_proof_of_False (V : Type w) [SetTheory V]
    {capHint fuel small : Nat} {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv}
    {wc' : WorkerCache .anon}
    (hcap : capHint ≤ 1073741816)
    (hload : nativeLoadChunks (nativeEnvEmpty capHint) chunks = env)
    (hchk : env.tasks.size < cfCheckErrBit)
    (hpass : nativeCheckBatchCached env (nativeWorkerCacheEmpty small) 0 env.tasks.size fuel =
      ⟨env.tasks.size, wc'⟩) :
    env.failed = false ∧
    ∀ (k : Key .anon) (hci : HConstInfo .anon),
      env.ctx.find? k = some hci →
      hci.toConstInfo.toConstantVal.type = .const falseName [] → False := by
  obtain ⟨hf, envCtx, _, hfind_eq, _, _, heq, ⟨⟨mp, _⟩, _⟩⟩ :=
    nativeABICached_envModelT V hcap hload hchk hpass
  refine ⟨hf, fun k hci hfk hty => ?_⟩
  have hfc : envCtx.find? k = some hci.toConstInfo := by rw [← hfind_eq k, hfk]; rfl
  obtain ⟨c', hc', hcv⟩ := find?_same_cv_of_thmEquiv heq hfc
  exact no_constant_of_False mp c' (find?_mem hc') (by rw [hcv]; exact hty)

/-- **End-to-end consistency (`Empty`) for persistent-cache `NativeABI` (Root 6).**
Quantifies directly over `env.ctx`: no entry stored in `env.ctx` has type `Empty`. -/
theorem nativeABICached_no_proof_of_Empty (V : Type w) [SetTheory V]
    {capHint fuel small : Nat} {chunks : List (Array UInt32 × Nat)} {env : PhaseAEnv}
    {wc' : WorkerCache .anon}
    (hcap : capHint ≤ 1073741816)
    (hload : nativeLoadChunks (nativeEnvEmpty capHint) chunks = env)
    (hchk : env.tasks.size < cfCheckErrBit)
    (hpass : nativeCheckBatchCached env (nativeWorkerCacheEmpty small) 0 env.tasks.size fuel =
      ⟨env.tasks.size, wc'⟩) :
    env.failed = false ∧
    ∀ (k : Key .anon) (hci : HConstInfo .anon),
      env.ctx.find? k = some hci →
      hci.toConstInfo.toConstantVal.type = .const emptyName [] → False := by
  obtain ⟨hf, envCtx, _, hfind_eq, _, _, heq, ⟨⟨mp, _⟩, _⟩⟩ :=
    nativeABICached_envModelT V hcap hload hchk hpass
  refine ⟨hf, fun k hci hfk hty => ?_⟩
  have hfc : envCtx.find? k = some hci.toConstInfo := by rw [← hfind_eq k, hfk]; rfl
  obtain ⟨c', hc', hcv⟩ := find?_same_cv_of_thmEquiv heq hfc
  exact no_constant_of_Empty mp c' (find?_mem hc') (by rw [hcv]; exact hty)

end Ix.Kernel
