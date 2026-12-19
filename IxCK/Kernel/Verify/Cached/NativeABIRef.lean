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
    (cache : CheckCache md) (lc : LiftCache md) (uc : UnliftCache md) (kind : BasisKind)
    (st' : CachedCheckState md)
    (h : seqInstallBasis ⟨ctx, limit, env₁, indTrie, cache, lc, uc⟩ kind = .ok st') :
    ∃ added, st'.env.consts = added ++ env₁.consts ∧
      seqInstallBasis ⟨ctx, limit, env₂, indTrie, cache, lc, uc⟩ kind =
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

private theorem installSumCtorsH_env_irrel {md : Mode} (nP : Nat) :
    ∀ (cs : List (CtorCheckedH md)) (ctx : FinalHEnv md) (limit : Nat)
      (env₁ env₂ : Env md) (indTrie : FinalTrie md) (inst : InstallCtorsRes md),
      installSumCtorsH nP cs ctx limit env₁ indTrie = .ok inst →
      ∃ added, inst.env.consts = added ++ env₁.consts ∧
        installSumCtorsH nP cs ctx limit env₂ indTrie =
          .ok { inst with env := ⟨added ++ env₂.consts⟩ }
  | [], _, _, env₁, env₂, _, inst, h => by
    unfold installSumCtorsH at h ⊢
    obtain rfl := SilentM.ok.inj h
    exact ⟨[], rfl, rfl⟩
  | c :: cs, ctx, limit, env₁, env₂, indTrie, inst, h => by
    unfold installSumCtorsH at h ⊢
    by_cases h1 : (ctx.indexedFind? limit c.cv.name).isSome = true
    · rw [ite_eq_left h1] at h; exact nomatch h
    rw [ite_eq_right h1] at h ⊢
    obtain ⟨added, heq, hrest⟩ := installSumCtorsH_env_irrel nP cs _ (limit + 1)
      ⟨.ctorInfo c.cv nP c.nF :: env₁.consts⟩ ⟨.ctorInfo c.cv nP c.nF :: env₂.consts⟩
      (indTrie.overlay (.ctorInfo c.cv nP c.nF)) inst h
    exact ⟨added ++ [.ctorInfo c.cv nP c.nF],
      by rw [heq, List.append_assoc]; rfl, by rw [List.append_assoc, List.singleton_append]; exact hrest⟩

private theorem checkNativeTableCached_env_irrel {md : Mode} (p : NativeParts md)
    (ctorsA : List (ConstantVal md × Nat)) (sortss : List (List Level))
    (ctx₃ : FinalHEnv md) (limit₃ : Nat) (env₁ env₂ : Env md) (indTrie₃ : FinalTrie md)
    (cache : CheckCache md) (lc : LiftCache md) (uc : UnliftCache md)
    (st' : CachedCheckState md)
    (h : checkNativeTableCached p ctorsA sortss ctx₃ limit₃ env₁ indTrie₃ cache lc uc = .ok st') :
    ∃ added, st'.env.consts = added ++ env₁.consts ∧
      checkNativeTableCached p ctorsA sortss ctx₃ limit₃ env₂ indTrie₃ cache lc uc =
        .ok { st' with env := ⟨added ++ env₂.consts⟩ } := by
  unfold checkNativeTableCached at h ⊢
  cases ctorsA with
  | nil => obtain rfl := SilentM.ok.inj h; exact ⟨[], rfl, rfl⟩
  | cons cA restC =>
    cases restC with
    | cons _ _ => obtain rfl := SilentM.ok.inj h; exact ⟨[], rfl, rfl⟩
    | nil =>
      cases sortss with
      | nil => obtain rfl := SilentM.ok.inj h; exact ⟨[], rfl, rfl⟩
      | cons sorts restS =>
        cases restS with
        | cons _ _ => obtain rfl := SilentM.ok.inj h; exact ⟨[], rfl, rfl⟩
        | nil =>
          dsimp only at h ⊢
          by_cases hn : Nat.beq p.nIdx 0 = true
          · rw [ite_eq_left hn] at h ⊢
            unfold checkStructProjTableCached at h ⊢
            cases hb : structProjBodiesDirect p.cvT.name p.nP cA.2 cA.1.type with
            | none => rw [hb] at h; exact nomatch h
            | some bodies =>
              rw [hb] at h; dsimp only at h ⊢
              by_cases h1 : (!Nat.beq bodies.size cA.2) = true
              · rw [ite_eq_left h1] at h; exact nomatch h
              rw [ite_eq_right h1] at h ⊢
              by_cases h2 : (!allProjFnFreeH ctx₃ limit₃ p.cvT.name cA.2) = true
              · rw [ite_eq_left h2] at h; exact nomatch h
              rw [ite_eq_right h2] at h ⊢
              by_cases h3 : ctx₃.hasAt limit₃ (projTableName p.cvT.name) = true
              · rw [ite_eq_left h3] at h; exact nomatch h
              rw [ite_eq_right h3] at h ⊢
              by_cases h4 : (!(liftCheckProjBodiesGo ctx₃ limit₃ p.cvT.levelParams p.nP bodies cA.2 0 ((Array.emptyWithCapacity cA.2).push HExpr.dummy).pop cache lc).ok) = true
              · rw [ite_eq_left h4] at h; exact nomatch h
              rw [ite_eq_right h4] at h ⊢
              cases h
              exact ⟨[_], rfl, rfl⟩
          · rw [ite_eq_right hn] at h ⊢
            cases h; exact ⟨[], rfl, rfl⟩

private theorem checkNativeTailCached_env_irrel {md : Mode}
    (fuel : Nat) (pre : Bool) (limit₀ : Nat)
    (ctx₁ : FinalHEnv md) (limit₁ : Nat) (env₁ env₂ : Env md) (indTrie₁ : FinalTrie md)
    (cvTa : ConstantVal md) (p : NativeParts md) (ctorsH : List (CtorCheckedH md))
    (ctorsA : List (ConstantVal md × Nat)) (sortss : List (List Level))
    (cache : CheckCache md) (lc : LiftCache md) (uc : UnliftCache md)
    (st' : CachedCheckState md)
    (h : checkNativeTailCached fuel pre limit₀ ctx₁ limit₁ env₁ indTrie₁ cvTa p ctorsH ctorsA sortss cache lc uc = .ok st') :
    ∃ added, st'.env.consts = added ++ env₁.consts ∧
      checkNativeTailCached fuel pre limit₀ ctx₁ limit₁ env₂ indTrie₁ cvTa p ctorsH ctorsA sortss cache lc uc =
        .ok { st' with env := ⟨added ++ env₂.consts⟩ } := by
  unfold checkNativeTailCached at h ⊢
  by_cases hlg : (p.large && !p.resSort.isNeverZero && decide (2 ≤ p.ctors.length)) = true
  · rw [ite_eq_left hlg] at h; exact nomatch h
  rw [ite_eq_right hlg] at h ⊢
  cases ho : openPisAtFvarsDirect (p.nP + p.nIdx) cvTa.type 0 with
  | none => rw [ho] at h; exact nomatch h
  | some tq =>
    rw [ho] at h; dsimp only at h ⊢
    cases hfi : checkStructFieldSortsICached fuel ctx₁ limit₁ true false p.resSort p.nP
        (tq.1.drop p.nP) [] p.nIdx cache lc with
    | error _ => rw [hfi] at h; exact nomatch h
    | ok rIdx =>
      rw [hfi] at h; dsimp only at h ⊢
      by_cases hnf : (!(nativeFieldsOkH ctx₁ limit₀ p.cvT.name p.cvT.levelParams p.nP p.nIdx ctorsA p.kinds rIdx.cache rIdx.lc).ok) = true
      · rw [ite_eq_left hnf] at h; exact nomatch h
      rw [ite_eq_right hnf] at h ⊢
      by_cases hnr : (!nativeRulesOkDirect p.cvR.name (levelParamsToLevels p.cvR.levelParams) .never p.nP p.ctors.length ctorsA p.kinds p.rhss p.cvR.type) = true
      · rw [ite_eq_left hnr] at h; exact nomatch h
      rw [ite_eq_right hnr] at h ⊢
      cases hs : installSumCtorsH p.nP ctorsH ctx₁ limit₁ env₁ indTrie₁ with
      | error _ => rw [hs] at h; exact nomatch h
      | ok inst =>
        rw [hs] at h; dsimp only at h ⊢
        obtain ⟨added1, heq1, hs2⟩ := installSumCtorsH_env_irrel p.nP ctorsH ctx₁ limit₁ env₁ env₂ indTrie₁ inst hs
        rw [hs2]; dsimp only at h ⊢
        cases hrec : checkNativeRecCached fuel pre inst.ctx inst.limit p cvTa ctorsA _ _ uc with
        | error _ => rw [hrec] at h; exact nomatch h
        | ok rRec =>
          rw [hrec] at h; dsimp only at h ⊢
          by_cases hpl : (!allRecRulePlain rRec.cvRa.type p.majorIdx p.rulePrefix p.nP ctorsA) = true
          · rw [ite_eq_left hpl] at h; exact nomatch h
          rw [ite_eq_right hpl] at h ⊢
          let ciR : ConstantInfo md := .recInfo rRec.cvRa p.majorIdx p.rulePrefix
            (sumRulesH inst.ctx inst.limit rRec.cvRa.name p.nP p.majorIdx p.rulePrefix rRec.cvRa.type ctorsA rRec.rhss)
          obtain ⟨added2, heq2, htab⟩ := checkNativeTableCached_env_irrel p ctorsA sortss _ _
            ⟨ciR :: inst.env.consts⟩ ⟨ciR :: (added1 ++ env₂.consts)⟩ _ _ _ _ st' h
          refine ⟨added2 ++ ciR :: added1, by rw [heq2, heq1]; simp only [List.append_assoc, List.cons_append], ?_⟩
          rw [htab]; simp only [List.append_assoc, List.cons_append]

private theorem checkNativeCached_env_irrel {md : Mode}
    (fuel : Nat) (pre : Bool) (ctx : FinalHEnv md) (limit : Nat)
    (env₁ env₂ : Env md) (indTrie : FinalTrie md)
    (cache : CheckCache md) (lc : LiftCache md) (uc : UnliftCache md)
    (p₀ : NativeParts md) (st' : CachedCheckState md)
    (h : checkNativeCached fuel pre ⟨ctx, limit, env₁, indTrie, cache, lc, uc⟩ p₀ = .ok st') :
    ∃ added, st'.env.consts = added ++ env₁.consts ∧
      checkNativeCached fuel pre ⟨ctx, limit, env₂, indTrie, cache, lc, uc⟩ p₀ =
        .ok { st' with env := ⟨added ++ env₂.consts⟩ } := by
  unfold checkNativeCached at h ⊢
  dsimp only at h ⊢
  by_cases hnod : (!keysNodupFO (mapCtorNames p₀.ctors)) = true
  · rw [ite_eq_left hnod] at h; exact nomatch h
  rw [ite_eq_right hnod] at h ⊢
  by_cases hlim : Nat.ble 1073741823 (limit + p₀.ctors.length + 3) = true
  · rw [ite_eq_left hlim] at h; exact nomatch h
  rw [ite_eq_right hlim] at h ⊢
  cases hi : checkSumIndPreCached fuel pre ctx limit p₀.toInductiveShape cache lc uc with
  | error _ => rw [hi] at h; exact nomatch h
  | ok rInd =>
    rw [hi] at h; dsimp only at h ⊢
    cases ho : openPisAtFvarsDirect (p₀.complete rInd.p₁).nP rInd.cvTa.type 0 with
    | none => rw [ho] at h; exact nomatch h
    | some tq =>
      rw [ho] at h; dsimp only at h ⊢
      let ctx1 := (ctx.insertSlot (UInt32.ofNat (limit + 1))
        (.indInfo ⟨rInd.cvTa.name, rInd.cvTa.levelParams, rInd.tyH⟩
          (nativeCapsAtFO rInd.p₁ (nativeRawRecFO p₀)))).refreshCaps (limit + 1)
      cases hc : checkSumCtorsCached fuel pre ctx1 (limit + 1)
          (p₀.complete rInd.p₁).cvT.name (p₀.complete rInd.p₁).cvT.levelParams
          (p₀.complete rInd.p₁).nP (p₀.complete rInd.p₁).nIdx (p₀.complete rInd.p₁).resSort
          (p₀.complete rInd.p₁).isProp (p₀.complete rInd.p₁).large (mapFvarTypeD tq.1)
          (p₀.complete rInd.p₁).ctors rInd.cache rInd.lc rInd.uc with
      | error _ => rw [hc] at h; exact nomatch h
      | ok rCt =>
        rw [hc] at h; dsimp only at h ⊢
        cases hk : classifyFixKindsDirect (p₀.complete rInd.p₁).cvT.name (p₀.complete rInd.p₁).cvT.levelParams
            (p₀.complete rInd.p₁).nP (p₀.complete rInd.p₁).nIdx (mapCtorCheckedToVal rCt.ctorsH) with
        | error _ => rw [hk] at h; exact nomatch h
        | ok kinds =>
          rw [hk] at h; dsimp only at h ⊢
          by_cases hrec : indCapsEqFO (nativeCapsFO ((p₀.complete rInd.p₁).withKinds kinds))
              (nativeCapsAtFO rInd.p₁ (nativeRawRecFO p₀)) = true
          · rw [ite_eq_left hrec] at h ⊢
            let ciI : ConstantInfo md := .indInfo rInd.cvTa (nativeCapsAtFO rInd.p₁ (nativeRawRecFO p₀))
            obtain ⟨added, heq, ht2⟩ := checkNativeTailCached_env_irrel fuel pre limit _ _
              ⟨ciI :: env₁.consts⟩ ⟨ciI :: env₂.consts⟩ _ rInd.cvTa _ rCt.ctorsH _ rCt.sortss
              rCt.cache rCt.lc rCt.uc st' h
            exact ⟨added ++ [ciI], by rw [heq, List.append_assoc]; rfl, by rw [ht2]; simp only [List.append_assoc, List.singleton_append]⟩
          · rw [ite_eq_right hrec] at h ⊢
            cases hc' : checkSumCtorsCached fuel pre _ _
                (p₀.complete rInd.p₁).cvT.name (p₀.complete rInd.p₁).cvT.levelParams
                (p₀.complete rInd.p₁).nP (p₀.complete rInd.p₁).nIdx (p₀.complete rInd.p₁).resSort
                (p₀.complete rInd.p₁).isProp (p₀.complete rInd.p₁).large (mapFvarTypeD tq.1)
                (p₀.complete rInd.p₁).ctors (CheckCache.empty 512 1024 1024 256) rCt.lc rCt.uc with
            | error _ => rw [hc'] at h; exact nomatch h
            | ok rCt' =>
              rw [hc'] at h; dsimp only at h ⊢
              cases hk' : classifyFixKindsDirect (p₀.complete rInd.p₁).cvT.name (p₀.complete rInd.p₁).cvT.levelParams
                  (p₀.complete rInd.p₁).nP (p₀.complete rInd.p₁).nIdx (mapCtorCheckedToVal rCt'.ctorsH) with
              | error _ => rw [hk'] at h; exact nomatch h
              | ok kinds' =>
                rw [hk'] at h; dsimp only at h ⊢
                by_cases hrec' : indCapsEqFO (nativeCapsFO ((p₀.complete rInd.p₁).withKinds kinds'))
                    (nativeCapsAtFO rInd.p₁ (nativeIsRecFO kinds)) = true
                · rw [ite_eq_left hrec'] at h ⊢
                  let ciI' : ConstantInfo md := .indInfo rInd.cvTa (nativeCapsAtFO rInd.p₁ (nativeIsRecFO kinds))
                  obtain ⟨added, heq, ht2⟩ := checkNativeTailCached_env_irrel fuel pre limit _ _
                    ⟨ciI' :: env₁.consts⟩ ⟨ciI' :: env₂.consts⟩ _ rInd.cvTa _ rCt'.ctorsH _ rCt'.sortss
                    rCt'.cache rCt'.lc rCt'.uc st' h
                  exact ⟨added ++ [ciI'], by rw [heq, List.append_assoc]; rfl, by rw [ht2]; simp only [List.append_assoc, List.singleton_append]⟩
                · rw [ite_eq_right hrec'] at h; exact nomatch h

private theorem checkIndMembersCached_env_irrel {md : Mode} (fuel : Nat) (pre : Bool)
    (blockNames : List (Key md)) (caps : IndCaps md) :
    ∀ (ctx : FinalHEnv md) (limit : Nat) (env₁ env₂ : Env md) (indTrie : FinalTrie md)
      (cs : List (ConstantInfo md)) (cache : CheckCache md) (lc : LiftCache md) (uc : UnliftCache md)
      (r : ModeledMembersRes md),
      checkIndMembersCached fuel pre blockNames caps ctx limit env₁ indTrie cs cache lc uc = .ok r →
      ∃ added, r.env.consts = added ++ env₁.consts ∧
        checkIndMembersCached fuel pre blockNames caps ctx limit env₂ indTrie cs cache lc uc =
          .ok { r with env := ⟨added ++ env₂.consts⟩ }
  | _, _, env₁, env₂, _, [], _, _, _, r, h => by
    unfold checkIndMembersCached at h ⊢
    obtain rfl := SilentM.ok.inj h
    exact ⟨[], rfl, rfl⟩
  | ctx, limit, env₁, env₂, indTrie, ci :: rest, cache, lc, uc, r, h => by
    unfold checkIndMembersCached at h ⊢
    cases h0 : checkMemberValCached fuel pre blockNames ctx limit ci.toConstantVal cache lc uc with
    | error _ => rw [h0] at h; exact nomatch h
    | ok r0 =>
      rw [h0] at h; dsimp only at h ⊢
      cases ci with
      | indInfo _ _ =>
        obtain ⟨added, heq, hr⟩ := checkIndMembersCached_env_irrel fuel pre blockNames caps _ _
          ⟨_ :: env₁.consts⟩ ⟨_ :: env₂.consts⟩ _ rest r0.cache r0.lc r0.uc r h
        exact ⟨added ++ [_], by rw [heq, List.append_assoc]; rfl, by rw [List.append_assoc, List.singleton_append]; exact hr⟩
      | ctorInfo _ nP nF =>
        obtain ⟨added, heq, hr⟩ := checkIndMembersCached_env_irrel fuel pre blockNames caps _ _
          ⟨_ :: env₁.consts⟩ ⟨_ :: env₂.consts⟩ _ rest r0.cache r0.lc r0.uc r h
        exact ⟨added ++ [_], by rw [heq, List.append_assoc]; rfl, by rw [List.append_assoc, List.singleton_append]; exact hr⟩
      | _ => exact nomatch h

private theorem provisionRecsCached_env_irrel {md : Mode} (fuel : Nat) (pre : Bool)
    (blockNames : List (Key md)) :
    ∀ (ctx : FinalHEnv md) (limit : Nat) (env₁ env₂ : Env md) (recs : List (ConstantInfo md))
      (cache : CheckCache md) (lc : LiftCache md) (uc : UnliftCache md)
      (r : ProvisionRecsRes md),
      provisionRecsCached fuel pre blockNames ctx limit env₁ recs cache lc uc = .ok r →
      ∃ added, r.envSelf.consts = added ++ env₁.consts ∧
        provisionRecsCached fuel pre blockNames ctx limit env₂ recs cache lc uc =
          .ok { r with envSelf := ⟨added ++ env₂.consts⟩ }
  | _, _, env₁, env₂, [], _, _, _, r, h => by
    unfold provisionRecsCached at h ⊢
    obtain rfl := SilentM.ok.inj h
    exact ⟨[], rfl, rfl⟩
  | ctx, limit, env₁, env₂, ci :: rest, cache, lc, uc, r, h => by
    unfold provisionRecsCached at h ⊢
    cases ci with
    | recInfo _ mI rP rules =>
      cases h0 : checkMemberValCached fuel pre blockNames ctx limit _ cache lc uc with
      | error _ => rw [h0] at h; exact nomatch h
      | ok r0 =>
        rw [h0] at h; dsimp only at h ⊢
        cases hp : provisionRecsCached fuel pre blockNames _ _ ⟨_ :: env₁.consts⟩ rest r0.cache r0.lc r0.uc with
        | error _ => rw [hp] at h; exact nomatch h
        | ok rp =>
          rw [hp] at h; dsimp only at h ⊢
          obtain ⟨added, heq, hr⟩ := provisionRecsCached_env_irrel fuel pre blockNames _ _
            ⟨_ :: env₁.consts⟩ ⟨_ :: env₂.consts⟩ rest r0.cache r0.lc r0.uc rp hp
          rw [hr]; cases h
          exact ⟨added ++ [_], by rw [heq, List.append_assoc]; rfl, by simp only [List.append_assoc, List.singleton_append]⟩
    | _ => exact nomatch h

private theorem finalizeModeledRecsH_env_irrel {md : Mode} :
    ∀ (ctx : FinalHEnv md) (env₁ env₂ : Env md) (indTrie : FinalTrie md) (lc : LiftCache md)
      (recs : List (CheckedModeledRecH md)),
      ∃ added,
        (finalizeModeledRecsH ctx env₁ indTrie lc recs).2.1.consts = added ++ env₁.consts ∧
        finalizeModeledRecsH ctx env₂ indTrie lc recs =
          let out := finalizeModeledRecsH ctx env₁ indTrie lc recs
          (out.1, ⟨added ++ env₂.consts⟩, out.2.2.1, out.2.2.2)
  | _, env₁, env₂, _, _, [] => ⟨[], rfl, rfl⟩
  | ctx, env₁, env₂, indTrie, lc, r :: rest => by
    unfold finalizeModeledRecsH
    let ci : ConstantInfo md := .recInfo r.cvA r.mI r.rP r.rules
    cases hpr : hLiftRecRulesMemo r.rules lc with
    | mk hrules lc1 =>
      let hci : HConstInfo md := .recInfo ⟨r.cvA.name, r.cvA.levelParams, r.typeH⟩ r.mI r.rP hrules
      obtain ⟨added, heq, hr⟩ := finalizeModeledRecsH_env_irrel (ctx.insertSlot (UInt32.ofNat r.slot) hci)
        ⟨ci :: env₁.consts⟩ ⟨ci :: env₂.consts⟩ (indTrie.overlay ci) lc1 rest
      refine ⟨added ++ [ci], by dsimp only [ci] at heq ⊢; rw [heq, List.append_assoc]; rfl, ?_⟩
      dsimp only; rw [List.append_assoc, List.singleton_append]; exact hr

private theorem checkModeledCached_env_irrel {md : Mode}
    (fuel : Nat) (pre : Bool) (ctx : FinalHEnv md) (limit : Nat)
    (env₁ env₂ : Env md) (indTrie : FinalTrie md)
    (cache : CheckCache md) (lc : LiftCache md) (uc : UnliftCache md)
    (block : List (ConstantInfo md)) (st' : CachedCheckState md)
    (h : checkModeledCached fuel pre ⟨ctx, limit, env₁, indTrie, cache, lc, uc⟩ block = .ok st') :
    ∃ added, st'.env.consts = added ++ env₁.consts ∧
      checkModeledCached fuel pre ⟨ctx, limit, env₂, indTrie, cache, lc, uc⟩ block =
        .ok { st' with env := ⟨added ++ env₂.consts⟩ } := by
  unfold checkModeledCached at h ⊢
  dsimp only at h ⊢
  by_cases hlim : Nat.ble 1073741823 (limit + block.length + 1) = true
  · rw [ite_eq_left hlim] at h; exact nomatch h
  rw [ite_eq_right hlim] at h ⊢
  by_cases hsf : (!recsFormSuffixFO block) = true
  · rw [ite_eq_left hsf] at h; exact nomatch h
  rw [ite_eq_right hsf] at h ⊢
  cases hm : checkIndMembersCached fuel pre (mapConstNames block) {} ctx limit env₁ indTrie
      (filterNonRecs block) cache lc uc with
  | error _ => rw [hm] at h; exact nomatch h
  | ok rM =>
    rw [hm] at h; dsimp only at h ⊢
    obtain ⟨added1, heq1, hm2⟩ := checkIndMembersCached_env_irrel fuel pre (mapConstNames block) {}
      ctx limit env₁ env₂ indTrie (filterNonRecs block) cache lc uc rM hm
    rw [hm2]; dsimp only at h ⊢
    cases hrecs : filterRecs block with
    | nil =>
      rw [hrecs] at h; dsimp only at h ⊢
      cases h
      exact ⟨added1, heq1, rfl⟩
    | cons r0 rs0 =>
      rw [hrecs] at h; dsimp only at h ⊢
      by_cases heqK : (!hOptIsEqA (rM.ctx.indexedFind? rM.limit eqName)) = true
      · rw [ite_eq_left heqK] at h; exact nomatch h
      rw [ite_eq_right heqK] at h ⊢
      cases hp : provisionRecsCached fuel pre (mapConstNames block) rM.ctx rM.limit rM.env
          (r0 :: rs0) (CheckCache.empty 256 512 512 128) rM.lc rM.uc with
      | error _ => rw [hp] at h; exact nomatch h
      | ok rP =>
        rw [hp] at h; dsimp only at h ⊢
        obtain ⟨_, _, hp2⟩ := provisionRecsCached_env_irrel fuel pre (mapConstNames block)
          rM.ctx rM.limit rM.env ⟨added1 ++ env₂.consts⟩ (r0 :: rs0)
          (CheckCache.empty 256 512 512 128) rM.lc rM.uc rP hp
        rw [hp2]; dsimp only
        cases hl : checkModeledRecsLoop fuel rP.ctxSelf rM.limit rP.ctxSelf rP.limitSelf
            (mapConstNames block) rP.checked rP.cache rP.lc rP.uc with
        | error _ => rw [hl] at h; exact nomatch h
        | ok rC =>
          rw [hl] at h; dsimp only at h ⊢
          obtain ⟨added2, heq2, hf2⟩ := finalizeModeledRecsH_env_irrel rP.ctxSelf rM.env
            ⟨added1 ++ env₂.consts⟩ rM.indTrie rC.lc rC.recs
          obtain rfl := SilentM.ok.inj h
          refine ⟨added2 ++ added1, by simp [heq2, heq1, List.append_assoc], ?_⟩
          simp only [hf2, List.append_assoc]

theorem checkDeclNativeSeq_env_irrel {md : Mode}
    (fuel : Nat) (pre : Bool) (ev : Evidences md)
    (ctx : FinalHEnv md) (limit : Nat) (env₁ env₂ : Env md)
    (indTrie : FinalTrie md) (cache : CheckCache md) (lc : LiftCache md) (uc : UnliftCache md)
    (d : Declaration md) (st' : CachedCheckState md)
    (h : checkDeclNativeSeq fuel pre ev ⟨ctx, limit, env₁, indTrie, cache, lc, uc⟩ d = .ok st') :
    ∃ added, st'.env.consts = added ++ env₁.consts ∧
      checkDeclNativeSeq fuel pre ev ⟨ctx, limit, env₂, indTrie, cache, lc, uc⟩ d =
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
                        | SilentM.ok c6 => SilentM.ok ⟨ctx2, limit + 1, ⟨ci :: env₁.consts⟩, indTrie.overlay ci, c6, (hLiftExprIC value lc1 c1).2.1, (hUnliftIfChanged value (hLiftExprIC value lc1 c1).1 jvH uc1).2⟩
                        | SilentM.error _ => SilentM.error ()
                      else SilentM.ok ⟨ctx2, limit + 1, ⟨ci :: env₁.consts⟩, indTrie.overlay ci, c5, (hLiftExprIC value lc1 c1).2.1, (hUnliftIfChanged value (hLiftExprIC value lc1 c1).1 jvH uc1).2⟩) : SilentM md (CachedCheckState md)) = SilentM.ok st' →
                  ∃ added, st'.env.consts = added ++ env₁.consts ∧
                    ((match step with
                      | SilentM.error _ => SilentM.error ()
                      | SilentM.ok c5 =>
                        if keyListContainsFO natDivModNames cv'.name then
                          match checkDivModEvidenceCached fuel pre ev ctx ctx2 indTrie limit (limit + 1) cv'.name jv c5 with
                          | SilentM.ok c6 => SilentM.ok ⟨ctx2, limit + 1, ⟨ci :: env₂.consts⟩, indTrie.overlay ci, c6, (hLiftExprIC value lc1 c1).2.1, (hUnliftIfChanged value (hLiftExprIC value lc1 c1).1 jvH uc1).2⟩
                          | SilentM.error _ => SilentM.error ()
                        else SilentM.ok ⟨ctx2, limit + 1, ⟨ci :: env₂.consts⟩, indTrie.overlay ci, c5, (hLiftExprIC value lc1 c1).2.1, (hUnliftIfChanged value (hLiftExprIC value lc1 c1).1 jvH uc1).2⟩) : SilentM md (CachedCheckState md)) = SilentM.ok { st' with env := ⟨added ++ env₂.consts⟩ } := by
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
    exact seqInstallBasis_env_irrel ctx limit env₁ env₂ indTrie cache.bumpIntern lc uc kind st' h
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
        exact seqInstallBasis_env_irrel ctx limit env₁ env₂ indTrie cache0 lc0 uc kind st' h
      | none =>
        rw [hpin] at h; dsimp only at h ⊢
        by_cases hno : indParamsOkFO nP block = true
        · rw [ite_eq_left hno] at h ⊢
          cases hnat : nativeParts?FO nP block with
          | some p =>
            rw [hnat] at h; dsimp only at h ⊢
            by_cases hrec : (ctx.indexedFind? limit (auxKey p.cvT.name .model)).isSome = true
            · rw [ite_eq_left hrec] at h ⊢
              exact checkModeledCached_env_irrel fuel pre ctx limit env₁ env₂ indTrie cache0 lc0 uc block st' h
            · rw [ite_eq_right hrec] at h ⊢
              exact checkNativeCached_env_irrel fuel pre ctx limit env₁ env₂ indTrie cache0 lc0 uc p st' h
          | none =>
            rw [hnat] at h; dsimp only at h ⊢
            exact checkModeledCached_env_irrel fuel pre ctx limit env₁ env₂ indTrie cache0 lc0 uc block st' h
        · rw [ite_eq_right hno] at h; exact nomatch h
  | quotDecl k cv =>
    dsimp only at h ⊢
    by_cases hq : quotPinHitFO k cv = true
    · rw [ite_eq_left hq] at h ⊢
      cases k with
      | type => exact seqInstallBasis_env_irrel ctx limit env₁ env₂ indTrie cache.bumpIntern lc uc .quotK st' h
      | ctor | lift | ind | sound =>
        obtain rfl := SilentM.ok.inj h
        exact ⟨[], rfl, rfl⟩
    · rw [ite_eq_right hq] at h; exact nomatch h

/-! ## Section 4: `checkHDeclPairCachedExpected` soundness (modes 1 and 2) -/

theorem checkHDeclValExpected_sound {md : Mode} {env : Env md} {ctx : FinalHEnv md} {limit : Nat}
    (hfa : FinalHEnvAgree env ctx) (hag : HEnvAgree ctx limit env)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env)
    (hnop : ctx.natOps = true → NatOpGuardInv env)
    {fuel : Nat} {valPreAnnotated checkValEq : Bool} {lps : List LevelParam}
    {tyA valH expectedValH : HExpr md} {cache cache' : CheckCache md}
    (htyAW : tyA.Wf) (htyARes : tyA.toExpr.constsResolve env = true)
    (hvalW : valH.Wf) (hexpVW : expectedValH.Wf)
    (hpreRes : valPreAnnotated = true → valH.toExpr.constsResolve env = true)
    (hc : cache.Ok env)
    (h : checkHDeclValExpected fuel valPreAnnotated checkValEq ctx limit lps tyA valH expectedValH cache = .ok true cache') :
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
    cases hinf : inferCached fuel ctx 0 valH cache with
    | err => rw [hinf] at h; exact nomatch h
    | ok vtype c5 =>
      rw [hinf] at h
      obtain ⟨hvtyW, hvtyRes, hInfV, hc5⟩ := inferCached_sound hfa hwf hrc hnop hvalW (hpreRes rfl) hc hinf
      obtain ⟨hc', hDef⟩ := isDefEqCached_sound hfa hwf hrc hnop hvtyW htyAW hvtyRes htyARes hc5 h
      exact ⟨hc', valH, vtype.toExpr, hvalW, fun _ => rfl, fun hf => False.elim (Bool.noConfusion hf), hpreRes rfl, hInfV, hDef rfl⟩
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
    obtain ⟨himp, hc3a⟩ := hConstsResolveAtC_sound hag hvalW hc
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
    {fuel : Nat} {valPreAnnotated isThm checkValEq : Bool} {lps : List LevelParam}
    {tyA valH expectedValH : HExpr md} {cache cache' : CheckCache md}
    (htyAW : tyA.Wf) (htyARes : tyA.toExpr.constsResolve env = true)
    (hvalW : valH.Wf) (hexpVW : expectedValH.Wf)
    (hpreRes : valPreAnnotated = true → valH.toExpr.constsResolve env = true)
    (hc : cache.Ok env)
    (h : checkHDeclTyPostExpected fuel valPreAnnotated isThm checkValEq ctx limit lps tyA valH expectedValH cache = .ok true cache') :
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
    {fuel : Nat} {preAnnotated valPreAnnotated isThm checkValEq : Bool}
    {lps : List LevelParam} {tyH valH expectedTyH expectedValH : HExpr md}
    {cache cache' : CheckCache md}
    (htyW : tyH.Wf) (hvalW : valH.Wf) (hexpTW : expectedTyH.Wf) (hexpVW : expectedValH.Wf)
    (hpreTyRes : preAnnotated = true → tyH.toExpr.constsResolve env = true)
    (hpreValRes : valPreAnnotated = true → valH.toExpr.constsResolve env = true)
    (hc : cache.Ok env)
    (h : checkHDeclPairCachedExpected fuel preAnnotated valPreAnnotated isThm checkValEq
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
    obtain ⟨hc', ⟨stype, u, hInfT, hSortT, hthmZ⟩, hval⟩ :=
      checkHDeclTyPostExpected_sound hfa hag hwf hrc hnop htyW (hpreTyRes rfl)
        hvalW hexpVW hpreValRes hcB h
    exact ⟨hc', tyH, stype, u, htyW, fun _ => rfl, fun hf => False.elim (Bool.noConfusion hf),
      hpreTyRes rfl, hInfT, hSortT, hthmZ, hval⟩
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
    obtain ⟨himp, hc0⟩ := hConstsResolveAtC_sound hag htyW hcB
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
  | step {bound j : Nat} {cPrev cNext : CheckCache .anon}
      (hj : j < tasks.size)
      (hlim : (tasks.getD j default).limit ≤ bound)
      (hprev : CacheProv ctx envNatOpCount tasks fuel (tasks.getD j default).limit cPrev)
      (hrun : let tj := tasks.getD j default
        checkHDeclPairCachedExpected fuel tj.preAnnotated tj.valPreAnnotated tj.isThm tj.checkValEq
          (cfTaskCtx ctx envNatOpCount tj) tj.limit tj.lps tj.tyH tj.valH tj.expectedTyH tj.expectedValH
          cPrev = .ok true cNext) :
      CacheProv ctx envNatOpCount tasks fuel bound cNext

theorem CacheProv.mono {ctx : FinalHEnv .anon} {envNatOpCount : Nat}
    {tasks : Array (HDeclTask .anon)} {fuel b₁ b₂ : Nat} {c : CheckCache .anon}
    (h : CacheProv ctx envNatOpCount tasks fuel b₁ c) (hle : b₁ ≤ b₂) :
    CacheProv ctx envNatOpCount tasks fuel b₂ c := by
  cases h with
  | emptySmall _ => exact .emptySmall b₂
  | emptyFull _ => exact .emptyFull b₂
  | step hj hl hp hr => exact .step hj (Nat.le_trans hl hle) hp hr

/-- Acceptance certificate for task `i` with finite non-circular `CacheProv`. -/
def TaskAccepted (ctx : FinalHEnv .anon) (envNatOpCount : Nat)
    (tasks : Array (HDeclTask .anon)) (fuel : Nat) (i : Nat) : Prop :=
  let t := tasks.getD i default
  ∃ cIn c1 : CheckCache .anon,
    CacheProv ctx envNatOpCount tasks fuel t.limit cIn ∧
    checkHDeclPairCachedExpected fuel t.preAnnotated t.valPreAnnotated t.isThm t.checkValEq
      (cfTaskCtx ctx envNatOpCount t) t.limit t.lps t.tyH t.valH t.expectedTyH t.expectedValH
      cIn = .ok true c1

theorem nativeWorkerCacheEmpty_prov (ctx : FinalHEnv .anon) (envNatOpCount : Nat)
    (tasks : Array (HDeclTask .anon)) (fuel : Nat) (small : Nat) :
    let wc := nativeWorkerCacheEmpty small
    CacheProv ctx envNatOpCount tasks fuel wc.limit wc.cache := by
  unfold nativeWorkerCacheEmpty
  split
  · exact .emptyFull 0
  · exact .emptySmall 0

private theorem cf_step_prov {ctx : FinalHEnv .anon} {envNatOpCount : Nat}
    {tasks : Array (HDeclTask .anon)} {fuel i : Nat} {wc : WorkerCache .anon}
    {c1 : CheckCache .anon}
    (hi : i < tasks.size)
    (hprov : CacheProv ctx envNatOpCount tasks fuel wc.limit wc.cache)
    (hrun :
      let t := tasks.getD i default
      let cIn := if Nat.ble wc.limit t.limit then wc.cache else CheckCache.empty 256 512 512 128
      checkHDeclPairCachedExpected fuel t.preAnnotated t.valPreAnnotated t.isThm t.checkValEq
        (cfTaskCtx ctx envNatOpCount t) t.limit t.lps t.tyH t.valH t.expectedTyH t.expectedValH
        cIn = .ok true c1) :
    CacheProv ctx envNatOpCount tasks fuel (tasks.getD i default).limit c1 ∧
    TaskAccepted ctx envNatOpCount tasks fuel i := by
  dsimp only [TaskAccepted] at ⊢
  let t := tasks.getD i default
  change checkHDeclPairCachedExpected fuel t.preAnnotated t.valPreAnnotated t.isThm t.checkValEq
    (cfTaskCtx ctx envNatOpCount t) t.limit t.lps t.tyH t.valH t.expectedTyH t.expectedValH
    (if Nat.ble wc.limit t.limit then wc.cache else CheckCache.empty 256 512 512 128) = .ok true c1 at hrun
  by_cases hle : Nat.ble wc.limit t.limit = true
  · rw [ite_eq_left hle] at hrun
    have hprev := hprov.mono (Nat.le_of_ble_eq_true hle)
    exact ⟨.step hi (Nat.le_refl _) hprev hrun, wc.cache, c1, hprev, hrun⟩
  · rw [ite_eq_right hle] at hrun
    exact ⟨.step hi (Nat.le_refl _) (.emptySmall t.limit) hrun,
      CheckCache.empty 256 512 512 128, c1, .emptySmall t.limit, hrun⟩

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
    · cases hrun : checkHDeclPairCachedExpected fuel (tasks.getD i default).preAnnotated
          (tasks.getD i default).valPreAnnotated (tasks.getD i default).isThm
          (tasks.getD i default).checkValEq
          (cfTaskCtx ctx envNatOpCount (tasks.getD i default)) (tasks.getD i default).limit
          (tasks.getD i default).lps (tasks.getD i default).tyH (tasks.getD i default).valH
          (tasks.getD i default).expectedTyH (tasks.getD i default).expectedValH
          (if Nat.ble wc.limit (tasks.getD i default).limit then wc.cache
           else CheckCache.empty 256 512 512 128) with
      | err =>
        dsimp only at h; rw [hrun] at h
        have hbad : cfCheckErrBit + i = checked + (rem + 1) := h
        unfold cfCheckErrBit at hltE hbad; omega
      | ok b c1 =>
        cases b with
        | false =>
          dsimp only at h; rw [hrun] at h
          have hbad : cfCheckErrBit + i = checked + (rem + 1) := h
          unfold cfCheckErrBit at hltE hbad; omega
        | true =>
          dsimp only at h; rw [hrun] at h
          obtain ⟨hprov1, hiAcc⟩ := cf_step_prov (by omega) hprov hrun
          have hrest := checkBatchLoop_sound ctx envNatOpCount tasks fuel hi rem (i + 1) (checked + 1)
            ⟨c1, (tasks.getD i default).limit⟩ hprov1 (by omega) (by omega)
            (by rw [show checked + 1 + rem = checked + (rem + 1) by omega]; exact h)
          intro k hk1 hk2
          by_cases heq : k = i
          · exact heq ▸ hiAcc
          · exact hrest k (by omega) (by omega)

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
    · cases hrun : checkHDeclPairCachedExpected fuel (tasks.getD i default).preAnnotated
          (tasks.getD i default).valPreAnnotated (tasks.getD i default).isThm
          (tasks.getD i default).checkValEq
          (cfTaskCtx ctx envNatOpCount (tasks.getD i default)) (tasks.getD i default).limit
          (tasks.getD i default).lps (tasks.getD i default).tyH (tasks.getD i default).valH
          (tasks.getD i default).expectedTyH (tasks.getD i default).expectedValH
          (if Nat.ble wc.limit (tasks.getD i default).limit then wc.cache
           else CheckCache.empty 256 512 512 128) with
      | err =>
        dsimp only at h; rw [hrun] at h
        have h0 := congrArg WorkerBatchRes.result h; dsimp only at h0; omega
      | ok b c1 =>
        cases b with
        | false =>
          dsimp only at h; rw [hrun] at h
          have h0 := congrArg WorkerBatchRes.result h; dsimp only at h0; omega
        | true =>
          dsimp only at h; rw [hrun] at h
          obtain ⟨hprov1, hiAcc⟩ := cf_step_prov (by omega) hprov hrun
          obtain ⟨hprov', hrest⟩ := checkBatchLoopKeep_sound ctx envNatOpCount tasks fuel hi rem
            (i + 1) (checked + 1) ⟨c1, (tasks.getD i default).limit⟩ wc' hprov1 (by omega) (by omega)
            (by rw [show checked + 1 + rem = checked + (rem + 1) by omega]; exact h)
          refine ⟨hprov', fun k hk1 hk2 => ?_⟩
          by_cases heq : k = i
          · exact heq ▸ hiAcc
          · exact hrest k (by omega) (by omega)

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

/-- Structural Phase-A step relation linking `g` to `g'` for one decoded `Declaration .anon`,
covering `mode = 0` (`sync`), `mode = 1`, and `mode = 2`. -/
inductive PhaseAStep : PhaseAGhost → Declaration .anon → PhaseAGhost → Prop where
  | sync (ev : Evidences .anon) (d : Declaration .anon) (g : PhaseAGhost)
      (st' : CachedCheckState .anon)
      (hrun : checkDeclNativeSeq cfPhaseAFuel false ev
        ⟨g.ctx, g.limit, Env.empty, g.indTrie, g.cache, g.lc, g.uc⟩ d = .ok st') :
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
           ⟨isThm, isDefn, false, false, g.limit,
            g.ctx.hasNat, g.ctx.hasStr, g.ctx.hasPUnit, g.natOpCount,
            cv.levelParams, tyH, valH, pTyH, if isDefn then pValH else valH⟩,
         g.cache, g.lc, g.uc⟩
  | mode2Defn (g : PhaseAGhost) (cv : ConstantVal .anon) (val : Expr .anon)
      (hint : ReducibilityHint) (tyH valH tyA valA : HExpr .anon)
      (tyRawA valRawA : Expr .anon) (c0a c1 c1a c2 : CheckCache .anon)
      (uc1 uc2 : UnliftCache .anon)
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
      (hcrT : hConstsResolveAtC g.ctx g.limit tyH g.cache.bumpIntern = ⟨true, c0a⟩)
      (hannT : annotateCached cfPhaseAFuel g.ctx false 0 tyH c0a = .ok tyA c1)
      (htyAL : hAllLevelParamsDefined cv.levelParams tyA = true)
      (hvalB : valH.toExpr.looseBVarsBounded 0 = true)
      (hvalF : valH.toExpr.hasFvar = false)
      (hvalL : valH.toExpr.allLevelParamsDefined cv.levelParams = true)
      (hcrV : hConstsResolveAtC g.ctx g.limit valH c1 = ⟨true, c1a⟩)
      (hannV : annotateCached cfPhaseAFuel g.ctx false 0 valH c1a = .ok valA c2)
      (hvalAL : hAllLevelParamsDefined cv.levelParams valA = true)
      (hu1 : hUnliftIfChanged cv.type tyH tyA g.uc = (tyRawA, uc1))
      (hu2 : hUnliftIfChanged val valH valA uc1 = (valRawA, uc2)) :
      PhaseAStep g (.defnDecl cv val hint)
        ⟨(g.ctx.insertSlot (UInt32.ofNat (g.limit + 1)) (.defnInfo ⟨cv.name, cv.levelParams, tyA⟩ valA hint)).refreshCaps (g.limit + 1),
         g.limit + 1, g.natOpCount,
         g.indTrie.overlay (.defnInfo ⟨cv.name, cv.levelParams, tyRawA⟩ valRawA hint),
         g.tasks.push
           ⟨false, false, true, true, g.limit,
            g.ctx.hasNat, g.ctx.hasStr, g.ctx.hasPUnit, g.natOpCount,
            cv.levelParams, tyA, valA, tyA, valA⟩,
         c2, g.lc, uc2⟩
  | mode2NonDefn (g : PhaseAGhost) (isThm : Bool) (cv : ConstantVal .anon)
      (val : Expr .anon) (tyH valH tyA : HExpr .anon) (tyRawA : Expr .anon)
      (c0a c1 : CheckCache .anon) (uc1 : UnliftCache .anon)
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
      (hcrT : hConstsResolveAtC g.ctx g.limit tyH g.cache.bumpIntern = ⟨true, c0a⟩)
      (hannT : annotateCached cfPhaseAFuel g.ctx false 0 tyH c0a = .ok tyA c1)
      (htyAL : hAllLevelParamsDefined cv.levelParams tyA = true)
      (hu1 : hUnliftIfChanged cv.type tyH tyA g.uc = (tyRawA, uc1)) :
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
           ⟨isThm, false, true, false, g.limit,
            g.ctx.hasNat, g.ctx.hasStr, g.ctx.hasPUnit, g.natOpCount,
            cv.levelParams, tyA, valH, tyA, valH⟩,
         c1, g.lc, uc1⟩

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
  cases hr : checkDeclNativeSeq cfPhaseAFuel false ev ⟨ctx, limit, Env.empty, indTrie, cache, lc, uc⟩ d with
  | error _ => rw [hr] at h; subst h; exact nomatch hok
  | ok st1 => rw [hr] at h; subst h; exact .sync ev d _ st1 hr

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
                    cases hb : cfkParallelDeclPreOk ctx limit isDefn d cvRaw <;> simp_all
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
                        !hAllLevelParamsDefined cvRaw.levelParams tyH) <;> simp_all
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
                  cases hcrT : hConstsResolveAtC ctx limit tyH cache.bumpIntern with
                  | mk tyResOk c0a =>
                    rw [hcrT] at h; dsimp only at h
                    cases tyResOk with
                    | false => subst h; exact nomatch hok
                    | true =>
                      cases hannT : annotateCached cfPhaseAFuel ctx false 0 tyH c0a with
                    | err => rw [hannT] at h; dsimp only at h; subst h; exact nomatch hok
                    | ok tyA c1 =>
                      rw [hannT] at h; dsimp only at h
                      by_cases htyAL : (!hAllLevelParamsDefined cvRaw.levelParams tyA) = true
                      · rw [ite_eq_left htyAL] at h; subst h; exact nomatch hok
                      rw [ite_eq_right htyAL] at h
                      have htyALT : hAllLevelParamsDefined cvRaw.levelParams tyA = true := by
                        cases hb : hAllLevelParamsDefined cvRaw.levelParams tyA <;> simp_all
                      cases hisD : isDefn with
                      | true =>
                        have hk0 : Nat.beq kind 0 = true := hisD
                        rw [hisD] at hnat; rw [hk0] at h; dsimp only [d] at hanc ⊢
                        have hancD : declAnchorOkFO (.defnDecl cvRaw valRaw hintVal) = true := by
                          simpa [isDefn, hisD] using hanc
                        have hnatD := hnat rfl
                        by_cases hclV : (!HExpr.looseBVarsBounded 0 valH || HExpr.hasFvar valH ||
                            !hAllLevelParamsDefined cvRaw.levelParams valH) = true
                        · rw [ite_eq_left hclV] at h; subst h; exact nomatch hok
                        rw [ite_eq_right hclV] at h
                        have hclVF : (!HExpr.looseBVarsBounded 0 valH || HExpr.hasFvar valH ||
                            !hAllLevelParamsDefined cvRaw.levelParams valH) = false := by
                          cases hb : (!HExpr.looseBVarsBounded 0 valH || HExpr.hasFvar valH ||
                              !hAllLevelParamsDefined cvRaw.levelParams valH) <;> simp_all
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
                                | false => rw [hb] at hvalAL; exact absurd rfl hvalAL
                                | true => rfl
                              rcases hu1 : hUnliftIfChanged cvRaw.type tyH tyA uc with ⟨tyRawA, uc1⟩
                              rcases hu2 : hUnliftIfChanged valRaw valH valA uc1 with ⟨valRawA, uc2⟩
                              rw [hu1, hu2] at h; dsimp only at h; subst h
                              exact ⟨.defnDecl cvRaw valRaw hintVal,
                                .mode2Defn _ cvRaw valRaw hintVal tyH valH tyA valA tyRawA valRawA
                                  c0a c1 c1a c2 uc1 uc2 hlim hancD hct hnatD hfresh hres hproj hnd
                                  htyW hvalW htyE hvalE htyB htyF htyL hcrT hannT htyALT
                                  hvalB hvalF hvalL hcrV hannV hvalALT hu1 hu2⟩
                      | false =>
                        have hk0 : Nat.beq kind 0 = false := hisD
                        rw [hk0] at h
                        have hancND : declAnchorOkFO
                            (if isThm = true then Declaration.thmDecl cvRaw valRaw
                             else Declaration.opaqueDecl cvRaw valRaw) = true := by
                          dsimp only [d] at hanc
                          rw [hk0] at hanc
                          exact hanc
                        rcases hu1 : hUnliftIfChanged cvRaw.type tyH tyA uc with ⟨tyRawA, uc1⟩
                        rw [hu1] at h; dsimp only at h; subst h
                        exact ⟨if isThm = true then .thmDecl cvRaw valRaw else .opaqueDecl cvRaw valRaw,
                          .mode2NonDefn _ isThm cvRaw valRaw tyH valH tyA tyRawA c0a c1 uc1
                            hlim hancND hct hfresh hres hproj hnd htyW hvalW htyE hvalE
                            htyB htyF htyL hcrT hannT htyALT hu1⟩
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
        | _ + 7, h => subst h; exact nomatch hw'ok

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
    (e : HExpr md) (c : CheckCache md) :
    hConstsResolveAtC ctx₁ limit e c = hConstsResolveAtC ctx₂ limit e c := by
  unfold hConstsResolveAtC
  have hnat : ctx₁.natLitSupportedAt limit = ctx₂.natLitSupportedAt limit := by
    unfold FinalHEnv.natLitSupportedAt; simp only [hidx]
  have hstr : ctx₁.strLitSupportedAt limit = ctx₂.strLitSupportedAt limit := by
    unfold FinalHEnv.strLitSupportedAt; simp only [hnat, hidx]
  dsimp only
  rw [hnat, hstr, hConstsResolveAtFlags_congr_idx _ _ hidx e]
  cases c; dsimp only
  rw [hConstsResolveAtMemoGo_congr_idx _ _ hidx e]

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
  rcases st with ⟨ctx, limit, env, indTrie, cache, lc, uc⟩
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

private theorem installSumCtorsH_prefix {nP : Nat} :
    ∀ {cs : List (CtorCheckedH .anon)} {ctx : FinalHEnv .anon} {limit : Nat}
      {env : Env .anon} {indTrie : FinalTrie .anon} {inst : InstallCtorsRes .anon},
      FinalHEnvShapeInv ctx →
      (∀ k p, ctx.findSlot? k = some p → p.1.toNat ≤ limit) →
      ctx.table.len.toNat ≤ limit →
      limit + cs.length < 1073741823 →
      (∀ c ∈ cs, keyIsProjFnShapeFO c.cv.name = false) →
      installSumCtorsH nP cs ctx limit env indTrie = .ok inst →
      FinalHEnvShapeInv inst.ctx ∧ limit ≤ inst.limit ∧
      (∀ k p, inst.ctx.findSlot? k = some p → p.1.toNat ≤ inst.limit) ∧
      inst.ctx.table.len.toNat ≤ inst.limit ∧
      FinalHEnvPrefix ctx limit inst.ctx
  | [], ctx, limit, _, _, _, hinv, hbd, hlen, _, _, h => by
    unfold installSumCtorsH at h; obtain rfl := SilentM.ok.inj h
    exact ⟨FinalHEnv.refreshCaps_shape_inv hinv limit, Nat.le_refl _,
      fun k p hp => hbd k p (by rwa [FinalHEnv.refreshCaps_findSlot?] at hp),
      by rw [FinalHEnv.refreshCaps_table]; exact hlen,
      (FinalHEnvPrefix.refl hbd).refresh_right⟩
  | c :: cs, ctx, limit, env, indTrie, inst, hinv, hbd, hlen, hlim, hnoProj, h => by
    unfold installSumCtorsH at h
    by_cases hdup : (ctx.indexedFind? limit c.cv.name).isSome = true
    · rw [ite_eq_left hdup] at h; exact nomatch h
    rw [ite_eq_right hdup] at h
    have hfresh : (ctx.indexedFind? limit c.cv.name).isNone = true := by
      cases h0 : ctx.indexedFind? limit c.cv.name with
      | none => rfl | some _ => rw [h0] at hdup; exact absurd rfl hdup
    have hnone : ctx.findSlot? c.cv.name = none := by
      unfold FinalHEnv.indexedFind? at hfresh
      cases hs : ctx.findSlot? c.cv.name with
      | none => rfl
      | some p =>
        rw [hs] at hfresh; dsimp only at hfresh
        rw [Nat.ble_eq_true_of_le (hbd c.cv.name p hs)] at hfresh; exact nomatch hfresh
    have hproj := hnoProj c List.mem_cons_self
    let hci : HConstInfo .anon := .ctorInfo ⟨c.cv.name, c.cv.levelParams, c.typeH⟩ nP c.nF
    simp only [List.length_cons] at hlim
    have hsFresh : ∀ k p, ctx.findSlot? k = some p → p.1.toNat ≠ limit + 1 :=
      fun k p hp => by have := hbd k p hp; omega
    obtain ⟨hinv1, hnat1, hlen1, hself1, hother1⟩ :=
      FinalHEnv.insertSlot_shape_spec hinv (by omega) (slot := limit + 1) (by omega) (by omega) hsFresh hci
    have hslot_val : (UInt32.ofNat (limit + 1)).toNat = limit + 1 :=
      u32_toNat_ofNat_of_lt (by omega)
    have hbd1 : ∀ k p, (ctx.insertSlot (UInt32.ofNat (limit + 1)) hci).findSlot? k = some p →
        p.1.toNat ≤ limit + 1 := by
      intro k p hp
      by_cases hk : k = c.cv.name
      · subst hk; change ((ctx.insertSlot (UInt32.ofNat (limit + 1)) hci).findSlot? hci.name) = some p at hp
        rw [hself1] at hp; obtain rfl := Option.some.inj hp; rw [hslot_val]; exact Nat.le_refl _
      · rw [hother1 k hk] at hp; exact Nat.le_trans (hbd k p hp) (Nat.le_succ _)
    have hp1 : FinalHEnvPrefix ctx limit (ctx.insertSlot (UInt32.ofNat (limit + 1)) hci) := by
      refine ⟨fun k p hp => ?_, fun k p hn hp => ?_, hnat1, fun T _ => ⟨fun p hp => ?_, fun i p hp => ?_⟩⟩
      · by_cases hk : k = c.cv.name
        · subst hk; rw [hnone] at hp; exact nomatch hp
        · rw [hother1 k hk]; exact hp
      · by_cases hk : k = c.cv.name
        · subst hk; change (ctx.insertSlot (UInt32.ofNat (limit + 1)) hci).findSlot? hci.name = some p at hp
          rw [hself1] at hp; obtain rfl := Option.some.inj hp; rw [hslot_val]; omega
        · rw [hother1 k hk] at hp; rw [hn] at hp; exact nomatch hp
      · by_cases hk : projTableName T = c.cv.name
        · have : keyIsProjFnShapeFO c.cv.name = true := by rw [← hk]; rfl
          rw [hproj] at this; exact nomatch this
        · rw [hother1 _ hk] at hp; exact hbd _ p hp
      · by_cases hk : projFnName T i = c.cv.name
        · have : keyIsProjFnShapeFO c.cv.name = true := by rw [← hk]; rfl
          rw [hproj] at this; exact nomatch this
        · rw [hother1 _ hk] at hp; exact hbd _ p hp
    obtain ⟨hinv', hle', hbd', hlen', hp'⟩ := installSumCtorsH_prefix hinv1 hbd1 (by omega)
      (by omega) (fun x hx => hnoProj x (List.mem_cons_of_mem _ hx)) h
    exact ⟨hinv', Nat.le_trans (Nat.le_succ _) hle', hbd', hlen',
      FinalHEnvPrefix.trans hbd (Nat.le_succ _) hp1 hp'⟩

private theorem normCtorValCached_name {fuel : Nat} {pre : Bool}
    {ctx : FinalHEnv .anon} {limit : Nat} {T : Key .anon} {nP nF : Nat}
    {cvC cvCa : ConstantVal .anon} {cTyH : HExpr .anon}
    {cache : CheckCache .anon} {lc : LiftCache .anon} {uc : UnliftCache .anon}
    {r : CheckValRes .anon}
    (hcvC_nm : cvC.name = cvCa.name)
    (h : normCtorValCached fuel pre ctx limit T nP nF cvC cvCa cTyH cache lc uc = .ok r) :
    r.cv.name = cvCa.name := by
  unfold normCtorValCached at h
  cases hsp : stripPisFO nP cvCa.type with
  | none => rw [hsp] at h; exact nomatch h
  | some p =>
    rw [hsp] at h; dsimp only at h
    cases ho : openPisAtFvarsDirect nP cvCa.type 0 with
    | none => rw [ho] at h; exact nomatch h
    | some q =>
      rw [ho] at h; dsimp only at h
      cases hn : normFieldDomsCached fuel ctx limit T nP nF q.2 cache lc uc with
      | error _ => rw [hn] at h; exact nomatch h
      | ok rn =>
        rw [hn] at h; dsimp only at h
        by_cases hc : (!rn.changed) = true
        · rw [ite_eq_left hc] at h; obtain rfl := SilentM.ok.inj h; rfl
        rw [ite_eq_right hc] at h
        by_cases he : exprEqFO (closeTelescope (zipParamBinders q.1 p.1 ++ rn.bs) 0 rn.rest) cvCa.type = true
        · rw [ite_eq_left he] at h; obtain rfl := SilentM.ok.inj h; rfl
        rw [ite_eq_right he] at h
        exact (checkConstantValCached_name_props h).1.trans hcvC_nm

private theorem checkSumCtorsCached_noProj {fuel : Nat} {pre : Bool}
    {ctx : FinalHEnv .anon} {limit : Nat} {T : Key .anon} {lps : List LevelParam}
    {nP nIdx : Nat} {resSort : Level} {isProp large : Bool} {tDoms : List (Expr .anon)}
    {ctors : List (ConstantVal .anon × Nat)} {cache : CheckCache .anon} {lc : LiftCache .anon}
    {uc : UnliftCache .anon} {r : SumCtorsRes .anon}
    (h : checkSumCtorsCached fuel pre ctx limit T lps nP nIdx resSort isProp large tDoms ctors cache lc uc = .ok r) :
    ∀ c ∈ r.ctorsH, keyIsProjFnShapeFO c.cv.name = false := by
  induction ctors generalizing cache lc uc r with
  | nil =>
    unfold checkSumCtorsCached at h; obtain rfl := SilentM.ok.inj h
    intro _ hm; exact nomatch hm
  | cons c0 rest ih =>
    unfold checkSumCtorsCached at h
    cases h1 : checkSumCtorCached fuel pre ctx limit T lps nP nIdx resSort isProp large tDoms c0.1 c0.2 cache lc uc with
    | error _ => rw [h1] at h; exact nomatch h
    | ok r1 =>
      rw [h1] at h; dsimp only at h
      have hnp1 : keyIsProjFnShapeFO r1.ctorH.cv.name = false := by
        unfold checkSumCtorCached at h1
        cases h0 : checkConstantValCached fuel pre ctx limit c0.1 cache lc uc with
        | error _ => rw [h0] at h1; exact nomatch h1
        | ok r0 =>
          rw [h0] at h1; dsimp only at h1
          obtain ⟨hnm0, _, hproj0⟩ := checkConstantValCached_name_props h0
          cases hnr : normCtorValCached fuel pre ctx limit T nP c0.2 c0.1 r0.cv r0.typeH r0.cache r0.lc r0.uc with
          | error _ => rw [hnr] at h1; exact nomatch h1
          | ok rn =>
            rw [hnr] at h1; dsimp only at h1
            have hnm1 := normCtorValCached_name hnm0.symm hnr
            cases hs : stripPisFO (nP + c0.2) rn.cv.type with
            | none => rw [hs] at h1; exact nomatch h1
            | some pS =>
              rw [hs] at h1; dsimp only at h1
              by_cases hrS : (!structCtorResidOkFO T lps nP c0.2 nIdx pS.2) = true
              · rw [ite_eq_left hrS] at h1; exact nomatch h1
              rw [ite_eq_right hrS] at h1
              cases ho : openPisAtFvarsDirect nP rn.cv.type 0 with
              | none => rw [ho] at h1; exact nomatch h1
              | some cq =>
                rw [ho] at h1; dsimp only at h1
                cases hds : checkStructDomsAtCached fuel ctx limit 0 cq.1 tDoms nP rn.cache rn.lc with
                | error _ => rw [hds] at h1; exact nomatch h1
                | ok r2 =>
                  rw [hds] at h1; dsimp only at h1
                  cases hxq : openPisAtFvarsDirect c0.2 cq.2 nP with
                  | none => rw [hxq] at h1; exact nomatch h1
                  | some xq =>
                    rw [hxq] at h1; dsimp only at h1
                    by_cases hok : (!(exprEqFO xq.2.getAppFn (Expr.const T (levelParamsToLevels lps)) &&
                        exprListEqFO (xq.2.getAppArgsFast.take nP) cq.1 &&
                        Nat.beq xq.2.getAppArgsFast.length (nP + nIdx))) = true
                    · rw [ite_eq_left hok] at h1; exact nomatch h1
                    rw [ite_eq_right hok] at h1
                    by_cases hidx : (!(hAllExprsResolveAtCLift ctx limit (xq.2.getAppArgsFast.drop nP) r2.cache r2.lc).ok) = true
                    · rw [ite_eq_left hidx] at h1; exact nomatch h1
                    rw [ite_eq_right hidx] at h1
                    cases hfs : checkStructFieldSortsICached fuel ctx limit isProp large resSort nP xq.1 (xq.2.getAppArgsFast.drop nP) c0.2 _ _ with
                    | error _ => rw [hfs] at h1; exact nomatch h1
                    | ok r3 =>
                      rw [hfs] at h1; obtain rfl := SilentM.ok.inj h1
                      dsimp only; rw [hnm1, hnm0]; exact hproj0
      cases hr : checkSumCtorsCached fuel pre ctx limit T lps nP nIdx resSort isProp large tDoms rest r1.cache r1.lc r1.uc with
      | error _ => rw [hr] at h; exact nomatch h
      | ok rr =>
        rw [hr] at h; obtain rfl := SilentM.ok.inj h
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hnp1
        · exact ih hr c hc'

private theorem checkSumIndPreCached_name_props {fuel : Nat} {pre : Bool}
    {ctx : FinalHEnv .anon} {limit : Nat} {sh : InductiveShape .anon}
    {cache : CheckCache .anon} {lc : LiftCache .anon} {uc : UnliftCache .anon}
    {r : SumIndPreRes .anon}
    (h : checkSumIndPreCached fuel pre ctx limit sh cache lc uc = .ok r) :
    r.cvTa.name = sh.cvT.name ∧
    (ctx.indexedFind? limit sh.cvT.name).isNone = true ∧
    keyIsProjFnShapeFO sh.cvT.name = false ∧
    r.p₁.cvT.name = sh.cvT.name ∧
    r.p₁.ctors.length = sh.ctors.length := by
  have hfb : ∀ tyH₀ ca lc0 uc0,
      checkSumIndPreFallback fuel pre ctx limit sh tyH₀ ca lc0 uc0 = .ok r →
      r.cvTa.name = sh.cvT.name ∧ r.p₁.cvT.name = sh.cvT.name ∧ r.p₁.ctors.length = sh.ctors.length := by
    intro tyH₀ ca lc0 uc0 hf
    unfold checkSumIndPreFallback at hf
    cases hw : whnfTelescopeCached fuel ctx 0 (sh.nP + sh.nIdx) tyH₀ ca lc0 uc0 with
    | error _ => rw [hw] at hf; exact nomatch hf
    | ok wt =>
      rw [hw] at hf; dsimp only at hf
      cases h2 : checkConstantValCached fuel pre ctx limit { sh.cvT with type := closeTelescope wt.bs 0 (.sort wt.sort) } wt.cache wt.lc wt.uc with
      | error _ => rw [h2] at hf; exact nomatch hf
      | ok r2 =>
        rw [h2] at hf; dsimp only at hf
        cases hs : stripPisFO (sh.nP + sh.nIdx) r2.cv.type with
        | none => rw [hs] at hf; exact nomatch hf
        | some p =>
          rw [hs] at hf; dsimp only at hf
          by_cases he : exprEqFO p.2 (.sort wt.sort) = true
          · rw [ite_eq_left he] at hf; obtain rfl := SilentM.ok.inj hf
            have hn2 : r2.cv.name = sh.cvT.name := (checkConstantValCached_name_props h2).1
            exact ⟨hn2, rfl, rfl⟩
          · rw [ite_eq_right he] at hf; exact nomatch hf
  unfold checkSumIndPreCached at h
  cases h0 : checkConstantValCached fuel pre ctx limit sh.cvT cache lc uc with
  | error _ => rw [h0] at h; exact nomatch h
  | ok r0 =>
    rw [h0] at h; dsimp only at h
    obtain ⟨hnm, hfr, hproj⟩ := checkConstantValCached_name_props h0
    cases hs : stripPisFO (sh.nP + sh.nIdx) r0.cv.type with
    | none => rw [hs] at h; obtain ⟨h1, h2, h3⟩ := hfb _ _ _ _ h; exact ⟨h1, hfr, hproj, h2, h3⟩
    | some p =>
      rw [hs] at h; dsimp only at h
      cases htb : p.2 with
      | sort s => rw [htb] at h; obtain rfl := SilentM.ok.inj h; exact ⟨hnm, hfr, hproj, rfl, rfl⟩
      | _ => rw [htb] at h; obtain ⟨h1, h2, h3⟩ := hfb _ _ _ _ h; exact ⟨h1, hfr, hproj, h2, h3⟩

private theorem checkNativeRecCached_name_props {fuel : Nat} {pre : Bool}
    {ctx : FinalHEnv .anon} {limit : Nat} {p : NativeParts .anon}
    {cvTa : ConstantVal .anon} {ctorsA : List (ConstantVal .anon × Nat)}
    {cache : CheckCache .anon} {lc : LiftCache .anon} {uc : UnliftCache .anon}
    {r : NativeRecRes .anon}
    (h : checkNativeRecCached fuel pre ctx limit p cvTa ctorsA cache lc uc = .ok r) :
    r.cvRa.name = p.cvR.name ∧
    (ctx.indexedFind? limit p.cvR.name).isNone = true ∧
    keyIsProjFnShapeFO p.cvR.name = false := by
  unfold checkNativeRecCached at h
  by_cases h1 : (!(nativeRecLpsOkFO p.toInductiveShape && p.recPinned)) = true
  · rw [ite_eq_left h1] at h; exact nomatch h
  rw [ite_eq_right h1] at h
  cases h0 : checkConstantValCached fuel pre ctx limit p.cvR cache lc uc with
  | error _ => rw [h0] at h; exact nomatch h
  | ok r0 =>
    rw [h0] at h; dsimp only at h
    obtain ⟨hnm, hfr, hproj⟩ := checkConstantValCached_name_props h0
    cases hr : structRecTyRDirect p.cvT.name p.cvT.levelParams p.elim p.large p.nP p.nIdx cvTa.type (nativeCtors4FO ctorsA p.kinds) with
    | none => rw [hr] at h; exact nomatch h
    | some recTy =>
      rw [hr] at h; dsimp only at h
      by_cases h2 : (!(hAllLevelParamsDefined p.cvR.levelParams (hLiftExprIC recTy r0.lc r0.cache).1 && HExpr.looseBVarsBounded 0 (hLiftExprIC recTy r0.lc r0.cache).1 && !HExpr.hasFvar (hLiftExprIC recTy r0.lc r0.cache).1)) = true
      · rw [ite_eq_left h2] at h; exact nomatch h
      rw [ite_eq_right h2] at h
      by_cases h3 : (!(hConstsResolveAtC ctx limit (hLiftExprIC recTy r0.lc r0.cache).1 (hLiftExprIC recTy r0.lc r0.cache).2.2).1) = true
      · rw [ite_eq_left h3] at h; exact nomatch h
      rw [ite_eq_right h3] at h
      by_cases hfe : hexprEqFO r0.typeH (hLiftExprIC recTy r0.lc r0.cache).1 = true
      · rw [ite_eq_left hfe] at h; dsimp only at h
        cases hrr : checkNativeRulesCached ctx limit p.cvR.levelParams p.cvT.name p.cvT.levelParams p.elim p.large p.nP p.nIdx cvTa.type (nativeCtors4FO ctorsA p.kinds) p.cvR.name (levelParamsToLevels p.cvR.levelParams) (nativeCtors4FO ctorsA p.kinds).length 0 (hConstsResolveAtC ctx limit (hLiftExprIC recTy r0.lc r0.cache).1 (hLiftExprIC recTy r0.lc r0.cache).2.2).cache (hLiftExprIC recTy r0.lc r0.cache).2.1 with
        | error _ => rw [hrr] at h; exact nomatch h
        | ok rr => rw [hrr] at h; obtain rfl := SilentM.ok.inj h; exact ⟨rfl, hfr, hproj⟩
      · rw [ite_eq_right hfe] at h
        cases hd : isDefEqCached fuel ctx 0 r0.typeH (hLiftExprIC recTy r0.lc r0.cache).1 (hConstsResolveAtC ctx limit (hLiftExprIC recTy r0.lc r0.cache).1 (hLiftExprIC recTy r0.lc r0.cache).2.2).cache with
        | err => rw [hd] at h; exact nomatch h
        | ok b c2 =>
          rw [hd] at h; cases b with
          | false => exact nomatch h
          | true =>
            dsimp only at h
            cases hrr : checkNativeRulesCached ctx limit p.cvR.levelParams p.cvT.name p.cvT.levelParams p.elim p.large p.nP p.nIdx cvTa.type (nativeCtors4FO ctorsA p.kinds) p.cvR.name (levelParamsToLevels p.cvR.levelParams) (nativeCtors4FO ctorsA p.kinds).length 0 c2 (hLiftExprIC recTy r0.lc r0.cache).2.1 with
            | error _ => rw [hrr] at h; exact nomatch h
            | ok rr => rw [hrr] at h; obtain rfl := SilentM.ok.inj h; exact ⟨rfl, hfr, hproj⟩

private theorem checkIndMembersCached_prefix {fuel : Nat} {pre : Bool}
    {blockNames : List (Key .anon)} {caps : IndCaps .anon} :
    ∀ {cs : List (ConstantInfo .anon)} {ctx : FinalHEnv .anon} {limit : Nat}
      {env : Env .anon} {indTrie : FinalTrie .anon}
      {cache : CheckCache .anon} {lc : LiftCache .anon} {uc : UnliftCache .anon}
      {r : ModeledMembersRes .anon},
      FinalHEnvShapeInv ctx →
      (∀ k p, ctx.findSlot? k = some p → p.1.toNat ≤ limit) →
      ctx.table.len.toNat ≤ limit →
      limit + cs.length < 1073741823 →
      checkIndMembersCached fuel pre blockNames caps ctx limit env indTrie cs cache lc uc = .ok r →
      FinalHEnvShapeInv r.ctx ∧ limit ≤ r.limit ∧
      (∀ k p, r.ctx.findSlot? k = some p → p.1.toNat ≤ r.limit) ∧
      r.ctx.table.len.toNat ≤ r.limit ∧
      FinalHEnvPrefix ctx limit r.ctx
  | [], ctx, limit, _, _, _, _, _, _, hinv, hbd, hlen, _, h => by
    unfold checkIndMembersCached at h; obtain rfl := SilentM.ok.inj h
    exact ⟨FinalHEnv.refreshCaps_shape_inv hinv limit, Nat.le_refl _,
      fun k p hp => hbd k p (by rwa [FinalHEnv.refreshCaps_findSlot?] at hp),
      by rw [FinalHEnv.refreshCaps_table]; exact hlen,
      (FinalHEnvPrefix.refl hbd).refresh_right⟩
  | ci :: rest, ctx, limit, env, indTrie, cache, lc, uc, r, hinv, hbd, hlen, hlim, h => by
    unfold checkIndMembersCached at h
    cases h0 : checkMemberValCached fuel pre blockNames ctx limit ci.toConstantVal cache lc uc with
    | error _ => rw [h0] at h; exact nomatch h
    | ok r0 =>
      rw [h0] at h; dsimp only at h
      have ⟨hnm, hfr, hproj⟩ : r0.cv.name = ci.toConstantVal.name ∧
          (ctx.indexedFind? limit ci.toConstantVal.name).isNone = true ∧
          keyIsProjFnShapeFO ci.toConstantVal.name = false := by
        unfold checkMemberValCached at h0
        cases hcv : checkConstantValCached fuel pre ctx limit ci.toConstantVal cache lc uc with
        | error _ => rw [hcv] at h0; exact nomatch h0
        | ok rc =>
          rw [hcv] at h0; dsimp only at h0
          obtain ⟨hnm', hfr', hproj'⟩ := checkConstantValCached_name_props hcv
          by_cases hm : keyIsModelSuffixFO rc.cv.name = true
          · rw [ite_eq_left hm] at h0; exact nomatch h0
          rw [ite_eq_right hm] at h0
          cases hf : ctx.indexedFind? limit (auxKey rc.cv.name .model) with
          | none => rw [hf] at h0; exact nomatch h0
          | some hci =>
            rw [hf] at h0; dsimp only at h0
            cases hci with
            | defnInfo cvmH _ _ =>
              dsimp only at h0
              by_cases hl : (!natListEqFO cvmH.levelParams rc.cv.levelParams) = true
              · rw [ite_eq_left hl] at h0; exact nomatch h0
              rw [ite_eq_right hl] at h0
              by_cases he : hexprEqFO (hLiftExprIC (renameConstsBlock blockNames rc.cv.type) rc.lc rc.cache).1 cvmH.type = true
              · rw [ite_eq_left he] at h0; obtain rfl := SilentM.ok.inj h0; exact ⟨hnm', hfr', hproj'⟩
              · rw [ite_eq_right he] at h0; exact nomatch h0
            | _ => exact nomatch h0
      simp only [List.length_cons] at hlim
      cases ci with
      | indInfo _ _ =>
        obtain ⟨hinv1, hbd1, hlen1, hp1⟩ := insertSlot_refresh_prefix hinv hbd hlen (by omega)
          (hci := .indInfo ⟨r0.cv.name, r0.cv.levelParams, r0.typeH⟩ caps)
          (by show (ctx.indexedFind? limit r0.cv.name).isNone = true; rw [hnm]; exact hfr)
          (by show keyIsProjFnShapeFO r0.cv.name = false; rw [hnm]; exact hproj)
        obtain ⟨hinv', hle', hbd', hlen', hp'⟩ := checkIndMembersCached_prefix hinv1 hbd1 hlen1 (by omega) h
        exact ⟨hinv', Nat.le_trans (Nat.le_succ _) hle', hbd', hlen',
          FinalHEnvPrefix.trans hbd (Nat.le_succ _) hp1 hp'⟩
      | ctorInfo _ nP nF =>
        obtain ⟨hinv1, hbd1, hlen1, hp1⟩ := insertSlot_refresh_prefix hinv hbd hlen (by omega)
          (hci := .ctorInfo ⟨r0.cv.name, r0.cv.levelParams, r0.typeH⟩ nP nF)
          (by show (ctx.indexedFind? limit r0.cv.name).isNone = true; rw [hnm]; exact hfr)
          (by show keyIsProjFnShapeFO r0.cv.name = false; rw [hnm]; exact hproj)
        obtain ⟨hinv', hle', hbd', hlen', hp'⟩ := checkIndMembersCached_prefix hinv1 hbd1 hlen1 (by omega) h
        exact ⟨hinv', Nat.le_trans (Nat.le_succ _) hle', hbd', hlen',
          FinalHEnvPrefix.trans hbd (Nat.le_succ _) hp1 hp'⟩
      | _ => exact nomatch h

private theorem provisionRecsCached_prefix {fuel : Nat} {pre : Bool}
    {blockNames : List (Key .anon)} :
    ∀ {recs : List (ConstantInfo .anon)} {ctx : FinalHEnv .anon} {limit : Nat}
      {env : Env .anon} {cache : CheckCache .anon} {lc : LiftCache .anon} {uc : UnliftCache .anon}
      {r : ProvisionRecsRes .anon},
      FinalHEnvShapeInv ctx →
      (∀ k p, ctx.findSlot? k = some p → p.1.toNat ≤ limit) →
      ctx.table.len.toNat ≤ limit →
      limit + recs.length < 1073741823 →
      provisionRecsCached fuel pre blockNames ctx limit env recs cache lc uc = .ok r →
      FinalHEnvShapeInv r.ctxSelf ∧ limit ≤ r.limitSelf ∧
      (∀ k p, r.ctxSelf.findSlot? k = some p → p.1.toNat ≤ r.limitSelf) ∧
      r.ctxSelf.table.len.toNat ≤ r.limitSelf ∧
      FinalHEnvPrefix ctx limit r.ctxSelf ∧
      (∀ pr ∈ r.checked, limit < pr.slot ∧ pr.slot ≤ r.limitSelf ∧
        r.ctxSelf.findSlot? pr.cvA.name = some (UInt32.ofNat pr.slot,
          .recInfo ⟨pr.cvA.name, pr.cvA.levelParams, pr.typeH⟩ pr.mI pr.rP []) ∧
        keyIsProjFnShapeFO pr.cvA.name = false)
  | [], ctx, limit, _, _, _, _, _, hinv, hbd, hlen, _, h => by
    unfold provisionRecsCached at h; obtain rfl := SilentM.ok.inj h
    exact ⟨FinalHEnv.refreshCaps_shape_inv hinv limit, Nat.le_refl _,
      fun k p hp => hbd k p (by rwa [FinalHEnv.refreshCaps_findSlot?] at hp),
      by rw [FinalHEnv.refreshCaps_table]; exact hlen,
      (FinalHEnvPrefix.refl hbd).refresh_right, fun _ hm => nomatch hm⟩
  | ci :: rest, ctx, limit, env, cache, lc, uc, r, hinv, hbd, hlen, hlim, h => by
    unfold provisionRecsCached at h
    cases ci with
    | recInfo cv mI rP rules =>
      cases h0 : checkMemberValCached fuel pre blockNames ctx limit _ cache lc uc with
      | error _ => rw [h0] at h; exact nomatch h
      | ok r0 =>
        rw [h0] at h; dsimp only at h
        have ⟨hnm, hfr, hproj⟩ : r0.cv.name = cv.name ∧
            (ctx.indexedFind? limit cv.name).isNone = true ∧
            keyIsProjFnShapeFO cv.name = false := by
          unfold checkMemberValCached at h0
          dsimp only [ConstantInfo.toConstantVal] at h0
          cases hcv : checkConstantValCached fuel pre ctx limit cv cache lc uc with
          | error _ => rw [hcv] at h0; exact nomatch h0
          | ok rc =>
            rw [hcv] at h0; dsimp only at h0
            obtain ⟨hnm', hfr', hproj'⟩ := checkConstantValCached_name_props hcv
            by_cases hm : keyIsModelSuffixFO rc.cv.name = true
            · rw [ite_eq_left hm] at h0; exact nomatch h0
            rw [ite_eq_right hm] at h0
            cases hf : ctx.indexedFind? limit (auxKey rc.cv.name .model) with
            | none => rw [hf] at h0; exact nomatch h0
            | some hci =>
              rw [hf] at h0; dsimp only at h0
              cases hci with
              | defnInfo cvmH _ _ =>
                dsimp only at h0
                by_cases hl : (!natListEqFO cvmH.levelParams rc.cv.levelParams) = true
                · rw [ite_eq_left hl] at h0; exact nomatch h0
                rw [ite_eq_right hl] at h0
                by_cases he : hexprEqFO (hLiftExprIC (renameConstsBlock blockNames rc.cv.type) rc.lc rc.cache).1 cvmH.type = true
                · rw [ite_eq_left he] at h0; obtain rfl := SilentM.ok.inj h0; exact ⟨hnm', hfr', hproj'⟩
                · rw [ite_eq_right he] at h0; exact nomatch h0
              | _ => exact nomatch h0
        simp only [List.length_cons] at hlim
        let hci0 : HConstInfo .anon := .recInfo ⟨r0.cv.name, r0.cv.levelParams, r0.typeH⟩ mI rP []
        obtain ⟨hinv1, hbd1, hlen1, hp1⟩ := insertSlot_refresh_prefix hinv hbd hlen (by omega)
          (hci := hci0)
          (by show (ctx.indexedFind? limit r0.cv.name).isNone = true; rw [hnm]; exact hfr)
          (by show keyIsProjFnShapeFO r0.cv.name = false; rw [hnm]; exact hproj)
        cases hrp : provisionRecsCached fuel pre blockNames _ (limit + 1) _ rest r0.cache r0.lc r0.uc with
        | error _ => rw [hrp] at h; exact nomatch h
        | ok rp =>
          rw [hrp] at h; obtain rfl := SilentM.ok.inj h
          obtain ⟨hinv', hle', hbd', hlen', hp', hchk⟩ := provisionRecsCached_prefix hinv1 hbd1 hlen1 (by omega) hrp
          have hsFresh : ∀ k p, ctx.findSlot? k = some p → p.1.toNat ≠ limit + 1 :=
            fun k p hp => by have := hbd k p hp; omega
          have hself1 : ((ctx.insertSlot (UInt32.ofNat (limit + 1)) hci0).refreshCaps (limit + 1)).findSlot?
              r0.cv.name = some (UInt32.ofNat (limit + 1), hci0) := by
            rw [FinalHEnv.refreshCaps_findSlot?]
            exact (FinalHEnv.insertSlot_shape_spec hinv (by omega) (slot := limit + 1) (by omega) (by omega) hsFresh hci0).2.2.2.1
          refine ⟨hinv', Nat.le_trans (Nat.le_succ _) hle', hbd', hlen',
            FinalHEnvPrefix.trans hbd (Nat.le_succ _) hp1 hp', fun pr hpr => ?_⟩
          rcases List.mem_cons.mp hpr with rfl | hpr'
          · exact ⟨Nat.lt_succ_self _, hle', hp'.findSlot_eq _ _ hself1, by rw [hnm]; exact hproj⟩
          · obtain ⟨hl, hr, hfs, hpj⟩ := hchk pr hpr'
            exact ⟨Nat.lt_trans (Nat.lt_succ_self _) hl, hr, hfs, hpj⟩
    | _ => exact nomatch h

private theorem finalizeModeledRecsH_prefix {ctx₀ : FinalHEnv .anon} {limit₀ limit : Nat}
    {env : Env .anon} {indTrie : FinalTrie .anon} {lc : LiftCache .anon}
    (hbd₀ : ∀ k p, ctx₀.findSlot? k = some p → p.1.toNat ≤ limit₀)
    (hlim_lt : limit < 1073741823) :
    ∀ {recs : List (CheckedModeledRecH .anon)} {ctx : FinalHEnv .anon},
      FinalHEnvShapeInv ctx →
      (∀ k p, ctx.findSlot? k = some p → p.1.toNat ≤ limit) →
      ctx.table.len.toNat ≤ limit →
      limit₀ ≤ limit →
      FinalHEnvPrefix ctx₀ limit₀ ctx →
      (∀ r ∈ recs, limit₀ < r.slot ∧ r.slot ≤ limit ∧ keyIsProjFnShapeFO r.cvA.name = false ∧
        ∃ old, ctx.findSlot? r.cvA.name = some (UInt32.ofNat r.slot, old)) →
      let out := finalizeModeledRecsH ctx env indTrie lc recs
      FinalHEnvShapeInv out.1 ∧
      (∀ k p, out.1.findSlot? k = some p → p.1.toNat ≤ limit) ∧
      out.1.table.len.toNat ≤ limit ∧
      FinalHEnvPrefix ctx₀ limit₀ out.1
  | [], ctx, hinv, hbd, hlen, _, hp, _ => ⟨hinv, hbd, hlen, hp⟩
  | r :: rest, ctx, hinv, hbd, hlen, hle, hp, hrecs => by
    unfold finalizeModeledRecsH
    obtain ⟨hgt, hrle, hproj, old, hold⟩ := hrecs r List.mem_cons_self
    let hci : HConstInfo .anon :=
      .recInfo ⟨r.cvA.name, r.cvA.levelParams, r.typeH⟩ r.mI r.rP (hLiftRecRulesMemo r.rules lc).1
    have hslot_val : (UInt32.ofNat r.slot).toNat = r.slot :=
      u32_toNat_ofNat_of_lt (by omega)
    obtain ⟨hinv1, hnat1, hlen1, hself1, hother1⟩ :=
      FinalHEnv.insertSlot_overwrite_shape_spec hinv (by omega) (slot := r.slot) (by omega) (by omega) hci ⟨old, hold⟩
    have hbd1 : ∀ k p, (ctx.insertSlot (UInt32.ofNat r.slot) hci).findSlot? k = some p →
        p.1.toNat ≤ limit := by
      intro k p hp0
      by_cases hk : k = r.cvA.name
      · subst hk; change (ctx.insertSlot (UInt32.ofNat r.slot) hci).findSlot? hci.name = some p at hp0
        rw [hself1] at hp0; obtain rfl := Option.some.inj hp0; rw [hslot_val]; exact hrle
      · rw [hother1 k hk] at hp0; exact hbd k p hp0
    have hp1 : FinalHEnvPrefix ctx₀ limit₀ (ctx.insertSlot (UInt32.ofNat r.slot) hci) := by
      refine ⟨fun k p hp0 => ?_, fun k p hn hp0 => ?_, hnat1.trans hp.natOps_eq,
        fun T hT => ⟨fun p hp0 => ?_, fun i p hp0 => ?_⟩⟩
      · have hc := hp.findSlot_eq k p hp0
        by_cases hk : k = r.cvA.name
        · subst hk; rw [hc] at hold; cases hold
          have hle0 := hbd₀ r.cvA.name _ hp0
          rw [hslot_val] at hle0; omega
        · rw [hother1 k hk]; exact hc
      · by_cases hk : k = r.cvA.name
        · subst hk; change (ctx.insertSlot (UInt32.ofNat r.slot) hci).findSlot? hci.name = some p at hp0
          rw [hself1] at hp0; obtain rfl := Option.some.inj hp0; rw [hslot_val]; exact hgt
        · rw [hother1 k hk] at hp0; exact hp.findSlot_new_gt k p hn hp0
      · by_cases hk : projTableName T = r.cvA.name
        · have : keyIsProjFnShapeFO r.cvA.name = true := by rw [← hk]; rfl
          rw [hproj] at this; exact nomatch this
        · rw [hother1 _ hk] at hp0
          exact (hp.noLateAux T (by
            unfold FinalHEnv.indexedFind? at hT ⊢
            by_cases hk2 : T = r.cvA.name
            · rw [hk2] at hT
              rw [show (ctx.insertSlot (UInt32.ofNat r.slot) hci).findSlot? r.cvA.name = some (UInt32.ofNat r.slot, hci) from hself1] at hT
              dsimp only at hT
              split at hT
              · next hle' => have := Nat.le_of_ble_eq_true hle'; rw [hslot_val] at this; omega
              · exact nomatch hT
            · rwa [hother1 T hk2] at hT)).1 p hp0
      · by_cases hk : projFnName T i = r.cvA.name
        · have : keyIsProjFnShapeFO r.cvA.name = true := by rw [← hk]; rfl
          rw [hproj] at this; exact nomatch this
        · rw [hother1 _ hk] at hp0
          exact (hp.noLateAux T (by
            unfold FinalHEnv.indexedFind? at hT ⊢
            by_cases hk2 : T = r.cvA.name
            · rw [hk2] at hT
              rw [show (ctx.insertSlot (UInt32.ofNat r.slot) hci).findSlot? r.cvA.name = some (UInt32.ofNat r.slot, hci) from hself1] at hT
              dsimp only at hT
              split at hT
              · next hle' => have := Nat.le_of_ble_eq_true hle'; rw [hslot_val] at this; omega
              · exact nomatch hT
            · rwa [hother1 T hk2] at hT)).2 i p hp0
    exact finalizeModeledRecsH_prefix hbd₀ hlim_lt hinv1 hbd1 (Nat.le_trans (Nat.le_of_eq hlen1) hlen) hle hp1 fun x hx => by
      obtain ⟨hg, hl, hpj, ox, hox⟩ := hrecs x (List.mem_cons_of_mem _ hx)
      refine ⟨hg, hl, hpj, ?_⟩
      by_cases hk : x.cvA.name = r.cvA.name
      · have hseq : x.slot = r.slot := by
          rw [hk, hold] at hox
          have heq := congrArg (fun p => p.1.toNat) (Option.some.inj hox)
          rw [u32_toNat_ofNat_of_lt (by omega), u32_toNat_ofNat_of_lt (by omega)] at heq
          exact heq.symm
        exact ⟨hci, by rw [hk, hseq]; change (ctx.insertSlot (UInt32.ofNat r.slot) hci).findSlot? hci.name = _; exact hself1⟩
      · exact ⟨ox, by rw [hother1 _ hk]; exact hox⟩

private theorem checkModeledRecsLoop_sub {fuel : Nat} {ctx₂ : FinalHEnv .anon} {limit₂ : Nat}
    {ctxSelf : FinalHEnv .anon} {limitSelf : Nat} {blockNames : List (Key .anon)} :
    ∀ {ps : List (ProvisionedRecH .anon)} {cache : CheckCache .anon}
      {lc : LiftCache .anon} {uc : UnliftCache .anon} {res : CheckedModeledRecsRes .anon},
      checkModeledRecsLoop fuel ctx₂ limit₂ ctxSelf limitSelf blockNames ps cache lc uc = .ok res →
      ∀ r ∈ res.recs, ∃ p ∈ ps, r.slot = p.slot ∧ r.cvA.name = p.cvA.name
  | [], _, _, _, _, h => by
    unfold checkModeledRecsLoop at h; obtain rfl := SilentM.ok.inj h
    intro _ hm; exact nomatch hm
  | p :: rest, cache, lc, uc, res, h => by
    unfold checkModeledRecsLoop at h
    split at h; · exact nomatch h
    cases hr : checkModeledRecsLoop fuel ctx₂ limit₂ ctxSelf limitSelf blockNames rest _ _ _ with
    | error _ => rw [hr] at h; exact nomatch h
    | ok r2 =>
      rw [hr] at h; obtain rfl := SilentM.ok.inj h
      intro r hr0
      rcases List.mem_cons.mp hr0 with rfl | hr'
      · exact ⟨p, List.mem_cons_self, rfl, rfl⟩
      · obtain ⟨p', hp', hs, hn⟩ := checkModeledRecsLoop_sub hr r hr'
        exact ⟨p', List.mem_cons_of_mem _ hp', hs, hn⟩

private theorem checkModeledCached_prefix {fuel : Nat} {pre : Bool}
    {st st' : CachedCheckState .anon} {block : List (ConstantInfo .anon)}
    (hinv : FinalHEnvShapeInv st.ctx)
    (hbd : ∀ k p, st.ctx.findSlot? k = some p → p.1.toNat ≤ st.limit)
    (hlen : st.ctx.table.len.toNat ≤ st.limit)
    (h : checkModeledCached fuel pre st block = .ok st') :
    FinalHEnvShapeInv st'.ctx ∧ st.limit ≤ st'.limit ∧
    (∀ k p, st'.ctx.findSlot? k = some p → p.1.toNat ≤ st'.limit) ∧
    st'.ctx.table.len.toNat ≤ st'.limit ∧
    FinalHEnvPrefix st.ctx st.limit st'.ctx := by
  rcases st with ⟨ctx, limit, env, indTrie, cache, lc, uc⟩
  dsimp only at hinv hbd hlen ⊢
  unfold checkModeledCached at h; dsimp only at h
  split at h; · exact nomatch h
  next hlim =>
  have hlt : limit + block.length + 1 < 1073741823 := by
    cases hb : Nat.ble 1073741823 (limit + block.length + 1) with
    | true => exact absurd hb hlim
    | false =>
      have : ¬ (1073741823 ≤ limit + block.length + 1) :=
        fun h1 => by rw [Nat.ble_eq_true_of_le h1] at hb; exact nomatch hb
      omega
  split at h; · exact nomatch h
  next hsf =>
  have hnr_le : (filterNonRecs block).length ≤ block.length := by
    clear h hlt hlim hsf
    induction block with
    | nil => exact Nat.le_refl 0
    | cons c rest ih =>
      cases c <;> simp only [filterNonRecs, List.length_cons] <;>
        first | exact Nat.succ_le_succ ih | exact Nat.le_trans ih (Nat.le_succ _)
  have hr_le : (filterRecs block).length ≤ block.length := by
    clear h hlt hlim hsf hnr_le
    induction block with
    | nil => exact Nat.le_refl 0
    | cons c rest ih =>
      cases c <;> simp only [filterRecs, List.length_cons] <;>
        first | exact Nat.succ_le_succ ih | exact Nat.le_trans ih (Nat.le_succ _)
  cases hm : checkIndMembersCached fuel pre (mapConstNames block) {} ctx limit env indTrie
      (filterNonRecs block) cache lc uc with
  | error _ => rw [hm] at h; exact nomatch h
  | ok rM =>
    rw [hm] at h; dsimp only at h
    obtain ⟨hinvM, hleM, hbdM, hlenM, hpM⟩ := checkIndMembersCached_prefix hinv hbd hlen (by omega) hm
    cases hrecs : filterRecs block with
    | nil =>
      rw [hrecs] at h; obtain rfl := SilentM.ok.inj h
      exact ⟨hinvM, hleM, hbdM, hlenM, hpM⟩
    | cons r0 rs0 =>
      rw [hrecs] at h; dsimp only at h
      split at h; · exact nomatch h
      cases hp : provisionRecsCached fuel pre (mapConstNames block) rM.ctx rM.limit rM.env
          (r0 :: rs0) (CheckCache.empty 256 512 512 128) rM.lc rM.uc with
      | error _ => rw [hp] at h; exact nomatch h
      | ok rP =>
        rw [hp] at h; dsimp only at h
        have hnr_r_sum : (filterNonRecs block).length + (filterRecs block).length = block.length := by
          clear h hm hp hrecs hlt hlim hsf hnr_le hr_le
          induction block with
          | nil => rfl
          | cons c rest ih =>
            cases c <;> simp only [filterNonRecs, filterRecs, List.length_cons] <;>
              first | (rw [Nat.succ_add]; exact congrArg Nat.succ ih)
                    | (rw [Nat.add_succ]; exact congrArg Nat.succ ih)
        have hlimM : rM.limit ≤ limit + (filterNonRecs block).length := by
          clear hp h hrecs
          have go : ∀ (cs : List (ConstantInfo .anon)) (c0 : FinalHEnv .anon) (l0 : Nat)
              (e0 : Env .anon) (t0 : FinalTrie .anon) (ca0 : CheckCache .anon)
              (lc0 : LiftCache .anon) (uc0 : UnliftCache .anon) (rr : ModeledMembersRes .anon),
              checkIndMembersCached fuel pre (mapConstNames block) {} c0 l0 e0 t0 cs ca0 lc0 uc0 = .ok rr →
              rr.limit ≤ l0 + cs.length := by
            intro cs; induction cs with
            | nil => intro c0 l0 _ _ _ _ _ rr hh; unfold checkIndMembersCached at hh; obtain rfl := SilentM.ok.inj hh; simp
            | cons x xs ih =>
              intro c0 l0 e0 t0 ca0 lc0 uc0 rr hh; unfold checkIndMembersCached at hh
              split at hh; · exact nomatch hh
              cases x with
              | indInfo _ _ => have := ih _ (l0 + 1) _ _ _ _ _ rr hh; simp only [List.length_cons]; omega
              | ctorInfo _ _ _ => have := ih _ (l0 + 1) _ _ _ _ _ rr hh; simp only [List.length_cons]; omega
              | _ => exact nomatch hh
          exact go _ _ _ _ _ _ _ _ _ hm
        have hlimP : rP.limitSelf ≤ rM.limit + (r0 :: rs0).length := by
          clear h hrecs
          have go : ∀ (cs : List (ConstantInfo .anon)) (c0 : FinalHEnv .anon) (l0 : Nat)
              (e0 : Env .anon) (ca0 : CheckCache .anon) (lc0 : LiftCache .anon)
              (uc0 : UnliftCache .anon) (rr : ProvisionRecsRes .anon),
              provisionRecsCached fuel pre (mapConstNames block) c0 l0 e0 cs ca0 lc0 uc0 = .ok rr →
              rr.limitSelf ≤ l0 + cs.length := by
            intro cs; induction cs with
            | nil => intro c0 l0 _ _ _ _ rr hh; unfold provisionRecsCached at hh; obtain rfl := SilentM.ok.inj hh; simp
            | cons x xs ih =>
              intro c0 l0 e0 ca0 lc0 uc0 rr hh; unfold provisionRecsCached at hh
              cases x with
              | recInfo _ _ _ _ =>
                cases h0 : checkMemberValCached fuel pre (mapConstNames block) c0 l0 _ ca0 lc0 uc0 with
                | error _ => rw [h0] at hh; exact nomatch hh
                | ok r0 =>
                  rw [h0] at hh; dsimp only at hh
                  cases h1 : provisionRecsCached fuel pre (mapConstNames block) _ (l0 + 1) _ xs _ _ _ with
                  | error _ => rw [h1] at hh; exact nomatch hh
                  | ok rp => rw [h1] at hh; obtain rfl := SilentM.ok.inj hh; have := ih _ _ _ _ _ _ _ h1; simp only [List.length_cons]; omega
              | _ => exact nomatch hh
          exact go _ _ _ _ _ _ _ _ hp
        have hrlen : (r0 :: rs0).length = (filterRecs block).length := by rw [hrecs]
        obtain ⟨hinvP, hleP, hbdP, hlenP, hpP, hchk⟩ :=
          provisionRecsCached_prefix hinvM hbdM hlenM (by omega) hp
        cases hl : checkModeledRecsLoop fuel rP.ctxSelf rM.limit rP.ctxSelf rP.limitSelf
            (mapConstNames block) rP.checked rP.cache rP.lc rP.uc with
        | error _ => rw [hl] at h; exact nomatch h
        | ok rC =>
          rw [hl] at h; obtain rfl := SilentM.ok.inj h
          have hpMP := FinalHEnvPrefix.trans hbd hleM hpM hpP
          obtain ⟨hinvF, hbdF, hlenF, hpF⟩ := finalizeModeledRecsH_prefix hbd (by omega)
            hinvP hbdP hlenP (Nat.le_trans hleM hleP) hpMP
            (fun r hr => by
              obtain ⟨pr, hpr, hsr, hnr⟩ := checkModeledRecsLoop_sub hl r hr
              obtain ⟨hgt, hrle, hfs, hpj⟩ := hchk pr hpr
              exact ⟨Nat.lt_of_le_of_lt hleM (hsr ▸ hgt), hsr ▸ hrle, hnr ▸ hpj,
                _, by rw [hnr, hsr]; exact hfs⟩)
          exact ⟨FinalHEnv.refreshCaps_shape_inv hinvF _, Nat.le_trans hleM hleP,
            fun k p hp0 => hbdF k p (by rwa [FinalHEnv.refreshCaps_findSlot?] at hp0),
            by rw [FinalHEnv.refreshCaps_table]; exact hlenF, hpF.refresh_right⟩

private theorem checkNativeTableCached_prefix {p : NativeParts .anon}
    {ctorsA : List (ConstantVal .anon × Nat)} {sortss : List (List Level)}
    {ctx₃ : FinalHEnv .anon} {limit₃ : Nat} {env₃ : Env .anon} {indTrie₃ : FinalTrie .anon}
    {cache : CheckCache .anon} {lc : LiftCache .anon} {uc : UnliftCache .anon}
    {st' : CachedCheckState .anon}
    (hinv : FinalHEnvShapeInv ctx₃)
    (hbd : ∀ k q, ctx₃.findSlot? k = some q → q.1.toNat ≤ limit₃)
    (hlen : ctx₃.table.len.toNat ≤ limit₃)
    (hlim : limit₃ < 1073741823)
    (h : checkNativeTableCached p ctorsA sortss ctx₃ limit₃ env₃ indTrie₃ cache lc uc = .ok st') :
    FinalHEnvShapeInv st'.ctx ∧ limit₃ ≤ st'.limit ∧
    (∀ k q, st'.ctx.findSlot? k = some q → q.1.toNat ≤ st'.limit) ∧
    st'.ctx.table.len.toNat ≤ st'.limit ∧
    (∀ k q, ctx₃.findSlot? k = some q → st'.ctx.findSlot? k = some q) ∧
    (∀ k q, ctx₃.findSlot? k = none → st'.ctx.findSlot? k = some q → limit₃ < q.1.toNat) ∧
    st'.ctx.natOps = ctx₃.natOps ∧
    (∀ k q, st'.ctx.findSlot? k = some q → ctx₃.findSlot? k = some q ∨ k = projTableName p.cvT.name) := by
  have hrefl : st'.ctx = ctx₃ ∧ st'.limit = limit₃ →
      FinalHEnvShapeInv st'.ctx ∧ limit₃ ≤ st'.limit ∧
      (∀ k q, st'.ctx.findSlot? k = some q → q.1.toNat ≤ st'.limit) ∧
      st'.ctx.table.len.toNat ≤ st'.limit ∧
      (∀ k q, ctx₃.findSlot? k = some q → st'.ctx.findSlot? k = some q) ∧
      (∀ k q, ctx₃.findSlot? k = none → st'.ctx.findSlot? k = some q → limit₃ < q.1.toNat) ∧
      st'.ctx.natOps = ctx₃.natOps ∧
      (∀ k q, st'.ctx.findSlot? k = some q → ctx₃.findSlot? k = some q ∨ k = projTableName p.cvT.name) := by
    rintro ⟨hc, hl⟩; rw [hc, hl]
    exact ⟨hinv, Nat.le_refl _, hbd, hlen, (fun _ _ hx => hx),
      (fun _ _ hn hs => by rw [hn] at hs; exact nomatch hs), rfl, (fun _ _ hx => Or.inl hx)⟩
  unfold checkNativeTableCached at h
  cases ctorsA with
  | nil => obtain rfl := SilentM.ok.inj h; exact hrefl ⟨rfl, rfl⟩
  | cons cA restC =>
    cases restC with
    | cons _ _ => obtain rfl := SilentM.ok.inj h; exact hrefl ⟨rfl, rfl⟩
    | nil =>
      cases sortss with
      | nil => obtain rfl := SilentM.ok.inj h; exact hrefl ⟨rfl, rfl⟩
      | cons sorts restS =>
        cases restS with
        | cons _ _ => obtain rfl := SilentM.ok.inj h; exact hrefl ⟨rfl, rfl⟩
        | nil =>
          dsimp only at h
          by_cases hn0 : Nat.beq p.nIdx 0 = true
          · rw [ite_eq_left hn0] at h
            unfold checkStructProjTableCached at h
            cases hb : structProjBodiesDirect p.cvT.name p.nP cA.2 cA.1.type with
            | none => rw [hb] at h; exact nomatch h
            | some bodies =>
              rw [hb] at h; dsimp only at h
              by_cases h1 : (!Nat.beq bodies.size cA.2) = true
              · rw [ite_eq_left h1] at h; exact nomatch h
              rw [ite_eq_right h1] at h
              by_cases h2 : (!allProjFnFreeH ctx₃ limit₃ p.cvT.name cA.2) = true
              · rw [ite_eq_left h2] at h; exact nomatch h
              rw [ite_eq_right h2] at h
              by_cases hhas : ctx₃.hasAt limit₃ (projTableName p.cvT.name) = true
              · rw [ite_eq_left hhas] at h; exact nomatch h
              rw [ite_eq_right hhas] at h
              by_cases h4 : (!(liftCheckProjBodiesGo ctx₃ limit₃ p.cvT.levelParams p.nP bodies cA.2 0 ((Array.emptyWithCapacity cA.2).push HExpr.dummy).pop cache lc).ok) = true
              · rw [ite_eq_left h4] at h; exact nomatch h
              rw [ite_eq_right h4] at h
              obtain rfl := SilentM.ok.inj h
              have hnone : ctx₃.findSlot? (projTableName p.cvT.name) = none := by
                rw [FinalHEnv.hasAt_eq] at hhas
                unfold FinalHEnv.indexedFind? at hhas
                cases hs : ctx₃.findSlot? (projTableName p.cvT.name) with
                | none => rfl
                | some q =>
                  rw [hs] at hhas; dsimp only at hhas
                  rw [Nat.ble_eq_true_of_le (hbd _ q hs)] at hhas; exact nomatch hhas
              let hci : HConstInfo .anon := .projInfo ⟨p.cvT.name, p.cvT.levelParams, p.nP, cA.1.name, cA.2, p.resSort,
                (liftCheckProjBodiesGo ctx₃ limit₃ p.cvT.levelParams p.nP bodies cA.2 0 ((Array.emptyWithCapacity cA.2).push HExpr.dummy).pop cache lc).bodies,
                structProjGuardsDirect cA.1.type p.nP cA.2 sorts, 1⟩
              have hsFresh : ∀ k q, ctx₃.findSlot? k = some q → q.1.toNat ≠ limit₃ + 1 :=
                fun k q hq => by have := hbd k q hq; omega
              obtain ⟨hinv1, hnat1, hlen1, hself1, hother1⟩ :=
                FinalHEnv.insertSlot_shape_spec hinv (by omega) (slot := limit₃ + 1) (by omega) (by omega) hsFresh hci
              have hslot_val : (UInt32.ofNat (limit₃ + 1)).toNat = limit₃ + 1 :=
                u32_toNat_ofNat_of_lt (by omega)
              have hrf := FinalHEnv.refreshCaps_findSlot? (ctx₃.insertSlot (UInt32.ofNat (limit₃ + 1)) hci) (limit₃ + 1)
              refine ⟨FinalHEnv.refreshCaps_shape_inv hinv1 _, Nat.le_succ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro k q hq; rw [hrf] at hq
                by_cases hk : k = projTableName p.cvT.name
                · rw [hk] at hq
                  rw [show (ctx₃.insertSlot (UInt32.ofNat (limit₃ + 1)) hci).findSlot? (projTableName p.cvT.name) = some (UInt32.ofNat (limit₃ + 1), hci) from hself1] at hq
                  obtain rfl := Option.some.inj hq; rw [hslot_val]; exact Nat.le_refl _
                · rw [hother1 k hk] at hq; exact Nat.le_trans (hbd k q hq) (Nat.le_succ _)
              · rw [FinalHEnv.refreshCaps_table]; dsimp only [hci] at hlen1; show _ ≤ limit₃ + 1; omega
              · intro k q hq; rw [hrf]
                by_cases hk : k = projTableName p.cvT.name
                · subst hk; rw [hnone] at hq; exact nomatch hq
                · rw [hother1 k hk]; exact hq
              · intro k q hn hq; rw [hrf] at hq
                by_cases hk : k = projTableName p.cvT.name
                · rw [hk] at hq
                  rw [show (ctx₃.insertSlot (UInt32.ofNat (limit₃ + 1)) hci).findSlot? (projTableName p.cvT.name) = some (UInt32.ofNat (limit₃ + 1), hci) from hself1] at hq
                  obtain rfl := Option.some.inj hq; rw [hslot_val]; omega
                · rw [hother1 k hk] at hq; rw [hn] at hq; exact nomatch hq
              · rw [FinalHEnv.refreshCaps_natOps]; exact hnat1
              · intro k q hq; rw [hrf] at hq
                by_cases hk : k = projTableName p.cvT.name
                · exact Or.inr hk
                · rw [hother1 k hk] at hq; exact Or.inl hq
          · rw [ite_eq_right hn0] at h; obtain rfl := SilentM.ok.inj h; exact hrefl ⟨rfl, rfl⟩

private theorem checkNativeCached_prefix {fuel : Nat} {pre : Bool}
    {st st' : CachedCheckState .anon} {p₀ : NativeParts .anon}
    (hinv : FinalHEnvShapeInv st.ctx)
    (hbd : ∀ k q, st.ctx.findSlot? k = some q → q.1.toNat ≤ st.limit)
    (hlen : st.ctx.table.len.toNat ≤ st.limit)
    (h : checkNativeCached fuel pre st p₀ = .ok st') :
    FinalHEnvShapeInv st'.ctx ∧ st.limit ≤ st'.limit ∧
    (∀ k q, st'.ctx.findSlot? k = some q → q.1.toNat ≤ st'.limit) ∧
    st'.ctx.table.len.toNat ≤ st'.limit ∧
    FinalHEnvPrefix st.ctx st.limit st'.ctx := by
  rcases st with ⟨ctx, limit, env, indTrie, cache, lc, uc⟩
  dsimp only at hinv hbd hlen ⊢
  unfold checkNativeCached at h; dsimp only at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  next hlim =>
  have hlt : limit + p₀.ctors.length + 3 < 1073741823 := by
    cases hb : Nat.ble 1073741823 (limit + p₀.ctors.length + 3) with
    | true => exact absurd hb hlim
    | false =>
      have : ¬ (1073741823 ≤ limit + p₀.ctors.length + 3) :=
        fun h1 => by rw [Nat.ble_eq_true_of_le h1] at hb; exact nomatch hb
      omega
  cases hi : checkSumIndPreCached fuel pre ctx limit p₀.toInductiveShape cache lc uc with
  | error _ => rw [hi] at h; exact nomatch h
  | ok rInd =>
    rw [hi] at h; dsimp only at h
    obtain ⟨hTnm, hTfr, hTproj, hp1Nm, hp1Len⟩ := checkSumIndPreCached_name_props hi
    have hTnone : ctx.findSlot? p₀.cvT.name = none := by
      unfold FinalHEnv.indexedFind? at hTfr
      cases hs : ctx.findSlot? p₀.cvT.name with
      | none => rfl
      | some q =>
        rw [hs] at hTfr; dsimp only at hTfr
        rw [Nat.ble_eq_true_of_le (hbd _ q hs)] at hTfr; exact nomatch hTfr
    have htail : ∀ (ctx₁ : FinalHEnv .anon) (cvTa : ConstantVal .anon)
        (p : NativeParts .anon) (ctorsH : List (CtorCheckedH .anon))
        (ctorsA : List (ConstantVal .anon × Nat)) (sortss : List (List Level))
        (env₁ : Env .anon) (trie₁ : FinalTrie .anon)
        (ca : CheckCache .anon) (lc1 : LiftCache .anon) (uc1 : UnliftCache .anon),
        p.cvT.name = p₀.cvT.name →
        ctorsH.length = p₀.ctors.length →
        (∀ c ∈ ctorsH, keyIsProjFnShapeFO c.cv.name = false) →
        FinalHEnvShapeInv ctx₁ →
        (∀ k q, ctx₁.findSlot? k = some q → q.1.toNat ≤ limit + 1) →
        ctx₁.table.len.toNat ≤ limit + 1 →
        FinalHEnvPrefix ctx limit ctx₁ →
        checkNativeTailCached fuel pre limit ctx₁ (limit + 1) env₁ trie₁ cvTa p ctorsH ctorsA sortss ca lc1 uc1 = .ok st' →
        FinalHEnvShapeInv st'.ctx ∧ limit ≤ st'.limit ∧
        (∀ k q, st'.ctx.findSlot? k = some q → q.1.toNat ≤ st'.limit) ∧
        st'.ctx.table.len.toNat ≤ st'.limit ∧
        FinalHEnvPrefix ctx limit st'.ctx := by
      intro ctx₁ cvTa p ctorsH ctorsA sortss env₁ trie₁ ca lc1 uc1 hpTnm hclen hcNP hinv₁ hbd₁ hlen₁ hp₁ ht
      unfold checkNativeTailCached at ht
      split at ht; · exact nomatch ht
      cases ho : openPisAtFvarsDirect (p.nP + p.nIdx) cvTa.type 0 with
      | none => rw [ho] at ht; exact nomatch ht
      | some tq =>
        rw [ho] at ht; dsimp only at ht
        cases hfi : checkStructFieldSortsICached fuel ctx₁ (limit + 1) true false p.resSort p.nP
            (tq.1.drop p.nP) [] p.nIdx ca lc1 with
        | error _ => rw [hfi] at ht; exact nomatch ht
        | ok rIdx =>
          rw [hfi] at ht; dsimp only at ht
          split at ht; · exact nomatch ht
          split at ht; · exact nomatch ht
          cases hs : installSumCtorsH p.nP ctorsH ctx₁ (limit + 1) env₁ trie₁ with
          | error _ => rw [hs] at ht; exact nomatch ht
          | ok inst =>
            rw [hs] at ht; dsimp only at ht
            have hinst_lim : inst.limit ≤ limit + 1 + ctorsH.length := by
              clear ht
              have go : ∀ (cs : List (CtorCheckedH .anon)) (c0 : FinalHEnv .anon) (l0 : Nat)
                  (e0 : Env .anon) (t0 : FinalTrie .anon) (rr : InstallCtorsRes .anon),
                  installSumCtorsH p.nP cs c0 l0 e0 t0 = .ok rr → rr.limit ≤ l0 + cs.length := by
                intro cs; induction cs with
                | nil => intro c0 l0 e0 t0 rr hh; unfold installSumCtorsH at hh; obtain rfl := SilentM.ok.inj hh; simp
                | cons x xs ih =>
                  intro c0 l0 e0 t0 rr hh; unfold installSumCtorsH at hh
                  split at hh; · exact nomatch hh
                  have := ih _ (l0 + 1) _ _ rr hh; simp only [List.length_cons]; omega
              exact go _ _ _ _ _ _ hs
            obtain ⟨hinv₂, hle₂, hbd₂, hlen₂, hp₂⟩ :=
              installSumCtorsH_prefix hinv₁ hbd₁ hlen₁ (by omega) hcNP hs
            cases hrec : checkNativeRecCached fuel pre inst.ctx inst.limit p cvTa ctorsA _ _ uc1 with
            | error _ => rw [hrec] at ht; exact nomatch ht
            | ok rRec =>
              rw [hrec] at ht; dsimp only at ht
              split at ht; · exact nomatch ht
              obtain ⟨hRnm, hRfr, hRproj⟩ := checkNativeRecCached_name_props hrec
              let recHci : HConstInfo .anon :=
                .recInfo ⟨rRec.cvRa.name, rRec.cvRa.levelParams, rRec.recTyH⟩ p.majorIdx p.rulePrefix
                  (hLiftRecRulesMemo (sumRulesH inst.ctx inst.limit rRec.cvRa.name p.nP p.majorIdx p.rulePrefix rRec.cvRa.type ctorsA rRec.rhss) rRec.lc).1
              let ctx₃ := (inst.ctx.insertSlot (UInt32.ofNat (inst.limit + 1)) recHci).refreshCaps (inst.limit + 1)
              obtain ⟨hinv₃, hbd₃, hlen₃, hp₃⟩ := insertSlot_refresh_prefix hinv₂ hbd₂ hlen₂ (by omega)
                (hci := recHci)
                (by show (inst.ctx.indexedFind? inst.limit rRec.cvRa.name).isNone = true; rw [hRnm]; exact hRfr)
                (by show keyIsProjFnShapeFO rRec.cvRa.name = false; rw [hRnm]; exact hRproj)
              obtain ⟨hinv₄, hle₄, hbd₄, hlen₄, hfs₄, hnew₄, hno₄, honly₄⟩ :=
                checkNativeTableCached_prefix hinv₃ hbd₃ hlen₃ (by omega) ht
              have hp03 : FinalHEnvPrefix ctx limit ctx₃ :=
                FinalHEnvPrefix.trans hbd (Nat.le_trans (Nat.le_succ _) hle₂)
                  (FinalHEnvPrefix.trans hbd (Nat.le_succ _) hp₁ hp₂) hp₃
              have hlim03 : limit ≤ inst.limit + 1 := Nat.le_trans (Nat.le_succ _) (Nat.le_trans hle₂ (Nat.le_succ _))
              refine ⟨hinv₄, Nat.le_trans hlim03 hle₄, hbd₄, hlen₄, ?_, ?_, hno₄.trans hp03.natOps_eq, ?_⟩
              · intro k q hq; exact hfs₄ k q (hp03.findSlot_eq k q hq)
              · intro k q hn hq
                cases h3 : ctx₃.findSlot? k with
                | some q3 =>
                  have := hfs₄ k q3 h3; rw [this] at hq; obtain rfl := Option.some.inj hq
                  exact hp03.findSlot_new_gt k q3 hn h3
                | none =>
                  exact Nat.lt_of_le_of_lt hlim03 (hnew₄ k q h3 hq)
              · intro T hT
                have hT0 : (ctx.indexedFind? limit T).isSome = true := by
                  unfold FinalHEnv.indexedFind? at hT ⊢
                  cases h1 : ctx.findSlot? T with
                  | none =>
                    cases h4 : st'.ctx.findSlot? T with
                    | none => rw [h4] at hT; exact nomatch hT
                    | some q =>
                      rw [h4] at hT; dsimp only at hT
                      split at hT
                      · next hle' =>
                        have hqle := Nat.le_of_ble_eq_true hle'
                        rcases honly₄ T q h4 with h3 | heq
                        · have := hp03.findSlot_new_gt T q h1 h3; omega
                        · rw [heq] at h4
                          cases h3 : ctx₃.findSlot? (projTableName p.cvT.name) with
                          | none => have := hnew₄ _ q h3 h4; omega
                          | some q3 =>
                            have := hfs₄ _ q3 h3; rw [this] at h4; obtain rfl := Option.some.inj h4
                            have h3n : ctx.findSlot? (projTableName p.cvT.name) = none := by
                              rw [← heq]; exact h1
                            have := hp03.findSlot_new_gt _ q3 h3n h3; omega
                      · exact nomatch hT
                  | some q => simp [Nat.ble_eq_true_of_le (hbd T q h1)]
                have hTne : T ≠ p.cvT.name := by
                  intro heq; rw [heq, hpTnm] at hT0
                  unfold FinalHEnv.indexedFind? at hT0; rw [hTnone] at hT0; exact nomatch hT0
                have hT03 : (ctx₃.indexedFind? limit T).isSome = true := by
                  unfold FinalHEnv.indexedFind? at hT0 ⊢
                  cases h1 : ctx.findSlot? T with
                  | none => rw [h1] at hT0; exact nomatch hT0
                  | some r =>
                    rw [hp03.findSlot_eq T r h1]; dsimp only
                    simp [Nat.ble_eq_true_of_le (hbd T r h1)]
                refine ⟨fun q hq => ?_, fun i q hq => ?_⟩
                · rcases honly₄ (projTableName T) q hq with h3 | heq
                  · exact (hp03.noLateAux T hT03).1 q h3
                  · exact absurd (projTableName_inj heq) hTne
                · rcases honly₄ (projFnName T i) q hq with h3 | heq
                  · exact (hp03.noLateAux T hT03).2 i q h3
                  · exact absurd (by cases heq) False.elim
    cases ho : openPisAtFvarsDirect (p₀.complete rInd.p₁).nP rInd.cvTa.type 0 with
    | none => rw [ho] at h; exact nomatch h
    | some tq =>
      rw [ho] at h; dsimp only at h
      let ctx₁ := (ctx.insertSlot (UInt32.ofNat (limit + 1))
        (.indInfo ⟨rInd.cvTa.name, rInd.cvTa.levelParams, rInd.tyH⟩
          (nativeCapsAtFO rInd.p₁ (nativeRawRecFO p₀)))).refreshCaps (limit + 1)
      cases hc : checkSumCtorsCached fuel pre ctx₁ (limit + 1)
          (p₀.complete rInd.p₁).cvT.name (p₀.complete rInd.p₁).cvT.levelParams
          (p₀.complete rInd.p₁).nP (p₀.complete rInd.p₁).nIdx (p₀.complete rInd.p₁).resSort
          (p₀.complete rInd.p₁).isProp (p₀.complete rInd.p₁).large (mapFvarTypeD tq.1)
          (p₀.complete rInd.p₁).ctors rInd.cache rInd.lc rInd.uc with
      | error _ => rw [hc] at h; exact nomatch h
      | ok rCt =>
        rw [hc] at h; dsimp only at h
        have hcNP := checkSumCtorsCached_noProj hc
        have hctLen : rCt.ctorsH.length = p₀.ctors.length := by
          clear h hcNP
          have go : ∀ (cs : List (ConstantVal .anon × Nat)) (ca : CheckCache .anon)
              (lc0 : LiftCache .anon) (uc0 : UnliftCache .anon) (rr : SumCtorsRes .anon),
              checkSumCtorsCached fuel pre ctx₁ (limit + 1)
                (p₀.complete rInd.p₁).cvT.name (p₀.complete rInd.p₁).cvT.levelParams
                (p₀.complete rInd.p₁).nP (p₀.complete rInd.p₁).nIdx (p₀.complete rInd.p₁).resSort
                (p₀.complete rInd.p₁).isProp (p₀.complete rInd.p₁).large (mapFvarTypeD tq.1) cs
                ca lc0 uc0 = .ok rr → rr.ctorsH.length = cs.length := by
            intro cs; induction cs with
            | nil => intro ca lc0 uc0 rr hh; unfold checkSumCtorsCached at hh; obtain rfl := SilentM.ok.inj hh; rfl
            | cons x xs ih =>
              intro ca lc0 uc0 rr hh; unfold checkSumCtorsCached at hh
              cases h1 : checkSumCtorCached fuel pre ctx₁ (limit + 1)
                  (p₀.complete rInd.p₁).cvT.name (p₀.complete rInd.p₁).cvT.levelParams
                  (p₀.complete rInd.p₁).nP (p₀.complete rInd.p₁).nIdx (p₀.complete rInd.p₁).resSort
                  (p₀.complete rInd.p₁).isProp (p₀.complete rInd.p₁).large (mapFvarTypeD tq.1)
                  x.1 x.2 ca lc0 uc0 with
              | error _ => rw [h1] at hh; exact nomatch hh
              | ok r1 =>
                rw [h1] at hh; dsimp only at hh
                cases hr : checkSumCtorsCached fuel pre ctx₁ (limit + 1)
                    (p₀.complete rInd.p₁).cvT.name (p₀.complete rInd.p₁).cvT.levelParams
                    (p₀.complete rInd.p₁).nP (p₀.complete rInd.p₁).nIdx (p₀.complete rInd.p₁).resSort
                    (p₀.complete rInd.p₁).isProp (p₀.complete rInd.p₁).large (mapFvarTypeD tq.1)
                    xs r1.cache r1.lc r1.uc with
                | error _ => rw [hr] at hh; exact nomatch hh
                | ok rr' => rw [hr] at hh; obtain rfl := SilentM.ok.inj hh; simp [ih _ _ _ _ hr]
          exact (go (p₀.complete rInd.p₁).ctors _ _ _ _ hc).trans hp1Len
        obtain ⟨hinv₁, hbd₁, hlen₁, hp₁⟩ := insertSlot_refresh_prefix hinv hbd hlen (by omega)
          (hci := .indInfo ⟨rInd.cvTa.name, rInd.cvTa.levelParams, rInd.tyH⟩
            (nativeCapsAtFO rInd.p₁ (nativeRawRecFO p₀)))
          (by show (ctx.indexedFind? limit rInd.cvTa.name).isNone = true; rw [hTnm]; exact hTfr)
          (by show keyIsProjFnShapeFO rInd.cvTa.name = false; rw [hTnm]; exact hTproj)
        cases hk : classifyFixKindsDirect (p₀.complete rInd.p₁).cvT.name (p₀.complete rInd.p₁).cvT.levelParams
            (p₀.complete rInd.p₁).nP (p₀.complete rInd.p₁).nIdx (mapCtorCheckedToVal rCt.ctorsH) with
        | error _ => rw [hk] at h; exact nomatch h
        | ok kinds =>
          rw [hk] at h; dsimp only at h
          by_cases hcap : indCapsEqFO (nativeCapsFO ((p₀.complete rInd.p₁).withKinds kinds))
              (nativeCapsAtFO rInd.p₁ (nativeRawRecFO p₀)) = true
          · rw [ite_eq_left hcap] at h
            exact htail ctx₁ rInd.cvTa ((p₀.complete rInd.p₁).withKinds kinds) rCt.ctorsH (mapCtorCheckedToVal rCt.ctorsH) rCt.sortss
              ⟨.indInfo rInd.cvTa (nativeCapsAtFO rInd.p₁ (nativeRawRecFO p₀)) :: env.consts⟩
              (indTrie.overlay (.indInfo rInd.cvTa (nativeCapsAtFO rInd.p₁ (nativeRawRecFO p₀))))
              rCt.cache rCt.lc rCt.uc hp1Nm hctLen hcNP hinv₁ hbd₁ hlen₁ hp₁ h
          · rw [ite_eq_right hcap] at h
            cases hc' : checkSumCtorsCached fuel pre _ _
                (p₀.complete rInd.p₁).cvT.name (p₀.complete rInd.p₁).cvT.levelParams
                (p₀.complete rInd.p₁).nP (p₀.complete rInd.p₁).nIdx (p₀.complete rInd.p₁).resSort
                (p₀.complete rInd.p₁).isProp (p₀.complete rInd.p₁).large (mapFvarTypeD tq.1)
                (p₀.complete rInd.p₁).ctors (CheckCache.empty 512 1024 1024 256) rCt.lc rCt.uc with
            | error _ => rw [hc'] at h; exact nomatch h
            | ok rCt' =>
              rw [hc'] at h; dsimp only at h
              have hcNP' := checkSumCtorsCached_noProj hc'
              have hctLen' : rCt'.ctorsH.length = p₀.ctors.length := by
                clear h hcNP'
                have go : ∀ (cs : List (ConstantVal .anon × Nat)) (ca : CheckCache .anon)
                    (lc0 : LiftCache .anon) (uc0 : UnliftCache .anon) (rr : SumCtorsRes .anon),
                    checkSumCtorsCached fuel pre
                      ((ctx₁.insertSlot (UInt32.ofNat (limit + 1)) (.indInfo ⟨rInd.cvTa.name, rInd.cvTa.levelParams, rInd.tyH⟩ (nativeCapsAtFO rInd.p₁ (nativeIsRecFO kinds)))).refreshCaps (limit + 1))
                      (limit + 1)
                      (p₀.complete rInd.p₁).cvT.name (p₀.complete rInd.p₁).cvT.levelParams
                      (p₀.complete rInd.p₁).nP (p₀.complete rInd.p₁).nIdx (p₀.complete rInd.p₁).resSort
                      (p₀.complete rInd.p₁).isProp (p₀.complete rInd.p₁).large (mapFvarTypeD tq.1) cs
                      ca lc0 uc0 = .ok rr → rr.ctorsH.length = cs.length := by
                  intro cs; induction cs with
                  | nil => intro ca lc0 uc0 rr hh; unfold checkSumCtorsCached at hh; obtain rfl := SilentM.ok.inj hh; rfl
                  | cons x xs ih =>
                    intro ca lc0 uc0 rr hh; unfold checkSumCtorsCached at hh
                    cases h1 : checkSumCtorCached fuel pre
                        ((ctx₁.insertSlot (UInt32.ofNat (limit + 1)) (.indInfo ⟨rInd.cvTa.name, rInd.cvTa.levelParams, rInd.tyH⟩ (nativeCapsAtFO rInd.p₁ (nativeIsRecFO kinds)))).refreshCaps (limit + 1))
                        (limit + 1)
                        (p₀.complete rInd.p₁).cvT.name (p₀.complete rInd.p₁).cvT.levelParams
                        (p₀.complete rInd.p₁).nP (p₀.complete rInd.p₁).nIdx (p₀.complete rInd.p₁).resSort
                        (p₀.complete rInd.p₁).isProp (p₀.complete rInd.p₁).large (mapFvarTypeD tq.1)
                        x.1 x.2 ca lc0 uc0 with
                    | error _ => rw [h1] at hh; exact nomatch hh
                    | ok r1 =>
                      rw [h1] at hh; dsimp only at hh
                      cases hr : checkSumCtorsCached fuel pre
                          ((ctx₁.insertSlot (UInt32.ofNat (limit + 1)) (.indInfo ⟨rInd.cvTa.name, rInd.cvTa.levelParams, rInd.tyH⟩ (nativeCapsAtFO rInd.p₁ (nativeIsRecFO kinds)))).refreshCaps (limit + 1))
                          (limit + 1)
                          (p₀.complete rInd.p₁).cvT.name (p₀.complete rInd.p₁).cvT.levelParams
                          (p₀.complete rInd.p₁).nP (p₀.complete rInd.p₁).nIdx (p₀.complete rInd.p₁).resSort
                          (p₀.complete rInd.p₁).isProp (p₀.complete rInd.p₁).large (mapFvarTypeD tq.1)
                          xs r1.cache r1.lc r1.uc with
                      | error _ => rw [hr] at hh; exact nomatch hh
                      | ok rr' => rw [hr] at hh; obtain rfl := SilentM.ok.inj hh; simp [ih _ _ _ _ hr]
                exact (go (p₀.complete rInd.p₁).ctors _ _ _ _ hc').trans hp1Len
              cases hk' : classifyFixKindsDirect (p₀.complete rInd.p₁).cvT.name (p₀.complete rInd.p₁).cvT.levelParams
                  (p₀.complete rInd.p₁).nP (p₀.complete rInd.p₁).nIdx (mapCtorCheckedToVal rCt'.ctorsH) with
              | error _ => rw [hk'] at h; exact nomatch h
              | ok kinds' =>
                rw [hk'] at h; dsimp only at h
                by_cases hcap' : indCapsEqFO (nativeCapsFO ((p₀.complete rInd.p₁).withKinds kinds'))
                    (nativeCapsAtFO rInd.p₁ (nativeIsRecFO kinds)) = true
                · rw [ite_eq_left hcap'] at h
                  let caps1 := nativeCapsAtFO rInd.p₁ (nativeIsRecFO kinds)
                  let indHci1 : HConstInfo .anon := .indInfo ⟨rInd.cvTa.name, rInd.cvTa.levelParams, rInd.tyH⟩ caps1
                  have hsFresh : ∀ k q, ctx.findSlot? k = some q → q.1.toNat ≠ limit + 1 :=
                    fun k q hq => by have := hbd k q hq; omega
                  have hself : ctx₁.findSlot? rInd.cvTa.name =
                      some (UInt32.ofNat (limit + 1),
                        .indInfo ⟨rInd.cvTa.name, rInd.cvTa.levelParams, rInd.tyH⟩
                          (nativeCapsAtFO rInd.p₁ (nativeRawRecFO p₀))) := by
                    dsimp only [ctx₁]; rw [FinalHEnv.refreshCaps_findSlot?]
                    exact (FinalHEnv.insertSlot_shape_spec hinv (by omega) (slot := limit + 1) (by omega) (by omega) hsFresh _).2.2.2.1
                  have hslot_val : (UInt32.ofNat (limit + 1)).toNat = limit + 1 :=
                    u32_toNat_ofNat_of_lt (by omega)
                  obtain ⟨hinv₁', hnat₁', hlen₁', hself₁', hother₁'⟩ :=
                    FinalHEnv.insertSlot_overwrite_shape_spec hinv₁ (by omega) (slot := limit + 1) (by omega) (by omega) indHci1 ⟨_, hself⟩
                  have hrf := FinalHEnv.refreshCaps_findSlot? (ctx₁.insertSlot (UInt32.ofNat (limit + 1)) indHci1) (limit + 1)
                  have hbd₁' : ∀ k q, ((ctx₁.insertSlot (UInt32.ofNat (limit + 1)) indHci1).refreshCaps (limit + 1)).findSlot? k = some q →
                      q.1.toNat ≤ limit + 1 := by
                    intro k q hq; rw [hrf] at hq
                    by_cases hk0 : k = rInd.cvTa.name
                    · rw [hk0] at hq
                      rw [show (ctx₁.insertSlot (UInt32.ofNat (limit + 1)) indHci1).findSlot? rInd.cvTa.name = some (UInt32.ofNat (limit + 1), indHci1) from hself₁'] at hq
                      obtain rfl := Option.some.inj hq; rw [hslot_val]; exact Nat.le_refl _
                    · rw [hother₁' k hk0] at hq; exact hbd₁ k q hq
                  have hp₁' : FinalHEnvPrefix ctx limit ((ctx₁.insertSlot (UInt32.ofNat (limit + 1)) indHci1).refreshCaps (limit + 1)) := by
                    refine ⟨fun k q hq => ?_, fun k q hn hq => ?_, by
                      rw [FinalHEnv.refreshCaps_natOps, hnat₁', hp₁.natOps_eq],
                      fun T hT => ⟨fun q hq => ?_, fun i q hq => ?_⟩⟩
                    · rw [hrf]; by_cases hk0 : k = rInd.cvTa.name
                      · subst hk0; rw [hTnm] at hq; rw [hTnone] at hq; exact nomatch hq
                      · rw [hother₁' k hk0]; exact hp₁.findSlot_eq k q hq
                    · rw [hrf] at hq; by_cases hk0 : k = rInd.cvTa.name
                      · rw [hk0] at hq
                        rw [show (ctx₁.insertSlot (UInt32.ofNat (limit + 1)) indHci1).findSlot? rInd.cvTa.name = some (UInt32.ofNat (limit + 1), indHci1) from hself₁'] at hq
                        obtain rfl := Option.some.inj hq; rw [hslot_val]; omega
                      · rw [hother₁' k hk0] at hq; exact hp₁.findSlot_new_gt k q hn hq
                    · rw [hrf] at hq; by_cases hk0 : projTableName T = rInd.cvTa.name
                      · rw [hTnm] at hk0; have : keyIsProjFnShapeFO p₀.cvT.name = true := by rw [← hk0]; rfl
                        rw [hTproj] at this; exact nomatch this
                      · rw [hother₁' _ hk0] at hq
                        have hT₁ : (ctx₁.indexedFind? limit T).isSome = true := by
                          unfold FinalHEnv.indexedFind? at hT ⊢
                          by_cases hkT : T = rInd.cvTa.name
                          · rw [hkT] at hT
                            rw [hrf, show (ctx₁.insertSlot (UInt32.ofNat (limit + 1)) indHci1).findSlot? rInd.cvTa.name = some (UInt32.ofNat (limit + 1), indHci1) from hself₁'] at hT
                            dsimp only at hT
                            split at hT
                            · next hle' => have := Nat.le_of_ble_eq_true hle'; rw [hslot_val] at this; omega
                            · exact nomatch hT
                          · rwa [hrf, hother₁' T hkT] at hT
                        exact (hp₁.noLateAux T hT₁).1 q hq
                    · rw [hrf] at hq; by_cases hk0 : projFnName T i = rInd.cvTa.name
                      · rw [hTnm] at hk0; have : keyIsProjFnShapeFO p₀.cvT.name = true := by rw [← hk0]; rfl
                        rw [hTproj] at this; exact nomatch this
                      · rw [hother₁' _ hk0] at hq
                        have hT₁ : (ctx₁.indexedFind? limit T).isSome = true := by
                          unfold FinalHEnv.indexedFind? at hT ⊢
                          by_cases hkT : T = rInd.cvTa.name
                          · rw [hkT] at hT
                            rw [hrf, show (ctx₁.insertSlot (UInt32.ofNat (limit + 1)) indHci1).findSlot? rInd.cvTa.name = some (UInt32.ofNat (limit + 1), indHci1) from hself₁'] at hT
                            dsimp only at hT
                            split at hT
                            · next hle' => have := Nat.le_of_ble_eq_true hle'; rw [hslot_val] at this; omega
                            · exact nomatch hT
                          · rwa [hrf, hother₁' T hkT] at hT
                        exact (hp₁.noLateAux T hT₁).2 i q hq
                  exact htail _ _ _ _ _ _ _ _ _ _ _ hp1Nm hctLen' hcNP'
                    (FinalHEnv.refreshCaps_shape_inv hinv₁' _) hbd₁'
                    (by rw [FinalHEnv.refreshCaps_table]; exact Nat.le_trans (Nat.le_of_eq hlen₁') hlen₁) hp₁' h
                · rw [ite_eq_right hcap'] at h; exact nomatch h

private theorem phaseAStep_sync_prefix {ev : Evidences .anon} {d : Declaration .anon}
    {ctx : FinalHEnv .anon} {limit : Nat} {env : Env .anon} {indTrie : FinalTrie .anon}
    {cache : CheckCache .anon} {lc : LiftCache .anon} {uc : UnliftCache .anon}
    {st' : CachedCheckState .anon}
    (hinv : FinalHEnvShapeInv ctx)
    (hbd : ∀ k q, ctx.findSlot? k = some q → q.1.toNat ≤ limit)
    (hlen : ctx.table.len.toNat ≤ limit)
    (h : checkDeclNativeSeq cfPhaseAFuel false ev ⟨ctx, limit, env, indTrie, cache, lc, uc⟩ d = .ok st') :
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
                  st' = ⟨ctx2, limit + 1, ⟨ci :: env.consts⟩, indTrie.overlay ci, c5, (hLiftExprIC value lc1 c1).2.1, (hUnliftIfChanged value (hLiftExprIC value lc1 c1).1 jvH uc1).2⟩ →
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
        · cases hnat : nativeParts?FO nP block with
          | some p =>
            rw [hnat] at h; dsimp only at h
            split at h
            · exact checkModeledCached_prefix hinv hbd hlen h
            · exact checkNativeCached_prefix hinv hbd hlen h
          | none => rw [hnat] at h; exact checkModeledCached_prefix hinv hbd hlen h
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
      subst heq; rw [array_getD_push_spec g₁.tasks _ default _ (by omega), ite_eq_right (Nat.lt_irrefl _)]
  | mode2Defn _ cv val hint tyH valH tyA valA _ _ _ _ _ _ _ _ hlim _ _ _ hfresh _ hproj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    dsimp only
    obtain ⟨hinv', hbd', hlen', hp'⟩ := insertSlot_refresh_prefix hinv₁ hbd₁ hlen₁ hlim
      (hci := .defnInfo ⟨cv.name, cv.levelParams, tyA⟩ valA hint) hfresh hproj
    refine ⟨hinv', Nat.le_succ _, Nat.le_refl _, hbd', hlen', hp', by simp, ?_, ?_⟩
    · intro i hi; rw [array_getD_push_spec g₁.tasks _ default i (by omega), ite_eq_left hi]
    · intro i h1 h2; simp only [Array.size_push] at h2
      have heq : i = g₁.tasks.size := by omega
      subst heq; rw [array_getD_push_spec g₁.tasks _ default _ (by omega), ite_eq_right (Nat.lt_irrefl _)]
  | mode2NonDefn _ isThm cv val tyH valH tyA _ _ _ _ hlim _ _ hfresh _ hproj _ _ _ _ _ _ _ _ _ _ _ _ =>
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
      subst heq; rw [array_getD_push_spec g₁.tasks _ default _ (by omega), ite_eq_right (Nat.lt_irrefl _)]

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
    (hidx : ∀ k, taskCtx.indexedFind? limit k = ctxOrig.indexedFind? limit k)
    (hwf : EnvWF env) (hrc : RecCtorsResolved env)
    (hnop : taskCtx.natOps = true → NatOpGuardInv env)
    {fuel : Nat} {preAnnotated valPreAnnotated isThm checkValEq : Bool}
    {lps : List LevelParam} {tyH valH expectedTyH expectedValH : HExpr .anon}
    {cache cache' : CheckCache .anon}
    (htyW : tyH.Wf) (hvalW : valH.Wf) (hexpTW : expectedTyH.Wf) (hexpVW : expectedValH.Wf)
    (hpreTyRes : preAnnotated = true → tyH.toExpr.constsResolve env = true)
    (hpreValRes : valPreAnnotated = true → valH.toExpr.constsResolve env = true)
    (hc : cache.Ok env)
    (h : checkHDeclPairCachedExpected fuel preAnnotated valPreAnnotated isThm checkValEq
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
  have hval_sound : ∀ {tyA : HExpr .anon} {c c' : CheckCache .anon},
      tyA.Wf → tyA.toExpr.constsResolve env = true → c.Ok env →
      checkHDeclValExpected fuel valPreAnnotated checkValEq taskCtx limit lps tyA valH expectedValH c = .ok true c' →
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
    have hv' : checkHDeclValExpected fuel valPreAnnotated checkValEq taskCtx limit lps tyA valH expectedValH c = .ok true c' := hv
    unfold checkHDeclValExpected at hv'
    cases valPreAnnotated with
    | true =>
      dsimp only at hv'
      cases hinf : inferCached fuel taskCtx 0 valH c with
      | err => rw [hinf] at hv'; exact nomatch hv'
      | ok vtype c5 =>
        rw [hinf] at hv'; dsimp only at hv'
        obtain ⟨hvtyW, hvtyRes, hInfV, hc5⟩ := inferCached_sound hfa hwf hrc hnop hvalW (hpreValRes rfl) hc0 hinf
        obtain ⟨hc', hDef⟩ := isDefEqCached_sound hfa hwf hrc hnop hvtyW htyAW hvtyRes htyARes hc5 hv'
        exact ⟨hc', valH, vtype.toExpr, hvalW, fun _ => rfl,
          fun hf => False.elim (Bool.noConfusion hf), hpreValRes rfl, hInfV, hDef rfl⟩
    | false =>
      dsimp only at hv'
      have hcongr := hConstsResolveAtC_congr_idx hidx valH c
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
      obtain ⟨himp, hc3a⟩ := hConstsResolveAtC_sound hag hvalW hc0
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
      checkHDeclTyPostExpected fuel valPreAnnotated isThm checkValEq taskCtx limit lps tyA valH expectedValH c = .ok true c' →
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
    obtain ⟨hc', ⟨stype, u, hInfT, hSortT, hthmZ⟩, hv⟩ := hpost_sound htyW (hpreTyRes rfl) hcB h
    exact ⟨hc', tyH, stype, u, htyW, fun _ => rfl, fun hf => False.elim (Bool.noConfusion hf), hpreTyRes rfl, hInfT, hSortT, hthmZ, hv⟩
  | false =>
    rw [hConstsResolveAtC_congr_idx hidx tyH cache.bumpIntern] at h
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
    obtain ⟨himp, hc0⟩ := hConstsResolveAtC_sound hag htyW hcB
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

private theorem memberValRunJ_rulesJ_of_thmSub {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂)
    {blockNames : List (Key md)} {cv cvA : ConstantVal md}
    (hr : MemberValRunJ rulesJ env₁ blockNames cv cvA) :
    MemberValRunJ rulesJ env₂ blockNames cv cvA := by
  obtain ⟨type', hcv, heqA, hsuf, cvm, mval, hint, hfm, hlps, hty⟩ := hr
  exact ⟨type', constantValRunJ_rulesJ_of_thmSub h hcv, heqA, hsuf, cvm, mval, hint,
    (EnvCohEquiv.of_thmEquiv h.equiv).find?_nonThmProj_mp hfm rfl, hlps, hty⟩

private theorem indMembersRunJ_rulesJ_of_thmSub {blockNames : List (Key md)} {caps : IndCaps md} :
    ∀ {cs : List (ConstantInfo md)} {env₁ env₁' env₂ : Env md},
      EnvThmSub env₁ env₂ →
      IndMembersRunJ rulesJ blockNames caps env₁ cs env₁' →
      ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
        IndMembersRunJ rulesJ blockNames caps env₂ cs ⟨added ++ env₂.consts⟩
  | [], _, _, _, _, hr => by subst hr; exact ⟨[], rfl, rfl⟩
  | ci :: _, _, _, _, h, ⟨cvA, hmv, hrest⟩ => by
    cases ci with
    | indInfo _ _ =>
      obtain ⟨added, h1, h2⟩ :=
        indMembersRunJ_rulesJ_of_thmSub (h.cons_same (.indInfo cvA caps)) hrest
      exact ⟨added ++ [.indInfo cvA caps], by rw [h1]; simp [List.append_assoc],
        ⟨cvA, memberValRunJ_rulesJ_of_thmSub h hmv, by simpa [List.append_assoc] using h2⟩⟩
    | ctorInfo _ nP nF =>
      obtain ⟨added, h1, h2⟩ :=
        indMembersRunJ_rulesJ_of_thmSub (h.cons_same (.ctorInfo cvA nP nF)) hrest
      exact ⟨added ++ [.ctorInfo cvA nP nF], by rw [h1]; simp [List.append_assoc],
        ⟨cvA, memberValRunJ_rulesJ_of_thmSub h hmv, by simpa [List.append_assoc] using h2⟩⟩
    | _ => exact nomatch hrest

private theorem provisionRecsRunJ_rulesJ_of_thmSub {blockNames : List (Key md)} :
    ∀ {recs : List (ConstantInfo md)} {env₁ envS₁ env₂ : Env md}
      {checked : List (ConstantVal md × Nat × Nat × List (RecRule md))},
      EnvThmSub env₁ env₂ →
      ProvisionRecsRunJ rulesJ blockNames env₁ recs envS₁ checked →
      ∃ added, envS₁ = ⟨added ++ env₁.consts⟩ ∧
        ProvisionRecsRunJ rulesJ blockNames env₂ recs ⟨added ++ env₂.consts⟩ checked
  | [], _, _, _, _, _, ⟨h1, h2⟩ => by subst h1; exact ⟨[], rfl, rfl, h2⟩
  | _ :: _, _, _, _, _, h, ⟨cvA, mI, rP, rules, rest', hci, hmv, hrest, hchk⟩ => by
    obtain ⟨added, h1, h2⟩ :=
      provisionRecsRunJ_rulesJ_of_thmSub (h.cons_same (.recInfo cvA mI rP [])) hrest
    exact ⟨added ++ [.recInfo cvA mI rP []], by rw [h1]; simp [List.append_assoc],
      ⟨cvA, mI, rP, rules, rest', hci, memberValRunJ_rulesJ_of_thmSub h hmv,
        by simpa [List.append_assoc] using h2, hchk⟩⟩

private theorem constantValCheckJ_rulesJ_of_thmSub {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂)
    {cv cv' : ConstantVal md}
    (hr : ConstantValCheckJ rulesJ env₁ cv cv') : ConstantValCheckJ rulesJ env₂ cv cv' := by
  obtain ⟨type', hcv, hq⟩ := hr
  exact ⟨type', constantValRunJ_rulesJ_of_thmSub h hcv, hq⟩

private theorem iotaThmRunJ_rulesJ_of_thmSub {env₁ env₂ envS₁ envS₂ : Env md}
    (h₁ : EnvThmSub env₁ env₂) (hS : EnvThmSub envS₁ envS₂)
    {f : Key md → Key md} {cvName : Key md} {lps : List LevelParam} {tyA : Expr md}
    {mI rP j : Nat} {r : RecRule md} {cvj : ConstantVal md} {cnP cnF : Nat} {rhsA : Expr md}
    (hr : IotaThmRunJ rulesJ env₁ envS₁ f cvName lps tyA mI rP j r cvj cnP cnF rhsA) :
    IotaThmRunJ rulesJ env₂ envS₂ f cvName lps tyA mI rP j r cvj cnP cnF rhsA := by
  obtain ⟨cvt, fvs, tbody, hfcv, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    cdoms, cres, rdoms, fvsP, cdomsP, crestP, xFvsP, crest2, ldoms, lrest,
    g1, g2, g3, g4, g5, g6, ldomsL, lrest2, k1, k2, k3⟩ := hr
  exact ⟨cvt, fvs, tbody, by rw [← (EnvCohEquiv.of_thmEquiv h₁.equiv).findCV?_eq]; exact hfcv,
    h2, h3, h4, h5, h6, h7, h8, h9, h10,
    cdoms, cres, rdoms, fvsP, cdomsP, crestP, xFvsP, crest2, ldoms, lrest,
    g1, g2, g3, g4, g5, g6, ldomsL, lrest2, k1,
    defEqListJ_rulesJ_of_thmSub hS k2, iotaRunsJ_rulesJ_of_thmSub hS k3⟩

private theorem typedListJ_rulesJ_of_thmSub {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂)
    {d : Nat} : ∀ {as bs : List (Expr md)},
      TypedListJ rulesJ env₁ d as bs → TypedListJ rulesJ env₂ d as bs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨⟨ty, hi, hd⟩, h2⟩ =>
    ⟨⟨ty, infer_of_thmSub h hi, defEq_of_thmSub h hd⟩,
     typedListJ_rulesJ_of_thmSub h h2⟩

private theorem iotaThmNRunJ_rulesJ_of_thmSub {env₁ env₂ envS₁ envS₂ : Env md}
    (h₁ : EnvThmSub env₁ env₂) (hS : EnvThmSub envS₁ envS₂)
    {f : Key md → Key md} {cvName : Key md} {lps : List LevelParam} {tyA : Expr md}
    {mI rP j : Nat} {r : RecRule md} {cvj : ConstantVal md} {cnP cnF : Nat} {rhsA : Expr md}
    {lvls : List Level} {pins : List (Expr md)}
    (hr : IotaThmNRunJ rulesJ env₁ envS₁ f cvName lps tyA mI rP j r cvj cnP cnF rhsA lvls pins) :
    IotaThmNRunJ rulesJ env₂ envS₂ f cvName lps tyA mI rP j r cvj cnP cnF rhsA lvls pins := by
  have heq₁ := EnvCohEquiv.of_thmEquiv h₁.equiv
  have heqS := EnvCohEquiv.of_thmEquiv hS.equiv
  obtain ⟨hnest, cvt, fvs, tbody, hfcv, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    cdoms, cres, rdoms, lrest, fvsP, crest2, cdomsP, crestP, xFvsP, ldoms,
    g1, g2, g3, g4, g5, ldomsL, lrest2, k1, k2, k3⟩ := hr
  exact ⟨by rw [← heq₁.nestedRuleShape_eq heqS]; exact hnest,
    cvt, fvs, tbody, by rw [← heq₁.findCV?_eq]; exact hfcv, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    cdoms, cres, rdoms, lrest, fvsP, crest2, cdomsP, crestP, xFvsP, ldoms,
    g1, g2, g3, g4, g5, ldomsL, lrest2, k1,
    typedListJ_rulesJ_of_thmSub hS k2, iotaRunsJ_rulesJ_of_thmSub hS k3⟩

private theorem iotaRuleRunJ_rulesJ_of_thmSub {env₁ env₂ envS₁ envS₂ : Env md}
    (h₁ : EnvThmSub env₁ env₂) (hS : EnvThmSub envS₁ envS₂)
    {f : Key md → Key md} {cvName : Key md} {lps : List LevelParam} {tyA : Expr md}
    {mI rP j : Nat} {r r' : RecRule md}
    (hr : IotaRuleRunJ rulesJ env₁ envS₁ f cvName lps tyA mI rP j r r') :
    IotaRuleRunJ rulesJ env₂ envS₂ f cvName lps tyA mI rP j r r' := by
  have heq₁ := EnvCohEquiv.of_thmEquiv h₁.equiv
  have heqS := EnvCohEquiv.of_thmEquiv hS.equiv
  obtain ⟨cvj, cnP, cnF, rhsA, hfc, h2, h3, h4, h5, h6, h7, h8, ⟨t', h9⟩, fire, h10, hbr⟩ := hr
  refine ⟨cvj, cnP, cnF, rhsA, heq₁.find?_nonThmProj_mp hfc rfl,
    h2, h3, h4, h5, h6, by rw [← heqS.constsResolve_eq]; exact h7, h8,
    ⟨t', infer_of_thmSub hS h9⟩, fire, by rw [← heq₁.recRuleBits_eq]; exact h10, ?_⟩
  rcases hbr with ⟨hp, hf, hthm⟩ | ⟨hp, lvls, pins, hf, hthm⟩
  · exact Or.inl ⟨hp, hf, iotaThmRunJ_rulesJ_of_thmSub h₁ hS hthm⟩
  · exact Or.inr ⟨hp, lvls, pins, hf, iotaThmNRunJ_rulesJ_of_thmSub h₁ hS hthm⟩

private theorem iotaRulesRunJ_rulesJ_of_thmSub {env₁ env₂ envS₁ envS₂ : Env md}
    (h₁ : EnvThmSub env₁ env₂) (hS : EnvThmSub envS₁ envS₂)
    {f : Key md → Key md} {cvName : Key md} {lps : List LevelParam} {tyA : Expr md}
    {mI rP : Nat} :
    ∀ {j : Nat} {rs out : List (RecRule md)},
      IotaRulesRunJ rulesJ env₁ envS₁ f cvName lps tyA mI rP j rs out →
      IotaRulesRunJ rulesJ env₂ envS₂ f cvName lps tyA mI rP j rs out
  | _, [], _, hr => hr
  | _, _ :: _, _, ⟨r', rest', hr, hrest, hout⟩ =>
    ⟨r', rest', iotaRuleRunJ_rulesJ_of_thmSub h₁ hS hr,
      iotaRulesRunJ_rulesJ_of_thmSub h₁ hS hrest, hout⟩

private theorem indRecsFoldRunJ_rulesJ_of_thmSub {blockNames : List (Key md)}
    {envB₁ envB₂ envS₁ envS₂ : Env md} (hB : EnvThmSub envB₁ envB₂) (hS : EnvThmSub envS₁ envS₂) :
    ∀ {checked : List (ConstantVal md × Nat × Nat × List (RecRule md))}
      {acc₁ out₁ acc₂ : Env md},
      IndRecsFoldRunJ rulesJ blockNames envB₁ envS₁ acc₁ checked out₁ →
      ∃ added, out₁ = ⟨added ++ acc₁.consts⟩ ∧
        IndRecsFoldRunJ rulesJ blockNames envB₂ envS₂ acc₂ checked ⟨added ++ acc₂.consts⟩
  | [], _, _, _, hr => by subst hr; exact ⟨[], rfl, rfl⟩
  | c :: _, _, _, acc₂, ⟨rules', hrules, hrest⟩ => by
    obtain ⟨added, h1, h2⟩ :=
      indRecsFoldRunJ_rulesJ_of_thmSub hB hS (acc₂ := ⟨.recInfo c.1 c.2.1 c.2.2.1 rules' :: acc₂.consts⟩) hrest
    exact ⟨added ++ [.recInfo c.1 c.2.1 c.2.2.1 rules'], by rw [h1]; simp [List.append_assoc],
      ⟨rules', iotaRulesRunJ_rulesJ_of_thmSub hB hS hrules, by simpa [List.append_assoc] using h2⟩⟩

private theorem declIndRunJ_rulesJ_of_thmSub {env₁ env₁' env₂ : Env md} (h : EnvThmSub env₁ env₂)
    {block : List (ConstantInfo md)} (hr : DeclIndRunJ rulesJ env₁ block env₁') :
    ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
      DeclIndRunJ rulesJ env₂ block ⟨added ++ env₂.consts⟩ := by
  obtain ⟨hsplit, _, hmem, hrecs⟩ := hr
  obtain ⟨addM, rfl, hmem₂⟩ := indMembersRunJ_rulesJ_of_thmSub h hmem
  have hM : EnvThmSub ⟨addM ++ env₁.consts⟩ ⟨addM ++ env₂.consts⟩ := h.append_same addM
  rcases hrecs with ⟨h0, rfl⟩ | ⟨hne, heqA, _, checked, hprov, hfold⟩
  · exact ⟨addM, rfl, hsplit, ⟨addM ++ env₂.consts⟩, hmem₂, Or.inl ⟨h0, rfl⟩⟩
  · obtain ⟨addP, rfl, hprov₂⟩ := provisionRecsRunJ_rulesJ_of_thmSub hM hprov
    have hS : EnvThmSub ⟨addP ++ (addM ++ env₁.consts)⟩ ⟨addP ++ (addM ++ env₂.consts)⟩ := hM.append_same addP
    obtain ⟨addR, rfl, hfold₂⟩ :=
      indRecsFoldRunJ_rulesJ_of_thmSub hM hS (acc₂ := ⟨addM ++ env₂.consts⟩) hfold
    refine ⟨addR ++ addM, by simp [List.append_assoc], hsplit, ⟨addM ++ env₂.consts⟩, hmem₂,
      Or.inr ⟨hne, (EnvCohEquiv.of_thmEquiv hM.equiv).find?_nonThmProj_mp heqA rfl,
        ⟨addP ++ (addM ++ env₂.consts)⟩, checked, hprov₂, by simpa [List.append_assoc] using hfold₂⟩⟩

private theorem sumIndRunJ_rulesJ_of_thmSub {env₁ env₂ envI₁ : Env md} (h : EnvThmSub env₁ env₂)
    {p p' : InductiveShape md} {capsOf : InductiveShape md → IndCaps md} {cvTa : ConstantVal md}
    (hr : SumIndRunJ rulesJ env₁ p capsOf envI₁ cvTa p') :
    ∃ ci, envI₁ = ⟨ci :: env₁.consts⟩ ∧
      SumIndRunJ rulesJ env₂ p capsOf ⟨ci :: env₂.consts⟩ cvTa p' := by
  obtain ⟨cvTa₀, s, bs, cvS, h1, h2, h3, h4, h5, rfl⟩ := hr
  refine ⟨.indInfo cvS (capsOf p'), rfl, cvTa₀, s, bs, cvS,
    constantValCheckJ_rulesJ_of_thmSub h h1, ?_, h3, ?_, h5, rfl⟩
  · rcases h2 with rfl | ⟨ty, hty⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨ty, constantValCheckJ_rulesJ_of_thmSub h hty⟩
  · rcases h4 with h4a | ⟨h4a, h4b, h4c⟩
    · exact Or.inl h4a
    · exact Or.inr ⟨h4a, defEq_of_thmSub h h4b, h4c⟩

private theorem fieldSortsJ_rulesJ_of_thmSub {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂)
    {isProp large : Bool} {s : Level} {nP n : Nat} {fvs idxArgs : List (Expr md)}
    {sorts : List Level} (hr : FieldSortsJ rulesJ env₁ isProp large s nP fvs idxArgs n sorts) :
    FieldSortsJ rulesJ env₂ isProp large s nP fvs idxArgs n sorts := by
  refine ⟨hr.1, fun i hi => ?_⟩
  obtain ⟨fv, ty, u, h1, h2, h3, h4, h5, h6⟩ := hr.2 i hi
  exact ⟨fv, ty, u, h1, h2, infer_of_thmSub h h3, red_of_thmSub h h4, h5, h6⟩

private theorem sumCtorRunJ_rulesJ_of_thmSub {env₀₁ env₀₂ env₁ env₂ : Env md}
    (h₀ : EnvThmSub env₀₁ env₀₂) (h₁ : EnvThmSub env₁ env₂)
    {T : Key md} {lps : List LevelParam} {nP nIdx : Nat} {resSort : Level}
    {isProp large : Bool} {cvC : ConstantVal md} {nF : Nat} {cvTa cvCa : ConstantVal md}
    {sorts : List Level}
    (hr : SumCtorRunJ rulesJ env₀₁ env₁ T lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts) :
    SumCtorRunJ rulesJ env₀₂ env₂ T lps nP nIdx resSort isProp large cvC nF cvTa cvCa sorts := by
  have heq₀ := EnvCohEquiv.of_thmEquiv h₀.equiv
  obtain ⟨⟨cvCa₀, hc0, hbr⟩, hsp, fvsP, crest, tfvs, trest, xFvs, idxArgs,
    g1, g2, hdoms, g3, g4, g5, g6, g7⟩ := hr
  refine ⟨⟨cvCa₀, constantValCheckJ_rulesJ_of_thmSub h₁ hc0, ?_⟩, hsp, fvsP, crest, tfvs, trest, xFvs, idxArgs,
    g1, g2, ?_, g3, g4,
    fun x hx => by rw [← heq₀.constsResolve_eq]; exact g5 x hx,
    fun e he => by rw [← heq₀.constsResolve_eq]; exact g6 e he,
    fieldSortsJ_rulesJ_of_thmSub h₁ g7⟩
  · rcases hbr with rfl | ⟨ty', hty'⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨ty', constantValCheckJ_rulesJ_of_thmSub h₁ hty'⟩
  · rcases hdoms with hd | hd
    · exact Or.inl fun i hi => by
        obtain ⟨a, b, ha, hb, hde⟩ := hd i hi
        exact ⟨a, b, ha, hb, defEq_of_thmSub h₁ hde⟩
    · exact Or.inr fun i hi => by
        obtain ⟨a, b, a', ha, hb, he, hde, hl⟩ := hd i hi
        exact ⟨a, b, a', ha, hb, he, defEq_of_thmSub h₁ hde, hl⟩

private theorem sumCtorsRunJ_rulesJ_of_thmSub {env₀₁ env₀₂ env₁ env₂ : Env md}
    (h₀ : EnvThmSub env₀₁ env₀₂) (h₁ : EnvThmSub env₁ env₂)
    {T : Key md} {lps : List LevelParam} {nP nIdx : Nat} {resSort : Level}
    {isProp large : Bool} {cvTa : ConstantVal md} {cs ctorsA : List (ConstantVal md × Nat)}
    {sortss : List (List Level)}
    (hr : SumCtorsRunJ rulesJ env₀₁ env₁ T lps nP nIdx resSort isProp large cvTa cs ctorsA sortss) :
    SumCtorsRunJ rulesJ env₀₂ env₂ T lps nP nIdx resSort isProp large cvTa cs ctorsA sortss := by
  refine ⟨hr.1, hr.2.1, fun j c cA hcs hcA => ?_⟩
  obtain ⟨hnf, sorts, hs, hc⟩ := hr.2.2 j c cA hcs hcA
  exact ⟨hnf, sorts, hs, sumCtorRunJ_rulesJ_of_thmSub h₀ h₁ hc⟩

private theorem envThmSub_consSumCtors_same {nP : Nat} :
    ∀ {ctorsA : List (ConstantVal md × Nat)} {env₁ env₂ : Env md},
      EnvThmSub env₁ env₂ →
      EnvThmSub (consSumCtors nP ctorsA env₁) (consSumCtors nP ctorsA env₂)
  | [], _, _, h => h
  | c :: rest, _, _, h => envThmSub_consSumCtors_same (ctorsA := rest) (h.cons_same (.ctorInfo c.1 nP c.2))

private theorem consSumCtors_consts_ts {nP : Nat} :
    ∀ (ctorsA : List (ConstantVal md × Nat)) (env : Env md),
      ∃ cs, (consSumCtors nP ctorsA env).consts = cs ++ env.consts ∧
        ∀ env' : Env md, (consSumCtors nP ctorsA env').consts = cs ++ env'.consts
  | [], _ => ⟨[], rfl, fun _ => rfl⟩
  | c :: rest, env => by
    obtain ⟨cs, h1, h2⟩ := consSumCtors_consts_ts (nP := nP) rest ⟨.ctorInfo c.1 nP c.2 :: env.consts⟩
    refine ⟨cs ++ [.ctorInfo c.1 nP c.2], ?_, fun env' => ?_⟩
    · simp only [consSumCtors, h1, List.append_assoc, List.cons_append, List.nil_append]
    · simp only [consSumCtors, h2, List.append_assoc, List.cons_append, List.nil_append]

private theorem nativeRecJ_rulesJ_of_thmSub {env₁ env₂ : Env md} (h : EnvThmSub env₁ env₂)
    {p : NativeParts md} {cvTa : ConstantVal md} {ctorsA : List (ConstantVal md × Nat)}
    {cvRa : ConstantVal md} {rhss : List (Expr md)}
    (hr : NativeRecJ rulesJ env₁ p cvTa ctorsA cvRa rhss) :
    NativeRecJ rulesJ env₂ p cvTa ctorsA cvRa rhss := by
  have heq := EnvCohEquiv.of_thmEquiv h.equiv
  obtain ⟨cvRg, rhsG, ⟨h1, h2, cvRi, recTy, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, hst⟩ := hr
  refine ⟨cvRg, rhsG, ⟨h1, h2, cvRi, recTy, constantValCheckJ_rulesJ_of_thmSub h h3, h4, h5,
    by rw [← heq.constsResolve_eq]; exact h6, h7, h8, defEq_of_thmSub h h9,
    (heq.cons_same _).checkNativeRules_ok h10, h11⟩, ?_⟩
  rcases hst with hs1 | ⟨cvRi', h1', h2', h3', h4', h5', h6', h7', h8', h9'⟩
  · exact Or.inl hs1
  · exact Or.inr ⟨cvRi', constantValCheckJ_rulesJ_of_thmSub h h1', h2', h3'.of_cohEquiv heq,
      Forall₂.imp (fun _ _ hw => hw.of_cohEquiv heq) h4', h5', h6', h7', h8', h9'⟩

private theorem declNativeRunJ_rulesJ_of_thmSub {env₁ env₁' env₂ : Env md} (h : EnvThmSub env₁ env₂)
    {p₀ : NativeParts md} (hr : DeclNativeRunJ rulesJ env₁ p₀ env₁') :
    ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
      DeclNativeRunJ rulesJ env₂ p₀ ⟨added ++ env₂.consts⟩ := by
  have heq := EnvCohEquiv.of_thmEquiv h.equiv
  obtain ⟨hnd, isRec, _, cvTa, p₁, p, ctorsA, sortss, kinds, cvRa, rhss, tfvs, trest, isorts,
    hInd, hp, hCtors, hK, hcaps, helim, hopen, hfs, hnf, hRec, hTbl, hFR⟩ := hr
  obtain ⟨ciI, rfl, hInd₂⟩ := sumIndRunJ_rulesJ_of_thmSub h hInd
  have hI : EnvThmSub ⟨ciI :: env₁.consts⟩ ⟨ciI :: env₂.consts⟩ := h.cons_same ciI
  have heqI := EnvCohEquiv.of_thmEquiv hI.equiv
  have hC : EnvThmSub (consSumCtors p.nP ctorsA ⟨ciI :: env₁.consts⟩)
      (consSumCtors p.nP ctorsA ⟨ciI :: env₂.consts⟩) := envThmSub_consSumCtors_same hI
  have heqC := EnvCohEquiv.of_thmEquiv hC.equiv
  let rs := sumRules (consSumCtors p.nP ctorsA ⟨ciI :: env₁.consts⟩).find? cvRa.name
      p.nP p.majorIdx p.rulePrefix cvRa.type ctorsA rhss
  have hrs : rs = sumRules (consSumCtors p.nP ctorsA ⟨ciI :: env₂.consts⟩).find? cvRa.name
      p.nP p.majorIdx p.rulePrefix cvRa.type ctorsA rhss :=
    heqC.sumRules_eq cvRa.name p.nP p.majorIdx p.rulePrefix cvRa.type ctorsA rhss
  let rci : ConstantInfo md := .recInfo cvRa p.majorIdx p.rulePrefix rs
  have heqR := heqC.cons_same rci
  obtain ⟨addT, hTbl1, hTbl2⟩ := heqR.checkNativeTable_eq hTbl
  obtain ⟨csC, hcs1, hcs2⟩ := consSumCtors_consts_ts (nP := p.nP) ctorsA ⟨ciI :: env₁.consts⟩
  have hcs2' := hcs2 ⟨ciI :: env₂.consts⟩
  refine ⟨addT ++ rci :: csC ++ [ciI], ?_, hnd, isRec, ⟨ciI :: env₂.consts⟩, cvTa, p₁, p,
    ctorsA, sortss, kinds, cvRa, rhss, tfvs, trest, isorts,
    hInd₂, hp, sumCtorsRunJ_rulesJ_of_thmSub hI hI hCtors, hK, hcaps, helim, hopen,
    fieldSortsJ_rulesJ_of_thmSub hI hfs, by rw [← heq.nativeFieldsOk_eq]; exact hnf,
    nativeRecJ_rulesJ_of_thmSub hC hRec, ?_, ?_⟩
  · rw [hTbl1, hcs1]; simp [List.append_assoc]
  · rw [← hrs]; simpa [rci, hcs2', List.append_assoc] using hTbl2
  · rcases hFR with ⟨caps, hfind⟩ | hall
    · exact Or.inl ⟨caps, heqI.find?_nonThmProj_mp hfind rfl⟩
    · exact Or.inr hall

private theorem declRunJ_rulesJ_of_thmSub {env₁ env₁' env₂ : Env md} (h : EnvThmSub env₁ env₂)
    {d : Declaration md}
    (hr : DeclRunJ rulesJ
      (fun b nP e₂ =>
        (∃ p₀, nativeParts? nP b = some p₀ ∧ DeclNativeRunJ rulesJ env₁ p₀ e₂) ∨
        DeclIndRunJ rulesJ env₁ b e₂)
      env₁ d env₁') :
    (env₁' = env₁ ∧ DeclRunJ rulesJ
      (fun b nP e₂ =>
        (∃ p₀, nativeParts? nP b = some p₀ ∧ DeclNativeRunJ rulesJ env₂ p₀ e₂) ∨
        DeclIndRunJ rulesJ env₂ b e₂)
      env₂ d env₂) ∨
    ∃ added, env₁' = ⟨added ++ env₁.consts⟩ ∧
      DeclRunJ rulesJ
        (fun b nP e₂ =>
          (∃ p₀, nativeParts? nP b = some p₀ ∧ DeclNativeRunJ rulesJ env₂ p₀ e₂) ∨
          DeclIndRunJ rulesJ env₂ b e₂)
        env₂ d ⟨added ++ env₂.consts⟩ := by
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
    obtain ⟨type', value', hcv, ⟨stype, u, hi, hs, hz⟩, hvf, rfl⟩ := hr
    exact Or.inr ⟨[.thmInfo ⟨cv.name, cv.levelParams, type'⟩ value'], rfl,
      type', value', constantValRunJ_rulesJ_of_thmSub h hcv,
      ⟨stype, u, infer_of_thmSub h hi, red_of_thmSub h hs, hz⟩,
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
      rcases hr with ⟨p₀, hp, hN⟩ | hM
      · obtain ⟨added, rfl, hN₂⟩ := declNativeRunJ_rulesJ_of_thmSub h hN
        exact Or.inr ⟨added, rfl, Or.inl ⟨p₀, hp, hN₂⟩⟩
      · obtain ⟨added, rfl, hM₂⟩ := declIndRunJ_rulesJ_of_thmSub h hM
        exact Or.inr ⟨added, rfl, Or.inr hM₂⟩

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
        EnvModelT V .verified envMod ∧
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
        EnvThmSub.refl _, EnvModelT.empty, hc₀, hlc₀, huc₀,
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
      obtain ⟨⟨mp1, hT1⟩, hE1⟩ := hm1
      have hwf1 : EnvWF envCtx1 := hsub1.envWF mp1.base2.wf
      have hnop1 : NatOpGuardInv envCtx1 := hsub1.natOpGuardInv mp1.toEnvFacts.nat_op_guard
      have hnoLate1 : HNoLateAux g1.ctx g1.limit := HNoLateAux.of_bound hbd1
      have hfa1 : FinalHEnvAgree envCtx1 g1.ctx := FinalHEnvAgree.of_caps hag1 hnoLate1 hcaps1
      cases hs with
      | sync ev d _ st' hrun =>
        dsimp only at *
        obtain ⟨added, _, hrunCtx⟩ := checkDeclNativeSeq_env_irrel cfPhaseAFuel false ev
          g1.ctx g1.limit Env.empty envCtx1 g1.indTrie g1.cache g1.lc g1.uc d st' hrun
        obtain ⟨hinv', _, hle', hbd', hlen', hag', htrie', hcaps', hrc', hc', hlc', huc', hstep⟩ :=
          checkDeclNativeSeq_step rulesPack_rulesJ hinv1 hbd1 hlen1 hag1 htrie1 hcaps1
            hwf1 hrc1 (fun _ => hnop1) hc1 hlc1 huc1 hrunCtx
        have hcp_sync : ∀ b c, b < st'.limit →
            CacheProv gFinal.ctx gFinal.natOpCount gFinal.tasks fuel b c → c.Ok envCtx1 := by
          intro b c hb hcp
          cases hcp with
          | emptySmall _ => exact CheckCache.Ok.empty _
          | emptyFull _ => exact CheckCache.Ok.empty _
          | @step _ j cPrev cNext hj hjl hprev hrunJ =>
            have hjlt : j < g1.tasks.size := by
              cases Classical.em (j < g1.tasks.size) with
              | inl h => exact h
              | inr hge =>
                have hge' : g1.tasks.size ≤ j := Nat.le_of_not_lt hge
                have := htge2 j hge' hj
                change st'.limit ≤ _ at this
                omega
            have hlimj : (gFinal.tasks.getD j default).limit < g1.limit := by
              rw [hteq1 j hjlt]; exact htlim1 j hjlt
            exact hcp1 _ _ hlimj (.step hj (Nat.le_refl _) hprev hrunJ)
        have htlim_sync : ∀ i, i < g1.tasks.size → (g1.tasks.getD i default).limit < st'.limit :=
          fun i hi => Nat.lt_of_lt_of_le (htlim1 i hi) hle'
        rcases hstep with heq | hrunJ
        · rw [heq] at hag' htrie' hcaps' hrc' hc'
          exact ⟨envCtx1, envMod1, hinv', hbd', hlen', hag', htrie', hcaps',
            hrc', hsub1, ⟨⟨mp1, hT1⟩, hE1⟩, hc', hlc', huc', htlim_sync, hcp_sync⟩
        · rcases declRunJ_rulesJ_of_thmSub hsub1 hrunJ with ⟨heq0, _⟩ | ⟨added', haddEq, hrunMod⟩
          · rw [heq0] at hag' htrie' hcaps' hrc' hc'
            exact ⟨envCtx1, envMod1, hinv', hbd', hlen', hag', htrie', hcaps',
              hrc', hsub1, ⟨⟨mp1, hT1⟩, hE1⟩, hc', hlc', huc', htlim_sync, hcp_sync⟩
          · have hsub2 : EnvThmSub ⟨added' ++ envCtx1.consts⟩ ⟨added' ++ envMod1.consts⟩ :=
              hsub1.append_same added'
            have hm2 : EnvModelT V .verified ⟨added' ++ envMod1.consts⟩ :=
              declStep_preservesT rulesJ_thmValue mp1 hT1 (judgeSound_rulesJ_of mp1)
                (axiomBits_rulesJ envMod1) hE1
                (fun hI => by
                  rcases hI with ⟨p₀, hdp, hN⟩ | hM
                  · exact nativeStep_rulesJ mp1 hT1 hE1 hdp hN
                  · exact modeledStep_rulesJ mp1 hE1 hM)
                hrunMod
            have hext : EnvExt envCtx1 ⟨added' ++ envCtx1.consts⟩ :=
              declRunJ_envExt (fun hb => basisRun_envExt hb)
                (fun hI => by
                  rcases hI with ⟨_, _, hN⟩ | hM
                  · exact declNativeRunJ_envExt hN
                  · exact declIndRunJ_envExt hM)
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
        have hteq_t : gFinal.tasks.getD tidx default =
            ⟨isThm, isDefn, false, false, g1.limit,
             g1.ctx.hasNat, g1.ctx.hasStr, g1.ctx.hasPUnit, g1.natOpCount,
             cv.levelParams, tyH, valH, pTyH, if isDefn then pValH else valH⟩ := by
          rw [hteq2 tidx (by simp [tidx]), array_getD_push_spec g1.tasks _ default tidx (by simp [tidx]),
              ite_eq_right (Nat.lt_irrefl _)]
        obtain ⟨cIn, cOut, hprovIn, hrunT⟩ := htasks_acc tidx htidx_lt
        rw [hteq_t] at hrunT
        obtain ⟨hfaT, hidxT⟩ := finalHEnvAgree_of_prefix (envNatOpCount := gFinal.natOpCount) hag1 hbd1 hcaps1 hpref1
          ⟨isThm, isDefn, false, false, g1.limit,
           g1.ctx.hasNat, g1.ctx.hasStr, g1.ctx.hasPUnit, g1.natOpCount,
           cv.levelParams, tyH, valH, pTyH, if isDefn then pValH else valH⟩ rfl rfl rfl
        have hexpVW : (if isDefn then pValH else valH).Wf := by cases isDefn <;> assumption
        have hcp_le : ∀ b c, b ≤ g1.limit →
            CacheProv gFinal.ctx gFinal.natOpCount gFinal.tasks fuel b c → c.Ok envCtx1 := by
          intro b c hb hcp
          induction hcp with
          | emptySmall _ => exact CheckCache.Ok.empty _
          | emptyFull _ => exact CheckCache.Ok.empty _
          | @step _ j cPrev cNext hj hjl hprev hrunJ ihc =>
            by_cases hjlt : j < tidx
            · have hlimj : (gFinal.tasks.getD j default).limit < g1.limit := by
                rw [hteq1 j hjlt]; exact htlim1 j hjlt
              exact hcp1 _ cNext hlimj (.step hj (Nat.le_refl _) hprev hrunJ)
            · have hjeq : j = tidx := by
                cases Classical.em (j = tidx) with
                | inl h => exact h
                | inr hne =>
                  have hge : (g1.tasks.push ⟨isThm, isDefn, false, false, g1.limit,
                      g1.ctx.hasNat, g1.ctx.hasStr, g1.ctx.hasPUnit, g1.natOpCount,
                      cv.levelParams, tyH, valH, pTyH, if isDefn then pValH else valH⟩).size ≤ j := by
                    rw [Array.size_push]; simp only [tidx] at hjlt; omega
                  have := htge2 j hge hj
                  change g1.limit + 1 ≤ _ at this
                  omega
              subst hjeq
              have hcPrev_ok : cPrev.Ok envCtx1 := ihc (by rw [hteq_t]; exact Nat.le_refl _)
              rw [hteq_t] at hrunJ
              exact (checkHDeclPairCachedExpected_sound_prefix hfaT hag1 hidxT hwf1 hrc1 (fun _ => hnop1)
                htyW hvalW hpTyW hexpVW (fun hf => False.elim (Bool.noConfusion hf)) (fun hf => False.elim (Bool.noConfusion hf)) hcPrev_ok hrunJ).1
        have hcIn_ok : cIn.Ok envCtx1 :=
          hcp_le g1.limit cIn (Nat.le_refl _) (by rw [hteq_t] at hprovIn; exact hprovIn)
        obtain ⟨_, tyA, stype, u, htyAW, _, htyPre, htyARes, hInfT, hSortT, hthmZ,
          valA, vtype, hvalAW, _, hvalPre, hvalARes, hInfV, hDefV⟩ :=
          checkHDeclPairCachedExpected_sound_prefix hfaT hag1 hidxT hwf1 hrc1 (fun _ => hnop1)
            htyW hvalW hpTyW hexpVW (fun hf => False.elim (Bool.noConfusion hf)) (fun hf => False.elim (Bool.noConfusion hf)) hcIn_ok hrunT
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
        have hrunM : DeclRunJ rulesJ
            (fun b nP e₂ =>
              (∃ p₀, nativeParts? nP b = some p₀ ∧ DeclNativeRunJ rulesJ envMod1 p₀ e₂) ∨
              DeclIndRunJ rulesJ envMod1 b e₂)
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
        have hm' : EnvModelT V .verified ⟨ciMod :: envMod1.consts⟩ :=
          declStep_preservesT rulesJ_thmValue mp1 hT1 (judgeSound_rulesJ_of mp1)
            (axiomBits_rulesJ envMod1) hE1
            (fun hI => by
              rcases hI with ⟨p₀, hdp, hN⟩ | hM
              · exact nativeStep_rulesJ mp1 hT1 hE1 hdp hN
              · exact modeledStep_rulesJ mp1 hE1 hM)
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
      | mode2Defn _ cv val hint tyH valH tyA valA tyRawA valRawA c0a c1' c1a c2 uc1 uc2
          hlim hanc hct hnat hfresh hres hproj hnd htyW hvalW htyE hvalE htyB htyF htyL
          hcrT hannT htyAL hvalB hvalF hvalL hcrV hannV hvalAL hu1 hu2 =>
        dsimp only at *
        have hc1_B : g1.cache.bumpIntern.Ok envCtx1 := hc1.bumpIntern
        obtain ⟨htyImp, hc0a⟩ := hConstsResolveAtC_sound hag1 htyW hc1_B
        rw [hcrT] at htyImp hc0a
        have htyRes0 : tyH.toExpr.constsResolve envCtx1 = true := htyImp rfl
        obtain ⟨htyAW, htyARes, hAnnT, hc1'⟩ := annotateCached_sound hfa1 hwf1 hrc1 (fun _ => hnop1) htyW htyRes0 hc0a hannT
        obtain ⟨hvalImp, hc1a⟩ := hConstsResolveAtC_sound hag1 hvalW hc1'
        rw [hcrV] at hvalImp hc1a
        have hvalRes0 : valH.toExpr.constsResolve envCtx1 = true := hvalImp rfl
        obtain ⟨hvalAW, hvalARes, hAnnV, hc2'⟩ := annotateCached_sound hfa1 hwf1 hrc1 (fun _ => hnop1) hvalW hvalRes0 hc1a hannV
        obtain ⟨htyRawE, huc1⟩ := hUnliftIfChanged_spec htyW htyE htyAW huc1
        rw [hu1] at htyRawE huc1
        obtain ⟨hvalRawE, huc2⟩ := hUnliftIfChanged_spec hvalW hvalE hvalAW huc1
        rw [hu2] at hvalRawE huc2
        let tidx := g1.tasks.size
        have htidx_lt : tidx < gFinal.tasks.size := Nat.lt_of_lt_of_le (by simp [tidx]) htle2
        have hteq_t : gFinal.tasks.getD tidx default =
            ⟨false, false, true, true, g1.limit,
             g1.ctx.hasNat, g1.ctx.hasStr, g1.ctx.hasPUnit, g1.natOpCount,
             cv.levelParams, tyA, valA, tyA, valA⟩ := by
          rw [hteq2 tidx (by simp [tidx]), array_getD_push_spec g1.tasks _ default tidx (by simp [tidx]),
              ite_eq_right (Nat.lt_irrefl _)]
        obtain ⟨cIn, cOut, hprovIn, hrunT⟩ := htasks_acc tidx htidx_lt
        rw [hteq_t] at hrunT
        obtain ⟨hfaT, hidxT⟩ := finalHEnvAgree_of_prefix (envNatOpCount := gFinal.natOpCount) hag1 hbd1 hcaps1 hpref1
          ⟨false, false, true, true, g1.limit,
           g1.ctx.hasNat, g1.ctx.hasStr, g1.ctx.hasPUnit, g1.natOpCount,
           cv.levelParams, tyA, valA, tyA, valA⟩ rfl rfl rfl
        have hcp_le : ∀ b c, b ≤ g1.limit →
            CacheProv gFinal.ctx gFinal.natOpCount gFinal.tasks fuel b c → c.Ok envCtx1 := by
          intro b c hb hcp
          induction hcp with
          | emptySmall _ => exact CheckCache.Ok.empty _
          | emptyFull _ => exact CheckCache.Ok.empty _
          | @step _ j cPrev cNext hj hjl hprev hrunJ ihc =>
            by_cases hjlt : j < tidx
            · have hlimj : (gFinal.tasks.getD j default).limit < g1.limit := by
                rw [hteq1 j hjlt]; exact htlim1 j hjlt
              exact hcp1 _ cNext hlimj (.step hj (Nat.le_refl _) hprev hrunJ)
            · have hjeq : j = tidx := by
                cases Classical.em (j = tidx) with
                | inl h => exact h
                | inr hne =>
                  have hge : (g1.tasks.push ⟨false, false, true, true, g1.limit,
                      g1.ctx.hasNat, g1.ctx.hasStr, g1.ctx.hasPUnit, g1.natOpCount,
                      cv.levelParams, tyA, valA, tyA, valA⟩).size ≤ j := by
                    rw [Array.size_push]; simp only [tidx] at hjlt; omega
                  have := htge2 j hge hj
                  change g1.limit + 1 ≤ _ at this
                  omega
              subst hjeq
              have hcPrev_ok : cPrev.Ok envCtx1 := ihc (by rw [hteq_t]; exact Nat.le_refl _)
              rw [hteq_t] at hrunJ
              exact (checkHDeclPairCachedExpected_sound_prefix hfaT hag1 hidxT hwf1 hrc1 (fun _ => hnop1)
                htyAW hvalAW htyAW hvalAW (fun _ => htyARes) (fun _ => hvalARes) hcPrev_ok hrunJ).1
        have hcIn_ok : cIn.Ok envCtx1 :=
          hcp_le g1.limit cIn (Nat.le_refl _) (by rw [hteq_t] at hprovIn; exact hprovIn)
        obtain ⟨_, tyA', stype, u, _, htyEq, _, _, hInfT, hSortT, _,
          valA', vtype, _, hvalEq, _, _, hInfV, hDefV⟩ :=
          checkHDeclPairCachedExpected_sound_prefix hfaT hag1 hidxT hwf1 hrc1 (fun _ => hnop1)
            htyAW hvalAW htyAW hvalAW (fun _ => htyARes) (fun _ => hvalARes) hcIn_ok hrunT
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
           hnd, htyE ▸ htyB, htyE ▸ htyF, htyE ▸ hAnnT,
           by rw [← hAllLevelParamsDefined_eq cv.levelParams htyAW]; exact htyAL,
           hsub1.equiv.constsResolve_eq _ |>.symm ▸ htyARes,
           stype, u, infer_of_thmSub hsub1 hInfT, red_of_thmSub hsub1 hSortT⟩
        have hvfJ : ValueFrontRunJ rulesJ envMod1 cv val tyA.toExpr valA.toExpr :=
          ⟨hvalE ▸ hvalB, hvalE ▸ hvalF, hvalE ▸ hAnnV,
           by rw [← hAllLevelParamsDefined_eq cv.levelParams hvalAW]; exact hvalAL,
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
        have hrunM : DeclRunJ rulesJ
            (fun b nP e₂ =>
              (∃ p₀, nativeParts? nP b = some p₀ ∧ DeclNativeRunJ rulesJ envMod1 p₀ e₂) ∨
              DeclIndRunJ rulesJ envMod1 b e₂)
            envMod1 (.defnDecl cv val hint) ⟨ci :: envMod1.consts⟩ :=
          ⟨tyA.toExpr, valA.toExpr, hcvJ, hvfJ, rfl,
           (fun hc0 => by have h1 := hnat.1; rw [keyListContainsFO_eq] at h1; rw [h1] at hc0; exact nomatch hc0),
           (fun hc0 => by have h2 := hnat.2; rw [keyListContainsFO_eq] at h2; rw [h2] at hc0; exact nomatch hc0)⟩
        have hm' : EnvModelT V .verified ⟨ci :: envMod1.consts⟩ :=
          declStep_preservesT rulesJ_thmValue mp1 hT1 (judgeSound_rulesJ_of mp1)
            (axiomBits_rulesJ envMod1) hE1
            (fun hI => by
              rcases hI with ⟨p₀, hdp, hN⟩ | hM
              · exact nativeStep_rulesJ mp1 hT1 hE1 hdp hN
              · exact modeledStep_rulesJ mp1 hE1 hM)
            hrunM
        have hrc' : RecCtorsResolved ⟨ci :: envCtx1.consts⟩ :=
          hrc1.cons_nonRec (by simp [ci])
        refine ⟨⟨ci :: envCtx1.consts⟩, ⟨ci :: envMod1.consts⟩,
          hinv', hbd', (Nat.le_trans hlen' (Nat.succ_le_succ hlen1)), hag', ?_, hcaps', hrc', hsub1.cons_same ci, hm',
          hc2'.weaken hextCtx, hlc1, huc2,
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
        dsimp only at htyRawE hvalRawE
        rw [htyRawE, hvalRawE]; rfl
      | mode2NonDefn _ isThm cv val tyH valH tyA tyRawA c0a c1' uc1
          hlim hanc hct hfresh hres hproj hnd htyW hvalW htyE hvalE htyB htyF htyL
          hcrT hannT htyAL hu1 =>
        dsimp only at *
        have hc1_B : g1.cache.bumpIntern.Ok envCtx1 := hc1.bumpIntern
        obtain ⟨htyImp, hc0a⟩ := hConstsResolveAtC_sound hag1 htyW hc1_B
        rw [hcrT] at htyImp hc0a
        have htyRes0 : tyH.toExpr.constsResolve envCtx1 = true := htyImp rfl
        obtain ⟨htyAW, htyARes, hAnnT, hc1'⟩ := annotateCached_sound hfa1 hwf1 hrc1 (fun _ => hnop1) htyW htyRes0 hc0a hannT
        obtain ⟨htyRawE, huc1⟩ := hUnliftIfChanged_spec htyW htyE htyAW huc1
        rw [hu1] at htyRawE huc1
        let tidx := g1.tasks.size
        have htidx_lt : tidx < gFinal.tasks.size := Nat.lt_of_lt_of_le (by simp [tidx]) htle2
        have hteq_t : gFinal.tasks.getD tidx default =
            ⟨isThm, false, true, false, g1.limit,
             g1.ctx.hasNat, g1.ctx.hasStr, g1.ctx.hasPUnit, g1.natOpCount,
             cv.levelParams, tyA, valH, tyA, valH⟩ := by
          rw [hteq2 tidx (by simp [tidx]), array_getD_push_spec g1.tasks _ default tidx (by simp [tidx]),
              ite_eq_right (Nat.lt_irrefl _)]
        obtain ⟨cIn, cOut, hprovIn, hrunT⟩ := htasks_acc tidx htidx_lt
        rw [hteq_t] at hrunT
        obtain ⟨hfaT, hidxT⟩ := finalHEnvAgree_of_prefix (envNatOpCount := gFinal.natOpCount) hag1 hbd1 hcaps1 hpref1
          ⟨isThm, false, true, false, g1.limit,
           g1.ctx.hasNat, g1.ctx.hasStr, g1.ctx.hasPUnit, g1.natOpCount,
           cv.levelParams, tyA, valH, tyA, valH⟩ rfl rfl rfl
        have hcp_le : ∀ b c, b ≤ g1.limit →
            CacheProv gFinal.ctx gFinal.natOpCount gFinal.tasks fuel b c → c.Ok envCtx1 := by
          intro b c hb hcp
          induction hcp with
          | emptySmall _ => exact CheckCache.Ok.empty _
          | emptyFull _ => exact CheckCache.Ok.empty _
          | @step _ j cPrev cNext hj hjl hprev hrunJ ihc =>
            by_cases hjlt : j < tidx
            · have hlimj : (gFinal.tasks.getD j default).limit < g1.limit := by
                rw [hteq1 j hjlt]; exact htlim1 j hjlt
              exact hcp1 _ cNext hlimj (.step hj (Nat.le_refl _) hprev hrunJ)
            · have hjeq : j = tidx := by
                cases Classical.em (j = tidx) with
                | inl h => exact h
                | inr hne =>
                  have hge : (g1.tasks.push ⟨isThm, false, true, false, g1.limit,
                      g1.ctx.hasNat, g1.ctx.hasStr, g1.ctx.hasPUnit, g1.natOpCount,
                      cv.levelParams, tyA, valH, tyA, valH⟩).size ≤ j := by
                    rw [Array.size_push]; simp only [tidx] at hjlt; omega
                  have := htge2 j hge hj
                  change g1.limit + 1 ≤ _ at this
                  omega
              subst hjeq
              have hcPrev_ok : cPrev.Ok envCtx1 := ihc (by rw [hteq_t]; exact Nat.le_refl _)
              rw [hteq_t] at hrunJ
              exact (checkHDeclPairCachedExpected_sound_prefix hfaT hag1 hidxT hwf1 hrc1 (fun _ => hnop1)
                htyAW hvalW htyAW hvalW (fun _ => htyARes) (fun hf => False.elim (Bool.noConfusion hf)) hcPrev_ok hrunJ).1
        have hcIn_ok : cIn.Ok envCtx1 :=
          hcp_le g1.limit cIn (Nat.le_refl _) (by rw [hteq_t] at hprovIn; exact hprovIn)
        obtain ⟨_, tyA', stype, u, _, htyEq, _, _, hInfT, hSortT, hthmZ,
          valA, vtype, hvalAW, _, hvalPre, hvalARes, hInfV, hDefV⟩ :=
          checkHDeclPairCachedExpected_sound_prefix hfaT hag1 hidxT hwf1 hrc1 (fun _ => hnop1)
            htyAW hvalW htyAW hvalW (fun _ => htyARes) (fun hf => False.elim (Bool.noConfusion hf)) hcIn_ok hrunT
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
           hnd, htyE ▸ htyB, htyE ▸ htyF, htyE ▸ hAnnT,
           by rw [← hAllLevelParamsDefined_eq cv.levelParams htyAW]; exact htyAL,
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
        have hrunM : DeclRunJ rulesJ
            (fun b nP e₂ =>
              (∃ p₀, nativeParts? nP b = some p₀ ∧ DeclNativeRunJ rulesJ envMod1 p₀ e₂) ∨
              DeclIndRunJ rulesJ envMod1 b e₂)
            envMod1
            (if isThm then .thmDecl cv val else .opaqueDecl cv val)
            ⟨ciMod :: envMod1.consts⟩ := by
          cases isThm with
          | true =>
            exact ⟨tyA.toExpr, valA.toExpr, hcvJ,
              ⟨stype, u, infer_of_thmSub hsub1 hInfT, red_of_thmSub hsub1 hSortT, hthmZ rfl⟩,
              hvfJ, by simp [ciMod, rulesJ_thmValue]⟩
          | false => exact ⟨tyA.toExpr, valA.toExpr, hcvJ, hvfJ, rfl⟩
        have hm' : EnvModelT V .verified ⟨ciMod :: envMod1.consts⟩ :=
          declStep_preservesT rulesJ_thmValue mp1 hT1 (judgeSound_rulesJ_of mp1)
            (axiomBits_rulesJ envMod1) hE1
            (fun hI => by
              rcases hI with ⟨p₀, hdp, hN⟩ | hM
              · exact nativeStep_rulesJ mp1 hT1 hE1 hdp hN
              · exact modeledStep_rulesJ mp1 hE1 hM)
            hrunM
        have hrc' : RecCtorsResolved ⟨ciCtx :: envCtx1.consts⟩ :=
          hrc1.cons_nonRec (by cases isThm <;> simp [ciCtx])
        refine ⟨⟨ciCtx :: envCtx1.consts⟩, ⟨ciMod :: envMod1.consts⟩,
          hinv', hbd', Nat.le_trans hlen' (Nat.succ_le_succ hlen1), hag', ?_, hcaps', hrc', hsub', hm',
          hc1'.weaken hextCtx, hlc1, huc1,
          fun i hi => by
            by_cases hlt : i < g1.tasks.size
            · rw [array_getD_push_spec g1.tasks _ default i (by omega), ite_eq_left hlt]
              exact Nat.lt_trans (htlim1 i hlt) (Nat.lt_succ_self _)
            · have heqi : i = g1.tasks.size := by rw [Array.size_push] at hi; omega
              subst heqi
              rw [array_getD_push_spec g1.tasks _ default _ (Nat.lt_succ_self _), ite_eq_right (Nat.lt_irrefl _)]
              exact Nat.lt_succ_self _,
          fun b c hb hcp => (hcp_le b c (Nat.le_of_lt_succ hb) hcp).weaken hextCtx⟩
        rw [htrie1]; dsimp only at htyRawE
        cases isThm <;> simp only [ciCtx, ↓reduceIte, Bool.false_eq_true] <;> rw [htyRawE] <;> rfl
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
  exact ⟨envCtx, envMod, hfind_eq, hag, hcaps, htrie, hsub, hm⟩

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
