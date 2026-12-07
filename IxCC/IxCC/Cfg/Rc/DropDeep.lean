import IxCC.Own.Plain.Owned
import IxCC.Src.Proof.NatMap

/-! # Static-Free Site Classification under Deep Uniqueness (`IxCC.Cfg.Rc.DropDeep`)

Walks checked deep-uniqueness ownership bodies (`Own.Plain.checkDeepCode`) in lockstep with
`Own.Plain.DeepCtx` to classify every release and reset site for count-free static lowering:

* `.act (.dec x)` with `Γ.isDun x = true` → `.freeDeep` (lowered to `Rt.Rc.Gen.freeDeep`,
  which never reads, tests, or modifies any live cell's refcount word);
* `.dropSlot s` → `.freeLeaf` (a reset slot holds either immediate `.erased` or a `.live 1 .dyn`
  `resetShell` with zero heap-pointer fields, lowered directly to count-free `Rt.Rc.Gen.freeLeaf`);
* `.reset s x ctor fields true` with `Γ.isDun x = true` → `resets[slotBase + s] = true`
  (dead fields are `DeepUniqVal`, lowered to `resetDWrapper` calling `freeDeep` instead of `dec`).

The classification is monotone (any conflicting site downgrades to `.dynamic` / `false`),
structurally recursive (kernel-evaluable style), recomputed deterministically from
`(F, bodies, borrows, uniqs, duns, jUniqsMap, jDunsMap)`, and never read from any certificate. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.DropDeep

open IxCC.Own.Plain (DeepCtx JCtx BorrowSigs UniqSigs DunSigs JUniq JDun checkDeepCode)

/-- Static release lowering classification for a variable or reset-slot register. -/
inductive FreeKind where
  | dynamic
  | freeDeep
  | freeLeaf
  deriving DecidableEq, Repr, Inhabited

/-- Per-function static-free site tables (`decs` for `.dec x` / `.dropSlot s`, `resets` for
`dun`-proved static-unique `.reset` slots). -/
structure FunSites where
  decs : Src.NatMap FreeKind := .leaf
  resets : Src.NatMap Bool := .leaf
  deriving Inhabited

/-- Program-wide map from `FunId` to its `FunSites`. -/
abbrev ProgramSites := Src.NatMap FunSites

def ProgramSites.decKind (S : ProgramSites) (f x : Nat) : FreeKind :=
  ((S.getD f {}).decs.get? x).getD .dynamic

def ProgramSites.isDunReset (S : ProgramSites) (f slotReg : Nat) : Bool :=
  (S.getD f {}).resets.get? slotReg == some true

/-- Monotone meet on `FreeKind`: `.dynamic` is bottom; distinct static kinds meet at `.dynamic`. -/
def mergeKind : Option FreeKind → FreeKind → FreeKind
  | none, k => k
  | some k0, k => if k0 == k then k0 else .dynamic

def recordDec (m : Src.NatMap FreeKind) (x : Nat) (k : FreeKind) : Src.NatMap FreeKind :=
  m.insert x (mergeKind (m.get? x) k)

/-- Monotone meet on `Bool`: `false` is bottom. -/
def recordReset (m : Src.NatMap Bool) (slotReg : Nat) (b : Bool) : Src.NatMap Bool :=
  let v := match m.get? slotReg with
    | none => b
    | some prev => prev && b
  m.insert slotReg v

/-! ## Monotonicity lemmas -/

def DecMonotone (m₁ m₂ : Src.NatMap FreeKind) : Prop :=
  (∀ y, m₁.get? y = some .dynamic → m₂.get? y = some .dynamic) ∧
  (∀ y, m₁.get? y = some .freeDeep → m₂.get? y = some .freeDeep ∨ m₂.get? y = some .dynamic) ∧
  (∀ y, m₁.get? y = some .freeLeaf → m₂.get? y = some .freeLeaf ∨ m₂.get? y = some .dynamic)

def ResetMonotone (m₁ m₂ : Src.NatMap Bool) : Prop :=
  ∀ y, m₁.get? y = some false → m₂.get? y = some false

def SitesMonotone (s₁ s₂ : FunSites) : Prop :=
  DecMonotone s₁.decs s₂.decs ∧ ResetMonotone s₁.resets s₂.resets

theorem SitesMonotone.refl (s : FunSites) : SitesMonotone s s :=
  ⟨⟨fun _ h => h, fun _ h => Or.inl h, fun _ h => Or.inl h⟩, fun _ h => h⟩

theorem SitesMonotone.trans {a b c : FunSites}
    (h1 : SitesMonotone a b) (h2 : SitesMonotone b c) : SitesMonotone a c :=
  ⟨⟨fun y h => h2.1.1 y (h1.1.1 y h),
    fun y h => by
      rcases h1.1.2.1 y h with hd | hdyn
      · exact h2.1.2.1 y hd
      · exact Or.inr (h2.1.1 y hdyn),
    fun y h => by
      rcases h1.1.2.2 y h with hl | hdyn
      · exact h2.1.2.2 y hl
      · exact Or.inr (h2.1.1 y hdyn)⟩,
   fun y h => h2.2 y (h1.2 y h)⟩

theorem recordDec_monotone (m : Src.NatMap FreeKind) (x : Nat) (k : FreeKind) :
    DecMonotone m (recordDec m x k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    by_cases hxy : y = x
    · subst hxy; simp [recordDec, Src.NatMap.get?_insert_self, hy, mergeKind]
    · rw [recordDec, Src.NatMap.get?_insert_ne _ _ hxy]; exact hy
  · intro y hy
    by_cases hxy : y = x
    · subst hxy
      cases k <;> simp [recordDec, Src.NatMap.get?_insert_self, hy, mergeKind]
    · rw [recordDec, Src.NatMap.get?_insert_ne _ _ hxy]; exact Or.inl hy
  · intro y hy
    by_cases hxy : y = x
    · subst hxy
      cases k <;> simp [recordDec, Src.NatMap.get?_insert_self, hy, mergeKind]
    · rw [recordDec, Src.NatMap.get?_insert_ne _ _ hxy]; exact Or.inl hy

theorem recordDec_self_dynamic (m : Src.NatMap FreeKind) (x : Nat) :
    (recordDec m x .dynamic).get? x = some .dynamic := by
  cases hm : m.get? x with
  | none => simp [recordDec, Src.NatMap.get?_insert_self, hm, mergeKind]
  | some k => cases k <;> simp [recordDec, Src.NatMap.get?_insert_self, hm, mergeKind]

theorem recordDec_self_freeDeep (m : Src.NatMap FreeKind) (x : Nat) :
    (recordDec m x .freeDeep).get? x = some .freeDeep ∨
      (recordDec m x .freeDeep).get? x = some .dynamic := by
  cases hm : m.get? x with
  | none => simp [recordDec, Src.NatMap.get?_insert_self, hm, mergeKind]
  | some k => cases k <;> simp [recordDec, Src.NatMap.get?_insert_self, hm, mergeKind]

theorem recordDec_self_freeLeaf (m : Src.NatMap FreeKind) (x : Nat) :
    (recordDec m x .freeLeaf).get? x = some .freeLeaf ∨
      (recordDec m x .freeLeaf).get? x = some .dynamic := by
  cases hm : m.get? x with
  | none => simp [recordDec, Src.NatMap.get?_insert_self, hm, mergeKind]
  | some k => cases k <;> simp [recordDec, Src.NatMap.get?_insert_self, hm, mergeKind]

theorem recordReset_monotone (m : Src.NatMap Bool) (slotReg : Nat) (b : Bool) :
    ResetMonotone m (recordReset m slotReg b) := by
  intro y hy
  by_cases hxy : y = slotReg
  · subst hxy; simp [recordReset, Src.NatMap.get?_insert_self, hy]
  · rw [recordReset, Src.NatMap.get?_insert_ne _ _ hxy]; exact hy

theorem recordReset_self_false (m : Src.NatMap Bool) (slotReg : Nat) :
    (recordReset m slotReg false).get? slotReg = some false := by
  cases hm : m.get? slotReg with
  | none => simp [recordReset, Src.NatMap.get?_insert_self, hm]
  | some prev => cases prev <;> simp [recordReset, Src.NatMap.get?_insert_self, hm]

/-! ## Collector in exact lockstep with `checkDeepCode` -/

mutual
def collectCode (slotBase : Nat) (Γ : DeepCtx) (c : Own.Plain.Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (jUniqs : JUniq) (jDuns : JDun) (acc : FunSites) : FunSites :=
  match c with
  | .act (.inc x n) k =>
    match Γ.inc x n with
    | .ok Γ' => collectCode slotBase Γ' k borrows uniqs duns ctors known jUniqs jDuns acc
    | .error _ => acc
  | .act (.dec x) k =>
    let kind := if Γ.isDun x then FreeKind.freeDeep else FreeKind.dynamic
    let acc1 : FunSites := { acc with decs := recordDec acc.decs x kind }
    match Γ.dec x with
    | .ok Γ' => collectCode slotBase Γ' k borrows uniqs duns ctors known jUniqs jDuns acc1
    | .error _ => acc1
  | .bind x r k =>
    match Γ.bindStepDeep x r borrows uniqs duns ctors false with
    | .ok Γ' => collectCode slotBase Γ' k borrows uniqs duns ctors known jUniqs jDuns acc
    | .error _ => acc
  | .reset s x ctor fields uniq k =>
    let acc1 : FunSites := { acc with resets := recordReset acc.resets (slotBase + s) (uniq && Γ.isDun x) }
    match Γ.reset ctors s x ctor fields uniq known with
    | .ok Γ' => collectCode slotBase Γ' k borrows uniqs duns ctors known jUniqs jDuns acc1
    | .error _ => acc1
  | .reuse x s ctor args uniq k =>
    match Γ.reuse ctors x s ctor args uniq known with
    | .ok Γ' => collectCode slotBase Γ' k borrows uniqs duns ctors known jUniqs jDuns acc
    | .error _ => acc
  | .dropSlot s k =>
    let acc1 : FunSites := { acc with decs := recordDec acc.decs (slotBase + s) .freeLeaf }
    match Γ.dropSlot s with
    | .ok Γ' => collectCode slotBase Γ' k borrows uniqs duns ctors known jUniqs jDuns acc1
    | .error _ => acc1
  | .ensureUnique dst src k =>
    match Γ.ensureUnique dst src with
    | .ok Γ' => collectCode slotBase Γ' k borrows uniqs duns ctors known jUniqs jDuns acc
    | .error _ => acc
  | .jp j ps captured _ body k =>
    let us := jUniqs.getD j []
    let ds := jDuns.getD j []
    let acc1 := collectCode slotBase (Γ.enterWith captured ps us ds) body borrows uniqs duns ctors known jUniqs jDuns acc
    collectCode slotBase Γ k borrows uniqs duns ctors known jUniqs jDuns acc1
  | .case x alts d =>
    let acc1 := collectAlts slotBase Γ x alts borrows uniqs duns ctors known jUniqs jDuns acc
    collectOpt slotBase Γ d borrows uniqs duns ctors known jUniqs jDuns acc1
  | .jmp .. | .ret .. | .tcall .. | .trap => acc

def collectAlts (slotBase : Nat) (Γ : DeepCtx) (x : Fir.Var) (alts : List Own.Plain.Alt)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (jUniqs : JUniq) (jDuns : JDun) (acc : FunSites) : FunSites :=
  match alts with
  | [] => acc
  | .mk key body :: rest =>
    let acc1 := collectCode slotBase (Γ.setCtor x key) body borrows uniqs duns ctors known jUniqs jDuns acc
    collectAlts slotBase Γ x rest borrows uniqs duns ctors known jUniqs jDuns acc1

def collectOpt (slotBase : Nat) (Γ : DeepCtx) (d : Option Own.Plain.Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (jUniqs : JUniq) (jDuns : JDun) (acc : FunSites) : FunSites :=
  match d with
  | none => acc
  | some c => collectCode slotBase Γ c borrows uniqs duns ctors known jUniqs jDuns acc
end

def collectFun (fd : Fir.Fun) (body : Own.Plain.Code)
    (borrows : BorrowSigs := .leaf) (selfBorrows : List Bool := [])
    (uniqs : UniqSigs := .leaf) (selfUniq : List Bool × Bool := ([], false))
    (duns : DunSigs := .leaf) (selfDun : List Bool × Bool := ([], false))
    (ctors : List Lam.CtorInfo := []) (known : Lam.Known := {})
    (jUniqs : JUniq := .leaf) (jDuns : JDun := .leaf) : FunSites :=
  let Γ0 := DeepCtx.entryWith (fd.params.map (·.1)) selfBorrows selfUniq.1 selfDun.1
  collectCode fd.vars Γ0 body borrows uniqs duns ctors known jUniqs jDuns {}

def collectProgram (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (jUniqsMap : Src.NatMap JUniq := .leaf) (jDunsMap : Src.NatMap JDun := .leaf) : ProgramSites :=
  (List.range F.size).foldl (init := .leaf) fun acc f =>
    match F.fun? f, bodies.get? f with
    | some fd, some body =>
      acc.insert f (collectFun fd body borrows (borrows.getD f [])
        uniqs (uniqs.getD f ([], false)) duns (duns.getD f ([], false))
        F.ctors F.known (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf))
    | _, _ => acc

/-! ## Soundness -/

mutual
theorem collectCode_monotone (slotBase : Nat) (Γ : DeepCtx) (c : Own.Plain.Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (jUniqs : JUniq) (jDuns : JDun) (acc : FunSites) :
    SitesMonotone acc (collectCode slotBase Γ c borrows uniqs duns ctors known jUniqs jDuns acc) := by
  match c with
  | .act (.inc x n) k =>
    unfold collectCode
    cases Γ.inc x n with
    | error _ => exact SitesMonotone.refl acc
    | ok Γ' => exact collectCode_monotone slotBase Γ' k borrows uniqs duns ctors known jUniqs jDuns acc
  | .act (.dec x) k =>
    unfold collectCode
    have hm1 : SitesMonotone acc { acc with decs := recordDec acc.decs x (if Γ.isDun x then .freeDeep else .dynamic) } :=
      ⟨recordDec_monotone _ _ _, fun _ h => h⟩
    cases Γ.dec x with
    | error _ => exact hm1
    | ok Γ' =>
      exact hm1.trans (collectCode_monotone slotBase Γ' k borrows uniqs duns ctors known jUniqs jDuns _)
  | .bind x r k =>
    unfold collectCode
    cases Γ.bindStepDeep x r borrows uniqs duns ctors false with
    | error _ => exact SitesMonotone.refl acc
    | ok Γ' => exact collectCode_monotone slotBase Γ' k borrows uniqs duns ctors known jUniqs jDuns acc
  | .reset s x ctor fields uniq k =>
    unfold collectCode
    have hm1 : SitesMonotone acc { acc with resets := recordReset acc.resets (slotBase + s) (uniq && Γ.isDun x) } :=
      ⟨⟨fun _ h => h, fun _ h => Or.inl h, fun _ h => Or.inl h⟩, recordReset_monotone _ _ _⟩
    cases Γ.reset ctors s x ctor fields uniq known with
    | error _ => exact hm1
    | ok Γ' =>
      exact hm1.trans (collectCode_monotone slotBase Γ' k borrows uniqs duns ctors known jUniqs jDuns _)
  | .reuse x s ctor args uniq k =>
    unfold collectCode
    cases Γ.reuse ctors x s ctor args uniq known with
    | error _ => exact SitesMonotone.refl acc
    | ok Γ' => exact collectCode_monotone slotBase Γ' k borrows uniqs duns ctors known jUniqs jDuns acc
  | .dropSlot s k =>
    unfold collectCode
    have hm1 : SitesMonotone acc { acc with decs := recordDec acc.decs (slotBase + s) .freeLeaf } :=
      ⟨recordDec_monotone _ _ _, fun _ h => h⟩
    cases Γ.dropSlot s with
    | error _ => exact hm1
    | ok Γ' =>
      exact hm1.trans (collectCode_monotone slotBase Γ' k borrows uniqs duns ctors known jUniqs jDuns _)
  | .ensureUnique dst src k =>
    unfold collectCode
    cases Γ.ensureUnique dst src with
    | error _ => exact SitesMonotone.refl acc
    | ok Γ' => exact collectCode_monotone slotBase Γ' k borrows uniqs duns ctors known jUniqs jDuns acc
  | .jp j ps captured _ body k =>
    unfold collectCode
    have h1 := collectCode_monotone slotBase (Γ.enterWith captured ps (jUniqs.getD j []) (jDuns.getD j []))
      body borrows uniqs duns ctors known jUniqs jDuns acc
    exact h1.trans (collectCode_monotone slotBase Γ k borrows uniqs duns ctors known jUniqs jDuns _)
  | .case x alts d =>
    unfold collectCode
    have h1 := collectAlts_monotone slotBase Γ x alts borrows uniqs duns ctors known jUniqs jDuns acc
    exact h1.trans (collectOpt_monotone slotBase Γ d borrows uniqs duns ctors known jUniqs jDuns _)
  | .jmp .. | .ret .. | .tcall .. | .trap => exact SitesMonotone.refl acc

theorem collectAlts_monotone (slotBase : Nat) (Γ : DeepCtx) (x : Fir.Var) (alts : List Own.Plain.Alt)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (jUniqs : JUniq) (jDuns : JDun) (acc : FunSites) :
    SitesMonotone acc (collectAlts slotBase Γ x alts borrows uniqs duns ctors known jUniqs jDuns acc) := by
  match alts with
  | [] => exact SitesMonotone.refl acc
  | .mk key body :: rest =>
    unfold collectAlts
    have h1 := collectCode_monotone slotBase (Γ.setCtor x key) body borrows uniqs duns ctors known jUniqs jDuns acc
    exact h1.trans (collectAlts_monotone slotBase Γ x rest borrows uniqs duns ctors known jUniqs jDuns _)

theorem collectOpt_monotone (slotBase : Nat) (Γ : DeepCtx) (d : Option Own.Plain.Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (jUniqs : JUniq) (jDuns : JDun) (acc : FunSites) :
    SitesMonotone acc (collectOpt slotBase Γ d borrows uniqs duns ctors known jUniqs jDuns acc) := by
  match d with
  | none => exact SitesMonotone.refl acc
  | some c => exact collectCode_monotone slotBase Γ c borrows uniqs duns ctors known jUniqs jDuns acc
end

mutual
/-- Simulation invariant carried alongside `checkDeepCode`: every `.dec x` classified `.freeDeep`
has `Γ.isDun x = true` and is never `.freeLeaf`; every `.dropSlot s` is never `.freeDeep`;
every `.reset s x ...` classified `resets[slotBase + s] = true` has `uniq = true ∧ Γ.isDun x = true`. -/
def DeepSitesOk (slotBase : Nat) (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known) (jUniqs : JUniq) (jDuns : JDun)
    (sf : FunSites) (Γ : DeepCtx) : Own.Plain.Code → Prop
  | .act (.inc x n) k =>
    ∀ Γ', Γ.inc x n = .ok Γ' → DeepSitesOk slotBase borrows uniqs duns ctors known jUniqs jDuns sf Γ' k
  | .act (.dec x) k =>
    (sf.decs.get? x = some .freeDeep → Γ.isDun x = true) ∧
    sf.decs.get? x ≠ some .freeLeaf ∧
    (∀ Γ', Γ.dec x = .ok Γ' → DeepSitesOk slotBase borrows uniqs duns ctors known jUniqs jDuns sf Γ' k)
  | .bind x r k =>
    ∀ Γ', Γ.bindStepDeep x r borrows uniqs duns ctors false = .ok Γ' →
      DeepSitesOk slotBase borrows uniqs duns ctors known jUniqs jDuns sf Γ' k
  | .reset s x ctor fields uniq k =>
    (sf.resets.get? (slotBase + s) = some true → uniq = true ∧ Γ.isDun x = true) ∧
    (∀ Γ', Γ.reset ctors s x ctor fields uniq known = .ok Γ' →
      DeepSitesOk slotBase borrows uniqs duns ctors known jUniqs jDuns sf Γ' k)
  | .reuse x s ctor args uniq k =>
    ∀ Γ', Γ.reuse ctors x s ctor args uniq known = .ok Γ' →
      DeepSitesOk slotBase borrows uniqs duns ctors known jUniqs jDuns sf Γ' k
  | .dropSlot s k =>
    sf.decs.get? (slotBase + s) ≠ some .freeDeep ∧
    (∀ Γ', Γ.dropSlot s = .ok Γ' → DeepSitesOk slotBase borrows uniqs duns ctors known jUniqs jDuns sf Γ' k)
  | .ensureUnique dst src k =>
    ∀ Γ', Γ.ensureUnique dst src = .ok Γ' →
      DeepSitesOk slotBase borrows uniqs duns ctors known jUniqs jDuns sf Γ' k
  | .jp j ps captured _ body k =>
    DeepSitesOk slotBase borrows uniqs duns ctors known jUniqs jDuns sf
      (Γ.enterWith captured ps (jUniqs.getD j []) (jDuns.getD j [])) body ∧
    DeepSitesOk slotBase borrows uniqs duns ctors known jUniqs jDuns sf Γ k
  | .case x alts d =>
    DeepSitesOkAlts slotBase borrows uniqs duns ctors known jUniqs jDuns sf Γ x alts ∧
    DeepSitesOkOpt slotBase borrows uniqs duns ctors known jUniqs jDuns sf Γ d
  | .jmp .. | .ret .. | .tcall .. | .trap => True

def DeepSitesOkAlts (slotBase : Nat) (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known) (jUniqs : JUniq) (jDuns : JDun)
    (sf : FunSites) (Γ : DeepCtx) (x : Fir.Var) : List Own.Plain.Alt → Prop
  | [] => True
  | .mk key body :: rest =>
    DeepSitesOk slotBase borrows uniqs duns ctors known jUniqs jDuns sf (Γ.setCtor x key) body ∧
    DeepSitesOkAlts slotBase borrows uniqs duns ctors known jUniqs jDuns sf Γ x rest

def DeepSitesOkOpt (slotBase : Nat) (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known) (jUniqs : JUniq) (jDuns : JDun)
    (sf : FunSites) (Γ : DeepCtx) : Option Own.Plain.Code → Prop
  | none => True
  | some c => DeepSitesOk slotBase borrows uniqs duns ctors known jUniqs jDuns sf Γ c
end

mutual
theorem collectCode_sound (slotBase : Nat) (Γ : DeepCtx) (c : Own.Plain.Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (jUniqs : JUniq) (jDuns : JDun) (acc sfFinal : FunSites)
    (hExt : SitesMonotone (collectCode slotBase Γ c borrows uniqs duns ctors known jUniqs jDuns acc) sfFinal) :
    DeepSitesOk slotBase borrows uniqs duns ctors known jUniqs jDuns sfFinal Γ c := by
  match c with
  | .act (.inc x n) k =>
    intro Γ' hstep
    unfold collectCode at hExt
    rw [hstep] at hExt
    exact collectCode_sound slotBase Γ' k borrows uniqs duns ctors known jUniqs jDuns acc sfFinal hExt
  | .act (.dec x) k =>
    unfold collectCode at hExt
    let kind := if Γ.isDun x then FreeKind.freeDeep else FreeKind.dynamic
    let acc1 : FunSites := { acc with decs := recordDec acc.decs x kind }
    have hmon1 : SitesMonotone acc1 sfFinal := by
      cases hstep : Γ.dec x with
      | error _ => simpa [hstep, acc1, kind] using hExt
      | ok Γ' =>
        rw [hstep] at hExt
        exact (collectCode_monotone slotBase Γ' k borrows uniqs duns ctors known jUniqs jDuns acc1).trans hExt
    refine ⟨?_, ?_, ?_⟩
    · intro hfd
      cases hd : Γ.isDun x with
      | true => rfl
      | false =>
        exfalso
        have hdyn1 : acc1.decs.get? x = some .dynamic := by
          simp only [acc1, kind, hd, Bool.false_eq_true, ↓reduceIte]
          exact recordDec_self_dynamic acc.decs x
        have hdynF := hmon1.1.1 x hdyn1
        rw [hfd] at hdynF; cases hdynF
    · intro hfl
      cases hd : Γ.isDun x with
      | false =>
        have hdyn1 : acc1.decs.get? x = some .dynamic := by
          simp only [acc1, kind, hd, Bool.false_eq_true, ↓reduceIte]
          exact recordDec_self_dynamic acc.decs x
        have hdynF := hmon1.1.1 x hdyn1
        rw [hfl] at hdynF; cases hdynF
      | true =>
        have hfd1 : acc1.decs.get? x = some .freeDeep ∨ acc1.decs.get? x = some .dynamic := by
          simp only [acc1, kind, hd, ↓reduceIte]
          exact recordDec_self_freeDeep acc.decs x
        rcases hfd1 with h1 | h1
        · rcases hmon1.1.2.1 x h1 with h2 | h2 <;> (rw [hfl] at h2; cases h2)
        · have h2 := hmon1.1.1 x h1; rw [hfl] at h2; cases h2
    · intro Γ' hstep
      rw [hstep] at hExt
      exact collectCode_sound slotBase Γ' k borrows uniqs duns ctors known jUniqs jDuns acc1 sfFinal hExt
  | .bind x r k =>
    intro Γ' hstep
    unfold collectCode at hExt
    rw [hstep] at hExt
    exact collectCode_sound slotBase Γ' k borrows uniqs duns ctors known jUniqs jDuns acc sfFinal hExt
  | .reset s x ctor fields uniq k =>
    unfold collectCode at hExt
    let acc1 : FunSites := { acc with resets := recordReset acc.resets (slotBase + s) (uniq && Γ.isDun x) }
    have hmon1 : SitesMonotone acc1 sfFinal := by
      cases hstep : Γ.reset ctors s x ctor fields uniq known with
      | error _ => simpa [hstep, acc1] using hExt
      | ok Γ' =>
        rw [hstep] at hExt
        exact (collectCode_monotone slotBase Γ' k borrows uniqs duns ctors known jUniqs jDuns acc1).trans hExt
    refine ⟨?_, ?_⟩
    · intro htrue
      cases hb : (uniq && Γ.isDun x) with
      | true => exact Bool.and_eq_true_iff.mp hb
      | false =>
        exfalso
        have hf1 : acc1.resets.get? (slotBase + s) = some false := by
          simp only [acc1, hb]; exact recordReset_self_false acc.resets (slotBase + s)
        have hfF := hmon1.2 (slotBase + s) hf1
        rw [htrue] at hfF; cases hfF
    · intro Γ' hstep
      rw [hstep] at hExt
      exact collectCode_sound slotBase Γ' k borrows uniqs duns ctors known jUniqs jDuns acc1 sfFinal hExt
  | .reuse x s ctor args uniq k =>
    intro Γ' hstep
    unfold collectCode at hExt
    rw [hstep] at hExt
    exact collectCode_sound slotBase Γ' k borrows uniqs duns ctors known jUniqs jDuns acc sfFinal hExt
  | .dropSlot s k =>
    unfold collectCode at hExt
    let acc1 : FunSites := { acc with decs := recordDec acc.decs (slotBase + s) .freeLeaf }
    have hmon1 : SitesMonotone acc1 sfFinal := by
      cases hstep : Γ.dropSlot s with
      | error _ => simpa [hstep, acc1] using hExt
      | ok Γ' =>
        rw [hstep] at hExt
        exact (collectCode_monotone slotBase Γ' k borrows uniqs duns ctors known jUniqs jDuns acc1).trans hExt
    refine ⟨?_, ?_⟩
    · intro hfd
      rcases recordDec_self_freeLeaf acc.decs (slotBase + s) with h1 | h1
      · rcases hmon1.1.2.2 (slotBase + s) h1 with h2 | h2 <;> (rw [hfd] at h2; cases h2)
      · have h2 := hmon1.1.1 (slotBase + s) h1; rw [hfd] at h2; cases h2
    · intro Γ' hstep
      rw [hstep] at hExt
      exact collectCode_sound slotBase Γ' k borrows uniqs duns ctors known jUniqs jDuns acc1 sfFinal hExt
  | .ensureUnique dst src k =>
    intro Γ' hstep
    unfold collectCode at hExt
    rw [hstep] at hExt
    exact collectCode_sound slotBase Γ' k borrows uniqs duns ctors known jUniqs jDuns acc sfFinal hExt
  | .jp j ps captured _ body k =>
    unfold collectCode at hExt
    let acc1 := collectCode slotBase (Γ.enterWith captured ps (jUniqs.getD j []) (jDuns.getD j []))
      body borrows uniqs duns ctors known jUniqs jDuns acc
    refine ⟨?_, ?_⟩
    · exact collectCode_sound slotBase (Γ.enterWith captured ps (jUniqs.getD j []) (jDuns.getD j []))
        body borrows uniqs duns ctors known jUniqs jDuns acc sfFinal
        ((collectCode_monotone slotBase Γ k borrows uniqs duns ctors known jUniqs jDuns acc1).trans hExt)
    · exact collectCode_sound slotBase Γ k borrows uniqs duns ctors known jUniqs jDuns acc1 sfFinal hExt
  | .case x alts d =>
    unfold collectCode at hExt
    let acc1 := collectAlts slotBase Γ x alts borrows uniqs duns ctors known jUniqs jDuns acc
    refine ⟨?_, ?_⟩
    · exact collectAlts_sound slotBase Γ x alts borrows uniqs duns ctors known jUniqs jDuns acc sfFinal
        ((collectOpt_monotone slotBase Γ d borrows uniqs duns ctors known jUniqs jDuns acc1).trans hExt)
    · exact collectOpt_sound slotBase Γ d borrows uniqs duns ctors known jUniqs jDuns acc1 sfFinal hExt
  | .jmp .. | .ret .. | .tcall .. | .trap => trivial

theorem collectAlts_sound (slotBase : Nat) (Γ : DeepCtx) (x : Fir.Var) (alts : List Own.Plain.Alt)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (jUniqs : JUniq) (jDuns : JDun) (acc sfFinal : FunSites)
    (hExt : SitesMonotone (collectAlts slotBase Γ x alts borrows uniqs duns ctors known jUniqs jDuns acc) sfFinal) :
    DeepSitesOkAlts slotBase borrows uniqs duns ctors known jUniqs jDuns sfFinal Γ x alts := by
  match alts with
  | [] => trivial
  | .mk key body :: rest =>
    unfold collectAlts at hExt
    let acc1 := collectCode slotBase (Γ.setCtor x key) body borrows uniqs duns ctors known jUniqs jDuns acc
    refine ⟨?_, ?_⟩
    · exact collectCode_sound slotBase (Γ.setCtor x key) body borrows uniqs duns ctors known jUniqs jDuns acc sfFinal
        ((collectAlts_monotone slotBase Γ x rest borrows uniqs duns ctors known jUniqs jDuns acc1).trans hExt)
    · exact collectAlts_sound slotBase Γ x rest borrows uniqs duns ctors known jUniqs jDuns acc1 sfFinal hExt

theorem collectOpt_sound (slotBase : Nat) (Γ : DeepCtx) (d : Option Own.Plain.Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (jUniqs : JUniq) (jDuns : JDun) (acc sfFinal : FunSites)
    (hExt : SitesMonotone (collectOpt slotBase Γ d borrows uniqs duns ctors known jUniqs jDuns acc) sfFinal) :
    DeepSitesOkOpt slotBase borrows uniqs duns ctors known jUniqs jDuns sfFinal Γ d := by
  match d with
  | none => trivial
  | some c => exact collectCode_sound slotBase Γ c borrows uniqs duns ctors known jUniqs jDuns acc sfFinal hExt
end

theorem collectFun_sound (fd : Fir.Fun) (body : Own.Plain.Code)
    (borrows : BorrowSigs := .leaf) (selfBorrows : List Bool := [])
    (uniqs : UniqSigs := .leaf) (selfUniq : List Bool × Bool := ([], false))
    (duns : DunSigs := .leaf) (selfDun : List Bool × Bool := ([], false))
    (ctors : List Lam.CtorInfo := []) (known : Lam.Known := {})
    (jUniqs : JUniq := .leaf) (jDuns : JDun := .leaf) :
    DeepSitesOk fd.vars borrows uniqs duns ctors known jUniqs jDuns
      (collectFun fd body borrows selfBorrows uniqs selfUniq duns selfDun ctors known jUniqs jDuns)
      (DeepCtx.entryWith (fd.params.map (·.1)) selfBorrows selfUniq.1 selfDun.1) body :=
  collectCode_sound fd.vars _ body borrows uniqs duns ctors known jUniqs jDuns {} _
    (SitesMonotone.refl _)

private theorem foldl_collectProgram_get?_not_mem (F : Fir.Program)
    (bodies : Src.NatMap Own.Plain.Code) (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (jUniqsMap : Src.NatMap JUniq) (jDunsMap : Src.NatMap JDun)
    (fs : List Nat) (acc : ProgramSites) {f : Nat} (hnot : f ∉ fs) :
    (fs.foldl (init := acc) fun m g =>
      match F.fun? g, bodies.get? g with
      | some fd, some body =>
        m.insert g (collectFun fd body borrows (borrows.getD g [])
          uniqs (uniqs.getD g ([], false)) duns (duns.getD g ([], false))
          F.ctors F.known (jUniqsMap.getD g .leaf) (jDunsMap.getD g .leaf))
      | _, _ => m).get? f = acc.get? f := by
  induction fs generalizing acc with
  | nil => rfl
  | cons g rest ih =>
    have hne : f ≠ g := fun he => hnot (by simp [he])
    have hnot' : f ∉ rest := fun hm => hnot (List.mem_cons_of_mem g hm)
    simp only [List.foldl_cons]
    rw [ih _ hnot']
    cases F.fun? g <;> cases bodies.get? g <;> try rfl
    exact Src.NatMap.get?_insert_ne _ _ hne

private theorem foldl_collectProgram_get? (F : Fir.Program)
    (bodies : Src.NatMap Own.Plain.Code) (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (jUniqsMap : Src.NatMap JUniq) (jDunsMap : Src.NatMap JDun)
    (fs : List Nat) (hnodup : fs.Nodup) (acc : ProgramSites)
    {f : Nat} {fd : Fir.Fun} {body : Own.Plain.Code}
    (hmem : f ∈ fs) (hfd : F.fun? f = some fd) (hbody : bodies.get? f = some body) :
    (fs.foldl (init := acc) fun m g =>
      match F.fun? g, bodies.get? g with
      | some fd', some body' =>
        m.insert g (collectFun fd' body' borrows (borrows.getD g [])
          uniqs (uniqs.getD g ([], false)) duns (duns.getD g ([], false))
          F.ctors F.known (jUniqsMap.getD g .leaf) (jDunsMap.getD g .leaf))
      | _, _ => m).get? f =
      some (collectFun fd body borrows (borrows.getD f [])
        uniqs (uniqs.getD f ([], false)) duns (duns.getD f ([], false))
        F.ctors F.known (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf)) := by
  induction fs generalizing acc with
  | nil => cases hmem
  | cons g rest ih =>
    obtain ⟨hgNot, hrestNd⟩ := List.nodup_cons.mp hnodup
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [foldl_collectProgram_get?_not_mem F bodies borrows uniqs duns jUniqsMap jDunsMap rest _ hgNot]
      simp only [hfd, hbody, Src.NatMap.get?_insert_self]
    · exact ih hrestNd _ hmem'

theorem collectProgram_sound (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (jUniqsMap : Src.NatMap JUniq := .leaf) (jDunsMap : Src.NatMap JDun := .leaf)
    {f : Nat} {fd : Fir.Fun} {body : Own.Plain.Code}
    (hf : f < F.size) (hfd : F.fun? f = some fd) (hbody : bodies.get? f = some body) :
    DeepSitesOk fd.vars borrows uniqs duns F.ctors F.known
      (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf)
      ((collectProgram F bodies borrows uniqs duns jUniqsMap jDunsMap).getD f {})
      (DeepCtx.entryWith (fd.params.map (·.1)) (borrows.getD f [])
        (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1) body := by
  have hget := foldl_collectProgram_get? F bodies borrows uniqs duns jUniqsMap jDunsMap
    (List.range F.size) List.nodup_range .leaf (List.mem_range.mpr hf) hfd hbody
  have hget' : (collectProgram F bodies borrows uniqs duns jUniqsMap jDunsMap).get? f = some _ := hget
  simp only [Src.NatMap.getD, hget', Option.getD_some]
  exact collectFun_sound fd body borrows (borrows.getD f []) uniqs (uniqs.getD f ([], false))
    duns (duns.getD f ([], false)) F.ctors F.known (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf)

theorem decKind_eq_freeDeep {S : ProgramSites} {f x : Nat}
    (h : S.decKind f x = .freeDeep) : (S.getD f {}).decs.get? x = some .freeDeep := by
  unfold ProgramSites.decKind at h
  cases hg : (S.getD f {}).decs.get? x with
  | none => simp [hg] at h
  | some k => cases k <;> simp [hg] at h ⊢

theorem decKind_eq_freeLeaf {S : ProgramSites} {f x : Nat}
    (h : S.decKind f x = .freeLeaf) : (S.getD f {}).decs.get? x = some .freeLeaf := by
  unfold ProgramSites.decKind at h
  cases hg : (S.getD f {}).decs.get? x with
  | none => simp [hg] at h
  | some k => cases k <;> simp [hg] at h ⊢

theorem isDunReset_eq_true {S : ProgramSites} {f slotReg : Nat}
    (h : S.isDunReset f slotReg = true) : (S.getD f {}).resets.get? slotReg = some true := by
  unfold ProgramSites.isDunReset at h
  cases hg : (S.getD f {}).resets.get? slotReg with
  | none => simp [hg] at h
  | some b => cases b <;> simp [hg] at h ⊢

/-! ## Deep-uniqueness array-`set` uniqueness site collector (`collectSetProgram`) -/

/-- Per-function map `x ↦ true` iff every `x := Array.set args` binding in the function writes
through a variable `arr` proven unique (`Γ.ctx.isUniq arr = true`) in `DeepCtx`. -/
abbrev SetUniqMap := Src.NatMap Bool

/-- Program-wide map from `FunId` to its `SetUniqMap`. -/
abbrev ProgramSetUniqs := Src.NatMap SetUniqMap

def ProgramSetUniqs.isUniqSet (S : ProgramSetUniqs) (f x : Nat) : Bool :=
  (S.getD f .leaf).get? x == some true

theorem isUniqSet_eq_true {S : ProgramSetUniqs} {f x : Nat}
    (h : S.isUniqSet f x = true) : (S.getD f .leaf).get? x = some true := by
  unfold ProgramSetUniqs.isUniqSet at h
  cases hg : (S.getD f .leaf).get? x with
  | none => simp [hg] at h
  | some b => cases b <;> simp [hg] at h ⊢

def recordSetSite (Γ : DeepCtx) (x : Fir.Var) (r : Fir.Rhs) (acc : SetUniqMap) : SetUniqMap :=
  match r with
  | .prim (.arr .set) (.var arr :: _) => recordReset acc x (Γ.ctx.isUniq arr)
  | .prim (.arr .set) _ => recordReset acc x false
  | _ => acc

theorem recordSetSite_monotone (Γ : DeepCtx) (x : Fir.Var) (r : Fir.Rhs) (acc : SetUniqMap) :
    ResetMonotone acc (recordSetSite Γ x r acc) := by
  unfold recordSetSite
  cases r with
  | prim op args =>
    cases op with
    | arr aop =>
      cases aop with
      | set =>
        cases args with
        | nil => exact recordReset_monotone acc x false
        | cons a rest =>
          cases a with
          | var arr => exact recordReset_monotone acc x (Γ.ctx.isUniq arr)
          | lit _ | erased => exact recordReset_monotone acc x false
      | _ => exact fun _ h => h
    | _ => exact fun _ h => h
  | _ => exact fun _ h => h

mutual
def collectSetCode (Γ : DeepCtx) (c : Own.Plain.Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (jUniqs : JUniq) (jDuns : JDun) (acc : SetUniqMap) : SetUniqMap :=
  match c with
  | .act (.inc x n) k =>
    match Γ.inc x n with
    | .ok Γ' => collectSetCode Γ' k borrows uniqs duns ctors known jUniqs jDuns acc
    | .error _ => acc
  | .act (.dec x) k =>
    match Γ.dec x with
    | .ok Γ' => collectSetCode Γ' k borrows uniqs duns ctors known jUniqs jDuns acc
    | .error _ => acc
  | .bind x r k =>
    let acc1 := recordSetSite Γ x r acc
    match Γ.bindStepDeep x r borrows uniqs duns ctors false with
    | .ok Γ' => collectSetCode Γ' k borrows uniqs duns ctors known jUniqs jDuns acc1
    | .error _ => acc1
  | .reset s x ctor fields uniq k =>
    match Γ.reset ctors s x ctor fields uniq known with
    | .ok Γ' => collectSetCode Γ' k borrows uniqs duns ctors known jUniqs jDuns acc
    | .error _ => acc
  | .reuse x s ctor args uniq k =>
    match Γ.reuse ctors x s ctor args uniq known with
    | .ok Γ' => collectSetCode Γ' k borrows uniqs duns ctors known jUniqs jDuns acc
    | .error _ => acc
  | .dropSlot s k =>
    match Γ.dropSlot s with
    | .ok Γ' => collectSetCode Γ' k borrows uniqs duns ctors known jUniqs jDuns acc
    | .error _ => acc
  | .ensureUnique dst src k =>
    match Γ.ensureUnique dst src with
    | .ok Γ' => collectSetCode Γ' k borrows uniqs duns ctors known jUniqs jDuns acc
    | .error _ => acc
  | .jp j ps captured _ body k =>
    let us := jUniqs.getD j []
    let ds := jDuns.getD j []
    let acc1 := collectSetCode (Γ.enterWith captured ps us ds) body borrows uniqs duns ctors known jUniqs jDuns acc
    collectSetCode Γ k borrows uniqs duns ctors known jUniqs jDuns acc1
  | .case x alts d =>
    let acc1 := collectSetAlts Γ x alts borrows uniqs duns ctors known jUniqs jDuns acc
    collectSetOpt Γ d borrows uniqs duns ctors known jUniqs jDuns acc1
  | .jmp .. | .ret .. | .tcall .. | .trap => acc

def collectSetAlts (Γ : DeepCtx) (x : Fir.Var) (alts : List Own.Plain.Alt)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (jUniqs : JUniq) (jDuns : JDun) (acc : SetUniqMap) : SetUniqMap :=
  match alts with
  | [] => acc
  | .mk key body :: rest =>
    let acc1 := collectSetCode (Γ.setCtor x key) body borrows uniqs duns ctors known jUniqs jDuns acc
    collectSetAlts Γ x rest borrows uniqs duns ctors known jUniqs jDuns acc1

def collectSetOpt (Γ : DeepCtx) (d : Option Own.Plain.Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (jUniqs : JUniq) (jDuns : JDun) (acc : SetUniqMap) : SetUniqMap :=
  match d with
  | none => acc
  | some c => collectSetCode Γ c borrows uniqs duns ctors known jUniqs jDuns acc
end

def collectSetFun (fd : Fir.Fun) (body : Own.Plain.Code)
    (borrows : BorrowSigs := .leaf) (selfBorrows : List Bool := [])
    (uniqs : UniqSigs := .leaf) (selfUniq : List Bool × Bool := ([], false))
    (duns : DunSigs := .leaf) (selfDun : List Bool × Bool := ([], false))
    (ctors : List Lam.CtorInfo := []) (known : Lam.Known := {})
    (jUniqs : JUniq := .leaf) (jDuns : JDun := .leaf) : SetUniqMap :=
  let Γ0 := DeepCtx.entryWith (fd.params.map (·.1)) selfBorrows selfUniq.1 selfDun.1
  collectSetCode Γ0 body borrows uniqs duns ctors known jUniqs jDuns .leaf

def collectSetProgram (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (jUniqsMap : Src.NatMap JUniq := .leaf) (jDunsMap : Src.NatMap JDun := .leaf) : ProgramSetUniqs :=
  (List.range F.size).foldl (init := .leaf) fun acc f =>
    match F.fun? f, bodies.get? f with
    | some fd, some body =>
      acc.insert f (collectSetFun fd body borrows (borrows.getD f [])
        uniqs (uniqs.getD f ([], false)) duns (duns.getD f ([], false))
        F.ctors F.known (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf))
    | _, _ => acc

mutual
theorem collectSetCode_monotone (Γ : DeepCtx) (c : Own.Plain.Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (jUniqs : JUniq) (jDuns : JDun) (acc : SetUniqMap) :
    ResetMonotone acc (collectSetCode Γ c borrows uniqs duns ctors known jUniqs jDuns acc) := by
  match c with
  | .act (.inc x n) k =>
    unfold collectSetCode
    cases Γ.inc x n with
    | error _ => exact fun _ h => h
    | ok Γ' => exact collectSetCode_monotone Γ' k borrows uniqs duns ctors known jUniqs jDuns acc
  | .act (.dec x) k =>
    unfold collectSetCode
    cases Γ.dec x with
    | error _ => exact fun _ h => h
    | ok Γ' => exact collectSetCode_monotone Γ' k borrows uniqs duns ctors known jUniqs jDuns acc
  | .bind x r k =>
    unfold collectSetCode
    have hm1 := recordSetSite_monotone Γ x r acc
    cases Γ.bindStepDeep x r borrows uniqs duns ctors false with
    | error _ => exact hm1
    | ok Γ' =>
      intro y hy
      exact collectSetCode_monotone Γ' k borrows uniqs duns ctors known jUniqs jDuns _ y (hm1 y hy)
  | .reset s x ctor fields uniq k =>
    unfold collectSetCode
    cases Γ.reset ctors s x ctor fields uniq known with
    | error _ => exact fun _ h => h
    | ok Γ' => exact collectSetCode_monotone Γ' k borrows uniqs duns ctors known jUniqs jDuns acc
  | .reuse x s ctor args uniq k =>
    unfold collectSetCode
    cases Γ.reuse ctors x s ctor args uniq known with
    | error _ => exact fun _ h => h
    | ok Γ' => exact collectSetCode_monotone Γ' k borrows uniqs duns ctors known jUniqs jDuns acc
  | .dropSlot s k =>
    unfold collectSetCode
    cases Γ.dropSlot s with
    | error _ => exact fun _ h => h
    | ok Γ' => exact collectSetCode_monotone Γ' k borrows uniqs duns ctors known jUniqs jDuns acc
  | .ensureUnique dst src k =>
    unfold collectSetCode
    cases Γ.ensureUnique dst src with
    | error _ => exact fun _ h => h
    | ok Γ' => exact collectSetCode_monotone Γ' k borrows uniqs duns ctors known jUniqs jDuns acc
  | .jp j ps captured _ body k =>
    unfold collectSetCode
    have h1 := collectSetCode_monotone (Γ.enterWith captured ps (jUniqs.getD j []) (jDuns.getD j []))
      body borrows uniqs duns ctors known jUniqs jDuns acc
    intro y hy
    exact collectSetCode_monotone Γ k borrows uniqs duns ctors known jUniqs jDuns _ y (h1 y hy)
  | .case x alts d =>
    unfold collectSetCode
    have h1 := collectSetAlts_monotone Γ x alts borrows uniqs duns ctors known jUniqs jDuns acc
    intro y hy
    exact collectSetOpt_monotone Γ d borrows uniqs duns ctors known jUniqs jDuns _ y (h1 y hy)
  | .jmp .. | .ret .. | .tcall .. | .trap => exact fun _ h => h

theorem collectSetAlts_monotone (Γ : DeepCtx) (x : Fir.Var) (alts : List Own.Plain.Alt)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (jUniqs : JUniq) (jDuns : JDun) (acc : SetUniqMap) :
    ResetMonotone acc (collectSetAlts Γ x alts borrows uniqs duns ctors known jUniqs jDuns acc) := by
  match alts with
  | [] => exact fun _ h => h
  | .mk key body :: rest =>
    unfold collectSetAlts
    have h1 := collectSetCode_monotone (Γ.setCtor x key) body borrows uniqs duns ctors known jUniqs jDuns acc
    intro y hy
    exact collectSetAlts_monotone Γ x rest borrows uniqs duns ctors known jUniqs jDuns _ y (h1 y hy)

theorem collectSetOpt_monotone (Γ : DeepCtx) (d : Option Own.Plain.Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (jUniqs : JUniq) (jDuns : JDun) (acc : SetUniqMap) :
    ResetMonotone acc (collectSetOpt Γ d borrows uniqs duns ctors known jUniqs jDuns acc) := by
  match d with
  | none => exact fun _ h => h
  | some c => exact collectSetCode_monotone Γ c borrows uniqs duns ctors known jUniqs jDuns acc
end

mutual
def DeepSetUniqOk (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known) (jUniqs : JUniq) (jDuns : JDun)
    (sm : SetUniqMap) (Γ : DeepCtx) : Own.Plain.Code → Prop
  | .act (.inc x n) k =>
    ∀ Γ', Γ.inc x n = .ok Γ' → DeepSetUniqOk borrows uniqs duns ctors known jUniqs jDuns sm Γ' k
  | .act (.dec x) k =>
    ∀ Γ', Γ.dec x = .ok Γ' → DeepSetUniqOk borrows uniqs duns ctors known jUniqs jDuns sm Γ' k
  | .bind x r k =>
    (∀ args, r = .prim (.arr .set) args → sm.get? x = some true →
      ∃ arr rest, args = .var arr :: rest ∧ Γ.ctx.isUniq arr = true) ∧
    (∀ Γ', Γ.bindStepDeep x r borrows uniqs duns ctors false = .ok Γ' →
      DeepSetUniqOk borrows uniqs duns ctors known jUniqs jDuns sm Γ' k)
  | .reset s x ctor fields uniq k =>
    ∀ Γ', Γ.reset ctors s x ctor fields uniq known = .ok Γ' →
      DeepSetUniqOk borrows uniqs duns ctors known jUniqs jDuns sm Γ' k
  | .reuse x s ctor args uniq k =>
    ∀ Γ', Γ.reuse ctors x s ctor args uniq known = .ok Γ' →
      DeepSetUniqOk borrows uniqs duns ctors known jUniqs jDuns sm Γ' k
  | .dropSlot s k =>
    ∀ Γ', Γ.dropSlot s = .ok Γ' → DeepSetUniqOk borrows uniqs duns ctors known jUniqs jDuns sm Γ' k
  | .ensureUnique dst src k =>
    ∀ Γ', Γ.ensureUnique dst src = .ok Γ' →
      DeepSetUniqOk borrows uniqs duns ctors known jUniqs jDuns sm Γ' k
  | .jp j ps captured _ body k =>
    DeepSetUniqOk borrows uniqs duns ctors known jUniqs jDuns sm
      (Γ.enterWith captured ps (jUniqs.getD j []) (jDuns.getD j [])) body ∧
    DeepSetUniqOk borrows uniqs duns ctors known jUniqs jDuns sm Γ k
  | .case x alts d =>
    DeepSetUniqOkAlts borrows uniqs duns ctors known jUniqs jDuns sm Γ x alts ∧
    DeepSetUniqOkOpt borrows uniqs duns ctors known jUniqs jDuns sm Γ d
  | .jmp .. | .ret .. | .tcall .. | .trap => True

def DeepSetUniqOkAlts (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known) (jUniqs : JUniq) (jDuns : JDun)
    (sm : SetUniqMap) (Γ : DeepCtx) (x : Fir.Var) : List Own.Plain.Alt → Prop
  | [] => True
  | .mk key body :: rest =>
    DeepSetUniqOk borrows uniqs duns ctors known jUniqs jDuns sm (Γ.setCtor x key) body ∧
    DeepSetUniqOkAlts borrows uniqs duns ctors known jUniqs jDuns sm Γ x rest

def DeepSetUniqOkOpt (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known) (jUniqs : JUniq) (jDuns : JDun)
    (sm : SetUniqMap) (Γ : DeepCtx) : Option Own.Plain.Code → Prop
  | none => True
  | some c => DeepSetUniqOk borrows uniqs duns ctors known jUniqs jDuns sm Γ c
end

mutual
theorem collectSetCode_sound (Γ : DeepCtx) (c : Own.Plain.Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (jUniqs : JUniq) (jDuns : JDun) (acc smFinal : SetUniqMap)
    (hExt : ResetMonotone (collectSetCode Γ c borrows uniqs duns ctors known jUniqs jDuns acc) smFinal) :
    DeepSetUniqOk borrows uniqs duns ctors known jUniqs jDuns smFinal Γ c := by
  match c with
  | .act (.inc x n) k =>
    intro Γ' hstep; unfold collectSetCode at hExt; rw [hstep] at hExt
    exact collectSetCode_sound Γ' k borrows uniqs duns ctors known jUniqs jDuns acc smFinal hExt
  | .act (.dec x) k =>
    intro Γ' hstep; unfold collectSetCode at hExt; rw [hstep] at hExt
    exact collectSetCode_sound Γ' k borrows uniqs duns ctors known jUniqs jDuns acc smFinal hExt
  | .bind x r k =>
    unfold collectSetCode at hExt
    let acc1 := recordSetSite Γ x r acc
    have hmon1 : ResetMonotone acc1 smFinal := by
      cases hstep : Γ.bindStepDeep x r borrows uniqs duns ctors false with
      | error _ => simpa [hstep, acc1] using hExt
      | ok Γ' =>
        rw [hstep] at hExt
        intro y hy
        exact hExt y (collectSetCode_monotone Γ' k borrows uniqs duns ctors known jUniqs jDuns acc1 y hy)
    refine ⟨?_, ?_⟩
    · intro args hr htrue
      subst hr
      cases args with
      | nil =>
        exfalso
        have hf1 : acc1.get? x = some false := recordReset_self_false acc x
        have hfF := hmon1 x hf1; rw [htrue] at hfF; cases hfF
      | cons a rest =>
        cases a with
        | lit _ | erased =>
          exfalso
          have hf1 : acc1.get? x = some false := recordReset_self_false acc x
          have hfF := hmon1 x hf1; rw [htrue] at hfF; cases hfF
        | var arr =>
          cases hu : Γ.ctx.isUniq arr with
          | true => exact ⟨arr, rest, rfl, hu⟩
          | false =>
            exfalso
            have hf1 : acc1.get? x = some false := by
              simp only [acc1, recordSetSite, hu]; exact recordReset_self_false acc x
            have hfF := hmon1 x hf1; rw [htrue] at hfF; cases hfF
    · intro Γ' hstep; rw [hstep] at hExt
      exact collectSetCode_sound Γ' k borrows uniqs duns ctors known jUniqs jDuns acc1 smFinal hExt
  | .reset s x ctor fields uniq k =>
    intro Γ' hstep; unfold collectSetCode at hExt; rw [hstep] at hExt
    exact collectSetCode_sound Γ' k borrows uniqs duns ctors known jUniqs jDuns acc smFinal hExt
  | .reuse x s ctor args uniq k =>
    intro Γ' hstep; unfold collectSetCode at hExt; rw [hstep] at hExt
    exact collectSetCode_sound Γ' k borrows uniqs duns ctors known jUniqs jDuns acc smFinal hExt
  | .dropSlot s k =>
    intro Γ' hstep; unfold collectSetCode at hExt; rw [hstep] at hExt
    exact collectSetCode_sound Γ' k borrows uniqs duns ctors known jUniqs jDuns acc smFinal hExt
  | .ensureUnique dst src k =>
    intro Γ' hstep; unfold collectSetCode at hExt; rw [hstep] at hExt
    exact collectSetCode_sound Γ' k borrows uniqs duns ctors known jUniqs jDuns acc smFinal hExt
  | .jp j ps captured _ body k =>
    unfold collectSetCode at hExt
    let acc1 := collectSetCode (Γ.enterWith captured ps (jUniqs.getD j []) (jDuns.getD j []))
      body borrows uniqs duns ctors known jUniqs jDuns acc
    refine ⟨?_, ?_⟩
    · exact collectSetCode_sound (Γ.enterWith captured ps (jUniqs.getD j []) (jDuns.getD j []))
        body borrows uniqs duns ctors known jUniqs jDuns acc smFinal
        (fun y hy => hExt y (collectSetCode_monotone Γ k borrows uniqs duns ctors known jUniqs jDuns acc1 y hy))
    · exact collectSetCode_sound Γ k borrows uniqs duns ctors known jUniqs jDuns acc1 smFinal hExt
  | .case x alts d =>
    unfold collectSetCode at hExt
    let acc1 := collectSetAlts Γ x alts borrows uniqs duns ctors known jUniqs jDuns acc
    refine ⟨?_, ?_⟩
    · exact collectSetAlts_sound Γ x alts borrows uniqs duns ctors known jUniqs jDuns acc smFinal
        (fun y hy => hExt y (collectSetOpt_monotone Γ d borrows uniqs duns ctors known jUniqs jDuns acc1 y hy))
    · exact collectSetOpt_sound Γ d borrows uniqs duns ctors known jUniqs jDuns acc1 smFinal hExt
  | .jmp .. | .ret .. | .tcall .. | .trap => trivial

theorem collectSetAlts_sound (Γ : DeepCtx) (x : Fir.Var) (alts : List Own.Plain.Alt)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (jUniqs : JUniq) (jDuns : JDun) (acc smFinal : SetUniqMap)
    (hExt : ResetMonotone (collectSetAlts Γ x alts borrows uniqs duns ctors known jUniqs jDuns acc) smFinal) :
    DeepSetUniqOkAlts borrows uniqs duns ctors known jUniqs jDuns smFinal Γ x alts := by
  match alts with
  | [] => trivial
  | .mk key body :: rest =>
    unfold collectSetAlts at hExt
    let acc1 := collectSetCode (Γ.setCtor x key) body borrows uniqs duns ctors known jUniqs jDuns acc
    refine ⟨?_, ?_⟩
    · exact collectSetCode_sound (Γ.setCtor x key) body borrows uniqs duns ctors known jUniqs jDuns acc smFinal
        (fun y hy => hExt y (collectSetAlts_monotone Γ x rest borrows uniqs duns ctors known jUniqs jDuns acc1 y hy))
    · exact collectSetAlts_sound Γ x rest borrows uniqs duns ctors known jUniqs jDuns acc1 smFinal hExt

theorem collectSetOpt_sound (Γ : DeepCtx) (d : Option Own.Plain.Code)
    (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (ctors : List Lam.CtorInfo) (known : Lam.Known)
    (jUniqs : JUniq) (jDuns : JDun) (acc smFinal : SetUniqMap)
    (hExt : ResetMonotone (collectSetOpt Γ d borrows uniqs duns ctors known jUniqs jDuns acc) smFinal) :
    DeepSetUniqOkOpt borrows uniqs duns ctors known jUniqs jDuns smFinal Γ d := by
  match d with
  | none => trivial
  | some c => exact collectSetCode_sound Γ c borrows uniqs duns ctors known jUniqs jDuns acc smFinal hExt
end

theorem collectSetFun_sound (fd : Fir.Fun) (body : Own.Plain.Code)
    (borrows : BorrowSigs := .leaf) (selfBorrows : List Bool := [])
    (uniqs : UniqSigs := .leaf) (selfUniq : List Bool × Bool := ([], false))
    (duns : DunSigs := .leaf) (selfDun : List Bool × Bool := ([], false))
    (ctors : List Lam.CtorInfo := []) (known : Lam.Known := {})
    (jUniqs : JUniq := .leaf) (jDuns : JDun := .leaf) :
    DeepSetUniqOk borrows uniqs duns ctors known jUniqs jDuns
      (collectSetFun fd body borrows selfBorrows uniqs selfUniq duns selfDun ctors known jUniqs jDuns)
      (DeepCtx.entryWith (fd.params.map (·.1)) selfBorrows selfUniq.1 selfDun.1) body :=
  collectSetCode_sound _ body borrows uniqs duns ctors known jUniqs jDuns .leaf _ (fun _ h => h)

private theorem foldl_collectSetProgram_get?_not_mem (F : Fir.Program)
    (bodies : Src.NatMap Own.Plain.Code) (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (jUniqsMap : Src.NatMap JUniq) (jDunsMap : Src.NatMap JDun)
    (fs : List Nat) (acc : ProgramSetUniqs) {f : Nat} (hnot : f ∉ fs) :
    (fs.foldl (init := acc) fun m g =>
      match F.fun? g, bodies.get? g with
      | some fd, some body =>
        m.insert g (collectSetFun fd body borrows (borrows.getD g [])
          uniqs (uniqs.getD g ([], false)) duns (duns.getD g ([], false))
          F.ctors F.known (jUniqsMap.getD g .leaf) (jDunsMap.getD g .leaf))
      | _, _ => m).get? f = acc.get? f := by
  induction fs generalizing acc with
  | nil => rfl
  | cons g rest ih =>
    have hne : f ≠ g := fun he => hnot (by simp [he])
    have hnot' : f ∉ rest := fun hm => hnot (List.mem_cons_of_mem g hm)
    simp only [List.foldl_cons]
    rw [ih _ hnot']
    cases F.fun? g <;> cases bodies.get? g <;> try rfl
    exact Src.NatMap.get?_insert_ne _ _ hne

private theorem foldl_collectSetProgram_get? (F : Fir.Program)
    (bodies : Src.NatMap Own.Plain.Code) (borrows : BorrowSigs) (uniqs : UniqSigs) (duns : DunSigs)
    (jUniqsMap : Src.NatMap JUniq) (jDunsMap : Src.NatMap JDun)
    (fs : List Nat) (hnodup : fs.Nodup) (acc : ProgramSetUniqs)
    {f : Nat} {fd : Fir.Fun} {body : Own.Plain.Code}
    (hmem : f ∈ fs) (hfd : F.fun? f = some fd) (hbody : bodies.get? f = some body) :
    (fs.foldl (init := acc) fun m g =>
      match F.fun? g, bodies.get? g with
      | some fd', some body' =>
        m.insert g (collectSetFun fd' body' borrows (borrows.getD g [])
          uniqs (uniqs.getD g ([], false)) duns (duns.getD g ([], false))
          F.ctors F.known (jUniqsMap.getD g .leaf) (jDunsMap.getD g .leaf))
      | _, _ => m).get? f =
      some (collectSetFun fd body borrows (borrows.getD f [])
        uniqs (uniqs.getD f ([], false)) duns (duns.getD f ([], false))
        F.ctors F.known (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf)) := by
  induction fs generalizing acc with
  | nil => cases hmem
  | cons g rest ih =>
    obtain ⟨hgNot, hrestNd⟩ := List.nodup_cons.mp hnodup
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [foldl_collectSetProgram_get?_not_mem F bodies borrows uniqs duns jUniqsMap jDunsMap rest _ hgNot]
      simp only [hfd, hbody, Src.NatMap.get?_insert_self]
    · exact ih hrestNd _ hmem'

theorem collectSetProgram_sound (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code)
    (borrows : BorrowSigs := .leaf) (uniqs : UniqSigs := .leaf) (duns : DunSigs := .leaf)
    (jUniqsMap : Src.NatMap JUniq := .leaf) (jDunsMap : Src.NatMap JDun := .leaf)
    {f : Nat} {fd : Fir.Fun} {body : Own.Plain.Code}
    (hf : f < F.size) (hfd : F.fun? f = some fd) (hbody : bodies.get? f = some body) :
    DeepSetUniqOk borrows uniqs duns F.ctors F.known
      (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf)
      ((collectSetProgram F bodies borrows uniqs duns jUniqsMap jDunsMap).getD f .leaf)
      (DeepCtx.entryWith (fd.params.map (·.1)) (borrows.getD f [])
        (uniqs.getD f ([], false)).1 (duns.getD f ([], false)).1) body := by
  have hget := foldl_collectSetProgram_get? F bodies borrows uniqs duns jUniqsMap jDunsMap
    (List.range F.size) List.nodup_range .leaf (List.mem_range.mpr hf) hfd hbody
  have hget' : (collectSetProgram F bodies borrows uniqs duns jUniqsMap jDunsMap).get? f = some _ := hget
  simp only [Src.NatMap.getD, hget', Option.getD_some]
  exact collectSetFun_sound fd body borrows (borrows.getD f []) uniqs (uniqs.getD f ([], false))
    duns (duns.getD f ([], false)) F.ctors F.known (jUniqsMap.getD f .leaf) (jDunsMap.getD f .leaf)

end IxCC.Cfg.Rc.DropDeep
