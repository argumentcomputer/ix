module

public import IxCK.Kernel.Model.StoreCompanions
public import IxCK.Kernel.Model.Inductives.BlockRouteStoreRecK
public import IxCK.Kernel.Model.Inductives.BlockRouteStoreTables
public import IxCK.Kernel.Semantics.Inductives.DeclBlockJRoute
public import IxCK.Kernel.Semantics.Inductives.DeclBlockJStored
/- `Ix.Kernel.PropWhen` seals its representation; the pinned blocks' facts are decided by
evaluating terms that carry it, so `import all` gives that view HERE only. -/
import all IxCK.Kernel.PropWhen

@[expose] public section

/-!
# Store facts along a run over the uniform inductive route

The store companions of `Model/StoreCompanions.lean`, kept by every declaration step of a run
whose inductive declarations take the uniform installer's route
(`DeclsRunJ rulesJ (fun e b nP e₂ => BlockRouteJ rulesJ e b nP e₂)`):

* `ThmTyped` (`thmTyped_declsRunJU`), `EtaTowers` (`etaTowers_declsRunJU`) and `TableBodies`
  (`tableBodies_declsRunJU`), as over the four routes; the route's own facts are
  `blockRoute_newSat`, `blockRoute_etaTowers_new` and `blockRoute_tableBodies_new`.
* `RecKU` (`recK_declsRunJU`): a set K bit is the store's verdict, and a rule with the K bit is
  its recursor's only rule at a recursor without a model companion. A set verdict reads only
  stored constants, so it survives every extension (`recRuleKOf_true_mono`), and the facts
  need no store invariant. The uniform route's single-rule fact (`blockRoute_recK_new`) reads
  `KCapCtors` (every stored inductive with the K capability lists at most one constructor),
  which every step keeps (`kCapCtors_declsRunJU`).
-/

namespace Ix.Kernel.Model

open Ix.Kernel.Semantics
open Ix.Kernel (Env Key Expr Level ConstantInfo ConstantVal RecRule Declaration BasisKind IndCaps
  EnvExt)

/-! ## A step extends the store -/

/-- **A step extends the store**, at every declaration kind, over the uniform route. -/
theorem declRunJ_envExt_routesU {J : Judgements md} {env env₂ : Env md} {d : Declaration md}
    (hrun : DeclRunJ J (BlockRouteJ J env) env d env₂) : EnvExt env env₂ :=
  declRunJ_envExt (fun hb => basisRun_envExt hb) (fun hI => blockRouteJ_envExt hI) hrun

/-- The uniform route stores no theorem. -/
theorem blockRoute_newSat_noThm {J : Judgements md} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} (hB : BlockRouteJ J env block nP env₂) :
    NewSat env env₂ NotThm :=
  blockRoute_newSat (Q := NotThm) (fun _ _ _ _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h)
    (fun _ _ _ _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) hB

/-! ## Stored theorems are typed -/

/-- **One declaration step keeps the stored theorems typed**, over the uniform route. -/
theorem thmTyped_declRunJU {env env₂ : Env md} {d : Declaration md} (h : ThmTyped env)
    (hrun : DeclRunJ rulesJ (BlockRouteJ rulesJ env) env d env₂) : ThmTyped env₂ := by
  have hext := declRunJ_envExt_routesU hrun
  cases d with
  | thmDecl cv value =>
    obtain ⟨type', value', hcv, ⟨stype, u, hst, hsu, hz⟩, hvf, rfl⟩ := hrun
    refine thmTyped_step hext h ?_
    intro n cv' value'' hf hn
    rw [Ix.Kernel.Env.find?_cons] at hf
    split at hf
    · obtain ⟨rfl, rfl⟩ := ConstantInfo.thmInfo.inj (Option.some.inj hf)
      obtain ⟨hb, hfv, hann, -, -, vt, hvt, hde⟩ := hvf
      obtain ⟨hfv', hb'⟩ := (judgeFrames_rulesJ env).annot_syntax hann hfv hb
      exact ⟨hfv', hb', vt, stype, u, Ix.Kernel.Rules.Infer.weaken hext hvt,
        Ix.Kernel.Rules.DefEq.weaken hext hde, Ix.Kernel.Rules.Infer.weaken hext hst,
        Ix.Kernel.Rules.Red.weaken hext hsu, hz⟩
    · rw [hf] at hn
      exact nomatch hn
  | defnDecl cv value hint =>
    obtain ⟨type', value', hcv, -, rfl, -, -⟩ := hrun
    exact thmTyped_step_noThm hext h (NewSat.cons (fun _ _ heq => nomatch heq))
  | opaqueDecl cv value =>
    obtain ⟨type', value', hcv, -, rfl⟩ := hrun
    exact thmTyped_step_noThm hext h (NewSat.cons (fun _ _ heq => nomatch heq))
  | axiomDecl cv =>
    rcases hrun with ⟨-, rfl⟩ | ⟨type', hcv, ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩⟩
    · exact h
    · exact thmTyped_step_noThm hext h (NewSat.cons (fun _ _ heq => nomatch heq))
    · exact h
  | basisDecl kind => exact thmTyped_step_noThm hext h (basis_newSat_noThm hrun)
  | indDecl block nP =>
    simp only [DeclRunJ] at hrun
    split at hrun
    · exact thmTyped_step_noThm hext h (basis_newSat_noThm hrun)
    · exact thmTyped_step_noThm hext h (blockRoute_newSat_noThm hrun)
  | quotDecl k cv =>
    simp only [DeclRunJ] at hrun
    split at hrun
    · exact thmTyped_step_noThm hext h (basis_newSat_noThm hrun)
    · subst hrun
      exact h

/-- **Along a run over the uniform route, every stored theorem is typed**, from an environment
where they are. -/
theorem thmTyped_declsRunJU {env env' : Env md} {ds : List (Declaration md)}
    (hds : DeclsRunJ rulesJ (fun e b nP e₂ => BlockRouteJ rulesJ e b nP e₂) env ds env')
    (h : ThmTyped env) : ThmTyped env' := by
  revert h
  induction hds with
  | nil => exact id
  | cons hd _ ih => exact fun h => ih (thmTyped_declRunJU h hd)

/-! ## The K bit -/

/-- **Every stored rule with the K bit set carries the store's verdict.** -/
def RecKImp (env : Env md) : Prop :=
  ∀ n cv mI rP rules, env.find? n = some (.recInfo cv mI rP rules) → ∀ r ∈ rules,
    r.k = true → r.k = Ix.Kernel.recRuleKOf env.find? r.ctor

/-- The K facts over the uniform route: a set K bit is the verdict, and a rule with the K bit
is its recursor's only rule (at a recursor without a model companion). -/
structure RecKU (env : Env md) : Prop where
  kImp : RecKImp env
  kSingle : RecKSingle env

theorem RecKU.empty : RecKU (md := md) Env.empty :=
  ⟨fun _ _ _ _ _ h => by simp [Env.find?, Env.empty] at h,
    fun _ _ _ _ _ h => by simp [Env.find?, Env.empty] at h⟩

theorem KCapCtors.empty : KCapCtors (md := md) Env.empty :=
  fun _ _ _ h => by simp [Env.find?, Env.empty] at h

/-- **A set K verdict survives every extension**: it reads only stored constants. -/
theorem recRuleKOf_true_mono {f g : Key md → Option (ConstantInfo md)}
    (hext : ∀ {k : Key md} {x : ConstantInfo md}, f k = some x → g k = some x) {c : Key md}
    (h : Ix.Kernel.recRuleKOf f c = true) : Ix.Kernel.recRuleKOf g c = true := by
  obtain ⟨cvj, cnP, T, us, cvT, caps, hc, hhead, hT, hK⟩ := Ix.Kernel.recRuleKOf_inv h
  unfold Ix.Kernel.recRuleKOf
  rw [hext hc]
  dsimp only
  rw [hhead]
  dsimp only
  rw [hext hT]
  simp [hK]

/-- Not an inductive with the K capability and more than one constructor. -/
def KCapOk (x : ConstantInfo md) : Prop :=
  ∀ cv caps, x = .indInfo cv caps → caps.ruleK = true → (caps : IndCaps md).ctors.length ≤ 1

theorem kCapCtors_step {env env₂ : Env md} (h : KCapCtors env) (hno : NewSat env env₂ KCapOk) :
    KCapCtors env₂ := by
  intro I cv caps hf hK
  rcases hno _ _ hf with h' | h'
  · exact h I cv caps h' hK
  · exact h' cv caps rfl hK

/-- A pinned block's inductives with the K capability list at most one constructor. -/
def basisKCapb {md : Ix.Kernel.Mode} (kind : BasisKind) : Bool :=
  (kind.declsA (md := md)).all fun c => match c with
    | .indInfo _ caps => !caps.ruleK || decide (caps.ctors.length ≤ 1)
    | _ => true

theorem basis_kCap (kind : BasisKind) : basisKCapb (md := md) kind = true := by
  cases kind <;> (cases md <;> decide +kernel)

theorem basis_newSat_kCap {env env₂ : Env md} {kind : BasisKind}
    (hrun : DeclBasisRun env kind env₂) : NewSat env env₂ KCapOk := by
  refine basis_newSat (fun c hc cv caps heq hK => ?_) hrun
  have h := List.all_eq_true.mp (basis_kCap (md := md) kind) c hc
  subst heq
  simpa [hK] using h

/-- **One step keeps the K facts**, given those of the recursors it stores. -/
theorem recKU_step {env env₂ : Env md} (hK : RecKU env)
    (hfind : ∀ {k : Key md} {x : ConstantInfo md}, env.find? k = some x → env₂.find? k = some x)
    (hnew : ∀ n cv mI rP rules, env₂.find? n = some (.recInfo cv mI rP rules) →
      env.find? n = none →
      (∀ r ∈ rules, r.k = true → r.k = Ix.Kernel.recRuleKOf env₂.find? r.ctor) ∧
      (¬ HasModel env₂ n → ∀ r ∈ rules, r.k = true → rules = [r])) :
    RecKU env₂ := by
  refine ⟨?_, ?_⟩
  · intro n cv mI rP rules hf r hr hk
    cases hold : env.find? n with
    | none => exact (hnew n cv mI rP rules hf hold).1 r hr hk
    | some c =>
      have h2 := hfind hold
      rw [hf] at h2
      obtain rfl := Option.some.inj h2
      rw [hk]
      have h1 := hK.kImp n cv mI rP rules hold r hr hk
      rw [hk] at h1
      exact (recRuleKOf_true_mono hfind h1.symm).symm
  · intro n cv mI rP rules hf hm r hr hk
    cases hold : env.find? n with
    | none => exact (hnew n cv mI rP rules hf hold).2 hm r hr hk
    | some c =>
      have h2 := hfind hold
      rw [hf] at h2
      obtain rfl := Option.some.inj h2
      exact hK.kSingle n cv mI rP rules hold (fun hm' => hm (hm'.mono hfind)) r hr hk

/-- A step that stores no recursor keeps the K facts. -/
theorem recKU_step_noRec {env env₂ : Env md} (hK : RecKU env)
    (hfind : ∀ {k : Key md} {x : ConstantInfo md}, env.find? k = some x → env₂.find? k = some x)
    (hno : NewSat env env₂ NotRec) : RecKU env₂ := by
  refine recKU_step hK hfind ?_
  intro n cv mI rP rules hf hn
  rcases hno _ _ hf with h' | h'
  · rw [h'] at hn
    exact nomatch hn
  · exact absurd rfl (h' cv mI rP rules)

/-- A basis step keeps the K facts. -/
theorem recKU_basis {env env₂ : Env md} {kind : BasisKind} (hK : RecKU env)
    (hrun : DeclBasisRun env kind env₂) : RecKU env₂ := by
  refine recKU_step hK (basisRun_envExt hrun).find (fun n cv mI rP rules hf hn => ?_)
  obtain ⟨h1, h2⟩ := basis_recK_new hrun n cv mI rP rules hf hn
  exact ⟨fun r hr _ => h1 r hr, h2⟩

/-- The uniform route keeps the K facts, at a store whose K-capable inductives list at most
one constructor. -/
theorem recKU_blockRoute {J : Judgements md} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} (hKC : KCapCtors env) (hK : RecKU env)
    (hB : BlockRouteJ J env block nP env₂) : RecKU env₂ := by
  refine recKU_step hK (blockRouteJ_envExt hB).find (fun n cv mI rP rules hf hn => ?_)
  obtain ⟨h1, h2⟩ := blockRoute_recK_new hKC hB n cv mI rP rules hf hn
  exact ⟨fun r hr _ => h1 r hr, h2⟩

/-- **One declaration step keeps the K facts**, over the uniform route, at a store whose
K-capable inductives list at most one constructor. -/
theorem recK_declRunJU {env env₂ : Env md} {d : Declaration md} (hKC : KCapCtors env)
    (hK : RecKU env)
    (hrun : DeclRunJ rulesJ (BlockRouteJ rulesJ env) env d env₂) : RecKU env₂ := by
  have hext := declRunJ_envExt_routesU hrun
  cases d with
  | thmDecl cv value =>
    obtain ⟨type', value', hcv, -, -, rfl⟩ := hrun
    exact recKU_step_noRec hK hext.find (NewSat.cons (fun _ _ _ _ heq => nomatch heq))
  | defnDecl cv value hint =>
    obtain ⟨type', value', hcv, -, rfl, -, -⟩ := hrun
    exact recKU_step_noRec hK hext.find (NewSat.cons (fun _ _ _ _ heq => nomatch heq))
  | opaqueDecl cv value =>
    obtain ⟨type', value', hcv, -, rfl⟩ := hrun
    exact recKU_step_noRec hK hext.find (NewSat.cons (fun _ _ _ _ heq => nomatch heq))
  | axiomDecl cv =>
    rcases hrun with ⟨-, rfl⟩ | ⟨type', hcv, ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩⟩
    · exact hK
    · exact recKU_step_noRec hK hext.find (NewSat.cons (fun _ _ _ _ heq => nomatch heq))
    · exact hK
  | basisDecl kind => exact recKU_basis hK hrun
  | indDecl block nP =>
    simp only [DeclRunJ] at hrun
    split at hrun
    · exact recKU_basis hK hrun
    · exact recKU_blockRoute hKC hK hrun
  | quotDecl k cv =>
    simp only [DeclRunJ] at hrun
    split at hrun
    · exact recKU_basis hK hrun
    · subst hrun
      exact hK

/-- **One declaration step keeps `KCapCtors`**, over the uniform route. -/
theorem kCapCtors_declRunJU {J : Judgements md} {env env₂ : Env md} {d : Declaration md}
    (h : KCapCtors env) (hrun : DeclRunJ J (BlockRouteJ J env) env d env₂) :
    KCapCtors env₂ := by
  cases d with
  | thmDecl cv value =>
    obtain ⟨type', value', hcv, -, -, rfl⟩ := hrun
    exact kCapCtors_step h (NewSat.cons (fun _ _ heq => nomatch heq))
  | defnDecl cv value hint =>
    obtain ⟨type', value', hcv, -, rfl, -, -⟩ := hrun
    exact kCapCtors_step h (NewSat.cons (fun _ _ heq => nomatch heq))
  | opaqueDecl cv value =>
    obtain ⟨type', value', hcv, -, rfl⟩ := hrun
    exact kCapCtors_step h (NewSat.cons (fun _ _ heq => nomatch heq))
  | axiomDecl cv =>
    rcases hrun with ⟨-, rfl⟩ | ⟨type', hcv, ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩⟩
    · exact h
    · exact kCapCtors_step h (NewSat.cons (fun _ _ heq => nomatch heq))
    · exact h
  | basisDecl kind => exact kCapCtors_step h (basis_newSat_kCap hrun)
  | indDecl block nP =>
    simp only [DeclRunJ] at hrun
    split at hrun
    · exact kCapCtors_step h (basis_newSat_kCap hrun)
    · exact blockRoute_kCapCtors h hrun
  | quotDecl k cv =>
    simp only [DeclRunJ] at hrun
    split at hrun
    · exact kCapCtors_step h (basis_newSat_kCap hrun)
    · subst hrun
      exact h

/-- **Along a run over the uniform route, `KCapCtors` holds**, from an environment where it
does. -/
theorem kCapCtors_declsRunJU {J : Judgements md} {env env' : Env md} {ds : List (Declaration md)}
    (hds : DeclsRunJ J (fun e b nP e₂ => BlockRouteJ J e b nP e₂) env ds env') :
    KCapCtors env → KCapCtors env' := by
  induction hds with
  | nil => exact id
  | cons hd _ ih => exact fun h => ih (kCapCtors_declRunJU h hd)

/-- **Along a run over the uniform route, the K facts hold**, from an environment keeping
them and `KCapCtors`. -/
theorem recK_declsRunJU {env env' : Env md} {ds : List (Declaration md)}
    (hds : DeclsRunJ rulesJ (fun e b nP e₂ => BlockRouteJ rulesJ e b nP e₂) env ds env') :
    KCapCtors env → RecKU env → RecKU env' := by
  induction hds with
  | nil => exact fun _ hK => hK
  | cons hd _ ih =>
    exact fun hKC hK => ih (kCapCtors_declRunJU hKC hd) (recK_declRunJU hKC hK hd)

/-! ## η families have their towers -/

/-- **One declaration step keeps the η towers**, over the uniform route. -/
theorem etaTowers_declRunJU {env env₂ : Env md} {d : Declaration md} (h : EtaTowers env)
    (hrun : DeclRunJ rulesJ (BlockRouteJ rulesJ env) env d env₂) : EtaTowers env₂ := by
  have hext := declRunJ_envExt_routesU hrun
  cases d with
  | thmDecl cv value =>
    obtain ⟨type', value', hcv, -, -, rfl⟩ := hrun
    exact etaTowers_step_noEta hext h (NewSat.cons (fun _ _ heq => nomatch heq))
  | defnDecl cv value hint =>
    obtain ⟨type', value', hcv, -, rfl, -, -⟩ := hrun
    exact etaTowers_step_noEta hext h (NewSat.cons (fun _ _ heq => nomatch heq))
  | opaqueDecl cv value =>
    obtain ⟨type', value', hcv, -, rfl⟩ := hrun
    exact etaTowers_step_noEta hext h (NewSat.cons (fun _ _ heq => nomatch heq))
  | axiomDecl cv =>
    rcases hrun with ⟨-, rfl⟩ | ⟨type', hcv, ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩⟩
    · exact h
    · exact etaTowers_step_noEta hext h (NewSat.cons (fun _ _ heq => nomatch heq))
    · exact h
  | basisDecl kind => exact etaTowers_step_noEta hext h (basis_newSat_noEta hrun)
  | indDecl block nP =>
    simp only [DeclRunJ] at hrun
    split at hrun
    · exact etaTowers_step_noEta hext h (basis_newSat_noEta hrun)
    · exact etaTowers_step hext h (blockRoute_etaTowers_new hrun)
  | quotDecl k cv =>
    simp only [DeclRunJ] at hrun
    split at hrun
    · exact etaTowers_step_noEta hext h (basis_newSat_noEta hrun)
    · subst hrun
      exact h

/-- **Along a run over the uniform route, every η family has its towers.** -/
theorem etaTowers_declsRunJU {env env' : Env md} {ds : List (Declaration md)}
    (hds : DeclsRunJ rulesJ (fun e b nP e₂ => BlockRouteJ rulesJ e b nP e₂) env ds env') :
    EtaTowers env → EtaTowers env' := by
  induction hds with
  | nil => exact id
  | cons hd _ ih => exact fun h => ih (etaTowers_declRunJU h hd)

/-! ## Projection tables are the generator's -/

/-- **One declaration step keeps the tables the generator's**, over the uniform route. -/
theorem tableBodies_declRunJU {env env₂ : Env md} {d : Declaration md} (h : TableBodies env)
    (hrun : DeclRunJ rulesJ (BlockRouteJ rulesJ env) env d env₂) : TableBodies env₂ := by
  have hext := declRunJ_envExt_routesU hrun
  cases d with
  | thmDecl cv value =>
    obtain ⟨type', value', hcv, -, -, rfl⟩ := hrun
    exact tableBodies_step_noProj hext.find h (NewSat.cons (fun _ heq => nomatch heq))
  | defnDecl cv value hint =>
    obtain ⟨type', value', hcv, -, rfl, -, -⟩ := hrun
    exact tableBodies_step_noProj hext.find h (NewSat.cons (fun _ heq => nomatch heq))
  | opaqueDecl cv value =>
    obtain ⟨type', value', hcv, -, rfl⟩ := hrun
    exact tableBodies_step_noProj hext.find h (NewSat.cons (fun _ heq => nomatch heq))
  | axiomDecl cv =>
    rcases hrun with ⟨-, rfl⟩ | ⟨type', hcv, ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩⟩
    · exact h
    · exact tableBodies_step_noProj hext.find h (NewSat.cons (fun _ heq => nomatch heq))
    · exact h
  | basisDecl kind => exact tableBodies_step_noProj hext.find h (basis_newSat_noProj hrun)
  | indDecl block nP =>
    simp only [DeclRunJ] at hrun
    split at hrun
    · exact tableBodies_step_noProj hext.find h (basis_newSat_noProj hrun)
    · exact tableBodies_step hext.find h (blockRoute_tableBodies_new hrun)
  | quotDecl k cv =>
    simp only [DeclRunJ] at hrun
    split at hrun
    · exact tableBodies_step_noProj hext.find h (basis_newSat_noProj hrun)
    · subst hrun
      exact h

/-- **Along a run over the uniform route, every stored projection table is the
generator's.** -/
theorem tableBodies_declsRunJU {env env' : Env md} {ds : List (Declaration md)}
    (hds : DeclsRunJ rulesJ (fun e b nP e₂ => BlockRouteJ rulesJ e b nP e₂) env ds env') :
    TableBodies env → TableBodies env' := by
  induction hds with
  | nil => exact id
  | cons hd _ ih => exact fun h => ih (tableBodies_declRunJU h hd)

end Ix.Kernel.Model
