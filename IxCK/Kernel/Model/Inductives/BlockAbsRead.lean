module

public import IxCK.Kernel.Model.Inductives.BlockRep
import IxCK.Kernel.Model.Annot.EnvModelM
import IxCK.Kernel.Model.Inductives.StructFrameKit
public import IxCK.Kernel.Model.Annot.LpDefF
public import IxCK.Kernel.Inductives.PosDefs
public import IxCK.Kernel.Semantics.Inductives.FieldsEqOn
public import IxCK.Kernel.Inductives.BlockInstall
import IxCK.Kernel.Model.Annot.CanonCrest
import IxCK.Kernel.Model.Install
import IxCK.Kernel.Model.Inductives.StoredShapes
import IxCK.Kernel.Model.Inductives.BlockHoleRead
import IxCK.Kernel.Verify.Inductives.PositivityInv

public section

/-!
# The fields with holes, read off the walk's normal form

A uniform block's datum carries its constructors' fields WITH HOLES as a
primary field (`BlockData.absFF`), chosen once — at the dummy carrier —
as the READING of the positivity walk's NORMAL FORM of the constructor
(`BlockData.nfFF`, the run's output: the stored, declared constructor
type with the members abstracted to the holes and the parameters
instantiated, each field reduced by the walk), read at `nP + k`, its
first `nF` domains (`nfFieldsRead`).  No field is classified: the flat
shape, the applied holes and the override law of these fields are the
stored field shape facts' (`StoredFieldShapes`), which the walk's run
produces.

`BlockAbsRead` is the reading fact at a model: the normal form reads as
the Π-tower over the datum's fields with holes ending in the component's
hole at the parameters and the result index readings, and the DECLARED
type's canonical crest reads as a Π-tower with the same body whose fields
read like the fields with holes at every frame satisfying the hole
context (`FieldsEqOn`, whnf's denotation lemma through the walk).  It
crosses every cons the stored type crosses (`BlockAbsRead.cross`); the
readings of the normal form depend on the level assignment only at the
block's level parameters (`nfFieldsRead_params`) and — the normal form
looking up no member — on the leaves only off the members
(`nfFieldsRead_agree`), so the dummy and the real carrier read them
alike.
-/

namespace Ix.Kernel.Model

variable {md : Ix.Kernel.Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Env Expr Key LevelParam Level ConstantInfo ConstantVal instPisWith NestCtx
  openPisAtFvars BlockParts)

universe w

variable {V : Type w} [SetTheory V]

/-! ## The normal form's field readings -/

/-- **The fields with holes of a normal form `N`** at a leaf assignment:
its reading at depth `D`, its first `nF` domains (`[]` where the reading
is missing). -/
@[expose] noncomputable def nfFieldsRead (acval : Key md → (LevelParam → Nat) → AnnotTerm) (env : (Env md))
    (D nF : Nat) (N : (Expr md)) (ψ : LevelParam → Nat) : List AnnotTerm :=
  match denoteMeta acval env ψ D N with
  | some t => ((stripPisAV nF t).map fun p => p.1.map (·.2.2)).getD []
  | none => []

/-- The fields' readings at a reading of the normal form. -/
theorem nfFieldsRead_eq {acval : Key md → (LevelParam → Nat) → AnnotTerm} {env : (Env md)} {D nF : Nat}
    {N : (Expr md)} {ψ : LevelParam → Nat} {ab : List (Nat × Nat × AnnotTerm)} {B : AnnotTerm}
    (hr : denoteMeta acval env ψ D N = some (mkPisAV ab B)) (hl : ab.length = nF) :
    nfFieldsRead acval env D nF N ψ = ab.map (·.2.2) := by
  unfold nfFieldsRead
  rw [hr]
  simp only
  rw [← hl, stripPisAV_mkPisAV]
  rfl

/-- **The fields' readings depend on the level assignment at the normal
form's footprint only.** -/
theorem nfFieldsRead_params {env : (Env md)} (m : EnvModel V env) {ps : List LevelParam} {D nF : Nat}
    {N : (Expr md)} (hl : lpDefF ps N = true) {ψ₁ ψ₂ : LevelParam → Nat} (hφ : ∀ p ∈ ps, ψ₁ p = ψ₂ p) :
    nfFieldsRead m.acval env D nF N ψ₁ = nfFieldsRead m.acval env D nF N ψ₂ := by
  unfold nfFieldsRead
  rw [denoteMeta_params_extF m hφ D N hl]

/-- **The fields' readings consult the leaves off the members only**: the
normal form mentions no member constant, and no literal-support or
stored projection-chain constant a reading consults is a member. -/
theorem nfFieldsRead_agree {acval₁ acval₂ : Key md → (LevelParam → Nat) → AnnotTerm} {env : (Env md)}
    {names : List (Key md)} {D nF : Nat} {N : (Expr md)}
    (hag : ∀ n, n ∉ names → acval₁ n = acval₂ n)
    (hocc : N.nestOcc names 0 0 = false)
    (hnat : Ix.Kernel.natLitSupported env = true →
      Ix.Kernel.natZeroName ∉ names ∧ Ix.Kernel.natSuccName ∉ names)
    (hstr : Ix.Kernel.strLitSupported env = true →
      Ix.Kernel.stringOfListName ∉ names ∧ Ix.Kernel.listNilName ∉ names ∧
        Ix.Kernel.listConsName ∉ names ∧ Ix.Kernel.charName ∉ names ∧
        Ix.Kernel.charOfNatName ∉ names)
    (hproj : ∀ sn i entry, env.findProj? sn i = some entry → ¬ entry.off ≤ 1 →
      (env.find? (projChainKey sn i)).isSome = true → projChainKey sn i ∉ names)
    (ψ : LevelParam → Nat) :
    nfFieldsRead acval₁ env D nF N ψ = nfFieldsRead acval₂ env D nF N ψ := by
  unfold nfFieldsRead
  rw [denoteMeta_agree_of_readsAt hag _ N (Expr.readsAt_of_nestOcc hnat hstr hproj _ hocc)]

/-- An instantiation at arguments looking up only `P`-names keeps it. -/
theorem Expr.ReadsAt.instPisWith {P : Key md → Prop} {env : (Env md)} :
    ∀ {vs : List (Expr md)} {e r : (Expr md)}, (∀ v ∈ vs, Expr.ReadsAt P env v) →
      instPisWith vs e = some r → Expr.ReadsAt P env e → Expr.ReadsAt P env r
  | [], e, r, _, h, he => by
    simp only [Ix.Kernel.instPisWith, Option.some.injEq] at h
    exact h ▸ he
  | v :: vs, e, r, hvs, h, he => by
    match e, h with
    | .forallE t b m, h =>
      have h' : Ix.Kernel.instPisWith vs (b.instantiate1 v) = some r := h
      exact Expr.ReadsAt.instPisWith (fun x hx => hvs x (List.mem_cons_of_mem _ hx)) h'
        (Expr.ReadsAt.instantiate1 (hvs v List.mem_cons_self) b 0 he.2)

/-- **The canonical crest consults the leaves off the members only**: it
mentions no member constant (from the kernel's uniform check), and no
literal-support or stored projection-chain constant a reading consults
is a member. -/
theorem canonCrest_read_agree {acval₁ acval₂ : Key md → (LevelParam → Nat) → AnnotTerm} {env : (Env md)}
    {names : List (Key md)} {A : (Expr md)}
    (hag : ∀ n, n ∉ names → acval₁ n = acval₂ n)
    (hocc : A.nestOcc names 0 0 = false)
    (hnat : Ix.Kernel.natLitSupported env = true →
      Ix.Kernel.natZeroName ∉ names ∧ Ix.Kernel.natSuccName ∉ names)
    (hstr : Ix.Kernel.strLitSupported env = true →
      Ix.Kernel.stringOfListName ∉ names ∧ Ix.Kernel.listNilName ∉ names ∧
        Ix.Kernel.listConsName ∉ names ∧ Ix.Kernel.charName ∉ names ∧
        Ix.Kernel.charOfNatName ∉ names)
    (hproj : ∀ sn i entry, env.findProj? sn i = some entry → ¬ entry.off ≤ 1 →
      (env.find? (projChainKey sn i)).isSome = true → projChainKey sn i ∉ names)
    (ψ : LevelParam → Nat) (d : Nat) :
    denoteMeta acval₁ env ψ d A = denoteMeta acval₂ env ψ d A :=
  denoteMeta_agree_of_readsAt hag _ A (Expr.readsAt_of_nestOcc hnat hstr hproj _ hocc)

/-- **The walk's crest is the canonical crest, up to erasure**: the kernel
puts the canonical parameter variables and holes back in with their
annotations only (`nestKeyMap`: parameters at `0 ..< nP`, holes at
`nP + t`). -/
theorem canonCrest_of_walk {ctx : (NestCtx md)} {holes : List (Expr md)} {cty crest : (Expr md)}
    (hpar : ∀ (i : Nat) (x : (Expr md)), ctx.params[i]? = some x → ∃ t, x = .fvar i t)
    (hplen : ctx.params.length = ctx.nP)
    (hholes : ∀ (t : Nat) (x : (Expr md)), holes[t]? = some x → ∃ t', x = .fvar (ctx.nP + t) t')
    (hcrest : Ix.Kernel.nestCrest ctx.names (ctx.lps.map .param) ctx.params holes cty
      = some crest) :
    ∃ A, Ix.Kernel.nestCanonCrest ctx.names (ctx.lps.map .param) ctx.nP cty = some A ∧
      Expr.ErasedEq crest A := by
  unfold Ix.Kernel.nestCrest at hcrest
  rw [hplen] at hcrest
  obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.mp hcrest
  refine ⟨A, hA, replaceFVars_erasedEq_idx (fun i a ha => ?_) A⟩
  unfold Ix.Kernel.nestKeyMap at ha
  split at ha
  · obtain ⟨t, rfl⟩ := hpar i a ha
    exact ⟨t, rfl⟩
  · obtain ⟨t', rfl⟩ := hholes _ a ha
    exact ⟨t', by congr 1; omega⟩

omit [SetTheory V] in
/-- **The canonical crest names no member constant, from the positivity
stage's run** (official's uniform check `nestUniform`). -/
theorem canonOcc_of_positivityAt {ops : Ix.Kernel.CheckerOps md (Ix.Kernel.CheckM md)} {env₁ : (Env md)}
    {find? : Key md → Option (ConstantInfo md)} {p : BlockParts md}
    {cvTas : List (ConstantVal md)} {ctorsAs : List (List ((ConstantVal md) × Nat))}
    {posKs : List (List (List Ix.Kernel.NestFieldKind)) × List (List (Expr md)) × Ix.Kernel.NestState md}
    {eqLvl : Level → Level → Ix.Kernel.CheckM md Bool} {rootFuel : Expr md → Nat}
    (hrun : Ix.Kernel.checkBlockPositivityAt eqLvl rootFuel ops env₁ find? p cvTas ctorsAs = .ok posKs)
    {d : BlockData md V} {lps : List LevelParam}
    (hnames : p.memberNames = d.memberNames) (hlps : p.lps = lps) (hnP : p.nP = d.nP)
    (hctorsAs : ∀ c, c < d.k → ctorsAs[c]? = some (d.ctorsM c))
    (hlpsA : ∀ (c j : Nat) (cA : (ConstantVal md) × Nat), (d.ctorsM c)[j]? = some cA →
      cA.1.levelParams = lps) :
    ∀ c, c < d.k → ∀ (j : Nat) (cA : (ConstantVal md) × Nat), (d.ctorsM c)[j]? = some cA →
      ∃ A, Ix.Kernel.nestCanonCrest d.memberNames (lps.map .param) d.nP cA.1.type = some A ∧
        A.nestOcc d.memberNames 0 0 = false := by
  obtain ⟨cvTa0, fvsP, rest, holes, -, -, -, hall⟩ := Ix.Kernel.checkBlockPositivityAt_m2 hrun
  intro c hc j cA hcj
  obtain ⟨A, hA, hocc⟩ := hall c (d.ctorsM c) (hctorsAs c hc) j cA hcj
  unfold Ix.Kernel.nestRootCanon at hA
  have hn : (p.nestCtx fvsP find?).names = d.memberNames := hnames
  have hl : (p.nestCtx fvsP find?).lps = lps := hlps
  have hP : (p.nestCtx fvsP find?).nP = d.nP := hnP
  rw [hn, hl, hP, ← hlpsA c j cA hcj, Expr.instantiateLevelParams_self] at hA
  rw [hn] at hocc
  exact ⟨A, by rw [hlpsA c j cA hcj] at hA; exact hA, hocc⟩

omit [SetTheory V] in
theorem canonOcc_of_positivity {ops : Ix.Kernel.CheckerOps md (Ix.Kernel.CheckM md)} {env₁ : (Env md)}
    {find? : Key md → Option (ConstantInfo md)} {p : BlockParts md}
    {cvTas : List (ConstantVal md)} {ctorsAs : List (List ((ConstantVal md) × Nat))}
    {posKs : List (List (List Ix.Kernel.NestFieldKind)) × List (List (Expr md)) × Ix.Kernel.NestState md}
    (hrun : Ix.Kernel.checkBlockPositivity ops env₁ find? p cvTas ctorsAs = .ok posKs)
    {d : BlockData md V} {lps : List LevelParam}
    (hnames : p.memberNames = d.memberNames) (hlps : p.lps = lps) (hnP : p.nP = d.nP)
    (hctorsAs : ∀ c, c < d.k → ctorsAs[c]? = some (d.ctorsM c))
    (hlpsA : ∀ (c j : Nat) (cA : (ConstantVal md) × Nat), (d.ctorsM c)[j]? = some cA →
      cA.1.levelParams = lps) :
    ∀ c, c < d.k → ∀ (j : Nat) (cA : (ConstantVal md) × Nat), (d.ctorsM c)[j]? = some cA →
      ∃ A, Ix.Kernel.nestCanonCrest d.memberNames (lps.map .param) d.nP cA.1.type = some A ∧
        A.nestOcc d.memberNames 0 0 = false :=
  canonOcc_of_positivityAt (by rwa [Ix.Kernel.checkBlockPositivity_eq_at] at hrun)
    hnames hlps hnP hctorsAs hlpsA

/-! ## The reading fact at a model -/

omit [SetTheory V] in
/-- Every constant bound before a cons is bound after it. -/
theorem ConstsBound.mono_cons {env : (Env md)} {c₀ : (ConstantInfo md)} :
    ∀ {e : (Expr md)}, ConstsBound env e → ConstsBound ⟨c₀ :: env.consts⟩ e := by
  intro e
  induction e with
  | const n us =>
    intro h
    simp only [constsBound_const, Ix.Kernel.Env.find?, List.find?_cons] at h ⊢
    split
    · rfl
    · exact h
  | app f a ihf iha => intro h; simp only [constsBound_app] at h ⊢; exact ⟨ihf h.1, iha h.2⟩
  | lam t b m iht ihb => intro h; simp only [constsBound_lam] at h ⊢; exact ⟨iht h.1, ihb h.2⟩
  | forallE t b m iht ihb =>
    intro h; simp only [constsBound_forallE] at h ⊢; exact ⟨iht h.1, ihb h.2⟩
  | letE t v b _ iht ihv ihb =>
    intro h; simp only [constsBound_letE] at h ⊢; exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
  | proj s i x ih => intro h; simp only [constsBound_proj] at h ⊢; exact ih h
  | fvar i ty ih => intro h; simp only [constsBound_fvar] at h ⊢; exact ih h
  | bvar => intro _; simp
  | sort => intro _; simp
  | lit => intro _; simp


/-- **The hole context** at a level assignment: the parameters (member
`0`'s former's), then one hole per member, typed by its hole type — the
member's index tower over the parameters, lifted past the earlier holes
(a hole stands for the member's whole application to the parameters). -/
@[expose] def BlockData.holeCtx (d : BlockData md V) (ψ : LevelParam → Nat) : List AnnotTerm :=
  d.params ψ ++ (List.range d.k).map fun t =>
    (mkPisAV ((d.ppsM t ψ).drop d.nP) (.sort (d.w ψ))).liftN t 0

/-- **The datum's fields with holes are the normal form's reading** at
the model, and the DECLARED constructor type's canonical crest reads as a
Π-tower with the same body whose fields read like them at every frame
satisfying the hole context: component `c`'s constructor `j` (`cA`). -/
@[expose] def BlockAbsRead {env : (Env md)} (m : EnvModel V env) (d : BlockData md V) (lps : List LevelParam)
    (c j : Nat) (cA : (ConstantVal md) × Nat) : Prop :=
  ConstsBound env (d.nfFF c j) ∧
  ∃ A, Ix.Kernel.nestCanonCrest d.memberNames (lps.map .param) d.nP cA.1.type = some A ∧
    ∀ ψ : LevelParam → Nat, ∃ abD abN : List (Nat × Nat × AnnotTerm),
      denoteMeta m.acval env ψ (d.nP + d.k) A
        = some (mkPisAV abD (AnnotTerm.mkAppN (.bvar (cA.2 + (d.k - 1 - c))) (d.absE ψ c j))) ∧
      denoteMeta m.acval env ψ (d.nP + d.k) (d.nfFF c j)
        = some (mkPisAV abN (AnnotTerm.mkAppN (.bvar (cA.2 + (d.k - 1 - c))) (d.absE ψ c j))) ∧
      abD.length = cA.2 ∧ abN.length = cA.2 ∧
      abD.map (fun x => (x.1, x.2.1)) = abN.map (fun x => (x.1, x.2.1)) ∧
      abN.map (·.2.2) = d.absF ψ c j ∧
      FieldsEqOn V (d.holeCtx ψ).reverse (abD.map (·.2.2)) (d.absF ψ c j)

/-- **The reading fact crosses a cons** the stored type crosses. -/
theorem BlockAbsRead.cross {env : (Env md)} {m : EnvModel V env} {d : BlockData md V} {lps : List LevelParam}
    {c j : Nat} {cA : (ConstantVal md) × Nat} (h : BlockAbsRead m d lps c j cA)
    {c₀ : (ConstantInfo md)} {B : (LevelParam → Nat) → AnnotTerm}
    (hfresh : env.find? c₀.name = none) (hat : ∀ e : (Expr md), ConsCrossAt c₀ e)
    (hcb : ConstsBound env cA.1.type)
    (m₂ : EnvModel V ⟨c₀ :: env.consts⟩) (hac : m₂.acval = acvalWith m.acval c₀.name B) :
    BlockAbsRead m₂ d lps c j cA := by
  obtain ⟨hnb, A, hA, hr⟩ := h
  refine ⟨ConstsBound.mono_cons hnb, A, hA, fun ψ => ?_⟩
  obtain ⟨abD, abN, hab, habN, hl, hlN, hbits, habF, hEq⟩ := hr ψ
  refine ⟨abD, abN, ?_, ?_, hl, hlN, hbits, habF, hEq⟩
  · rw [hac]
    exact denoteMeta_cons_mono hfresh (hat A) ψ _ (canonOf_constsBound hcb (.inl ⟨_, _, _, hA⟩)) hab
  · rw [hac]
    exact denoteMeta_cons_mono hfresh (hat _) ψ _ hnb habN


end Ix.Kernel.Model
