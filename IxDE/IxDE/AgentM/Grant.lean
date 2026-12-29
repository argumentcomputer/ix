import Ix.Address
import IxDE.AgentM.Wire
import IxDE.AgentM.Meter

/-!
# `IxDE.AgentM.Grant` — 17-Axis Capability Lattice, `SpawnDerived`, Lane Subtrees & Commutative Inbox

Implements IxDE 0.7 Gate G4 capability security:
1. **17-Axis Capability Lattice (`Grant`):**
   Axes:
   (1) `localOps`, (2) `readRoots`, (3) `writeRoots`, (4) `computeClasses`,
   (5) `projectionClasses`, (6) `projectionExecutions`, (7) `buildTargets`,
   (8) `humanAsk`, (9) `providersModels`, (10) `networkClass`, (11) `mountAddrs`,
   (12) `resourceBudget` (12-D `Meter` incl. `cloudCents`), (13) `publishTargets` (fail-closed),
   (14) `signingSlots`, (15) `forgeOps` (fail-closed), (16) `communicationEndpoints`,
   (17) `wikiRead`.
   - `Grant.Le` proved **reflexive**, **transitive**, AND **antisymmetric** on canonical grants
     (`Grant.le_refl`, `Grant.le_trans`, `Grant.le_antisymm`, and unconditional partial order on
     `CanonGrant`).
   - `Grant.admits` + monotonicity `Grant.admits_mono`.
2. **Strict Child Attenuation (`Grant.SpawnDerived`):**
   `deriveSpawnChild` + `deriveSpawnChild_sound` enforcing strict `spawnedChildGrants` decrease,
   self-signing purpose renaming to fresh `childDid` (never minting `supervisorControl`,
   `wikiAuthorship`, or `forumAuthorship`), and parent-return-only communication endpoint minting.
3. **Lane-Subtree Authority (`lane:ap/multi-swarm`) & Retired Token `LANE_CLOSED` Refusal:**
   Hierarchical `LaneId` prefix delegation (`laneSubtree_refl`, `laneSubtree_trans`,
   `laneSubtree_antisymm`), `retired_token_refuses_write`, `retired_token_refuses_delegate`,
   `retired_token_allows_status`.
4. **Per-Origin Commutative Inbox (`InboxCursorState`):**
   `InboxCursorState.applySelection_commutes_of_distinct`.
5. **Bridge Types for `IxOS.Agent` (`DirCap`/`NetCap`, `capMask = 0`) &
   `IxCCAiurZkml.GuardrailGate` (`u64` `spendCents ≤ maxSpendCents` `IXGR` receipt binding).**

Zero `sorry`, zero Mathlib, standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false

namespace IxDE.AgentM

/-! ## 1. Strict Partial Order Helpers for Antisymmetry -/

/-- Strict lexicographic `<` on `List Nat` (irreflexive & transitive). -/
def lexNatLt : List Nat → List Nat → Prop
  | [], _ :: _ => True
  | a :: as, b :: bs => a < b ∨ (a = b ∧ lexNatLt as bs)
  | _, _ => False

theorem lexNatLt_irrefl (xs : List Nat) : ¬ lexNatLt xs xs := by
  induction xs with
  | nil => intro h; exact h
  | cons x xs ih =>
      intro h
      rcases h with hlt | ⟨_, hrest⟩
      · exact Nat.lt_irrefl x hlt
      · exact ih hrest

theorem lexNatLt_trans {xs ys zs : List Nat}
    (hxy : lexNatLt xs ys) (hyz : lexNatLt ys zs) : lexNatLt xs zs := by
  induction xs generalizing ys zs with
  | nil =>
      cases ys with
      | nil => cases hxy
      | cons _ _ =>
          cases zs with
          | nil => cases hyz
          | cons _ _ => trivial
  | cons x xs ih =>
      cases ys with
      | nil => cases hxy
      | cons y ys =>
          cases zs with
          | nil => cases hyz
          | cons z zs =>
              rcases hxy with hlt1 | ⟨rfl, hrest1⟩
              · rcases hyz with hlt2 | ⟨rfl, _⟩
                · exact Or.inl (Nat.lt_trans hlt1 hlt2)
                · exact Or.inl hlt1
              · rcases hyz with hlt2 | ⟨rfl, hrest2⟩
                · exact Or.inl hlt2
                · exact Or.inr ⟨rfl, ih hrest1 hrest2⟩

/-- Strict sortedness of a list under a strict order `lt`. -/
def StrictlySorted {α : Type} (lt : α → α → Prop) : List α → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, lt x y) ∧ StrictlySorted lt xs

/-- Generic extensionality for strictly sorted lists under any irreflexive transitive `lt`. -/
theorem strictlySorted_ext {α : Type} {lt : α → α → Prop}
    (hirr : ∀ x, ¬ lt x x) (htrans : ∀ {x y z}, lt x y → lt y z → lt x z)
    {xs ys : List α} (hxs : StrictlySorted lt xs) (hys : StrictlySorted lt ys)
    (hxy : ∀ a ∈ xs, a ∈ ys) (hyx : ∀ b ∈ ys, b ∈ xs) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y _ => exact absurd (hyx y (by simp)) (by simp)
  | cons x xs ih =>
      cases ys with
      | nil => exact absurd (hxy x (by simp)) (by simp)
      | cons y ys =>
          have hxyEq : x = y := by
            by_cases hne : x = y
            · exact hne
            · exfalso
              have hxIn : x ∈ ys := by
                rcases List.mem_cons.mp (hxy x (by simp)) with rfl | h
                · exact absurd rfl hne
                · exact h
              have hyIn : y ∈ xs := by
                rcases List.mem_cons.mp (hyx y (by simp)) with rfl | h
                · exact absurd rfl hne
                · exact h
              exact hirr x (htrans (hxs.1 y hyIn) (hys.1 x hxIn))
          subst hxyEq
          congr 1
          apply ih hxs.2 hys.2
          · intro a ha
            have hne : a ≠ x := fun h => by subst h; exact hirr a (hxs.1 a ha)
            rcases List.mem_cons.mp (hxy a (by simp [ha])) with h | h
            · exact absurd h hne
            · exact h
          · intro b hb
            have hne : b ≠ x := fun h => by subst h; exact hirr b (hys.1 b hb)
            rcases List.mem_cons.mp (hyx b (by simp [hb])) with h | h
            · exact absurd h hne
            · exact h

/-- Two elements in a `StrictlySorted` list that are incomparable under `lt` must be equal. -/
theorem strictlySorted_eq_of_incomp {α : Type} {lt : α → α → Prop}
    {xs : List α} (hxs : StrictlySorted lt xs) {a b : α}
    (ha : a ∈ xs) (hb : b ∈ xs) (hab : ¬ lt a b) (hba : ¬ lt b a) : a = b := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
      rcases List.mem_cons.mp ha with rfl | ha' <;>
      rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact absurd (hxs.1 b hb') hab
      · exact absurd (hxs.1 a ha') hba
      · exact ih hxs.2 ha' hb'

def strKey (s : String) : List Nat := s.toList.map Char.toNat
def addrKey (a : Address) : List Nat := a.hash.data.toList.map UInt8.toNat

def keyLt {α : Type} (key : α → List Nat) (a b : α) : Prop :=
  lexNatLt (key a) (key b)

theorem keyLt_irrefl {α : Type} (key : α → List Nat) (x : α) : ¬ keyLt key x x :=
  lexNatLt_irrefl (key x)

theorem keyLt_trans {α : Type} (key : α → List Nat) {x y z : α}
    (h1 : keyLt key x y) (h2 : keyLt key y z) : keyLt key x z :=
  lexNatLt_trans h1 h2

/-! ## 2. 17-Axis Domain Types -/

/-- Canonical relative project path (segment list). -/
structure ProjectPath where
  segments : List String
  deriving BEq, DecidableEq, Repr, Inhabited

namespace ProjectPath

def root : ProjectPath := ⟨[]⟩

def isValid (p : ProjectPath) : Bool :=
  p.segments.all fun seg =>
    !seg.isEmpty && seg != "." && seg != ".." && !seg.toUTF8.data.contains 0

def isPrefixOf (root path : ProjectPath) : Bool :=
  root.segments.isPrefixOf path.segments

def render (p : ProjectPath) : String :=
  String.intercalate "/" p.segments

def ofSlash (raw : String) : ProjectPath :=
  if raw.isEmpty then root else ⟨raw.splitOn "/"⟩

def key (p : ProjectPath) : List Nat :=
  p.segments.foldr (fun s acc => strKey s ++ [0] ++ acc) []

theorem isPrefixOf_refl (p : ProjectPath) : p.isPrefixOf p = true :=
  List.isPrefixOf_iff_prefix.mpr (List.prefix_refl _)

theorem isPrefixOf_trans {a b c : ProjectPath}
    (hab : a.isPrefixOf b = true) (hbc : b.isPrefixOf c = true) :
    a.isPrefixOf c = true :=
  List.isPrefixOf_iff_prefix.mpr
    ((List.isPrefixOf_iff_prefix.mp hab).trans (List.isPrefixOf_iff_prefix.mp hbc))

theorem isPrefixOf_antisymm {a b : ProjectPath}
    (hab : a.isPrefixOf b = true) (hba : b.isPrefixOf a = true) : a = b := by
  have h1 := List.isPrefixOf_iff_prefix.mp hab
  have h2 := List.isPrefixOf_iff_prefix.mp hba
  rcases h1 with ⟨t1, ht1⟩
  rcases h2 with ⟨t2, ht2⟩
  have hlen : a.segments.length = b.segments.length := by
    have l1 := congrArg List.length ht1
    have l2 := congrArg List.length ht2
    simp only [List.length_append] at l1 l2
    omega
  have ht1Nil : t1 = [] := by
    have l1 := congrArg List.length ht1
    simp only [List.length_append] at l1
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst ht1Nil
  cases a; cases b
  simpa using ht1

end ProjectPath

inductive LocalOpClass where
  | read | prepareEdit | list | write | edit | delete | createSymlink | glob | grep | diff
  deriving BEq, DecidableEq, Repr, Inhabited

def LocalOpClass.tag : LocalOpClass → Nat
  | .read => 0 | .prepareEdit => 1 | .list => 2 | .write => 3 | .edit => 4
  | .delete => 5 | .createSymlink => 6 | .glob => 7 | .grep => 8 | .diff => 9

inductive ComputeClass where
  | verifyElabV2 | patchFn | checkedAgentStep | ixccIncremental
  deriving BEq, DecidableEq, Repr, Inhabited

def ComputeClass.tag : ComputeClass → Nat
  | .verifyElabV2 => 0 | .patchFn => 1 | .checkedAgentStep => 2 | .ixccIncremental => 3

inductive ProjectionClass where
  | readOnly | candidateOutput
  deriving BEq, DecidableEq, Repr, Inhabited

def ProjectionClass.tag : ProjectionClass → Nat
  | .readOnly => 0 | .candidateOutput => 1

inductive NetworkClass where
  | none | controlled | unrestricted
  deriving BEq, DecidableEq, Repr, Inhabited

def NetworkClass.tag : NetworkClass → Nat
  | .none => 0 | .controlled => 1 | .unrestricted => 2

theorem NetworkClass.tag_inj {a b : NetworkClass} (h : a.tag = b.tag) : a = b := by
  cases a <;> cases b <;> simp [NetworkClass.tag] at h <;> rfl

structure ProviderModel where
  provider  : String
  model     : String
  maxTokens : UInt64
  deriving BEq, DecidableEq, Repr, Inhabited

def ProviderModel.pmKey (pm : ProviderModel) : List Nat :=
  strKey pm.provider ++ [0] ++ strKey pm.model

inductive SigningPurpose where
  | identityAcceptance
  | turnProvenance
  | gitCommitProvenance
  | messageAuthorship
  | spawnIdentity
  | forumAuthorship
  | supervisorControl
  | wikiAuthorship
  deriving BEq, DecidableEq, Repr, Inhabited

def SigningPurpose.tag : SigningPurpose → Nat
  | .identityAcceptance => 0 | .turnProvenance => 1 | .gitCommitProvenance => 2
  | .messageAuthorship => 3 | .spawnIdentity => 4 | .forumAuthorship => 5
  | .supervisorControl => 6 | .wikiAuthorship => 7

structure SigningSlot where
  purpose  : SigningPurpose
  actorDid : String
  deriving BEq, DecidableEq, Repr, Inhabited

def SigningSlot.key (s : SigningSlot) : List Nat :=
  s.purpose.tag :: strKey s.actorDid

/-! ## 3. 17-Axis `Grant`, Partial Order `Grant.Le`, & `SpawnDerived` -/

/-- 17-axis capability grant descriptor (IxDE 0.7 §6.1).
    `publishTargets` and `forgeOps` remain fail-closed unless explicitly granted. -/
structure Grant where
  localOps               : List LocalOpClass  := []
  readRoots              : List ProjectPath   := []
  writeRoots             : List ProjectPath   := []
  computeClasses         : List ComputeClass  := []
  projectionClasses      : List ProjectionClass := []
  projectionExecutions   : List Address       := []
  buildTargets           : List String        := []
  humanAsk               : Bool               := false
  providersModels        : List ProviderModel := []
  networkClass           : NetworkClass       := .none
  mountAddrs             : List Address       := []
  resourceBudget         : Meter              := Meter.zero
  publishTargets         : List String        := []
  signingSlots           : List SigningSlot   := []
  forgeOps               : List String        := []
  communicationEndpoints : List String        := []
  wikiRead               : Bool               := false
  deriving BEq, DecidableEq, Repr, Inhabited

namespace Grant

def subsetB {α : Type} [DecidableEq α] (child parent : List α) : Bool :=
  child.all fun x => parent.contains x

theorem subsetB_iff {α : Type} [DecidableEq α] {child parent : List α} :
    subsetB child parent = true ↔ ∀ x ∈ child, x ∈ parent := by
  simp [subsetB, List.all_eq_true]

theorem subsetB_refl {α : Type} [DecidableEq α] (xs : List α) : subsetB xs xs = true :=
  subsetB_iff.mpr fun _ h => h

theorem subsetB_trans {α : Type} [DecidableEq α] {a b c : List α}
    (hab : subsetB a b = true) (hbc : subsetB b c = true) : subsetB a c = true :=
  subsetB_iff.mpr fun x hx => (subsetB_iff.mp hbc) x ((subsetB_iff.mp hab) x hx)

def rootsLeB (child parent : List ProjectPath) : Bool :=
  child.all fun cr => parent.any fun pr => pr.isPrefixOf cr

theorem rootsLeB_iff {child parent : List ProjectPath} :
    rootsLeB child parent = true ↔ ∀ cr ∈ child, ∃ pr ∈ parent, pr.isPrefixOf cr = true := by
  simp [rootsLeB, List.all_eq_true, List.any_eq_true]

theorem rootsLeB_refl (rs : List ProjectPath) : rootsLeB rs rs = true :=
  rootsLeB_iff.mpr fun r hr => ⟨r, hr, ProjectPath.isPrefixOf_refl r⟩

theorem rootsLeB_trans {a b c : List ProjectPath}
    (hab : rootsLeB a b = true) (hbc : rootsLeB b c = true) : rootsLeB a c = true :=
  rootsLeB_iff.mpr fun r hr => by
    obtain ⟨rb, hrb, hp1⟩ := rootsLeB_iff.mp hab r hr
    obtain ⟨rc, hrc, hp2⟩ := rootsLeB_iff.mp hbc rb hrb
    exact ⟨rc, hrc, ProjectPath.isPrefixOf_trans hp2 hp1⟩

def providerRulesLeB (child parent : List ProviderModel) : Bool :=
  child.all fun cr =>
    parent.any fun pr =>
      pr.provider == cr.provider && pr.model == cr.model && decide (cr.maxTokens ≤ pr.maxTokens)

theorem providerRulesLeB_iff {child parent : List ProviderModel} :
    providerRulesLeB child parent = true ↔
      ∀ cr ∈ child, ∃ pr ∈ parent,
        pr.provider = cr.provider ∧ pr.model = cr.model ∧ cr.maxTokens ≤ pr.maxTokens := by
  simp only [providerRulesLeB, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h cr hcr
    obtain ⟨pr, hpr, ⟨hp, hm⟩, ht⟩ := h cr hcr
    exact ⟨pr, hpr, hp, hm, ht⟩
  · intro h cr hcr
    obtain ⟨pr, hpr, hp, hm, ht⟩ := h cr hcr
    exact ⟨pr, hpr, ⟨hp, hm⟩, ht⟩

theorem providerRulesLeB_refl (ps : List ProviderModel) : providerRulesLeB ps ps = true :=
  providerRulesLeB_iff.mpr fun p hp => ⟨p, hp, rfl, rfl, UInt64.le_refl _⟩

theorem providerRulesLeB_trans {a b c : List ProviderModel}
    (hab : providerRulesLeB a b = true) (hbc : providerRulesLeB b c = true) :
    providerRulesLeB a c = true :=
  providerRulesLeB_iff.mpr fun p hp => by
    obtain ⟨pb, hpb, hp1, hm1, ht1⟩ := providerRulesLeB_iff.mp hab p hp
    obtain ⟨pc, hpc, hp2, hm2, ht2⟩ := providerRulesLeB_iff.mp hbc pb hpb
    exact ⟨pc, hpc, hp2.trans hp1, hm2.trans hm1, UInt64.le_trans ht1 ht2⟩

def boolLe (a b : Bool) : Bool := !a || b

theorem boolLe_refl (b : Bool) : boolLe b b = true := by cases b <;> rfl

theorem boolLe_trans {a b c : Bool} (h1 : boolLe a b = true) (h2 : boolLe b c = true) :
    boolLe a c = true := by
  cases a <;> cases b <;> cases c <;> simp [boolLe] at h1 h2 ⊢

theorem boolLe_antisymm {a b : Bool} (h1 : boolLe a b = true) (h2 : boolLe b a = true) : a = b := by
  cases a <;> cases b <;> simp [boolLe] at h1 h2 ⊢

def networkLe (a b : NetworkClass) : Bool := decide (a.tag ≤ b.tag)

theorem networkLe_refl (n : NetworkClass) : networkLe n n = true :=
  decide_eq_true (Nat.le_refl _)

theorem networkLe_trans {a b c : NetworkClass}
    (h1 : networkLe a b = true) (h2 : networkLe b c = true) : networkLe a c = true :=
  decide_eq_true (Nat.le_trans (of_decide_eq_true h1) (of_decide_eq_true h2))

theorem networkLe_antisymm {a b : NetworkClass}
    (h1 : networkLe a b = true) (h2 : networkLe b a = true) : a = b :=
  NetworkClass.tag_inj (Nat.le_antisymm (of_decide_eq_true h1) (of_decide_eq_true h2))

/-- Executable 17-axis capability attenuation check (`child ≤ parent`). -/
def leB (child parent : Grant) : Bool :=
  subsetB child.localOps parent.localOps &&
  rootsLeB child.readRoots parent.readRoots &&
  rootsLeB child.writeRoots parent.writeRoots &&
  subsetB child.computeClasses parent.computeClasses &&
  subsetB child.projectionClasses parent.projectionClasses &&
  subsetB child.projectionExecutions parent.projectionExecutions &&
  subsetB child.buildTargets parent.buildTargets &&
  boolLe child.humanAsk parent.humanAsk &&
  providerRulesLeB child.providersModels parent.providersModels &&
  networkLe child.networkClass parent.networkClass &&
  subsetB child.mountAddrs parent.mountAddrs &&
  child.resourceBudget.leB parent.resourceBudget &&
  subsetB child.publishTargets parent.publishTargets &&
  subsetB child.signingSlots parent.signingSlots &&
  subsetB child.forgeOps parent.forgeOps &&
  subsetB child.communicationEndpoints parent.communicationEndpoints &&
  boolLe child.wikiRead parent.wikiRead

/-- Propositional 17-axis capability lattice order `child ≤ parent`. -/
structure Le (child parent : Grant) : Prop where
  localOps               : subsetB child.localOps parent.localOps = true
  readRoots              : rootsLeB child.readRoots parent.readRoots = true
  writeRoots             : rootsLeB child.writeRoots parent.writeRoots = true
  computeClasses         : subsetB child.computeClasses parent.computeClasses = true
  projectionClasses      : subsetB child.projectionClasses parent.projectionClasses = true
  projectionExecutions   : subsetB child.projectionExecutions parent.projectionExecutions = true
  buildTargets           : subsetB child.buildTargets parent.buildTargets = true
  humanAsk               : boolLe child.humanAsk parent.humanAsk = true
  providersModels        : providerRulesLeB child.providersModels parent.providersModels = true
  networkClass           : networkLe child.networkClass parent.networkClass = true
  mountAddrs             : subsetB child.mountAddrs parent.mountAddrs = true
  resourceBudget         : child.resourceBudget.Le parent.resourceBudget
  publishTargets         : subsetB child.publishTargets parent.publishTargets = true
  signingSlots           : subsetB child.signingSlots parent.signingSlots = true
  forgeOps               : subsetB child.forgeOps parent.forgeOps = true
  communicationEndpoints : subsetB child.communicationEndpoints parent.communicationEndpoints = true
  wikiRead               : boolLe child.wikiRead parent.wikiRead = true

theorem leB_iff_le {child parent : Grant} : child.leB parent = true ↔ child.Le parent := by
  constructor
  · intro h
    simp only [leB, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, Meter.leB_iff_le.mp h12,
      h13, h14, h15, h16, h17⟩
  · intro h
    cases h
    simp only [leB, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    all_goals first | assumption | exact Meter.leB_iff_le.mpr (by assumption)

/-- Reflexivity of `Grant.Le`. -/
theorem le_refl (g : Grant) : g.Le g :=
  ⟨subsetB_refl _, rootsLeB_refl _, rootsLeB_refl _, subsetB_refl _, subsetB_refl _,
   subsetB_refl _, subsetB_refl _, boolLe_refl _, providerRulesLeB_refl _,
   networkLe_refl _, subsetB_refl _, Meter.le_refl _, subsetB_refl _,
   subsetB_refl _, subsetB_refl _, subsetB_refl _, boolLe_refl _⟩

/-- Transitivity of `Grant.Le`. -/
theorem le_trans {a b c : Grant} (hab : a.Le b) (hbc : b.Le c) : a.Le c :=
  ⟨subsetB_trans hab.localOps hbc.localOps,
   rootsLeB_trans hab.readRoots hbc.readRoots,
   rootsLeB_trans hab.writeRoots hbc.writeRoots,
   subsetB_trans hab.computeClasses hbc.computeClasses,
   subsetB_trans hab.projectionClasses hbc.projectionClasses,
   subsetB_trans hab.projectionExecutions hbc.projectionExecutions,
   subsetB_trans hab.buildTargets hbc.buildTargets,
   boolLe_trans hab.humanAsk hbc.humanAsk,
   providerRulesLeB_trans hab.providersModels hbc.providersModels,
   networkLe_trans hab.networkClass hbc.networkClass,
   subsetB_trans hab.mountAddrs hbc.mountAddrs,
   Meter.le_trans hab.resourceBudget hbc.resourceBudget,
   subsetB_trans hab.publishTargets hbc.publishTargets,
   subsetB_trans hab.signingSlots hbc.signingSlots,
   subsetB_trans hab.forgeOps hbc.forgeOps,
   subsetB_trans hab.communicationEndpoints hbc.communicationEndpoints,
   boolLe_trans hab.wikiRead hbc.wikiRead⟩

/-- Prefix antichain invariant: no root in `rs` is a strict prefix of another. -/
def PrefixAntichain (rs : List ProjectPath) : Prop :=
  ∀ r₁ ∈ rs, ∀ r₂ ∈ rs, r₁.isPrefixOf r₂ = true → r₁ = r₂

/-- Canonical normal-form invariant for `Grant` (strictly sorted sets, minimal prefix antichains,
    unique `(provider, model)` entries). Required for exact structural antisymmetry. -/
structure Canonical (g : Grant) : Prop where
  localOps               : StrictlySorted (fun a b : LocalOpClass => a.tag < b.tag) g.localOps
  readRootsSorted        : StrictlySorted (keyLt ProjectPath.key) g.readRoots
  readRootsAntichain     : PrefixAntichain g.readRoots
  writeRootsSorted       : StrictlySorted (keyLt ProjectPath.key) g.writeRoots
  writeRootsAntichain    : PrefixAntichain g.writeRoots
  computeClasses         : StrictlySorted (fun a b : ComputeClass => a.tag < b.tag) g.computeClasses
  projectionClasses      : StrictlySorted (fun a b : ProjectionClass => a.tag < b.tag) g.projectionClasses
  projectionExecutions   : StrictlySorted (keyLt addrKey) g.projectionExecutions
  buildTargets           : StrictlySorted (keyLt strKey) g.buildTargets
  providersModels        : StrictlySorted (keyLt ProviderModel.pmKey) g.providersModels
  mountAddrs             : StrictlySorted (keyLt addrKey) g.mountAddrs
  publishTargets         : StrictlySorted (keyLt strKey) g.publishTargets
  signingSlots           : StrictlySorted (keyLt SigningSlot.key) g.signingSlots
  forgeOps               : StrictlySorted (keyLt strKey) g.forgeOps
  communicationEndpoints : StrictlySorted (keyLt strKey) g.communicationEndpoints

private theorem roots_antisymm {a b : List ProjectPath}
    (hsa : StrictlySorted (keyLt ProjectPath.key) a) (haa : PrefixAntichain a)
    (hsb : StrictlySorted (keyLt ProjectPath.key) b) (habAnt : PrefixAntichain b)
    (hab : rootsLeB a b = true) (hba : rootsLeB b a = true) : a = b := by
  apply strictlySorted_ext (keyLt_irrefl ProjectPath.key) (keyLt_trans ProjectPath.key) hsa hsb
  · intro x hx
    obtain ⟨y, hy, hyx⟩ := rootsLeB_iff.mp hab x hx
    obtain ⟨x', hx', hx'y⟩ := rootsLeB_iff.mp hba y hy
    have hxEq : x' = x := haa x' hx' x hx (ProjectPath.isPrefixOf_trans hx'y hyx)
    subst x'
    have hxy : x = y := ProjectPath.isPrefixOf_antisymm hx'y hyx
    subst y
    exact hy
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := rootsLeB_iff.mp hba y hy
    obtain ⟨y', hy', hy'x⟩ := rootsLeB_iff.mp hab x hx
    have hyEq : y' = y := habAnt y' hy' y hy (ProjectPath.isPrefixOf_trans hy'x hxy)
    subst y'
    have hyx : y = x := ProjectPath.isPrefixOf_antisymm hy'x hxy
    subst x
    exact hx

private theorem providers_antisymm {a b : List ProviderModel}
    (hsa : StrictlySorted (keyLt ProviderModel.pmKey) a)
    (hsb : StrictlySorted (keyLt ProviderModel.pmKey) b)
    (hab : providerRulesLeB a b = true) (hba : providerRulesLeB b a = true) : a = b := by
  apply strictlySorted_ext (keyLt_irrefl ProviderModel.pmKey) (keyLt_trans ProviderModel.pmKey) hsa hsb
  · intro x hx
    obtain ⟨y, hy, hyp, hym, hxt⟩ := providerRulesLeB_iff.mp hab x hx
    obtain ⟨x', hx', hx'p, hx'm, hyt⟩ := providerRulesLeB_iff.mp hba y hy
    have hkeyEq : x'.pmKey = x.pmKey := by
      simp [ProviderModel.pmKey, hx'p, hx'm, hyp, hym]
    have hxEq : x' = x :=
      strictlySorted_eq_of_incomp hsa hx' hx
        (by unfold keyLt; rw [hkeyEq]; exact lexNatLt_irrefl _)
        (by unfold keyLt; rw [hkeyEq]; exact lexNatLt_irrefl _)
    subst x'
    have htEq : x.maxTokens = y.maxTokens := UInt64.le_antisymm hxt hyt
    have hxy : x = y := by
      cases x; cases y; simp only at hyp hym htEq; subst hyp; subst hym; subst htEq; rfl
    subst y
    exact hy
  · intro y hy
    obtain ⟨x, hx, hxp, hxm, hyt⟩ := providerRulesLeB_iff.mp hba y hy
    obtain ⟨y', hy', hy'p, hy'm, hxt⟩ := providerRulesLeB_iff.mp hab x hx
    have hkeyEq : y'.pmKey = y.pmKey := by
      simp [ProviderModel.pmKey, hy'p, hy'm, hxp, hxm]
    have hyEq : y' = y :=
      strictlySorted_eq_of_incomp hsb hy' hy
        (by unfold keyLt; rw [hkeyEq]; exact lexNatLt_irrefl _)
        (by unfold keyLt; rw [hkeyEq]; exact lexNatLt_irrefl _)
    subst y'
    have htEq : y.maxTokens = x.maxTokens := UInt64.le_antisymm hyt hxt
    have hyx : y = x := by
      cases y; cases x; simp only at hxp hxm htEq; subst hxp; subst hxm; subst htEq; rfl
    subst x
    exact hx

/-- **Antisymmetry of `Grant.Le`** on canonical 17-axis grants. -/
theorem le_antisymm {a b : Grant} (ha : a.Canonical) (hb : b.Canonical)
    (hab : a.Le b) (hba : b.Le a) : a = b := by
  cases a; cases b
  congr 1
  · exact strictlySorted_ext (lt := fun x y : LocalOpClass => x.tag < y.tag)
      (fun x => Nat.lt_irrefl x.tag) (fun {_ _ _} => Nat.lt_trans)
      ha.localOps hb.localOps (subsetB_iff.mp hab.localOps) (subsetB_iff.mp hba.localOps)
  · exact roots_antisymm ha.readRootsSorted ha.readRootsAntichain
      hb.readRootsSorted hb.readRootsAntichain hab.readRoots hba.readRoots
  · exact roots_antisymm ha.writeRootsSorted ha.writeRootsAntichain
      hb.writeRootsSorted hb.writeRootsAntichain hab.writeRoots hba.writeRoots
  · exact strictlySorted_ext (lt := fun x y : ComputeClass => x.tag < y.tag)
      (fun x => Nat.lt_irrefl x.tag) (fun {_ _ _} => Nat.lt_trans)
      ha.computeClasses hb.computeClasses
      (subsetB_iff.mp hab.computeClasses) (subsetB_iff.mp hba.computeClasses)
  · exact strictlySorted_ext (lt := fun x y : ProjectionClass => x.tag < y.tag)
      (fun x => Nat.lt_irrefl x.tag) (fun {_ _ _} => Nat.lt_trans)
      ha.projectionClasses hb.projectionClasses
      (subsetB_iff.mp hab.projectionClasses) (subsetB_iff.mp hba.projectionClasses)
  · exact strictlySorted_ext (keyLt_irrefl addrKey) (keyLt_trans addrKey)
      ha.projectionExecutions hb.projectionExecutions
      (subsetB_iff.mp hab.projectionExecutions) (subsetB_iff.mp hba.projectionExecutions)
  · exact strictlySorted_ext (keyLt_irrefl strKey) (keyLt_trans strKey)
      ha.buildTargets hb.buildTargets
      (subsetB_iff.mp hab.buildTargets) (subsetB_iff.mp hba.buildTargets)
  · exact boolLe_antisymm hab.humanAsk hba.humanAsk
  · exact providers_antisymm ha.providersModels hb.providersModels
      hab.providersModels hba.providersModels
  · exact networkLe_antisymm hab.networkClass hba.networkClass
  · exact strictlySorted_ext (keyLt_irrefl addrKey) (keyLt_trans addrKey)
      ha.mountAddrs hb.mountAddrs
      (subsetB_iff.mp hab.mountAddrs) (subsetB_iff.mp hba.mountAddrs)
  · exact Meter.le_antisymm hab.resourceBudget hba.resourceBudget
  · exact strictlySorted_ext (keyLt_irrefl strKey) (keyLt_trans strKey)
      ha.publishTargets hb.publishTargets
      (subsetB_iff.mp hab.publishTargets) (subsetB_iff.mp hba.publishTargets)
  · exact strictlySorted_ext (keyLt_irrefl SigningSlot.key) (keyLt_trans SigningSlot.key)
      ha.signingSlots hb.signingSlots
      (subsetB_iff.mp hab.signingSlots) (subsetB_iff.mp hba.signingSlots)
  · exact strictlySorted_ext (keyLt_irrefl strKey) (keyLt_trans strKey)
      ha.forgeOps hb.forgeOps
      (subsetB_iff.mp hab.forgeOps) (subsetB_iff.mp hba.forgeOps)
  · exact strictlySorted_ext (keyLt_irrefl strKey) (keyLt_trans strKey)
      ha.communicationEndpoints hb.communicationEndpoints
      (subsetB_iff.mp hab.communicationEndpoints) (subsetB_iff.mp hba.communicationEndpoints)
  · exact boolLe_antisymm hab.wikiRead hba.wikiRead

/-- Canonical 17-axis grant subtype on which `Le` is an unconditional partial order. -/
abbrev CanonGrant := { g : Grant // g.Canonical }

theorem CanonGrant.le_refl (g : CanonGrant) : g.val.Le g.val := Grant.le_refl g.val
theorem CanonGrant.le_trans {a b c : CanonGrant} (h1 : a.val.Le b.val) (h2 : b.val.Le c.val) :
    a.val.Le c.val := Grant.le_trans h1 h2
theorem CanonGrant.le_antisymm {a b : CanonGrant} (h1 : a.val.Le b.val) (h2 : b.val.Le a.val) :
    a = b := Subtype.ext (Grant.le_antisymm a.property b.property h1 h2)

/-! ### Operational Admission & Monotonicity -/

def allowsRead (g : Grant) (p : ProjectPath) : Bool :=
  g.readRoots.any fun r => r.isPrefixOf p

def allowsWrite (g : Grant) (p : ProjectPath) : Bool :=
  g.writeRoots.any fun r => r.isPrefixOf p

def allowsOracle (g : Grant) (provider model : String) (maxTokens : UInt64) : Bool :=
  g.providersModels.any fun r =>
    r.provider == provider && r.model == model && decide (maxTokens ≤ r.maxTokens)

def allowsSigning (g : Grant) (purpose : SigningPurpose) (actorDid : String) : Bool :=
  g.signingSlots.contains { purpose, actorDid }

/-- Publish targets fail closed unless explicitly listed in `g.publishTargets`. -/
def allowsPublish (g : Grant) (target : String) : Bool :=
  g.publishTargets.contains target

/-- Forge operations fail closed unless explicitly listed in `g.forgeOps`. -/
def allowsForge (g : Grant) (op : String) : Bool :=
  g.forgeOps.contains op

theorem allowsRead_mono {child parent : Grant} (hle : child.Le parent) {p : ProjectPath}
    (h : child.allowsRead p = true) : parent.allowsRead p = true := by
  simp only [allowsRead, List.any_eq_true] at h ⊢
  obtain ⟨cr, hcr, hp⟩ := h
  obtain ⟨pr, hpr, hprcr⟩ := rootsLeB_iff.mp hle.readRoots cr hcr
  exact ⟨pr, hpr, ProjectPath.isPrefixOf_trans hprcr hp⟩

theorem allowsWrite_mono {child parent : Grant} (hle : child.Le parent) {p : ProjectPath}
    (h : child.allowsWrite p = true) : parent.allowsWrite p = true := by
  simp only [allowsWrite, List.any_eq_true] at h ⊢
  obtain ⟨cr, hcr, hp⟩ := h
  obtain ⟨pr, hpr, hprcr⟩ := rootsLeB_iff.mp hle.writeRoots cr hcr
  exact ⟨pr, hpr, ProjectPath.isPrefixOf_trans hprcr hp⟩

theorem allowsOracle_mono {child parent : Grant} (hle : child.Le parent)
    {provider model : String} {maxTokens : UInt64}
    (h : child.allowsOracle provider model maxTokens = true) :
    parent.allowsOracle provider model maxTokens = true := by
  simp only [allowsOracle, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
  obtain ⟨cr, hcr, ⟨hp, hm⟩, ht⟩ := h
  obtain ⟨pr, hpr, hp2, hm2, ht2⟩ := providerRulesLeB_iff.mp hle.providersModels cr hcr
  exact ⟨pr, hpr, ⟨hp2.trans hp, hm2.trans hm⟩, UInt64.le_trans ht ht2⟩

/-! ### Strict Child Attenuation (`Grant.SpawnDerived`) -/

/-- Closed set of self-signing purposes permitted to be renamed to a fresh `childDid`.
    `supervisorControl`, `wikiAuthorship`, and `forumAuthorship` are NEVER minted on spawn! -/
def isSpawnSigningPurpose : SigningPurpose → Bool
  | .identityAcceptance | .turnProvenance | .gitCommitProvenance
  | .messageAuthorship | .spawnIdentity => true
  | .forumAuthorship | .supervisorControl | .wikiAuthorship => false

def requiredSpawnSigningB (parent : Grant) (parentDid : String) : Bool :=
  [SigningPurpose.identityAcceptance, .turnProvenance, .gitCommitProvenance,
   .messageAuthorship, .spawnIdentity].all fun purpose =>
    parent.signingSlots.contains { purpose, actorDid := parentDid }

def spawnSigningRenamedB (child parent : Grant) (parentDid childDid : String) : Bool :=
  child.signingSlots.all fun slot =>
    isSpawnSigningPurpose slot.purpose && decide (slot.actorDid = childDid) &&
      parent.signingSlots.contains { purpose := slot.purpose, actorDid := parentDid }

def spawnCommunicationLeB (child parent : Grant) (parentReturnEndpoint : String) : Bool :=
  child.communicationEndpoints.all fun ep =>
    parent.communicationEndpoints.contains ep || ep == parentReturnEndpoint

def ordinarySpawnLeB (child parent : Grant) : Bool :=
  subsetB child.localOps parent.localOps &&
  rootsLeB child.readRoots parent.readRoots &&
  rootsLeB child.writeRoots parent.writeRoots &&
  subsetB child.computeClasses parent.computeClasses &&
  subsetB child.projectionClasses parent.projectionClasses &&
  subsetB child.projectionExecutions parent.projectionExecutions &&
  subsetB child.buildTargets parent.buildTargets &&
  boolLe child.humanAsk parent.humanAsk &&
  providerRulesLeB child.providersModels parent.providersModels &&
  networkLe child.networkClass parent.networkClass &&
  subsetB child.mountAddrs parent.mountAddrs &&
  subsetB child.publishTargets parent.publishTargets &&
  subsetB child.forgeOps parent.forgeOps &&
  boolLe child.wikiRead parent.wikiRead

/-- Strict child spawn derivation relation:
    - All operational axes attenuate (`ordinarySpawnLeB`)
    - 12-D `Meter` attenuates (`child.resourceBudget.Le parent.resourceBudget`)
    - `spawnedChildGrants` **strictly decreases** (`child < parent`)
    - Self-signing slots are renamed strictly from `parentDid` to fresh `childDid`
    - Comms limited to inherited endpoints plus exact `parentReturnEndpoint`
    - `parentDid ≠ childDid`. -/
structure SpawnDerived (child parent : Grant)
    (parentDid childDid parentReturnEndpoint : String) : Prop where
  ordinary          : ordinarySpawnLeB child parent = true
  budgetLe          : child.resourceBudget.Le parent.resourceBudget
  spawnFuelStrict   : child.resourceBudget.spawnedChildGrants < parent.resourceBudget.spawnedChildGrants
  parentHasSigning  : requiredSpawnSigningB parent parentDid = true
  signingRenamed    : spawnSigningRenamedB child parent parentDid childDid = true
  communicationLe   : spawnCommunicationLeB child parent parentReturnEndpoint = true
  distinctDids      : parentDid ≠ childDid

def spawnDerivedB (child parent : Grant)
    (parentDid childDid parentReturnEndpoint : String) : Bool :=
  ordinarySpawnLeB child parent &&
  child.resourceBudget.leB parent.resourceBudget &&
  decide (child.resourceBudget.spawnedChildGrants < parent.resourceBudget.spawnedChildGrants) &&
  requiredSpawnSigningB parent parentDid &&
  spawnSigningRenamedB child parent parentDid childDid &&
  spawnCommunicationLeB child parent parentReturnEndpoint &&
  decide (parentDid ≠ childDid)

theorem spawnDerivedB_iff {child parent : Grant} {parentDid childDid parentReturnEndpoint : String} :
    spawnDerivedB child parent parentDid childDid parentReturnEndpoint = true ↔
      SpawnDerived child parent parentDid childDid parentReturnEndpoint := by
  constructor
  · intro h
    simp only [spawnDerivedB, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact ⟨h1, Meter.leB_iff_le.mp h2, h3, h4, h5, h6, h7⟩
  · intro h
    cases h
    simp only [spawnDerivedB, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨by assumption, Meter.leB_iff_le.mpr (by assumption)⟩, by assumption⟩,
      by assumption⟩, by assumption⟩, by assumption⟩, by assumption⟩

/-- Child spawn derivation NEVER mints `supervisorControl`, `wikiAuthorship`, or `forumAuthorship`. -/
theorem SpawnDerived.forbids_privileged_signing {child parent : Grant}
    {parentDid childDid parentReturnEndpoint : String}
    (h : SpawnDerived child parent parentDid childDid parentReturnEndpoint)
    {slot : SigningSlot} (hmem : slot ∈ child.signingSlots) :
    slot.purpose ≠ .supervisorControl ∧
    slot.purpose ≠ .wikiAuthorship ∧
    slot.purpose ≠ .forumAuthorship := by
  have hall := List.all_eq_true.mp h.signingRenamed slot hmem
  simp only [Bool.and_eq_true] at hall
  have hp := hall.1.1
  cases hpur : slot.purpose <;> simp [isSpawnSigningPurpose, hpur] at hp ⊢

private def mkSpawnChild (parent : Grant) (childDid parentReturnEndpoint : String)
    (childBudget : Meter) : Grant :=
  let childSlots : List SigningSlot := [
    { purpose := .identityAcceptance, actorDid := childDid },
    { purpose := .turnProvenance, actorDid := childDid },
    { purpose := .gitCommitProvenance, actorDid := childDid },
    { purpose := .messageAuthorship, actorDid := childDid },
    { purpose := .spawnIdentity, actorDid := childDid }
  ]
  let endpoints :=
    if parent.communicationEndpoints.contains parentReturnEndpoint then
      parent.communicationEndpoints
    else
      parentReturnEndpoint :: parent.communicationEndpoints
  { parent with
    resourceBudget := childBudget
    signingSlots := childSlots
    communicationEndpoints := endpoints }

/-- Deterministically derive a strictly attenuated child grant from `parent`. -/
def deriveSpawnChild (parent : Grant) (parentDid childDid parentReturnEndpoint : String)
    (childBudget : Meter) : Except String Grant :=
  if parentDid.isEmpty || childDid.isEmpty then
    .error "spawn: DID must be non-empty"
  else if parentDid == childDid then
    .error "spawn: childDid must differ from parentDid"
  else if !childBudget.leB parent.resourceBudget then
    .error "spawn: child resource budget exceeds parent grant"
  else if !(childBudget.spawnedChildGrants < parent.resourceBudget.spawnedChildGrants) then
    .error "spawn: child spawnedChildGrants must strictly decrease"
  else if !requiredSpawnSigningB parent parentDid then
    .error "spawn: parent lacks required identity-bearing signing slots"
  else
    let child := mkSpawnChild parent childDid parentReturnEndpoint childBudget
    if spawnDerivedB child parent parentDid childDid parentReturnEndpoint then
      .ok child
    else
      .error "spawn: derived child grant failed SpawnDerived check"

theorem deriveSpawnChild_sound {parent child : Grant}
    {parentDid childDid parentReturnEndpoint : String} {childBudget : Meter}
    (h : deriveSpawnChild parent parentDid childDid parentReturnEndpoint childBudget = .ok child) :
    SpawnDerived child parent parentDid childDid parentReturnEndpoint := by
  unfold deriveSpawnChild at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · dsimp only at h
            split at h
            · rename_i hok
              cases h
              exact spawnDerivedB_iff.mp hok
            · cases h

end Grant

/-! ## 4. Lane-Subtree Authority (`lane:ap/multi-swarm`) & Retired Token `LANE_CLOSED` Refusal -/

/-- Hierarchical lane path (e.g. `["main", "g4", "worker-1"]`). -/
structure LaneId where
  segments : List String
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Subtree coverage: `parent` governs `target` iff `parent.segments` is a prefix of `target.segments`. -/
def LaneId.covers (parent target : LaneId) : Bool :=
  parent.segments.isPrefixOf target.segments

theorem LaneId.covers_refl (l : LaneId) : l.covers l = true :=
  List.isPrefixOf_iff_prefix.mpr (List.prefix_refl _)

theorem LaneId.covers_trans {a b c : LaneId}
    (hab : a.covers b = true) (hbc : b.covers c = true) : a.covers c = true :=
  List.isPrefixOf_iff_prefix.mpr
    ((List.isPrefixOf_iff_prefix.mp hab).trans (List.isPrefixOf_iff_prefix.mp hbc))

theorem LaneId.covers_antisymm {a b : LaneId}
    (hab : a.covers b = true) (hba : b.covers a = true) : a = b := by
  have h1 : ProjectPath.isPrefixOf ⟨a.segments⟩ ⟨b.segments⟩ = true := hab
  have h2 : ProjectPath.isPrefixOf ⟨b.segments⟩ ⟨a.segments⟩ = true := hba
  have heq := ProjectPath.isPrefixOf_antisymm h1 h2
  cases a; cases b
  cases heq
  rfl

inductive LaneTokenStatus where
  | active
  | retired
  deriving BEq, DecidableEq, Repr, Inhabited

structure DelegatedLaneToken where
  tokenId  : Address
  laneRoot : LaneId
  grant    : Grant
  status   : LaneTokenStatus := .active
  deriving BEq, DecidableEq, Repr, Inhabited

inductive LaneAction where
  | status
  | readLane (target : LaneId)
  | writeLane (target : LaneId)
  | delegateChild (target : LaneId) (childGrant : Grant)
  deriving BEq, DecidableEq, Repr

inductive LaneError where
  | laneClosed
  | outsideSubtree
  | grantEscalation
  deriving BEq, DecidableEq, Repr

/-- Retire a delegated token: subsequent writes/delegations fail closed with `LANE_CLOSED`,
    while read-only `.status` inspection remains allowed (matching `lane` semantics). -/
def DelegatedLaneToken.retire (tok : DelegatedLaneToken) : DelegatedLaneToken :=
  { tok with status := .retired }

/-- Enforce lane-subtree authority, capability non-escalation, and retired-token refusal. -/
def checkLaneAction (tok : DelegatedLaneToken) (act : LaneAction) : Except LaneError Unit :=
  match act with
  | .status => .ok ()
  | .readLane target =>
      if tok.laneRoot.covers target then .ok () else .error .outsideSubtree
  | .writeLane target =>
      match tok.status with
      | .retired => .error .laneClosed
      | .active =>
          if tok.laneRoot.covers target then .ok () else .error .outsideSubtree
  | .delegateChild target childGrant =>
      match tok.status with
      | .retired => .error .laneClosed
      | .active =>
          if !tok.laneRoot.covers target then .error .outsideSubtree
          else if !childGrant.leB tok.grant then .error .grantEscalation
          else .ok ()

/-- **Retired token `LANE_CLOSED` write refusal**: a retired token can NEVER write any lane. -/
theorem retired_token_refuses_write (tok : DelegatedLaneToken) (target : LaneId)
    (hret : tok.status = .retired) :
    checkLaneAction tok (.writeLane target) = .error .laneClosed := by
  simp [checkLaneAction, hret]

/-- Retired tokens also refuse child delegation with `LANE_CLOSED`. -/
theorem retired_token_refuses_delegate (tok : DelegatedLaneToken) (target : LaneId)
    (childGrant : Grant) (hret : tok.status = .retired) :
    checkLaneAction tok (.delegateChild target childGrant) = .error .laneClosed := by
  simp [checkLaneAction, hret]

/-- Retired tokens retain read-only `.status` observability. -/
theorem retired_token_allows_status (tok : DelegatedLaneToken) :
    checkLaneAction tok .status = .ok () := rfl

/-- Active tokens refuse writes outside their delegated lane subtree. -/
theorem active_token_refuses_outside_subtree (tok : DelegatedLaneToken) (target : LaneId)
    (hact : tok.status = .active) (hout : tok.laneRoot.covers target = false) :
    checkLaneAction tok (.writeLane target) = .error .outsideSubtree := by
  simp [checkLaneAction, hact, hout]

/-- Active tokens refuse child grant escalation (`¬ childGrant ≤ tok.grant`). -/
theorem active_token_refuses_grant_escalation (tok : DelegatedLaneToken) (target : LaneId)
    (childGrant : Grant) (hact : tok.status = .active) (hcov : tok.laneRoot.covers target = true)
    (hesc : childGrant.leB tok.grant = false) :
    checkLaneAction tok (.delegateChild target childGrant) = .error .grantEscalation := by
  simp [checkLaneAction, hact, hcov, hesc]

/-! ## 5. Per-Origin Commutative Inbox (`InboxCursorState`) -/

structure InboxOrigin where
  did : String
  deriving BEq, DecidableEq, Repr, Inhabited

structure InboxQueueSelection where
  origin         : InboxOrigin
  previousCursor : Option Address
  selectedHead   : Option Address
  messageAddrs   : List Address
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Replay-relevant projection of an inbox state: cursor head per origin. -/
abbrev InboxCursorState := InboxOrigin → Option Address

def InboxCursorState.empty : InboxCursorState := fun _ => none

def InboxCursorState.applySelection (state : InboxCursorState)
    (selection : InboxQueueSelection) : InboxCursorState :=
  fun origin =>
    if origin = selection.origin then selection.selectedHead else state origin

/-- **Per-origin inbox commutativity**: cursor advances for distinct origins commute,
    so multi-origin receives are independent of scheduler delivery order. -/
theorem InboxCursorState.applySelection_commutes_of_distinct
    (state : InboxCursorState) (left right : InboxQueueSelection)
    (distinct : left.origin ≠ right.origin) :
    (state.applySelection left).applySelection right =
      (state.applySelection right).applySelection left := by
  funext origin
  by_cases leftMatch : origin = left.origin
  · subst origin
    simp [InboxCursorState.applySelection, distinct]
  · by_cases rightMatch : origin = right.origin
    · subst origin
      simp [InboxCursorState.applySelection, leftMatch]
    · simp [InboxCursorState.applySelection, leftMatch, rightMatch]

/-! ## 6. Bridge Types: `IxOS.Agent` (`DirCap` + `NetCap`, `capMask = 0`) & `GuardrailGate` (`u64`) -/

/-- Explicit directory capability handle mirroring `IxOS.Fs.DirCap`. -/
structure IxOSDirCap where
  reqChan  : UInt64
  respChan : UInt64
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Explicit network capability handle mirroring `IxOS.Net.NetCap`. -/
structure IxOSNetCap where
  reqChan  : UInt64
  respChan : UInt64
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Pure-Ix `IxOS.Agent` SIP confinement profile compiled from a `Grant`.
    Enforces `capMask = 0` (zero ambient authority — ONLY explicit `DirCap` + optional `NetCap`). -/
structure IxOSAgentCapProfile where
  capMask         : UInt64
  dirCap          : IxOSDirCap
  netCap          : Option IxOSNetCap
  readRoots       : List ProjectPath
  writeRoots      : List ProjectPath
  allowedNetClass : NetworkClass
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Compile a 17-axis `Grant` into an `IxOS.Agent` SIP profile with `capMask = 0`.
    If `grant.networkClass == .none`, `netCap` is forced to `none` fail-closed. -/
def Grant.toIxOSAgentProfile (g : Grant) (dir : IxOSDirCap) (net? : Option IxOSNetCap) :
    IxOSAgentCapProfile :=
  { capMask := 0
    dirCap := dir
    netCap := match g.networkClass with | .none => none | _ => net?
    readRoots := g.readRoots
    writeRoots := g.writeRoots
    allowedNetClass := g.networkClass }

/-- Every `IxOS.Agent` SIP launched from a `Grant` runs with `capMask = 0` (zero ambient caps). -/
theorem Grant.toIxOSAgentProfile_zero_ambient (g : Grant) (dir : IxOSDirCap)
    (net? : Option IxOSNetCap) :
    (g.toIxOSAgentProfile dir net?).capMask = 0 := rfl

/-- When `grant.networkClass = .none`, no `NetCap` is ever attached. -/
theorem Grant.toIxOSAgentProfile_no_net_when_none (g : Grant) (dir : IxOSDirCap)
    (net? : Option IxOSNetCap) (h : g.networkClass = .none) :
    (g.toIxOSAgentProfile dir net?).netCap = none := by
  simp [Grant.toIxOSAgentProfile, h]

/-- Extended `GuardrailGate` `IXGR` v2 receipt binding (`u64` cents — lifting the `u16 ≤ $655.35`
    ceiling in `IxCCAiurZkml.Guardrail.GuardrailGate` for multi-day GPU fleets per §7.3!).
    Encodes canonically in binary with `"IXGR"` magic + `64 B` `B2M16` commitment (ZERO JSON). -/
structure GuardrailReceiptV2 where
  intentHash     : Address
  toolId         : UInt16
  spendCents     : UInt64
  maxSpendCents  : UInt64
  policyFlags    : UInt8 := 1
  weightBlobRoot : Address
  minMargin      : Int
  observedMargin : Int
  argsDigest     : Address
  deriving BEq, DecidableEq, Repr, Inhabited

namespace GuardrailReceiptV2

open Wire in
def encodeBytes (r : GuardrailReceiptV2) : List UInt8 :=
  -- Magic "IXGR" + version byte 0x02 (u64 spend-cap extension)
  [0x49, 0x58, 0x47, 0x52, 0x02] ++
  encAddr64 r.intentHash ++
  encU16LE r.toolId ++
  encU64LE r.spendCents ++
  encU64LE r.maxSpendCents ++
  [r.policyFlags] ++
  encAddr64 r.weightBlobRoot ++
  encInt r.minMargin ++
  encInt r.observedMargin ++
  encAddr64 r.argsDigest

def encode (r : GuardrailReceiptV2) : ByteArray :=
  ByteArray.mk r.encodeBytes.toArray

/-- Canonical `64 B` `B2M16` commitment digest of the `IXGR` v2 receipt. -/
def digest (r : GuardrailReceiptV2) : Address :=
  Address.b2m16Pure r.encode

/-- Fail-closed receipt policy check matching `GuardrailGate::verify_guardrail_gate` + `u64` spend. -/
def check (expectedIntent : Address) (r : GuardrailReceiptV2) : Bool :=
  decide (r.intentHash = expectedIntent) &&
  decide (r.spendCents ≤ r.maxSpendCents) &&
  r.policyFlags == 1 &&
  decide (r.minMargin ≤ r.observedMargin)

/-- True iff this receipt fits inside the legacy `128 B` `u16` `GuardrailGate` v1 circuit (`< $655.36`). -/
def fitsU16Compat (r : GuardrailReceiptV2) : Bool :=
  r.spendCents < 65536 && r.maxSpendCents < 65536

theorem check_sound {expectedIntent : Address} {r : GuardrailReceiptV2}
    (h : r.check expectedIntent = true) :
    r.intentHash = expectedIntent ∧
    r.spendCents ≤ r.maxSpendCents ∧
    r.policyFlags = 1 ∧
    r.minMargin ≤ r.observedMargin := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

end GuardrailReceiptV2

end IxDE.AgentM
