module

public import IxCK.Kernel.CheckerBase
public import IxCK.Kernel.Inductives.PosDefs

@[expose] public section

/-!
# Positivity of an inductive block

The installer's positivity decision, and everything it reads:

* the occurrence test at the block's whole member list
  (`Expr.mentionsAnyConst`, memoized by `@[csimp]`);
* positivity through containers (`nestPos`): one walk, over the kernel's own
  `whnf`, whose root frame is the block itself (`nestRoot`) and whose container
  case recurses into the container's constructors at the concrete
  instantiation;
* the normal form the walk records for each constructor (`NestCtorNf`), which
  the recursor stage reads.

The walk's vocabulary (contexts, keys, holes, the crest abstraction and
`nestInstType`) is in `Inductives/PosDefs.lean`. The install runs the walk on the
stored constructors, and the model inverts that run; nothing else classifies a
field.
-/

variable {md : Mode}

namespace Ix.Kernel


/-! ## `mentionsAnyConst`: the positivity walk's question at k names -/

/-- Does any of the constants `names` occur in `e`?  A syntactic walk
(`fvar` annotations included; a `.proj` node names its structure) —
`Expr.mentionsConst` at a list, so that the k-ary positivity walk does
ONE traversal per field domain and not one per member. -/
def Expr.mentionsAnyConst (names : List (Key md)) : (Expr md) → Bool
  | .bvar _ | .sort _ | .lit _ => false
  | .const n _ => names.contains n
  | .fvar _ ty => ty.mentionsAnyConst names
  | .app f a => f.mentionsAnyConst names || a.mentionsAnyConst names
  | .lam ty b _ | .forallE ty b _ => ty.mentionsAnyConst names || b.mentionsAnyConst names
  | .letE ty v b _ =>
    ty.mentionsAnyConst names || v.mentionsAnyConst names || b.mentionsAnyConst names
  | .proj s _ e => names.contains s || e.mentionsAnyConst names

/-! ### `mentionsAnyConst`, memoized

`Expr.mentionsConst`'s arrangement (`IxCK/Kernel/Inductives/StructParts.lean`):
the tree walk does not finish on a DAG-shared field type, the memoized
walk is swapped in by `@[csimp]`, and the pure definition stays what
every proof consumes.  The memo is keyed by the node and dropped after
each call (the answer depends on `names`). -/

/-- The memo's invariant: every recorded answer is the real one. -/
def MentionsAnyMemoInv (names : List (Key md)) (memo : Std.HashMap (Expr md) Bool) : Prop :=
  ∀ (k : (Expr md)) (r : Bool), memo[k]? = some r → r = k.mentionsAnyConst names

theorem MentionsAnyMemoInv.empty {names : List (Key md)} : MentionsAnyMemoInv names {} := by
  intro k r h; simp at h

theorem MentionsAnyMemoInv.insert {names : List (Key md)} {memo : Std.HashMap (Expr md) Bool}
    (hm : MentionsAnyMemoInv names memo) {e : (Expr md)} {r : Bool}
    (heq : r = e.mentionsAnyConst names) :
    MentionsAnyMemoInv names (memo.insert e r) := by
  intro e' r' hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i hbeq
    cases hk
    rw [← eq_of_beq hbeq]
    exact heq
  · exact hm e' r' hk

/-- Memoized `mentionsAnyConst`. -/
def Expr.mentionsAnyGo (names : List (Key md)) (memo : Std.HashMap (Expr md) Bool) :
    (Expr md) → Bool × Std.HashMap (Expr md) Bool
  | .bvar _ => (false, memo)
  | .sort _ => (false, memo)
  | .lit _ => (false, memo)
  | .const n _ => (names.contains n, memo)
  | e =>
    match memo[e]? with
    | some r => (r, memo)
    | none =>
      let (r, memo) : Bool × Std.HashMap (Expr md) Bool :=
        match e with
        | .fvar _ ty => mentionsAnyGo names memo ty
        | .app f a =>
          let (b₁, memo) := mentionsAnyGo names memo f
          let (b₂, memo) := mentionsAnyGo names memo a
          (b₁ || b₂, memo)
        | .lam ty body _ =>
          let (b₁, memo) := mentionsAnyGo names memo ty
          let (b₂, memo) := mentionsAnyGo names memo body
          (b₁ || b₂, memo)
        | .forallE ty body _ =>
          let (b₁, memo) := mentionsAnyGo names memo ty
          let (b₂, memo) := mentionsAnyGo names memo body
          (b₁ || b₂, memo)
        | .letE ty val body _ =>
          let (b₁, memo) := mentionsAnyGo names memo ty
          let (b₂, memo) := mentionsAnyGo names memo val
          let (b₃, memo) := mentionsAnyGo names memo body
          (b₁ || b₂ || b₃, memo)
        | .proj s _ sub =>
          let (b, memo) := mentionsAnyGo names memo sub
          (names.contains s || b, memo)
        | e => (e.mentionsAnyConst names, memo)
      (r, memo.insert e r)

/-- **The memoized walk is `mentionsAnyConst`.** -/
theorem Expr.mentionsAnyGo_spec {names : List (Key md)} :
    ∀ (e : (Expr md)) (memo : Std.HashMap (Expr md) Bool), MentionsAnyMemoInv names memo →
      (mentionsAnyGo names memo e).1 = e.mentionsAnyConst names ∧
        MentionsAnyMemoInv names (mentionsAnyGo names memo e).2 := by
  intro e
  induction e with
  | bvar i => intro memo hm; exact ⟨rfl, hm⟩
  | sort u => intro memo hm; exact ⟨rfl, hm⟩
  | const n us => intro memo hm; exact ⟨rfl, hm⟩
  | lit l => intro memo hm; exact ⟨rfl, hm⟩
  | fvar i ty ih =>
    intro memo hm
    rw [mentionsAnyGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit).symm ▸ rfl, hm⟩
    · obtain ⟨h1, h2⟩ := ih memo hm
      refine ⟨by simp [mentionsAnyConst, h1], ?_⟩
      exact h2.insert (by simp [mentionsAnyConst, h1])
  | app a b iha ihb =>
    intro memo hm
    rw [mentionsAnyGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit).symm ▸ rfl, hm⟩
    · obtain ⟨h1, h2⟩ := iha memo hm
      obtain ⟨h3, h4⟩ := ihb _ h2
      refine ⟨by simp [mentionsAnyConst, h1, h3], ?_⟩
      exact h4.insert (by simp [mentionsAnyConst, h1, h3])
  | lam ty body bi iht ihb =>
    intro memo hm
    rw [mentionsAnyGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit).symm ▸ rfl, hm⟩
    · obtain ⟨h1, h2⟩ := iht memo hm
      obtain ⟨h3, h4⟩ := ihb _ h2
      refine ⟨by simp [mentionsAnyConst, h1, h3], ?_⟩
      exact h4.insert (by simp [mentionsAnyConst, h1, h3])
  | forallE ty body bi iht ihb =>
    intro memo hm
    rw [mentionsAnyGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit).symm ▸ rfl, hm⟩
    · obtain ⟨h1, h2⟩ := iht memo hm
      obtain ⟨h3, h4⟩ := ihb _ h2
      refine ⟨by simp [mentionsAnyConst, h1, h3], ?_⟩
      exact h4.insert (by simp [mentionsAnyConst, h1, h3])
  | letE ty val body _ iht ihv ihb =>
    intro memo hm
    rw [mentionsAnyGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit).symm ▸ rfl, hm⟩
    · obtain ⟨h1, h2⟩ := iht memo hm
      obtain ⟨h3, h4⟩ := ihv _ h2
      obtain ⟨h5, h6⟩ := ihb _ h4
      refine ⟨by simp [mentionsAnyConst, h1, h3, h5], ?_⟩
      exact h6.insert (by simp [mentionsAnyConst, h1, h3, h5])
  | proj s i sub ih =>
    intro memo hm
    rw [mentionsAnyGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit).symm ▸ rfl, hm⟩
    · obtain ⟨h1, h2⟩ := ih memo hm
      refine ⟨by simp [mentionsAnyConst, h1], ?_⟩
      exact h2.insert (by simp [mentionsAnyConst, h1])

/-- The executed `mentionsAnyConst` (one memoized DAG walk). -/
def Expr.mentionsAnyConstFast (names : List (Key md)) (e : (Expr md)) : Bool :=
  (mentionsAnyGo names {} e).1

@[csimp] theorem Expr.mentionsAnyConst_eq_mentionsAnyConstFast :
    @Expr.mentionsAnyConst = @Expr.mentionsAnyConstFast := by
  funext md names e
  exact (mentionsAnyGo_spec e {} MentionsAnyMemoInv.empty).1.symm

/-- Which member of the block a head expression names, at the block's
own level parameters (Lean's `m_ind_cnsts` lookup): `none` at any
other head, INCLUDING a member's constant at other levels.  The
recogniser's constructor grouping reads it (`ctorMember?`). -/
def memberIdxAt? (names : List (Key md)) (lvls : List Level) : (Expr md) → Option Nat
  | .const n us => if us == lvls then names.findIdx? (· == n) else none
  | _ => none


section Nested

variable {m : Type -> Type} [Monad m] [MonadExcept (CheckError md) m]

/-- The occurrence walk, memoised on the node. -/
def Expr.nestOccGo (names : List (Key md)) (lo hi : Nat) (memo : Std.HashMap (Expr md) Bool) :
    (Expr md) → Bool × Std.HashMap (Expr md) Bool
  | .bvar _ => (false, memo)
  | .sort _ => (false, memo)
  | .lit _ => (false, memo)
  | .fvar i _ => (decide (lo ≤ i ∧ i < hi), memo)
  | .const n _ => (names.contains n, memo)
  | e =>
    match memo[e]? with
    | some r => (r, memo)
    | none =>
      let (r, memo) : Bool × Std.HashMap (Expr md) Bool :=
        match e with
        | .app f a =>
          let (b₁, memo) := nestOccGo names lo hi memo f
          if b₁ then (true, memo) else nestOccGo names lo hi memo a
        | .lam ty body _ =>
          let (b₁, memo) := nestOccGo names lo hi memo ty
          if b₁ then (true, memo) else nestOccGo names lo hi memo body
        | .forallE ty body _ =>
          let (b₁, memo) := nestOccGo names lo hi memo ty
          if b₁ then (true, memo) else nestOccGo names lo hi memo body
        | .letE ty val body _ =>
          let (b₁, memo) := nestOccGo names lo hi memo ty
          if b₁ then (true, memo) else
          let (b₂, memo) := nestOccGo names lo hi memo val
          if b₂ then (true, memo) else nestOccGo names lo hi memo body
        | .proj _ _ sub => nestOccGo names lo hi memo sub
        | _ => (false, memo)
      (r, memo.insert e r)

/-- The memo's invariant: every recorded answer is the real one. -/
def NestOccMemoInv (names : List (Key md)) (lo hi : Nat) (memo : Std.HashMap (Expr md) Bool) : Prop :=
  ∀ (k : (Expr md)) (v : Bool), memo[k]? = some v → v = Expr.nestOcc names lo hi k

theorem NestOccMemoInv.insert {names : List (Key md)} {lo hi : Nat} {memo : Std.HashMap (Expr md) Bool}
    (hm : NestOccMemoInv names lo hi memo) {e : (Expr md)} {r : Bool}
    (heq : r = e.nestOcc names lo hi) : NestOccMemoInv names lo hi (memo.insert e r) := by
  intro k v hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i hbeq
    cases hk
    rw [← eq_of_beq hbeq]
    exact heq
  · exact hm k v hk

/-- **The memoised walk is `nestOcc`.** -/
theorem Expr.nestOccGo_spec {names : List (Key md)} {lo hi : Nat} :
    ∀ (e : (Expr md)) {memo : Std.HashMap (Expr md) Bool}, NestOccMemoInv names lo hi memo →
      (e.nestOccGo names lo hi memo).1 = e.nestOcc names lo hi ∧
        NestOccMemoInv names lo hi (e.nestOccGo names lo hi memo).2 := by
  intro e
  induction e with
  | bvar i => intro memo hm; exact ⟨rfl, hm⟩
  | sort u => intro memo hm; exact ⟨rfl, hm⟩
  | lit l => intro memo hm; exact ⟨rfl, hm⟩
  | const n us => intro memo hm; exact ⟨rfl, hm⟩
  | fvar i ty _ => intro memo hm; exact ⟨rfl, hm⟩
  | app a b iha ihb =>
    intro memo hm
    rw [Expr.nestOccGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit), hm⟩
    · obtain ⟨h1, h2⟩ := iha hm
      obtain ⟨h3, h4⟩ := ihb h2
      dsimp only
      by_cases hb : (a.nestOccGo names lo hi memo).1 = true
      · rw [if_pos hb]
        have : Expr.nestOcc names lo hi (.app a b) = true := by
          simp [Expr.nestOcc, ← h1, hb]
        exact ⟨this.symm, h2.insert this.symm⟩
      · rw [if_neg hb]
        have ha : a.nestOcc names lo hi = false := by rw [← h1]; simpa using hb
        have : Expr.nestOcc names lo hi (.app a b) = (b.nestOccGo names lo hi (a.nestOccGo names lo hi memo).2).1 := by
          simp [Expr.nestOcc, ha, h3]
        exact ⟨this.symm, h4.insert this.symm⟩
  | lam ty body mm iht ihb =>
    intro memo hm
    rw [Expr.nestOccGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit), hm⟩
    · obtain ⟨h1, h2⟩ := iht hm
      obtain ⟨h3, h4⟩ := ihb h2
      dsimp only
      by_cases hb : (ty.nestOccGo names lo hi memo).1 = true
      · rw [if_pos hb]
        have : Expr.nestOcc names lo hi (.lam ty body mm) = true := by
          simp [Expr.nestOcc, ← h1, hb]
        exact ⟨this.symm, h2.insert this.symm⟩
      · rw [if_neg hb]
        have ha : ty.nestOcc names lo hi = false := by rw [← h1]; simpa using hb
        have : Expr.nestOcc names lo hi (.lam ty body mm) = (body.nestOccGo names lo hi (ty.nestOccGo names lo hi memo).2).1 := by
          simp [Expr.nestOcc, ha, h3]
        exact ⟨this.symm, h4.insert this.symm⟩
  | forallE ty body mm iht ihb =>
    intro memo hm
    rw [Expr.nestOccGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit), hm⟩
    · obtain ⟨h1, h2⟩ := iht hm
      obtain ⟨h3, h4⟩ := ihb h2
      dsimp only
      by_cases hb : (ty.nestOccGo names lo hi memo).1 = true
      · rw [if_pos hb]
        have : Expr.nestOcc names lo hi (.forallE ty body mm) = true := by
          simp [Expr.nestOcc, ← h1, hb]
        exact ⟨this.symm, h2.insert this.symm⟩
      · rw [if_neg hb]
        have ha : ty.nestOcc names lo hi = false := by rw [← h1]; simpa using hb
        have : Expr.nestOcc names lo hi (.forallE ty body mm)
            = (body.nestOccGo names lo hi (ty.nestOccGo names lo hi memo).2).1 := by
          simp [Expr.nestOcc, ha, h3]
        exact ⟨this.symm, h4.insert this.symm⟩
  | letE ty v body lm iht ihv ihb =>
    intro memo hm
    rw [Expr.nestOccGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit), hm⟩
    · obtain ⟨h1, h2⟩ := iht hm
      dsimp only
      by_cases hb : (ty.nestOccGo names lo hi memo).1 = true
      · rw [if_pos hb]
        have : Expr.nestOcc names lo hi (.letE ty v body lm) = true := by
          simp [Expr.nestOcc, ← h1, hb]
        exact ⟨this.symm, h2.insert this.symm⟩
      · rw [if_neg hb]
        have ha : ty.nestOcc names lo hi = false := by rw [← h1]; simpa using hb
        obtain ⟨h3, h4⟩ := ihv h2
        by_cases hb2 : (v.nestOccGo names lo hi (ty.nestOccGo names lo hi memo).2).1 = true
        · rw [if_pos hb2]
          have : Expr.nestOcc names lo hi (.letE ty v body lm) = true := by
            simp [Expr.nestOcc, ha, ← h3, hb2]
          exact ⟨this.symm, h4.insert this.symm⟩
        · rw [if_neg hb2]
          have hv : v.nestOcc names lo hi = false := by rw [← h3]; simpa using hb2
          obtain ⟨h5, h6⟩ := ihb h4
          have : Expr.nestOcc names lo hi (.letE ty v body lm)
              = (body.nestOccGo names lo hi
                (v.nestOccGo names lo hi (ty.nestOccGo names lo hi memo).2).2).1 := by
            simp [Expr.nestOcc, ha, hv, h5]
          exact ⟨this.symm, h6.insert this.symm⟩
  | proj s i sub ih =>
    intro memo hm
    rw [Expr.nestOccGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit), hm⟩
    · obtain ⟨h1, h2⟩ := ih hm
      dsimp only
      have : Expr.nestOcc names lo hi (.proj s i sub) = (sub.nestOccGo names lo hi memo).1 := by
        simp [Expr.nestOcc, h1]
      exact ⟨this.symm, h2.insert this.symm⟩

/-- `nestOccGo` from an empty memo: the executed `nestOcc`. -/
def Expr.nestOccFast (names : List (Key md)) (lo hi : Nat) (e : (Expr md)) : Bool :=
  (e.nestOccGo names lo hi {}).1

@[csimp] theorem Expr.nestOcc_eq_nestOccFast : @Expr.nestOcc = @Expr.nestOccFast := by
  funext md names lo hi e
  exact (Expr.nestOccGo_spec e (fun k v h => by simp at h)).1.symm

/-! ### The input-derived fuel

The walks that read a telescope THROUGH whnf (`nestPos`, and the
recursor stage's `targetWhnfPis`) recurse on an explicit fuel, one unit
per `Π` body and per container descent.  The fuel is derived from the
term the walk starts on: its DEPTH (the longest root-to-leaf path,
`fvar` annotations not descended) bounds every `Π` and every container
argument the term carries syntactically, so a telescope or a nesting
written out in the input never exhausts it; `fuelSlack` on top covers
what the syntax does not show — a container constructor's own fields
walked in a frame, a redex that reduces to a `Π` — and keeps the fuel
at or above 1024.  Running out DECLINES (it takes a
telescope that reduction manufactures beyond both).  No proof reads
the value: the functions' theorems hold at every fuel. -/

/-- The fuel's slack above the term's depth (see the section header). -/
def fuelSlack : Nat := 1024

/-- `Expr.depth`'s memoised walk: every node is visited once (the memo
is keyed by the node), so a DAG costs its distinct nodes, never its
unfolding. -/
def Expr.depthGo (memo : Std.HashMap (Expr md) Nat) : (Expr md) → Nat × Std.HashMap (Expr md) Nat
  | .bvar _ => (1, memo)
  | .fvar .. => (1, memo)
  | .sort _ => (1, memo)
  | .const .. => (1, memo)
  | .lit _ => (1, memo)
  | e =>
    match memo[e]? with
    | some r => (r, memo)
    | none =>
      let (r, memo) : Nat × Std.HashMap (Expr md) Nat :=
        match e with
        | .app f a =>
          let (d₁, memo) := depthGo memo f
          let (d₂, memo) := depthGo memo a
          (max d₁ d₂ + 1, memo)
        | .lam ty body _ | .forallE ty body _ =>
          let (d₁, memo) := depthGo memo ty
          let (d₂, memo) := depthGo memo body
          (max d₁ d₂ + 1, memo)
        | .letE ty v body _ =>
          let (d₁, memo) := depthGo memo ty
          let (d₂, memo) := depthGo memo v
          let (d₃, memo) := depthGo memo body
          (max (max d₁ d₂) d₃ + 1, memo)
        | .proj _ _ x =>
          let (d, memo) := depthGo memo x
          (d + 1, memo)
        | _ => (1, memo)
      (r, memo.insert e r)

/-- A term's depth (the longest root-to-leaf path; `fvar` annotations
not descended), memoised. -/
def Expr.depth (e : (Expr md)) : Nat := (e.depthGo {}).1

/-- **The fuel of a walk through whnf** starting at `e`: its depth plus
the slack (see the section header). -/
def whnfWalkFuel (e : (Expr md)) : Nat := e.depth + fuelSlack

/-- A field kind with no container instantiation. -/
def NestFieldKind.flat : NestFieldKind → Bool
  | .ordinary | .recursive _ | .reflexive _ => true
  | _ => false

/-- **Every field of every constructor of every member is flat** (no
container instantiation): the reject-only conformance check's switch
(`checkBlockTail`: it has no container arm). -/
def nestKindsFlat (ks : List (List (List NestFieldKind))) : Bool :=
  ks.all (·.all (·.all NestFieldKind.flat))

/-- The run's state: the accepted instantiations (the cache, keyed by the
instantiation). -/
structure NestState (md : Mode) where
  keys : Array (NestKey md) := #[]
  /-- the instantiations whose frames are being walked (every group
  member at the key), outermost last: an instantiation walked at the
  EMPTY stack (`nestWalkStack`) is still in progress for the cycle check
  (`nestContKey`) -/
  active : List (NestKey md) := []
  /-- every derived node's constructors, normalised and read back
  (`NestCtorNf`), in walk order -/
  ctorNfs : Array (NestCtorNf md) := #[]
  deriving Inhabited

/-- What the run found: the accepted instantiations and every member
constructor's field kinds. -/
structure NestedPositivity (md : Mode) where
  keys : Array (NestKey md)
  kinds : List (List (List NestFieldKind))
  /-- every member constructor's normalised type, member-abstracted at the
  walk's context (the positivity function's output; the install stores
  the declared type) -/
  normals : List (List (Expr md)) := []
  /-- every derived node's constructors, normalised and read back
  (`NestState.ctorNfs`) -/
  ctorNfs : Array (NestCtorNf md) := #[]
  deriving Inhabited

/-- Lean's "non valid occurrence" (`check_positivity`). -/
def nestNonValid : (CheckError md) :=
  .invalid "nested positivity: non valid occurrence of the datatypes being declared"

/-- A container whose stored record lists a constructor not stored as its constructor
(`nestCtorsResolved`): no checked environment holds one. -/
def nestCtorsMissing : (CheckError md) :=
  .invalid "nested positivity: a container's stored record lists a constructor that is not \
    stored as its constructor"

/-! ### Reading a walked term back

A walked constructor's normal form is recorded for the recursor check
(`NestCtorNf`) in the recursor's representation: the members and
every frame's group back to their applications (`nestHoleImg`) — the
auxiliary constructor's type exactly as `restore_nested` writes it into
Lean's auxiliary recursor. -/

/-- The memo's invariant: every recorded answer is the real one. -/
def ReplaceFVarsMemoInv (f : Nat → Option (Expr md)) (memo : Std.HashMap (Expr md) (Expr md)) : Prop :=
  ∀ k v, memo[k]? = some v → v = Expr.replaceFVars f k

theorem ReplaceFVarsMemoInv.insert {f : Nat → Option (Expr md)} {memo : Std.HashMap (Expr md) (Expr md)}
    (hm : ReplaceFVarsMemoInv f memo) {e r : (Expr md)} (heq : r = Expr.replaceFVars f e) :
    ReplaceFVarsMemoInv f (memo.insert e r) := by
  intro k v hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i hbeq
    cases hk
    rw [← eq_of_beq hbeq]
    exact heq
  · exact hm k v hk

/-- Memoized `replaceFVars`. -/
def Expr.replaceFVarsGo (f : Nat → Option (Expr md)) (memo : Std.HashMap (Expr md) (Expr md)) :
    (Expr md) → (Expr md) × Std.HashMap (Expr md) (Expr md)
  | e@(.bvar _) => (e, memo)
  | e@(.sort _) => (e, memo)
  | e@(.lit _) => (e, memo)
  | e@(.const ..) => (e, memo)
  | .fvar i ty => ((f i).getD (.fvar i ty), memo)
  | e =>
    match memo[e]? with
    | some r => (r, memo)
    | none =>
      let (r, memo) : (Expr md) × Std.HashMap (Expr md) (Expr md) :=
        match e with
        | .app a b =>
          let (a', memo) := replaceFVarsGo f memo a
          let (b', memo) := replaceFVarsGo f memo b
          (.app a' b', memo)
        | .lam ty body m =>
          let (t, memo) := replaceFVarsGo f memo ty
          let (b, memo) := replaceFVarsGo f memo body
          (.lam t b m, memo)
        | .forallE ty body m =>
          let (t, memo) := replaceFVarsGo f memo ty
          let (b, memo) := replaceFVarsGo f memo body
          (.forallE t b m, memo)
        | .letE ty v body lm =>
          let (t, memo) := replaceFVarsGo f memo ty
          let (v', memo) := replaceFVarsGo f memo v
          let (b, memo) := replaceFVarsGo f memo body
          (.letE t v' b lm, memo)
        | .proj s i sub =>
          let (u, memo) := replaceFVarsGo f memo sub
          (.proj s i u, memo)
        | e => (e, memo)
      (r, memo.insert e r)

/-- **The memoized walk is `replaceFVars`.** -/
theorem Expr.replaceFVarsGo_spec {f : Nat → Option (Expr md)} :
    ∀ (e : (Expr md)) {memo : Std.HashMap (Expr md) (Expr md)}, ReplaceFVarsMemoInv f memo →
      (Expr.replaceFVarsGo f memo e).1 = Expr.replaceFVars f e ∧
        ReplaceFVarsMemoInv f (Expr.replaceFVarsGo f memo e).2 := by
  intro e
  induction e with
  | bvar i => intro memo hm; exact ⟨rfl, hm⟩
  | sort u => intro memo hm; exact ⟨rfl, hm⟩
  | lit l => intro memo hm; exact ⟨rfl, hm⟩
  | const n us => intro memo hm; exact ⟨rfl, hm⟩
  | fvar i ty _ => intro memo hm; exact ⟨rfl, hm⟩
  | app a b iha ihb =>
    intro memo hm
    rw [Expr.replaceFVarsGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit).symm ▸ rfl, hm⟩
    · obtain ⟨h1, h2⟩ := iha hm
      obtain ⟨h3, h4⟩ := ihb h2
      refine ⟨by simp [Expr.replaceFVars, h1, h3], ?_⟩
      exact h4.insert (by simp [Expr.replaceFVars, h1, h3])
  | lam ty body m iht ihb =>
    intro memo hm
    rw [Expr.replaceFVarsGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit).symm ▸ rfl, hm⟩
    · obtain ⟨h1, h2⟩ := iht hm
      obtain ⟨h3, h4⟩ := ihb h2
      refine ⟨by simp [Expr.replaceFVars, h1, h3], ?_⟩
      exact h4.insert (by simp [Expr.replaceFVars, h1, h3])
  | forallE ty body m iht ihb =>
    intro memo hm
    rw [Expr.replaceFVarsGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit).symm ▸ rfl, hm⟩
    · obtain ⟨h1, h2⟩ := iht hm
      obtain ⟨h3, h4⟩ := ihb h2
      refine ⟨by simp [Expr.replaceFVars, h1, h3], ?_⟩
      exact h4.insert (by simp [Expr.replaceFVars, h1, h3])
  | letE ty v body _ iht ihv ihb =>
    intro memo hm
    rw [Expr.replaceFVarsGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit).symm ▸ rfl, hm⟩
    · obtain ⟨h1, h2⟩ := iht hm
      obtain ⟨h3, h4⟩ := ihv h2
      obtain ⟨h5, h6⟩ := ihb h4
      refine ⟨by simp [Expr.replaceFVars, h1, h3, h5], ?_⟩
      exact h6.insert (by simp [Expr.replaceFVars, h1, h3, h5])
  | proj s i sub ih =>
    intro memo hm
    rw [Expr.replaceFVarsGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit).symm ▸ rfl, hm⟩
    · obtain ⟨h1, h2⟩ := ih hm
      refine ⟨by simp [Expr.replaceFVars, h1], ?_⟩
      exact h2.insert (by simp [Expr.replaceFVars, h1])

/-- The executed `replaceFVars` (one memoized DAG walk). -/
def Expr.replaceFVarsFast (f : Nat → Option (Expr md)) (e : (Expr md)) : (Expr md) :=
  (Expr.replaceFVarsGo f {} e).1

@[csimp] theorem Expr.replaceFVars_eq_replaceFVarsFast :
    @Expr.replaceFVars = @Expr.replaceFVarsFast := by
  funext md f e
  exact (Expr.replaceFVarsGo_spec e (fun k v h => by simp at h)).1.symm

/-! ### The whole-application abstraction

A frame abstracts its group (the root frame: the block's members) by
replacing every WHOLE application `c.{us} q⃗` — `c` a group member at the
frame's levels, applied to exactly the parameters — by the member's
hole, a family over the member's INDICES alone.  The replacement happens
BEFORE the constructor's parameters are instantiated, at the CANONICAL
variables (`nestCanonCrest`: parameter `i` the variable `i`, member `m`'s
hole the variable `n + m`, all annotated `Sort 0` — the form the model
records at the container's install); the key's parameters and the
frame's holes are then put in by one variable replacement (`nestCrest`).
A stored constructor passed Lean's uniform-occurrence check at its
own install (`nestUniform`), so every member occurrence in it is such an
application. -/

/-- The memo's invariant: every recorded answer is the real one. -/
def ReplaceAppsMemoInv (f : (Key md) → List Level → Option (Expr md)) (b n : Nat)
    (memo : Std.HashMap (Expr md) (Expr md)) : Prop :=
  ∀ k v, memo[k]? = some v → v = Expr.replaceApps f b n k

theorem ReplaceAppsMemoInv.insert {f : (Key md) → List Level → Option (Expr md)} {b n : Nat}
    {memo : Std.HashMap (Expr md) (Expr md)} (hm : ReplaceAppsMemoInv f b n memo) {e r : (Expr md)}
    (heq : r = Expr.replaceApps f b n e) : ReplaceAppsMemoInv f b n (memo.insert e r) := by
  intro k v hk
  rw [Std.HashMap.getElem?_insert] at hk
  split at hk
  · rename_i hbeq
    cases hk
    rw [← eq_of_beq hbeq]
    exact heq
  · exact hm k v hk

/-- The memoised `replaceApps`. -/
def Expr.replaceAppsGo (f : (Key md) → List Level → Option (Expr md)) (b n : Nat)
    (memo : Std.HashMap (Expr md) (Expr md)) : (Expr md) → (Expr md) × Std.HashMap (Expr md) (Expr md)
  | e@(.bvar _) => (e, memo)
  | e@(.sort _) => (e, memo)
  | e@(.lit _) => (e, memo)
  | e@(.fvar ..) => (e, memo)
  | .const c us => (((Expr.const c us).appHole? f b n).getD (.const c us), memo)
  | e =>
    match memo[e]? with
    | some r => (r, memo)
    | none =>
      let (r, memo) : (Expr md) × Std.HashMap (Expr md) (Expr md) :=
        match e with
        | .app a x =>
          match (Expr.app a x).appHole? f b n with
          | some h => (h, memo)
          | none =>
            let (a', memo) := replaceAppsGo f b n memo a
            let (x', memo) := replaceAppsGo f b n memo x
            (.app a' x', memo)
        | .lam t body m =>
          let (t', memo) := replaceAppsGo f b n memo t
          let (body', memo) := replaceAppsGo f b n memo body
          (.lam t' body' m, memo)
        | .forallE t body m =>
          let (t', memo) := replaceAppsGo f b n memo t
          let (body', memo) := replaceAppsGo f b n memo body
          (.forallE t' body' m, memo)
        | .letE t v body lm =>
          let (t', memo) := replaceAppsGo f b n memo t
          let (v', memo) := replaceAppsGo f b n memo v
          let (body', memo) := replaceAppsGo f b n memo body
          (.letE t' v' body' lm, memo)
        | .proj s i x =>
          let (x', memo) := replaceAppsGo f b n memo x
          (.proj s i x', memo)
        | e => (e, memo)
      (r, memo.insert e r)

/-- **The memoised walk is `replaceApps`.** -/
theorem Expr.replaceAppsGo_spec {f : (Key md) → List Level → Option (Expr md)} {b n : Nat} :
    ∀ (e : (Expr md)) {memo : Std.HashMap (Expr md) (Expr md)}, ReplaceAppsMemoInv f b n memo →
      (Expr.replaceAppsGo f b n memo e).1 = Expr.replaceApps f b n e ∧
        ReplaceAppsMemoInv f b n (Expr.replaceAppsGo f b n memo e).2 := by
  intro e
  induction e with
  | bvar i => intro memo hm; exact ⟨rfl, hm⟩
  | sort u => intro memo hm; exact ⟨rfl, hm⟩
  | lit l => intro memo hm; exact ⟨rfl, hm⟩
  | const c us => intro memo hm; exact ⟨rfl, hm⟩
  | fvar i ty _ => intro memo hm; exact ⟨rfl, hm⟩
  | app a x iha ihx =>
    intro memo hm
    rw [Expr.replaceAppsGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit).symm ▸ rfl, hm⟩
    · dsimp only
      split
      · rename_i h hh
        have : Expr.replaceApps f b n (.app a x) = h := by simp [Expr.replaceApps, hh]
        exact ⟨this.symm, hm.insert this.symm⟩
      · rename_i hh
        obtain ⟨h1, h2⟩ := iha hm
        obtain ⟨h3, h4⟩ := ihx h2
        have : Expr.replaceApps f b n (.app a x) = .app (Expr.replaceAppsGo f b n memo a).1
            (Expr.replaceAppsGo f b n (Expr.replaceAppsGo f b n memo a).2 x).1 := by
          simp [Expr.replaceApps, hh, h1, h3]
        exact ⟨this.symm, h4.insert this.symm⟩
  | lam t body m iht ihb =>
    intro memo hm
    rw [Expr.replaceAppsGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit).symm ▸ rfl, hm⟩
    · obtain ⟨h1, h2⟩ := iht hm
      obtain ⟨h3, h4⟩ := ihb h2
      refine ⟨by simp [Expr.replaceApps, h1, h3], ?_⟩
      exact h4.insert (by simp [Expr.replaceApps, h1, h3])
  | forallE t body m iht ihb =>
    intro memo hm
    rw [Expr.replaceAppsGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit).symm ▸ rfl, hm⟩
    · obtain ⟨h1, h2⟩ := iht hm
      obtain ⟨h3, h4⟩ := ihb h2
      refine ⟨by simp [Expr.replaceApps, h1, h3], ?_⟩
      exact h4.insert (by simp [Expr.replaceApps, h1, h3])
  | letE t v body _ iht ihv ihb =>
    intro memo hm
    rw [Expr.replaceAppsGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit).symm ▸ rfl, hm⟩
    · obtain ⟨h1, h2⟩ := iht hm
      obtain ⟨h3, h4⟩ := ihv h2
      obtain ⟨h5, h6⟩ := ihb h4
      refine ⟨by simp [Expr.replaceApps, h1, h3, h5], ?_⟩
      exact h6.insert (by simp [Expr.replaceApps, h1, h3, h5])
  | proj s i x ih =>
    intro memo hm
    rw [Expr.replaceAppsGo]
    split
    · rename_i r hhit
      exact ⟨(hm _ _ hhit).symm ▸ rfl, hm⟩
    · obtain ⟨h1, h2⟩ := ih hm
      refine ⟨by simp [Expr.replaceApps, h1], ?_⟩
      exact h2.insert (by simp [Expr.replaceApps, h1])

/-- The executed `replaceApps` (one memoised DAG walk). -/
def Expr.replaceAppsFast (f : (Key md) → List Level → Option (Expr md)) (b n : Nat) (e : (Expr md)) : (Expr md) :=
  (Expr.replaceAppsGo f b n {} e).1

@[csimp] theorem Expr.replaceApps_eq_replaceAppsFast :
    @Expr.replaceApps = @Expr.replaceAppsFast := by
  funext md f b n e
  exact (Expr.replaceAppsGo_spec e (fun k v h => by simp at h)).1.symm

/-- A constructor's field telescope `cur` (`nF` fields from field `j`),
each field through `rec` at its depth `base + j`, the field opened at the
variable `base + j`: the fields' kinds, the result (all fields opened)
and the state.  `err` is thrown at a telescope that is too short. -/
def nestFields
    (rec : List (NestHole md) → Nat → Nat → (Expr md) → (NestState md) → m (NestFieldKind × (Expr md) × (NestState md)))
    (prog : List (NestHole md)) (base : Nat) (err : (CheckError md)) :
    Nat → Nat → (Expr md) → (NestState md) →
      m (List NestFieldKind × List ((Expr md) × BinderMeta) × (Expr md) × (NestState md))
  | 0, _, cur, st => pure ([], [], cur, st)
  | nF + 1, j, cur, st =>
    match cur with
    | .forallE a b bm => do
      let (k, nd, st) ← rec prog (base + j) 0 a st
      let (ks, nds, res, st) ← nestFields rec prog base err nF (j + 1)
        (b.instantiate1 (.fvar (base + j) a)) st
      pure (k :: ks, (nd, bm) :: nds, res, st)
    | _ => throw err

/-- **A frame's constructors** — the ROOT frame's (the block's own,
`nestRoot`) and every container frame's (`nestFrame`) alike: each with
the frame's group abstracted
(`sub`), instantiated at `ds`, TYPED at the frame's context (the holes
typed by their formers — Lean types its auxiliary constructors; at
the root this is the typing of the member-abstracted constructor the
monotonicity proof reads; the frame's walk is read at a graded term),
its fields through `rec` at its instantiated type (the walk, fueled: a
container frame's is its enclosing walk one fuel lower, the root's is
fueled by the constructor, `nestRoot`)
above `hi`, the field-order check on the walked telescope (no later field and not the
result reads a non-ordinary field), its result
indices hole-free below `hi`, and its walked normal form recorded.  Returns every constructor's field kinds and walked normal form
(closed over its fields, holes kept) — the root's are the install's. -/
def nestCtors (ctx : (NestCtx md)) (ops : CheckerOps md m) (env : (Env md))
    (rec : (Expr md) → List (NestHole md) → Nat → Nat → (Expr md) → (NestState md) →
      m (NestFieldKind × (Expr md) × (NestState md)))
    (prog : List (NestHole md)) (hi : Nat) (us : List Level) (ds : List (Expr md)) (names : List (Key md))
    (holes : List (Expr md)) :
    List ((ConstantVal md) × Nat) → (NestState md) → m (List (List NestFieldKind × (Expr md)) × (NestState md))
  | [], st => pure ([], st)
  | (cv, nF) :: cs, st => do
    -- the constructor's level parameters are distinct (the substitution law
    -- instantiates them as the recorded reading does;
    -- every stored constant passed `checkConstantVal`'s own check)
    unless LevelParam.nodup cv.levelParams do
      throw (.invalid "nested positivity: invalid nested inductive datatype, its constructor \
        has a duplicate universe level parameter (Lean: duplicate universe level \
        parameter)")
    -- the container's constructor at the key, its group's WHOLE
    -- applications replaced by the holes BEFORE its parameters are
    -- instantiated (`nestCrest`), WITHOUT a β-step (Lean's
    -- `instantiate_pi_params`, `inductive.cpp` v4.34.0)
    let crest ← unwrapOr
      (nestCrest names us ds holes (cv.type.instantiateLevelParams cv.levelParams us))
      (.invalid "nested positivity: invalid nested inductive datatype, its constructor type \
        does not bind the parameters (Lean: ill-formed constructor)")
    let ty ← ops.inferType env hi crest
    let _ ← ops.ensureSort env hi ty
    let (ks, nds, cur, st) ← nestFields (rec crest) prog hi
      (.invalid "nested positivity: invalid nested inductive datatype, its constructor type \
        does not bind its fields (Lean: ill-formed constructor)") nF 0 crest st
    -- the field-order check on the instantiated constructor: no later field and not the result
    -- reads a field that is
    -- not ordinary (recursive, reflexive, nested or in progress) — on the
    -- walked (whnf'd) telescope.  Lean rejects every instance
    if (List.range nF).any (fun i => ks.getD i .ordinary != .ordinary &&
        structUsedLater (closeTelescope nds hi cur) 0 i) then
      throw (.invalid "nested positivity: non valid occurrence of the datatypes being \
        declared (a later field or the result depends on a recursive or nested field)")
    -- Lean's "invalid return type" on the instantiated constructor: its
    -- result is headed by its hole and no index mentions the block.  An
    -- index of a stored constructor's result may be one of the
    -- container's parameters (`Eq.refl : Eq a a`), so a container
    -- argument that mentions the block puts the block in an index
    -- (`PEqA` in `Tests/Ix/Kernel/NestedThroughBasis.lean`)
    unless nestResHead cur && cur.getAppArgs.all
        (fun x => !x.nestOcc ctx.names ctx.nP hi) do
      throw (.invalid "nested positivity: invalid return type — a constructor's result \
        index mentions the block")
    -- the constructor's walked normal form at the
    -- frame's key, read back (`NestCtorNf`)
    let st := { st with ctorNfs := st.ctorNfs.push (nestCtorNf ctx prog hi us ds cv nds cur) }
    let (os, st) ← nestCtors ctx ops env rec prog hi us ds names holes cs st
    pure ((ks, closeTelescope nds hi cur) :: os, st)

/-- The constructors of every container in `cs` (at one parameter
count), looked up (`nestContainer`). -/
def nestGroupCtors (ctx : (NestCtx md)) (nPc : Nat) :
    List (Key md) → m (List ((ConstantVal md) × Nat))
  | [] => pure []
  | c :: cs => do
    let q ← unwrapOr (nestContainer ctx c) nestNonValid
    unless nestCtorsResolved ctx.find? c do throw nestCtorsMissing
    let (nPc', ctors) := q
    unless nPc' == nPc || ctors.isEmpty do
      throw (.invalid "nested positivity: number of parameters mismatch in inductive \
        datatype declaration (a container's group)")
    let rest ← nestGroupCtors ctx nPc cs
    pure (ctors ++ rest)

/-- A frame's group grown by the named containers, each at the frame's
instantiation, its hole typed by its instantiated former. -/
def nestGrowGroup (ctx : (NestCtx md)) (hi : Nat) (us : List Level) (ds : List (Expr md)) :
    List (Key md) → List ((Key md) × (Expr md)) → m (List ((Key md) × (Expr md)))
  | [], grp => pure grp
  | c :: cs, grp => do
    let (_, cty) ← nestInstType ctx hi ⟨c, us, ds⟩
    nestGrowGroup ctx hi us ds cs (grp ++ [(c, cty)])

/-- A frame's group accepted with its instantiation: every member at the
instantiation `(us, ds)` cached, those not cached yet. -/
def nestAcceptGroup (us : List Level) (ds : List (Expr md)) :
    List ((Key md) × (Expr md)) → Array (NestKey md) → Array (NestKey md)
  | [], keys => keys
  | (c, _) :: rest, keys =>
    nestAcceptGroup us ds rest
      (if keys.contains ⟨c, us, ds⟩ then keys else keys.push ⟨c, us, ds⟩)

/-- **A container frame** at the instantiation `(us, ds)`, its holes the
container's WHOLE recorded group `grp` (at `hi, hi + 1, …`, typed by
their instantiated formers), every one of their constructors walked with
all of them abstracted, in one pass.  So an accepted frame's
readings are the joint operator of the container's block at the
instantiation. -/
def nestFrame (ctx : (NestCtx md)) (ops : CheckerOps md m) (env : (Env md))
    (rec : List (NestHole md) → Nat → Nat → (Expr md) → (NestState md) → m (NestFieldKind × (Expr md) × (NestState md)))
    (prog : List (NestHole md)) (hi : Nat) (us : List Level) (ds : List (Expr md)) (nPc : Nat)
    (grp : List ((Key md) × (Expr md))) (st : (NestState md)) : m (NestState md) := do
  -- the instantiation `C.{us} ds` is TYPED at the
  -- frame's own depth (its holes typed by their containers' formers, as
  -- the constants they stand for).  Lean imposes it: after the nested
  -- elimination, `add_inductive` type-checks every replaced nested
  -- application `I Ds` (`tc.check(nested, …)` over `m_aux2nested`,
  -- `inductive.cpp` v4.32.2 :1186–1189, v4.34.0 :1320–1323), and a reduct
  -- of a typed term is typed.  The model grades the key's parameters in
  -- the frame's stack context by it.
  let _ ← ops.inferType env hi (Expr.mkAppN (.const (grp.headD default).1 us) ds)
  let prog' := (grp.mapIdx fun _ (c, _) =>
    ({ key := ⟨c, us, ds⟩, base := hi } : (NestHole md))).reverse ++ prog
  let ctors ← nestGroupCtors ctx nPc (grp.map (·.1))
  let (_, st) ← nestCtors ctx ops env (fun _ => rec) prog' (hi + grp.length) us ds (grp.map (·.1))
    (grp.mapIdx fun i (_, ty) => Expr.fvar (hi + i) ty) ctors st
  pure st

/-- **The frame stack an instantiation is walked under**: the EMPTY one
when its parameters mention no frame hole (they then read only the
parameters and the members), else the frames it was met under. -/
def nestWalkStack (ctx : (NestCtx md)) (prog : List (NestHole md)) (ds : List (Expr md)) : List (NestHole md) :=
  if ds.all (fun x => x.fvarB ≤ ctx.hiAt 0) then [] else prog

/-- An instantiation's frame (`nestCont`'s last cases): the group-mates'
former checks (`nestGrowGroup`; the instantiation's own, `nestInstType`,
ran at the occurrence and gave `cty`, the type of its hole), the frame
(`nestFrame`), and the whole group cached — when its parameters mention
no frame hole, the only keys that can hit (`nestContKey`). -/
def nestContNew (ctx : (NestCtx md)) (ops : CheckerOps md m) (env : (Env md))
    (rec : List (NestHole md) → Nat → Nat → (Expr md) → (NestState md) → m (NestFieldKind × (Expr md) × (NestState md)))
    (prog : List (NestHole md)) (kb : Nat) (n : (Key md)) (us : List Level) (ds : List (Expr md)) (nPc : Nat)
    (cty : (Expr md)) (st : (NestState md)) : m (NestFieldKind × (NestState md)) := do
  -- an instantiation whose parameters mention no frame hole is walked at
  -- the EMPTY frame stack: its frame
  -- reads nothing of the frames it was met under, so every cached frame
  -- is derived at the root and a hit's subtree owns all its holes
  let wp := nestWalkStack ctx prog ds
  let grp ← nestGrowGroup ctx (ctx.hiAt wp.length) us ds (nestFrameMates ctx n) [(n, cty)]
  let act := st.active
  let st := { st with active := grp.map (fun p => ({ cname := p.1, lvls := us, ds := ds } : (NestKey md))) ++ act }
  let st ← nestFrame ctx ops env rec wp (ctx.hiAt wp.length) us ds nPc grp st
  -- the group is accepted with it — cached only when its parameters
  -- mention no frame hole: only such a key can ever hit (`nestContKey`)
  return (.nested (kb != 0),
    { st with active := act,
              keys := if ds.all (fun x => x.fvarB ≤ ctx.hiAt 0) then
                nestAcceptGroup us ds grp st.keys else st.keys })

/-- The instantiation `(n, us, ds)` met (`nestCont` after its checks): IN
PROGRESS (`active`: every frame being walked, the enclosing frames among
them — `Complete/ProgActive.lean`) — met as a CONSTANT, which only
reduction can produce (the frame abstracts its whole group, so a
syntactic occurrence of a group-mate at the key is its hole): Lean's
"non valid occurrence" (its `check_positivity` reads the reduct, where a
copied type's constant is no member of the auxiliary block); cached — a hit, but only
when its parameters mention no FRAME hole (a frame hole's variable is reused
by a later frame, with other
parameters, so such a key is walked again); else a new frame.  `cty`:
the type of its hole (`nestInstType`, run by the caller). -/
def nestContKey (ctx : (NestCtx md)) (ops : CheckerOps md m) (env : (Env md))
    (rec : List (NestHole md) → Nat → Nat → (Expr md) → (NestState md) → m (NestFieldKind × (Expr md) × (NestState md)))
    (prog : List (NestHole md)) (kb : Nat) (n : (Key md)) (us : List Level) (ds : List (Expr md)) (nPc : Nat)
    (cty : (Expr md)) (st : (NestState md)) : m (NestFieldKind × (NestState md)) :=
  if st.active.contains ⟨n, us, ds⟩ then
    throw (.invalid "nested positivity: non valid occurrence of the datatypes being \
      declared (an instantiation in progress, reached through reduction)")
  else if ds.all (fun x => x.fvarB ≤ ctx.hiAt 0) && st.keys.contains ⟨n, us, ds⟩ then
    pure (.nested (kb != 0), st)
  else nestContNew ctx ops env rec prog kb n us ds nPc cty st

/-- **The container case** of `nestPos`: the reduct `w` is the stored
inductive `n.{us}` applied to `args` (`contApp`), `rec` the walk
itself one fuel lower (at a frame's fields).  The container's
constructors are looked up by the names its record lists
(`nestContainer`); its checks (constructors
exist, enough arguments and hole-free indices, not `Quot`, parameters
without local variables); then the instantiation (`nestContKey`).  Split
off so that the monotonicity theorem can take the container case as its
own lemma. -/
def nestCont (ctx : (NestCtx md)) (ops : CheckerOps md m) (env : (Env md))
    (rec : List (NestHole md) → Nat → Nat → (Expr md) → (NestState md) → m (NestFieldKind × (Expr md) × (NestState md)))
    (prog : List (NestHole md)) (kb : Nat) (n : (Key md)) (us : List Level) (args : List (Expr md))
    (st : (NestState md)) : m (NestFieldKind × (NestState md)) := do
  let q ← unwrapOr (nestContainer ctx n) nestNonValid
  unless nestCtorsResolved ctx.find? n do throw nestCtorsMissing
  if args.length < q.1 ||
      !(args.drop q.1).all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length)) then
    throw nestNonValid
  -- `Quot` is stored as an `.indInfo` but is no inductive for
  -- Lean (`is_nested_inductive_app` asks `is_inductive()`):
  -- the one name read here.  Every other basis type (`Eq`, `Nat`,
  -- `Empty`, `False`, and `And`) is a container like any stored
  -- inductive.
  if n == quotName then throw nestNonValid
  unless (args.take q.1).all (fun x => x.bvarB == 0 && x.fvarB ≤ ctx.hiAt prog.length) do
    throw (.invalid "nested positivity: nested inductive datatypes parameters \
      cannot contain local variables")
  -- the instance is FULLY applied: the container case
  -- compares the container's family at the index tuple, and a partial
  -- application is a function, whose graph does not grow with its values.
  -- A field's domain is a type, so a checked constructor never has one.
  let ni ← nestInstType ctx (ctx.hiAt prog.length) ⟨n, us, args.take q.1⟩
  unless args.length == q.1 + ni.1 do
    throw (.invalid "nested positivity: type expected (a container instance that is not \
      fully applied)")
  nestContKey ctx ops env rec prog kb n us (args.take q.1) q.1 ni.2 st

/-- **The positivity function** (see the section header): the domain
`e` at depth `dep`, `kb` `Π` binders into the field, `prog` the
instantiations in progress (innermost first; frame `i` from the
outside has its hole at `ctx.hiAt i`).  The block's members are HOLES
(the free variables `nP ..< nP + k`, abstracted by
`nestedBlockPositivity`), and so is each instantiation in progress (its
container abstracted to its frame's hole before its constructors are
instantiated) — so every hole the monotonicity induction varies is a
variable of the term `ops.whnf` reduces.  Throws Lean's verdict on
a non-positive or non-valid occurrence; returns the field's kind and
the cache. -/
def nestPos (ops : CheckerOps md m) (env : (Env md)) (ctx : (NestCtx md)) :
    Nat → List (NestHole md) → Nat → Nat → (Expr md) → (NestState md) → m (NestFieldKind × (Expr md) × (NestState md))
  | 0, _, _, _, _, _ => throw (.notImplemented "nested positivity: fuel")
  | fuel + 1, prog, dep, kb, e, st => do
    let hi := ctx.hiAt prog.length
    let w ← ops.whnf env dep e
    -- `const`: the reduct mentions no member and no hole; the normal
    -- form is the input when it mentions none either, else the reduct
    if !w.nestOcc ctx.names ctx.nP hi then
      return (.ordinary, (if e.nestOcc ctx.names ctx.nP hi then w else e), st)
    match w with
    | .forallE a b bm =>
      -- `pi`: the domain hole-free, the codomain positive
      if a.nestOcc ctx.names ctx.nP hi then
        throw (.invalid "nested positivity: non positive occurrence of the datatypes \
          being declared")
      let (k, nb, st) ←
        nestPos ops env ctx fuel prog (dep + 1) (kb + 1) (b.instantiate1 (.fvar dep a)) st
      pure (k, .forallE a (nb.abstract1 dep) bm, st)
    | _ =>
      let args := w.getAppArgs
      match w.getAppFn with
      | .fvar i _ =>
        -- `holeApp`: a hole (`nestHoleAt`) — a member's, the ROOT frame's,
        -- or a container frame's, its instantiation in progress — standing
        -- for its entry's whole application to the parameters, applied to
        -- hole-free indices, at its full arity (Lean's
        -- `is_valid_ind_app`)
        match nestHoleAt ctx prog i with
        | some h =>
          if args.all (fun x => !x.nestOcc ctx.names ctx.nP hi) &&
              args.length + h.key.ds.length == nestArity ctx h.key.cname then
            return (if i < ctx.hiAt 0 then
                (if kb == 0 then .recursive (i - ctx.nP) else .reflexive (i - ctx.nP))
              else .inProgress, w, st)
          else throw nestNonValid
        | none => throw nestNonValid
      | .const n us =>
        -- a member constant left after the abstraction (other levels)
        if ctx.names.contains n then throw nestNonValid
        -- `contApp`: a stored inductive at a concrete instantiation
        let (k, st) ← nestCont ctx ops env (nestPos ops env ctx fuel) prog kb n us args st
        pure (k, w, st)
      | _ => throw nestNonValid

/-- **The root frame's canonical crest** of a member constructor `cv` (at
the block's levels): its whole member applications abstracted
(`nestCanonCrest`) — what the uniform-occurrence check reads; the root
walks it with the canonical parameters and holes put in (`nestCrest`). -/
def nestRootCanon (ctx : (NestCtx md)) (cv : (ConstantVal md)) : Option (Expr md) :=
  nestCanonCrest ctx.names (ctx.lps.map .param) ctx.nP
    (cv.type.instantiateLevelParams cv.levelParams (ctx.lps.map .param))

/-! ### Uniform occurrences

Lean v4.34.1 checks applications of the family against the binder depth
(`src/kernel/inductive.cpp:144-160,1248`). A lambda in a constructor
parameter domain can itself supply the required bound variables. For
example, `fun x => T x` passes the one-parameter check even there.

The installer checks the declared constructor, including its `let`s,
with `uniformOccs` in gate G2. The positivity walk also checks the
annotated constructor. It requires member-free parameter domains, so
it rejects the example even in a beta-erased argument. The canonical
crest replaces each whole uniform application by its hole. A member
constant left in the crest signals a nonuniform occurrence. -/

/-- Does a member or a hole occur in one of the first `n` binder domains
of `e`?  (The parameters' domains, at `n = nP`.) -/
def Expr.piDomsOcc (names : List (Key md)) (lo hi : Nat) : Nat → (Expr md) → Bool
  | 0, _ => false
  | n + 1, .forallE d b _ => d.nestOcc names lo hi || piDomsOcc names lo hi n b
  | _ + 1, _ => false

/-- The positivity walk requires that the parameter domains of `cv` name no
member, and its canonical crest (`nestRootCanon`: every whole application
`T_m.{lps} p⃗` abstracted) has no member constant left.  A type without
`nP` leading binders fails (the constructor stage already declined it). -/
def nestUniformOk (ctx : (NestCtx md)) (cv : (ConstantVal md)) : Bool :=
  !cv.type.piDomsOcc ctx.names ctx.nP (ctx.hiAt 0) ctx.nP &&
    match nestRootCanon ctx cv with
    | some crest => !crest.nestOcc ctx.names 0 0
    | none => false

/-- `nestUniformOk` at every stored constructor of every member, before
the walk (Lean runs it before anything else): a REJECT with
Lean's wording. -/
def nestUniform (ctx : (NestCtx md)) (ctorss : List (List ((ConstantVal md) × Nat))) : m Unit :=
  match ctorss.findSome? (·.find? (!nestUniformOk ctx ·.1)) with
  | some c => throw (.invalid s!"invalid occurrence of a datatype being declared in the \
      type of {c.1.name}: it must be applied to the parameters and universe levels of the \
      mutual declaration")
  | none => pure ()

/-! ### The root frame

The block itself is the walk's ROOT frame: its key each member at the
block's own levels and canonical parameters (`NestCtx.rootHoles`), its
holes the member holes, its constructors the block's own — walked by the
one constructor loop (`nestCtors`), exactly as a container frame's are:
instantiated at the key (the members' whole applications abstracted,
`nestCrest`), typed
at the holes' context, every field through `nestPos`, the field-order check, the result,
the normal form recorded.  What only the root has is, BEFORE
the walk, the uniform-occurrence check on its stored constructors
(`nestUniform`), and — at the install — the fields' universes at the
holes (`checkAbsCtorSorts`, `BlockInstall.lean`). -/

/-- **The root frame**: every member's constructors through `nestCtors`
at the root key (the block's levels `lps`, the canonical parameters, the
holes `nP + t` above them), member by member, sharing the
walk's state; each constructor walked at the input-derived fuel of its
instantiated type (`whnfWalkFuel`: the root has no enclosing walk).
Returns every constructor's kinds and walked normal form
(member-abstracted, at the walk's context), per member. -/
def nestRoot (ops : CheckerOps md m) (env : (Env md)) (ctx : (NestCtx md)) (holes : List (Expr md)) :
    List (List ((ConstantVal md) × Nat)) → (NestState md) →
      m (List (List (List NestFieldKind × (Expr md))) × (NestState md))
  | [], st => pure ([], st)
  | cs :: css, st => do
    let (o, st) ← nestCtors ctx ops env (fun crest => nestPos ops env ctx (whnfWalkFuel crest)) []
      (ctx.hiAt 0) (ctx.lps.map .param) ctx.params ctx.names holes cs st
    let (os, st) ← nestRoot ops env ctx holes css st
    pure (o :: os, st)

/-! ### The seeds

The stream's recursor family names the classes it eliminates: every
recursor's major `I.{us} D⃗ ı⃗`.  An outside one — `I` a stored inductive
that is no member and not `Quot` — is Lean's auxiliary type.  The
install's pass reads and RESOLVES every class before the walk
(`checkBlockClasses`, `GenRec.lean`: the head, the levels, the parameters
`D⃗` over the canonical parameters), and every outside class SEEDS the
walk (`nestSeedOf`): it is walked from the empty frame stack like a
container instance met at the root (`nestContKey`: a cache hit, or its
frame walked), after the members' constructors (the root frame), sharing
the cache — the positivity check is ONE run over the classes.  So every class of the
family is a node by construction — an occurrence whnf erases
(`K (List T)` with `K _ := Nat`) among them — and the walk reads no
syntactic occurrence.

A class is moved to the walk's representation (`nestSeedOf`): its
parameters' whole member applications `T_m.{lps} p⃗` abstracted to the
canonical holes (`replaceApps`, `nestCanonSub`, over the recursor's
parameter binders `0 ..< nP`), then every free variable — a recursor
parameter binder, or a canonical hole — replaced WHOLE by the canonical
parameter variable of its index (`ctx.params`) or the member's hole
(`nestKeyMap`), so the key's leaves are the canonical variables' and the
holes'.  Nothing
here trusts the stream: every seed is walked as the positivity check
walks any container instance, and the proofs read a seed's key only
through its frame's derivation and its leaves. -/

/-- **A resolved class as a seed**: the outside class `I.{us} ds`
(`ds` over the recursor's parameter binders `0 ..< nP`) in the walk's
representation, with its parameter count (see "The seeds"). -/
def nestSeedOf (ctx : (NestCtx md)) (holes : List (Expr md)) (I : (Key md)) (us : List Level)
    (ds : List (Expr md)) (nPc : Nat) : (NestKey md) × Nat :=
  (⟨I, us, ds.map fun x =>
      (x.replaceApps (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP).replaceFVars
        (nestKeyMap ctx.params holes)⟩,
    nPc)

/-- **The seeds walked**, in order, at the root (see "The seeds"): each
class a container instance met at the empty frame stack
(`nestContKey`).  A seed's parameters are closed and below the frame
holes by construction (`nestSeedOf` of a class whose parameters mention
only the recursor's parameter binders, `targetMajorOf`), so nothing about
them is checked here. -/
def nestSeeds (ops : CheckerOps md m) (env : (Env md)) (ctx : (NestCtx md)) :
    List ((NestKey md) × Nat) → (NestState md) → m (NestState md)
  | [], st => pure st
  | (key, nPc) :: ks, st => do
    let F := key.ds.foldl (fun a d => max a (whnfWalkFuel d)) fuelSlack
    let (_, cty) ← nestInstType ctx (ctx.hiAt 0) key
    let (_, st) ← nestContKey ctx ops env (nestPos ops env ctx F) [] 0 key.cname key.lvls
      key.ds nPc cty st
    nestSeeds ops env ctx ks st

/-- **Positivity through containers, for a whole block** (the unit
tests' entry): the stored uniform-occurrence check (`nestUniform`), then
the root frame (`nestRoot`) from the empty state.  `ctorss` are the members'
constructors ANNOTATED (not normalised: the function reduces itself).
Returns the accepted instantiations, the kinds, every constructor's
NORMALISED type and the recorded normal forms. -/
def nestedBlockPositivity (ops : CheckerOps md m) (env : (Env md)) (ctx : (NestCtx md))
    (ctorss : List (List ((ConstantVal md) × Nat))) : m (NestedPositivity md) := do
  let holes ← unwrapOr (nestHoles ctx)
    (.internal "nested positivity: a member is not a stored former")
  nestUniform ctx ctorss
  let (outs, st) ← nestRoot ops env ctx holes ctorss {}
  pure ⟨st.keys, outs.map (·.map (·.1)), outs.map (·.map (·.2)), st.ctorNfs⟩

/-- Default seed walk fuel derived from the key's parameter terms. -/
def seedWalkFuel (key : NestKey md) : Nat :=
  key.ds.foldl (fun a d => max a (whnfWalkFuel d)) fuelSlack

/-- Parameterized `nestGrowGroup` using `eqLvl`. -/
def nestGrowGroupAt (eqLvl : Level → Level → m Bool) (ctx : (NestCtx md)) (hi : Nat)
    (us : List Level) (ds : List (Expr md)) :
    List (Key md) → List ((Key md) × (Expr md)) → m (List ((Key md) × (Expr md)))
  | [], grp => pure grp
  | c :: cs, grp => do
    let (_, cty) ← nestInstTypeAt eqLvl ctx hi ⟨c, us, ds⟩
    nestGrowGroupAt eqLvl ctx hi us ds cs (grp ++ [(c, cty)])

theorem nestGrowGroup_eq_at (ctx : NestCtx md) (hi : Nat) (us : List Level) (ds : List (Expr md)) :
    ∀ (cs : List (Key md)) (grp : List (Key md × Expr md)),
      nestGrowGroup (m := m) ctx hi us ds cs grp =
        nestGrowGroupAt (m := m) defaultEqLvl ctx hi us ds cs grp
  | [], _ => rfl
  | c :: cs, grp => by
    simp only [nestGrowGroup, nestGrowGroupAt, nestInstType_eq_at]
    congr 1; funext x; exact nestGrowGroup_eq_at ctx hi us ds cs _

/-- Parameterized `nestContNew` using `eqLvl`. -/
def nestContNewAt (eqLvl : Level → Level → m Bool) (ctx : (NestCtx md)) (ops : CheckerOps md m)
    (env : (Env md))
    (rec : List (NestHole md) → Nat → Nat → (Expr md) → (NestState md) → m (NestFieldKind × (Expr md) × (NestState md)))
    (prog : List (NestHole md)) (kb : Nat) (n : (Key md)) (us : List Level) (ds : List (Expr md))
    (nPc : Nat) (cty : (Expr md)) (st : (NestState md)) : m (NestFieldKind × (NestState md)) := do
  let wp := nestWalkStack ctx prog ds
  let grp ← nestGrowGroupAt eqLvl ctx (ctx.hiAt wp.length) us ds (nestFrameMates ctx n) [(n, cty)]
  let act := st.active
  let st := { st with active := grp.map (fun p => ({ cname := p.1, lvls := us, ds := ds } : (NestKey md))) ++ act }
  let st ← nestFrame ctx ops env rec wp (ctx.hiAt wp.length) us ds nPc grp st
  return (.nested (kb != 0),
    { st with active := act,
              keys := if ds.all (fun x => x.fvarB ≤ ctx.hiAt 0) then
                nestAcceptGroup us ds grp st.keys else st.keys })

theorem nestContNew_eq_at (ctx : NestCtx md) (ops : CheckerOps md m) (env : Env md)
    (rec : List (NestHole md) → Nat → Nat → Expr md → NestState md → m (NestFieldKind × Expr md × NestState md))
    (prog : List (NestHole md)) (kb : Nat) (n : Key md) (us : List Level) (ds : List (Expr md))
    (nPc : Nat) (cty : Expr md) (st : NestState md) :
    nestContNew ctx ops env rec prog kb n us ds nPc cty st =
      nestContNewAt defaultEqLvl ctx ops env rec prog kb n us ds nPc cty st := by
  simp only [nestContNew, nestContNewAt, nestGrowGroup_eq_at]

/-- Parameterized `nestContKey` using `eqLvl`. -/
def nestContKeyAt (eqLvl : Level → Level → m Bool) (ctx : (NestCtx md)) (ops : CheckerOps md m)
    (env : (Env md))
    (rec : List (NestHole md) → Nat → Nat → (Expr md) → (NestState md) → m (NestFieldKind × (Expr md) × (NestState md)))
    (prog : List (NestHole md)) (kb : Nat) (n : (Key md)) (us : List Level) (ds : List (Expr md))
    (nPc : Nat) (cty : (Expr md)) (st : (NestState md)) : m (NestFieldKind × (NestState md)) :=
  if st.active.contains ⟨n, us, ds⟩ then
    throw (.invalid "nested positivity: non valid occurrence of the datatypes being \
      declared (an instantiation in progress, reached through reduction)")
  else if ds.all (fun x => x.fvarB ≤ ctx.hiAt 0) && st.keys.contains ⟨n, us, ds⟩ then
    pure (.nested (kb != 0), st)
  else nestContNewAt eqLvl ctx ops env rec prog kb n us ds nPc cty st

theorem nestContKey_eq_at (ctx : NestCtx md) (ops : CheckerOps md m) (env : Env md)
    (rec : List (NestHole md) → Nat → Nat → Expr md → NestState md → m (NestFieldKind × Expr md × NestState md))
    (prog : List (NestHole md)) (kb : Nat) (n : Key md) (us : List Level) (ds : List (Expr md))
    (nPc : Nat) (cty : Expr md) (st : NestState md) :
    nestContKey ctx ops env rec prog kb n us ds nPc cty st =
      nestContKeyAt defaultEqLvl ctx ops env rec prog kb n us ds nPc cty st := by
  simp only [nestContKey, nestContKeyAt, nestContNew_eq_at]

/-- Parameterized `nestCont` using `eqLvl`. -/
def nestContAt (eqLvl : Level → Level → m Bool) (ctx : (NestCtx md)) (ops : CheckerOps md m)
    (env : (Env md))
    (rec : List (NestHole md) → Nat → Nat → (Expr md) → (NestState md) → m (NestFieldKind × (Expr md) × (NestState md)))
    (prog : List (NestHole md)) (kb : Nat) (n : (Key md)) (us : List Level) (args : List (Expr md))
    (st : (NestState md)) : m (NestFieldKind × (NestState md)) := do
  let q ← unwrapOr (nestContainer ctx n) nestNonValid
  unless nestCtorsResolved ctx.find? n do throw nestCtorsMissing
  if args.length < q.1 ||
      !(args.drop q.1).all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length)) then
    throw nestNonValid
  if n == quotName then throw nestNonValid
  unless (args.take q.1).all (fun x => x.bvarB == 0 && x.fvarB ≤ ctx.hiAt prog.length) do
    throw (.invalid "nested positivity: nested inductive datatypes parameters \
      cannot contain local variables")
  let ni ← nestInstTypeAt eqLvl ctx (ctx.hiAt prog.length) ⟨n, us, args.take q.1⟩
  unless args.length == q.1 + ni.1 do
    throw (.invalid "nested positivity: type expected (a container instance that is not \
      fully applied)")
  nestContKeyAt eqLvl ctx ops env rec prog kb n us (args.take q.1) q.1 ni.2 st

theorem nestCont_eq_at (ctx : NestCtx md) (ops : CheckerOps md m) (env : Env md)
    (rec : List (NestHole md) → Nat → Nat → Expr md → NestState md → m (NestFieldKind × Expr md × NestState md))
    (prog : List (NestHole md)) (kb : Nat) (n : Key md) (us : List Level) (args : List (Expr md))
    (st : NestState md) :
    nestCont ctx ops env rec prog kb n us args st =
      nestContAt defaultEqLvl ctx ops env rec prog kb n us args st := by
  simp only [nestCont, nestContAt, nestInstType_eq_at, nestContKey_eq_at]

/-- Parameterized `nestPos` using `eqLvl`. -/
def nestPosAt (eqLvl : Level → Level → m Bool) (ops : CheckerOps md m) (env : (Env md))
    (ctx : (NestCtx md)) :
    Nat → List (NestHole md) → Nat → Nat → (Expr md) → (NestState md) → m (NestFieldKind × (Expr md) × (NestState md))
  | 0, _, _, _, _, _ => throw (.notImplemented "nested positivity: fuel")
  | fuel + 1, prog, dep, kb, e, st => do
    let hi := ctx.hiAt prog.length
    let w ← ops.whnf env dep e
    if !w.nestOcc ctx.names ctx.nP hi then
      return (.ordinary, (if e.nestOcc ctx.names ctx.nP hi then w else e), st)
    match w with
    | .forallE a b bm =>
      if a.nestOcc ctx.names ctx.nP hi then
        throw (.invalid "nested positivity: non positive occurrence of the datatypes \
          being declared")
      let (k, nb, st) ←
        nestPosAt eqLvl ops env ctx fuel prog (dep + 1) (kb + 1) (b.instantiate1 (.fvar dep a)) st
      pure (k, .forallE a (nb.abstract1 dep) bm, st)
    | _ =>
      let args := w.getAppArgs
      match w.getAppFn with
      | .fvar i _ =>
        match nestHoleAt ctx prog i with
        | some h =>
          if args.all (fun x => !x.nestOcc ctx.names ctx.nP hi) &&
              args.length + h.key.ds.length == nestArity ctx h.key.cname then
            return (if i < ctx.hiAt 0 then
                (if kb == 0 then .recursive (i - ctx.nP) else .reflexive (i - ctx.nP))
              else .inProgress, w, st)
          else throw nestNonValid
        | none => throw nestNonValid
      | .const n us =>
        if ctx.names.contains n then throw nestNonValid
        let (k, st) ← nestContAt eqLvl ctx ops env (nestPosAt eqLvl ops env ctx fuel) prog kb n us args st
        pure (k, w, st)
      | _ => throw nestNonValid

theorem nestPos_eq_at (ops : CheckerOps md m) (env : Env md) (ctx : NestCtx md) :
    ∀ (fuel : Nat) (prog : List (NestHole md)) (dep kb : Nat) (e : Expr md) (st : NestState md),
      nestPos ops env ctx fuel prog dep kb e st =
        nestPosAt defaultEqLvl ops env ctx fuel prog dep kb e st
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, prog, dep, kb, e, st => by
    have ih : nestPos ops env ctx fuel = nestPosAt defaultEqLvl ops env ctx fuel := by
      funext p d k x s; exact nestPos_eq_at ops env ctx fuel p d k x s
    simp only [nestPos, nestPosAt, ih, nestCont_eq_at]

/-- Parameterized `nestRoot` using `eqLvl` and a per-crest fuel function `rootFuel`. -/
def nestRootAt (eqLvl : Level → Level → m Bool) (rootFuel : Expr md → Nat)
    (ops : CheckerOps md m) (env : (Env md)) (ctx : (NestCtx md)) (holes : List (Expr md)) :
    List (List ((ConstantVal md) × Nat)) → (NestState md) →
      m (List (List (List NestFieldKind × (Expr md))) × (NestState md))
  | [], st => pure ([], st)
  | cs :: css, st => do
    let (o, st) ← nestCtors ctx ops env (fun crest => nestPosAt eqLvl ops env ctx (rootFuel crest))
      [] (ctx.hiAt 0) (ctx.lps.map .param) ctx.params ctx.names holes cs st
    let (os, st) ← nestRootAt eqLvl rootFuel ops env ctx holes css st
    pure (o :: os, st)

theorem nestRoot_eq_at (ops : CheckerOps md m) (env : Env md) (ctx : NestCtx md)
    (holes : List (Expr md)) :
    ∀ (css : List (List (ConstantVal md × Nat))) (st : NestState md),
      nestRoot ops env ctx holes css st =
        nestRootAt defaultEqLvl whnfWalkFuel ops env ctx holes css st
  | [], _ => rfl
  | cs :: css, st => by
    have hp : (fun (crest : Expr md) => nestPos ops env ctx (whnfWalkFuel crest)) =
        (fun (crest : Expr md) => nestPosAt defaultEqLvl ops env ctx (whnfWalkFuel crest)) := by
      funext crest p d k x s; exact nestPos_eq_at ops env ctx _ p d k x s
    simp only [nestRoot, nestRootAt, hp]
    congr 1; funext x; rw [nestRoot_eq_at]

/-- Parameterized `nestSeeds` using `eqLvl` and a per-seed fuel function `seedFuel`. -/
def nestSeedsAt (eqLvl : Level → Level → m Bool) (seedFuel : NestKey md → Nat)
    (ops : CheckerOps md m) (env : (Env md)) (ctx : (NestCtx md)) :
    List ((NestKey md) × Nat) → (NestState md) → m (NestState md)
  | [], st => pure st
  | (key, nPc) :: ks, st => do
    let F := seedFuel key
    let (_, cty) ← nestInstTypeAt eqLvl ctx (ctx.hiAt 0) key
    let (_, st) ← nestContKeyAt eqLvl ctx ops env (nestPosAt eqLvl ops env ctx F) [] 0
      key.cname key.lvls key.ds nPc cty st
    nestSeedsAt eqLvl seedFuel ops env ctx ks st

theorem nestSeeds_eq_at (ops : CheckerOps md m) (env : Env md) (ctx : NestCtx md) :
    ∀ (ks : List (NestKey md × Nat)) (st : NestState md),
      nestSeeds ops env ctx ks st =
        nestSeedsAt defaultEqLvl seedWalkFuel ops env ctx ks st
  | [], _ => rfl
  | (key, nPc) :: ks, st => by
    have hp : nestPos ops env ctx (seedWalkFuel key) =
        nestPosAt defaultEqLvl ops env ctx (seedWalkFuel key) := by
      funext p d k x s; exact nestPos_eq_at ops env ctx _ p d k x s
    simp only [nestSeeds, nestSeedsAt, seedWalkFuel, nestInstType_eq_at]
    congr 1; funext ni
    rw [nestContKey_eq_at, show nestPos ops env ctx
      (key.ds.foldl (fun a d => max a (whnfWalkFuel d)) fuelSlack) =
      nestPosAt defaultEqLvl ops env ctx
        (key.ds.foldl (fun a d => max a (whnfWalkFuel d)) fuelSlack) from hp]
    congr 1; funext r
    exact nestSeeds_eq_at ops env ctx ks r.2

end Nested

end Ix.Kernel
