import IxCK.Kernel.Model.Restrict

/-!
# The keys a term mentions, literals included (`IxCCCorrect.RefsLit`)

IxCK's `Expr.RefsIn` (`IxCK/Kernel/Model/Restrict.lean`) reads a literal as mentioning nothing and
asks for every literal key once, globally (`LitKeys`). `RefsInL` reads a string literal as
mentioning its constructor form's keys (`StrKeys`: `String.ofList`, `List.nil`, `List.cons`,
`Char`, `Char.ofNat`) and a projection as mentioning its structure, as IxCK's decided gate
`Expr.constsResolve` does; the natural-number literal's keys (`NatKeys`: `Nat.zero`, `Nat.succ`)
stay global, since the model's literal operations produce natural-number literals of their own.
-/

set_option autoImplicit false

namespace IxCC.Correct.Lit

open Ix.Kernel

variable {md : Mode}

/-- The natural-number literals' constructor-form keys. -/
def NatKeys (K : Key md → Prop) : Prop := K natZeroName ∧ K natSuccName

/-- The string literals' constructor-form keys (besides `NatKeys`). -/
def StrKeys (K : Key md → Prop) : Prop :=
  K stringOfListName ∧ K listNilName ∧ K listConsName ∧ K charName ∧ K charOfNatName

/-- **Every key `e` mentions satisfies `K`**: its constants, the structures it projects from, and
the string keys at a string literal. -/
def RefsInL (K : Key md → Prop) : Expr md → Prop
  | .bvar _ => True
  | .fvar _ _ => True
  | .sort _ => True
  | .const n _ => K n
  | .app f a => RefsInL K f ∧ RefsInL K a
  | .lam ty b _ => RefsInL K ty ∧ RefsInL K b
  | .forallE ty b _ => RefsInL K ty ∧ RefsInL K b
  | .letE ty v b _ => RefsInL K ty ∧ RefsInL K v ∧ RefsInL K b
  | .lit (.natVal _) => True
  | .lit (.strVal _) => StrKeys K
  | .proj s _ e => K s ∧ RefsInL K e

/-- `RefsInL` asks for at least what `RefsIn` does. -/
theorem refsIn_of_refsInL {K : Key md → Prop} : ∀ {e : Expr md}, RefsInL K e → e.RefsIn K := by
  intro e
  induction e with
  | app f a ihf iha => intro h; simp only [RefsInL] at h; simp only [Expr.RefsIn]; exact ⟨ihf h.1, iha h.2⟩
  | lam ty b _ iht ihb => intro h; simp only [RefsInL] at h; simp only [Expr.RefsIn]; exact ⟨iht h.1, ihb h.2⟩
  | forallE ty b _ iht ihb =>
    intro h; simp only [RefsInL] at h; simp only [Expr.RefsIn]; exact ⟨iht h.1, ihb h.2⟩
  | letE ty v b _ iht ihv ihb =>
    intro h; simp only [RefsInL] at h; simp only [Expr.RefsIn]; exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
  | proj _ _ e ih => intro h; simp only [RefsInL] at h; simp only [Expr.RefsIn]; exact ih h.2
  | const n _ => intro h; simp only [RefsInL] at h; simp only [Expr.RefsIn]; exact h
  | bvar _ => intro _; simp [Expr.RefsIn]
  | fvar _ _ _ => intro _; simp [Expr.RefsIn]
  | sort _ => intro _; simp [Expr.RefsIn]
  | lit _ => intro _; simp [Expr.RefsIn]

theorem refsInL_natLit {K : Key md → Prop} (hn : NatKeys K) :
    ∀ n : Nat, RefsInL K (natLitToConstructor n : Expr md)
  | 0 => hn.1
  | _ + 1 => And.intro hn.2 trivial

theorem refsInL_strLit {K : Key md → Prop} (hs : StrKeys K) (s : String) :
    RefsInL K (strLitToConstructor s : Expr md) := by
  obtain ⟨hso, hnil, hcons, hchar, hofNat⟩ := hs
  unfold strLitToConstructor
  simp only [RefsInL]
  refine And.intro hso ?_
  generalize s.toList = l
  induction l with
  | nil => simp only [List.foldr, RefsInL]; exact And.intro hnil hchar
  | cons c cs ih =>
    simp only [List.foldr, RefsInL] at ih ⊢
    exact ⟨⟨⟨hcons, hchar⟩, by first | exact ⟨hofNat, trivial⟩ | exact hofNat⟩, ih⟩

/-- Level instantiation keeps the keys a term mentions. -/
theorem refsInL_instantiateLevelParams {K : Key md → Prop} (ks : List LevelParam)
    (us : List Level) : ∀ {e : Expr md}, RefsInL K e →
      RefsInL K (e.instantiateLevelParams ks us) := by
  intro e
  induction e with
  | lit l => intro h; exact h
  | _ => simp_all [RefsInL, Expr.instantiateLevelParams]

/-- A spine's arguments mention only the keys the spine does. -/
theorem refsInL_getAppArgs {K : Key md → Prop} :
    ∀ {e : Expr md}, RefsInL K e → ∀ x ∈ e.getAppArgs, RefsInL K x := by
  intro e
  induction e with
  | app f a ihf _ =>
    intro h x hx
    simp only [RefsInL] at h
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ihf h.1 x hx
    · exact h.2
  | _ => intro _ x hx; simp [Expr.getAppArgs] at hx

end IxCC.Correct.Lit
