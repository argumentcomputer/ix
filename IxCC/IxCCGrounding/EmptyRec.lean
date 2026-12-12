import IxCC.Ground.EmptyRecCheck
import IxCCGrounding.Apply

/-!
# Empty eliminators are never fired on fitting arguments (`IxCCGrounding.EmptyRec`)

SrcEval traps at a recursor of kind `empty` and at a `casesOn` whose recursor has that kind (F4).
When the stored type has the empty-eliminator shape (`emptyShapeB`), no list of arguments as long
as the head's arity fits that type in a model:

* `Model.mem` puts the stored constant in its type's denotation;
* the parameters are applied as given; in place of the given motive, the motive `mot` whose
  applications to `ni + 1` arguments are all `∅` is applied (`sortTele_motive`: a graph of graphs
  ending in `∅ ∈ univ ℓ`, and `app` off a graph's domain is `∅` too);
* the index and major binder types do not mention the motive, so the given arguments still fit
  them with `mot` bound in its place (`den_agree`);
* the result lies in the codomain's denotation, `mot` applied to `ni + 1` sets, which is `∅`.

So F4's trap is unreachable from any argument list the fundamental lemma relates. This holds in
every model of the environment, under exactly the premise the other grounding results carry.
-/

set_option autoImplicit false

namespace IxCC.Grounding

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (CId Program Levels)

universe w

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}

theorem foldl_app_empty : ∀ ys : List V, ys.foldl app (empty : V) = empty
  | [] => rfl
  | y :: ys => by rw [List.foldl_cons, app_empty, foldl_app_empty ys]

theorem regime_of_isNever (φ : LevelParam → Nat) {pw : PropWhen} (h : pw.isNever = true) :
    regime φ pw = 1 := by
  rw [PropWhen.isNever_iff.mp h]
  simp [regime]

variable {cval : KKey → (LevelParam → Nat) → V} {φ : LevelParam → Nat}

/-- **The `∅` motive**: a telescope of `n` graph-regime `∀`s ending in a sort has a member whose
applications to any `n` or more sets are `∅`. -/
theorem sortTele_motive : ∀ (n : Nat) (A : KExpr) (ρ : BVarIdx → V) (X : V),
    sortTeleB n A = true → Denotes cval env φ ρ A X →
    ∃ m, m ∈ˢ X ∧ ∀ ys : List V, n ≤ ys.length → ys.foldl app m = empty
  | 0, A, ρ, X, hs, hA => by
    cases A with
    | sort u =>
      obtain rfl := den_sort.mp hA
      exact ⟨empty, empty_mem_univ _, fun ys _ => foldl_app_empty ys⟩
    | _ => simp [sortTeleB] at hs
  | n + 1, A, ρ, X, hs, hA => by
    cases A with
    | forallE D B bm =>
      simp only [sortTeleB, Bool.and_eq_true] at hs
      obtain ⟨hnv, hs⟩ := hs
      obtain ⟨Ad, Bf, _, hB, _, rfl⟩ := den_pi.mp hA
      have ih : ∀ x, x ∈ˢ Ad →
          ∃ mx, mx ∈ˢ Bf x ∧ ∀ ys : List V, n ≤ ys.length → ys.foldl app mx = empty :=
        fun x hx => sortTele_motive n B (push x ρ) (Bf x) hs (hB x hx)
      classical
      let F : V → V := fun x => if hx : x ∈ˢ Ad then Classical.choose (ih x hx) else empty
      refine ⟨lamR 1 Ad F, ?_, ?_⟩
      · rw [regime_of_isNever φ hnv]
        exact lamR_mem fun x hx => by
          simp only [F, hx, dite_true]
          exact (Classical.choose_spec (ih x hx)).1
      · intro ys hl
        cases ys with
        | nil => simp at hl
        | cons y ys =>
          rw [List.foldl_cons, lamR_pos (by decide : (1 : Nat) ≠ 0)]
          by_cases hy : y ∈ˢ Ad
          · rw [app_graph hy]
            simp only [F, hy, dite_true]
            exact (Classical.choose_spec (ih y hy)).2 ys (by simp at hl; omega)
          · rw [app_graph_of_not_mem hy, foldl_app_empty]
    | _ => simp [sortTeleB] at hs

/-- A bound variable applied to `n` arguments denotes the variable's set applied to `n` sets. -/
theorem spine_den (h : Nat) : ∀ (n : Nat) (e : KExpr) (ρ : BVarIdx → V) (T : V),
    spineB h n e = true → Denotes cval env φ ρ e T →
    ∃ Ys : List V, Ys.length = n ∧ T = Ys.foldl app (ρ h)
  | 0, e, ρ, T, hs, he => by
    cases e with
    | bvar i =>
      simp only [spineB, beq_iff_eq] at hs
      subst hs
      exact ⟨[], rfl, den_bvar.mp he⟩
    | _ => simp [spineB] at hs
  | n + 1, e, ρ, T, hs, he => by
    cases e with
    | app f a =>
      simp only [spineB] at hs
      obtain ⟨F, A, hf, _, rfl⟩ := den_app.mp he
      obtain ⟨Ys, hl, rfl⟩ := spine_den h n f ρ F hs hf
      exact ⟨Ys ++ [A], by simp [hl], by simp⟩
    | _ => simp [spineB] at hs

/-- **After the motive.** Arguments fitting the remaining telescope in an environment `ρa`, and a
member `g` of its denotation in an environment `ρb` that agrees with `ρa` except at the motive's
variable `d`, which `ρb` binds to the `∅` motive: impossible. -/
theorem afterMot_false (K : Nat) (m : V)
    (hm : ∀ ys : List V, K ≤ ys.length → ys.foldl app m = empty) :
    ∀ (n d : Nat) (B : KExpr) (ρa ρb σ : BVarIdx → V) (xs : List V) (R : KExpr) (g Tb : V),
    afterMotB d n B = true → K ≤ d + n → (∀ i, i ≠ d → ρa i = ρb i) → ρb d = m →
    Fits cval env φ ρa B xs σ R → n ≤ xs.length →
    Denotes cval env φ ρb B Tb → g ∈ˢ Tb → False
  | 0, d, B, _, ρb, _, _, _, _, Tb, hs, hK, _, hd, _, _, hB, hg => by
    simp only [afterMotB] at hs
    obtain ⟨Ys, hl, rfl⟩ := spine_den d d B ρb Tb hs hB
    rw [hd, hm Ys (by omega)] at hg
    exact not_mem_empty _ hg
  | n + 1, d, B, ρa, ρb, σ, xs, R, g, Tb, hs, hK, hag, hd, hfit, hl, hB, hg => by
    cases B with
    | forallE A B' bm =>
      simp only [afterMotB, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hs
      obtain ⟨hA, hs⟩ := hs
      cases hfit with
      | nil => simp at hl
      | cons hAd hx hfit' =>
        have hAb := den_agree hAd (ρ' := ρb) fun i hi => hag i fun hid => by
          subst hid
          rw [hA] at hi
          exact Bool.false_ne_true hi
        obtain ⟨T', hT', hg'⟩ := app_mem_den_pi hB hAb hg hx
        exact afterMot_false K m hm n (d + 1) B' _ _ σ _ R _ T' hs (by omega)
          (fun i hi => by
            cases i with
            | zero => rfl
            | succ j => exact hag j (by omega))
          hd hfit' (by simp at hl; omega) hT' hg'
    | _ => simp [afterMotB] at hs

/-- **No argument list fits an empty eliminator's type**: `np` parameters, a motive, `ni` indices
and a major premise never fit a type of the empty-eliminator shape whose denotation has a member. -/
theorem emptyShape_false : ∀ (np ni : Nat) (ty : KExpr) (ρ σ : BVarIdx → V) (As : List V)
    (R : KExpr) (f T : V),
    emptyShapeB np ni ty = true → Fits cval env φ ρ ty As σ R → np + 1 + (ni + 1) ≤ As.length →
    Denotes cval env φ ρ ty T → f ∈ˢ T → False
  | 0, ni, ty, ρ, σ, As, R, f, T, hs, hfit, hl, hT, hf => by
    cases ty with
    | forallE A B bm =>
      simp only [emptyShapeB, Bool.and_eq_true] at hs
      obtain ⟨hsA, hsB⟩ := hs
      cases hfit with
      | nil => simp at hl
      | cons hAd _ hfit' =>
        obtain ⟨mot, hmot, hfold⟩ := sortTele_motive (ni + 1) A ρ _ hsA hAd
        obtain ⟨T', hT', hg⟩ := app_mem_den_pi hT hAd hf hmot
        exact afterMot_false (ni + 1) mot hfold (ni + 1) 0 B _ _ σ _ R _ T' hsB (by omega)
          (fun i hi => by
            cases i with
            | zero => exact absurd rfl hi
            | succ j => rfl)
          rfl hfit' (by simp at hl; omega) hT' hg
    | _ => simp [emptyShapeB] at hs
  | np + 1, ni, ty, ρ, σ, As, R, f, T, hs, hfit, hl, hT, hf => by
    cases ty with
    | forallE A B bm =>
      simp only [emptyShapeB] at hs
      cases hfit with
      | nil => simp at hl
      | cons hAd hx hfit' =>
        obtain ⟨T', hT', hg⟩ := app_mem_den_pi hT hAd hf hx
        exact emptyShape_false np ni B _ σ _ R _ T' hs hfit' (by simp at hl; omega) hT' hg
    | _ => simp [emptyShapeB] at hs

/-- The same, at a stored constant: its `cval` is the member (`Model.mem`). -/
theorem emptyShapeAt_unfit (M : Model V env) {k : KKey} {np ni : Nat}
    (hs : emptyShapeAtB env k np ni = true) {ci : ConstantInfo .anon} (hf : env.find? k = some ci)
    {φ : LevelParam → Nat} {ρ σ : BVarIdx → V} {R : KExpr} {As : List V}
    (hfit : Fits M.cval env φ ρ ci.toConstantVal.type As σ R)
    (hl : np + 1 + (ni + 1) ≤ As.length) : False := by
  simp only [emptyShapeAtB, hf] at hs
  obtain ⟨T, hT, hm⟩ := mem_key M hf φ ρ
  exact emptyShape_false np ni _ ρ σ As R _ T hs hfit hl hT hm

variable {M : Model V env} {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
  {S : CId → Prop} {Ok : CId → Levels → Prop}

/-- **F4 at a recursor is unreachable**: an empty eliminator (`emptyRecB`) has no saturated list of
arguments fitting its stored type. -/
theorem emptyRec_unfit {r : CId} {ls : Levels} {φ : LevelParam → Nat} {kk : KKey} {T : KExpr}
    {ρ σ : BVarIdx → V} {R : KExpr} {As : List V}
    (hE : emptyRecB p env κ r = true) (hh : HeadAt M p κ lpsOf S Ok (.recr r) ls φ kk T)
    (hfit : Fits M.cval env φ ρ T As σ R) (hlen : As.length = p.headArity (.recr r)) : False := by
  cases hh with
  | recr _ _ hf _ =>
    unfold emptyRecB at hE
    cases hd : p.decl? r with
    | none => simp [hd] at hE
    | some d =>
      cases d with
      | recr sf kk' lvls np nmot nmin ni ind rules ty =>
        simp only [hd, Bool.and_eq_true, beq_iff_eq] at hE
        obtain ⟨⟨rfl, rfl⟩, hs⟩ := hE
        simp [Program.headArity, hd, IxCC.Src.Decl.recArity] at hlen
        exact emptyShapeAt_unfit M hs hf hfit (by omega)
      | _ => simp [hd] at hE

/-- **F4 at a `casesOn` is unreachable**: an empty `casesOn` (`emptyCasesB`) has no saturated list
of arguments fitting its stored type. -/
theorem emptyCases_unfit {c : CId} {ls : Levels} {φ : LevelParam → Nat} {kk : KKey} {T : KExpr}
    {ρ σ : BVarIdx → V} {R : KExpr} {As : List V}
    (hE : emptyCasesB p env κ c = true) (hh : HeadAt M p κ lpsOf S Ok (.cases c) ls φ kk T)
    (hfit : Fits M.cval env φ ρ T As σ R) (hlen : As.length = p.headArity (.cases c)) : False := by
  cases hh with
  | cases _ _ hf _ =>
    unfold emptyCasesB at hE
    cases hres : p.table.resolveOf c with
    | none => simp [hres] at hE
    | some e =>
      cases e with
      | case r =>
        cases hd : p.decl? r with
        | none => simp [hres, hd] at hE
        | some d =>
          cases d with
          | recr sf kk' lvls np nmot nmin ni ind rules ty =>
            simp only [hres, hd, Bool.and_eq_true, beq_iff_eq] at hE
            obtain ⟨rfl, hs⟩ := hE
            simp [Program.headArity, hres, hd] at hlen
            exact emptyShapeAt_unfit M hs hf hfit (by omega)
          | _ => simp [hres, hd] at hE
      | _ => simp [hres] at hE

end IxCC.Grounding
