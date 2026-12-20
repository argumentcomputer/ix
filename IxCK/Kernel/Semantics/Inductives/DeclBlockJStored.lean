module

public import IxCK.Kernel.Semantics.Inductives.DeclBlockJReplayAdded

@[expose] public section

/-!
# What the uniform installer stores

Every constant the uniform route stores is the base's or a former, a constructor, a
recursor or a projection table (`blockRoute_newSat`). The conclusions are stated unfolded,
in the shape of `Ix.Kernel.Model.NewSat`, so that they apply where that predicate is defined.
-/

namespace Ix.Kernel.Semantics

variable {md : Mode}

open Ix.Kernel (Env Key Level ConstantInfo ConstantVal BlockShape MemberShape CheckM)

/-- Every constant `env₂` stores is `env`'s or satisfies `Q`. -/
abbrev StoresNew (env env₂ : Env md) (Q : ConstantInfo md → Prop) : Prop :=
  ∀ (n : Key md) (x : ConstantInfo md), env₂.find? n = some x → env.find? n = some x ∨ Q x

theorem StoresNew.refl (env : Env md) (Q : ConstantInfo md → Prop) : StoresNew env env Q :=
  fun _ _ hf => .inl hf

theorem StoresNew.cons {env : Env md} {c : ConstantInfo md} {Q : ConstantInfo md → Prop}
    (hQ : Q c) : StoresNew env ⟨c :: env.consts⟩ Q := by
  intro n x hf
  rw [Ix.Kernel.Env.find?_cons] at hf
  split at hf
  · obtain rfl := Option.some.inj hf
    exact .inr hQ
  · exact .inl hf

theorem StoresNew.trans {e₁ e₂ e₃ : Env md} {Q : ConstantInfo md → Prop}
    (h₁ : StoresNew e₁ e₂ Q) (h₂ : StoresNew e₂ e₃ Q) : StoresNew e₁ e₃ Q := by
  intro n x hf
  rcases h₂ n x hf with h | h
  · exact h₁ n x h
  · exact .inr h


/-- **The projection tables' stage stores projection tables.** -/
theorem checkBlockTables_newSat {q : BlockShape md} {Q : ConstantInfo md → Prop}
    (hQp : ∀ t, Q (.projInfo t)) :
    ∀ {l : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level) × Level)}
      {X X₂ : Env md},
      Ix.Kernel.checkBlockTables (m := CheckM md) q l X = .ok X₂ → StoresNew X X₂ Q
  | [], X, X₂, h => by
    simp only [Ix.Kernel.checkBlockTables, pure, Except.pure, Except.ok.injEq] at h
    exact h ▸ StoresNew.refl X Q
  | (ms, ctorsA, sortss, s) :: rest, X, X₂, h => by
    unfold Ix.Kernel.checkBlockTables at h
    obtain ⟨X', hX', h⟩ := Ix.Kernel.exceptBind_ok h
    refine StoresNew.trans ?_ (checkBlockTables_newSat hQp h)
    split at hX'
    · split at hX'
      · obtain ⟨bodies, -, -, -, -, rfl⟩ := Ix.Kernel.checkStructProjTable_inv hX'
        exact StoresNew.cons (hQp _)
      · obtain rfl := Except.ok.inj hX'
        exact StoresNew.refl _ Q
    · obtain rfl := Except.ok.inj hX'
      exact StoresNew.refl _ Q

theorem newSat_append {E : Env md} {Q : ConstantInfo md → Prop} :
    ∀ {added : List (ConstantInfo md)}, (∀ c ∈ added, Q c) → StoresNew E ⟨added ++ E.consts⟩ Q
  | [], _ => StoresNew.refl E Q
  | c :: rest, h => by
    have ih : StoresNew E ⟨rest ++ E.consts⟩ Q :=
      newSat_append (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))
    exact ih.trans (StoresNew.cons (env := ⟨rest ++ E.consts⟩) (h c List.mem_cons_self))

/-- **The uniform route stores formers, constructors, recursors and projection tables.** -/
theorem blockRoute_newSat {J : Judgements md} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} {Q : ConstantInfo md → Prop}
    (hQi : ∀ cv caps, Q (.indInfo cv caps)) (hQc : ∀ cv a b, Q (.ctorInfo cv a b))
    (hQr : ∀ cv a b rs, Q (.recInfo cv a b rs)) (hQp : ∀ t, Q (.projInfo t))
    (h : BlockRouteJ J env block nP env₂) : StoresNew env env₂ Q := by
  obtain ⟨p₀, -, -, -, ops, -, -, -, -, -, isRec, env₁, cvTas, p₁, p, ctorsAs, sortsss, ctx, holes, rd, Ms,
    kinds, nfs, pos, st, isorts, out, out', hInd, -, -, -, -, -, -, -, -, -, -, -, hTbl, -⟩ := h
  obtain ⟨rfl, -⟩ := blockIndsRunJ_freshAt hInd
  obtain ⟨AI, hAI, hAIm⟩ := consBlockInds_added p₁ isRec cvTas 0
  obtain ⟨AC, hAC, hACm⟩ := consBlockCtors_added p.nP ctorsAs
  obtain ⟨AR, hAR, hARm⟩ := consBlockRecsT_added
    (Ix.Kernel.consBlockCtors p.nP ctorsAs (Ix.Kernel.consBlockInds p₁ isRec cvTas 0 env)).find?
    (·.constsResolve
      (Ix.Kernel.consBlockCtors p.nP ctorsAs (Ix.Kernel.consBlockInds p₁ isRec cvTas 0 env)))
    p.toBlockShape 0 out'
  rw [hAR, hAC, hAI] at hTbl
  simp only [← List.append_assoc] at hTbl
  refine StoresNew.trans (newSat_append fun c hc => ?_) (checkBlockTables_newSat hQp hTbl)
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨_, -, _, _, _, rfl⟩ := hARm c hc; exact hQr _ _ _ _
    · obtain ⟨_, -, _, -, rfl⟩ := hACm c hc; exact hQc _ _ _
  · obtain ⟨_, -, _, rfl⟩ := hAIm c hc; exact hQi _ _

end Ix.Kernel.Semantics
