module

public import IxCK.Kernel.Semantics.Inductives.DeclBlockJReplayKit

@[expose] public section

/-!
# The entries the uniform installer prepends

The formers, constructors and recursors the installer conses are prepended entries that do
not depend on the base (`consBlockInds_added`, `consBlockCtors_added`, `consBlockRecsT_added`),
with their kinds and names. A list of prepended entries whose every former has its table
absent from `X` and not shadowed by a later entry (`AddedOk`) keeps an extension
(`EnvExt.append_addedOk`).
-/

namespace Ix.Kernel.Semantics

open Ix.Kernel (Env Expr Key ConstantVal ConstantInfo IndCaps EnvExt BlockShape BlockParts
  TargetMajor projTableName)

variable {md : Mode}

/-- Every former among the entries satisfies `P`, and no older entry is named as its
table. -/
def AddedOk (P : ConstantVal md → Prop) : List (ConstantInfo md) → Prop
  | [] => True
  | c :: rest => AddedOk P rest ∧
      ∀ cv caps, c = .indInfo cv caps → P cv ∧ ∀ c' ∈ rest, c'.name ≠ projTableName cv.name

theorem AddedOk.of_forall {P : ConstantVal md → Prop} :
    ∀ {added : List (ConstantInfo md)},
      (∀ c ∈ added, (∀ T, c.name ≠ projTableName T) ∧
        ∀ cv caps, c = .indInfo cv caps → P cv) → AddedOk P added
  | [], _ => trivial
  | c :: _, h => ⟨AddedOk.of_forall (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')),
      fun cv caps hc => ⟨(h c List.mem_cons_self).2 cv caps hc,
        fun c' hc' => (h c' (List.mem_cons_of_mem _ hc')).1 _⟩⟩

theorem AddedOk.append_nonind {P : ConstantVal md → Prop} {b : List (ConstantInfo md)}
    (hb : AddedOk P b) :
    ∀ {a : List (ConstantInfo md)}, (∀ c ∈ a, ∀ cv caps, c ≠ .indInfo cv caps) →
      AddedOk P (a ++ b)
  | [], _ => hb
  | c :: _, h => ⟨AddedOk.append_nonind hb (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')),
      fun cv caps hc => absurd hc (h c List.mem_cons_self cv caps)⟩

/-- **Prepending the same entries keeps an extension** when every prepended former's table is
absent from the extension and not shadowed by an older prepended entry. -/
theorem EnvExt.append_addedOk {env X : Env md} (hx : EnvExt env X) {P : ConstantVal md → Prop}
    (hP : ∀ cv, P cv → X.find? (projTableName cv.name) = none) :
    ∀ {added : List (ConstantInfo md)}, AddedOk P added →
      EnvExt ⟨added ++ env.consts⟩ ⟨added ++ X.consts⟩
  | [], _ => hx
  | c :: rest, ⟨hrest, hc⟩ => by
    have ih := EnvExt.append_addedOk hx hP hrest
    refine EnvExt.cons_same (env := ⟨rest ++ env.consts⟩) (X := ⟨rest ++ X.consts⟩) ih ?_
    intro cv caps hcv
    obtain ⟨hPcv, hne⟩ := hc cv caps hcv
    rw [EnvExt.find?_append_of_fresh hne]
    exact hP cv hPcv

/-! ## The installer's prepended entries -/

theorem consBlockInds_added (p₁ : BlockShape md) (isRec : Bool) :
    ∀ (cvTas : List (ConstantVal md)) (i : Nat), ∃ added : List (ConstantInfo md),
      (∀ E : Env md, Ix.Kernel.consBlockInds p₁ isRec cvTas i E = ⟨added ++ E.consts⟩) ∧
      ∀ c ∈ added, ∃ cv ∈ cvTas, ∃ caps, c = .indInfo cv caps
  | [], _ => ⟨[], fun _ => rfl, fun _ h => nomatch h⟩
  | cv :: rest, i => by
    obtain ⟨added, h, hm⟩ := consBlockInds_added p₁ isRec rest (i + 1)
    refine ⟨added ++ [.indInfo cv (Ix.Kernel.blockCapsAt p₁ i isRec)], fun E => ?_, ?_⟩
    · simp only [Ix.Kernel.consBlockInds, h, List.append_assoc, List.singleton_append]
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨cv', hcv', caps, rfl⟩ := hm c hc
        exact ⟨cv', List.mem_cons_of_mem _ hcv', caps, rfl⟩
      · rw [List.mem_singleton] at hc
        exact ⟨cv, List.mem_cons_self, _, hc⟩

theorem consSumCtors_added (nP : Nat) :
    ∀ cs : List (ConstantVal md × Nat), ∃ added : List (ConstantInfo md),
      (∀ E : Env md, Ix.Kernel.consSumCtors nP cs E = ⟨added ++ E.consts⟩) ∧
      ∀ c ∈ added, ∃ x ∈ cs, c = .ctorInfo x.1 nP x.2
  | [] => ⟨[], fun _ => rfl, fun _ h => nomatch h⟩
  | x :: rest => by
    obtain ⟨added, h, hm⟩ := consSumCtors_added nP rest
    refine ⟨added ++ [.ctorInfo x.1 nP x.2], fun E => ?_, ?_⟩
    · simp only [Ix.Kernel.consSumCtors, h, List.append_assoc, List.singleton_append]
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨y, hy, rfl⟩ := hm c hc
        exact ⟨y, List.mem_cons_of_mem _ hy, rfl⟩
      · rw [List.mem_singleton] at hc
        exact ⟨x, List.mem_cons_self, hc⟩

theorem consBlockCtors_added (nP : Nat) :
    ∀ css : List (List (ConstantVal md × Nat)), ∃ added : List (ConstantInfo md),
      (∀ E : Env md, Ix.Kernel.consBlockCtors nP css E = ⟨added ++ E.consts⟩) ∧
      ∀ c ∈ added, ∃ cs ∈ css, ∃ x ∈ cs, c = .ctorInfo x.1 nP x.2
  | [] => ⟨[], fun _ => rfl, fun _ h => nomatch h⟩
  | cs :: rest => by
    obtain ⟨added, h, hm⟩ := consBlockCtors_added nP rest
    obtain ⟨a₀, h₀, hm₀⟩ := consSumCtors_added nP cs
    refine ⟨added ++ a₀, fun E => ?_, ?_⟩
    · simp only [Ix.Kernel.consBlockCtors, h, h₀, List.append_assoc]
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨cs', hcs', x, hx, rfl⟩ := hm c hc
        exact ⟨cs', List.mem_cons_of_mem _ hcs', x, hx, rfl⟩
      · obtain ⟨x, hx, rfl⟩ := hm₀ c hc
        exact ⟨cs, List.mem_cons_self, x, hx, rfl⟩

theorem consBlockRecsT_added (f : Key md → Option (ConstantInfo md)) (res : Expr md → Bool)
    (p : BlockShape md) :
    ∀ (m : Nat) (out : List (ConstantVal md × TargetMajor md × List (Expr md))),
      ∃ added : List (ConstantInfo md),
        (∀ E : Env md, Ix.Kernel.consBlockRecsT f res p m out E = ⟨added ++ E.consts⟩) ∧
        ∀ c ∈ added, ∃ o ∈ out, ∃ mI rP rules, c = .recInfo o.1 mI rP rules
  | _, [] => ⟨[], fun _ => rfl, fun _ h => nomatch h⟩
  | m, (cv, M, rhss) :: rest => by
    obtain ⟨added, h, hm⟩ := consBlockRecsT_added f res p (m + 1) rest
    refine ⟨added ++ [.recInfo cv (p.majorIdxAt m) (p.rulePrefixAt m)
      (Ix.Kernel.tgtStoredRules f res cv (p.majorIdxAt m) (p.rulePrefixAt m) M rhss)],
      fun E => ?_, ?_⟩
    · simp only [Ix.Kernel.consBlockRecsT, h, List.append_assoc, List.singleton_append]
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨o, ho, mI, rP, rules, rfl⟩ := hm c hc
        exact ⟨o, List.mem_cons_of_mem _ ho, mI, rP, rules, rfl⟩
      · rw [List.mem_singleton] at hc
        exact ⟨_, List.mem_cons_self, _, _, _, hc⟩

/-- Every recursor record of the recognised record is a recursor of the block. -/
theorem blockParts?_rec_mem {nP : Nat} {block : List (ConstantInfo md)} {p₀ : BlockParts md}
    (hp : Ix.Kernel.blockParts? nP block = some p₀) :
    ∀ rc ∈ p₀.recs, ∃ ci ∈ block, ci.name = rc.cvR.name := by
  obtain ⟨-, -, -, -, -, -, -, -, cvTs, cs, rs, nIdxs, hsp, -, -, -, -, -, -, hrecs⟩ :=
    Ix.Kernel.blockShape?_inv (Ix.Kernel.blockParts?_inv hp)
  intro rc hrc
  have hrc' : rc ∈ p₀.toBlockShape.recs := hrc
  rw [hrecs] at hrc'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrc'
  exact ⟨_, (blockSplit_mem hsp).2.2 r hr, rfl⟩

end Ix.Kernel.Semantics
