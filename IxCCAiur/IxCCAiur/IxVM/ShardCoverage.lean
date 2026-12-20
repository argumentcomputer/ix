import IxCCAiur.IxVM.ShardCoherence

/-! # Chronological shard replay

Each owned declaration advances the leaf through the actual kernel. Fresh
declarations extend the indexed owner environment. Repeated installations
must agree with that environment, just like assumed declarations.
-/

set_option autoImplicit false

namespace IxCCAiur.IxVM.ShardCoherence

open Ix.Kernel Ix.Kernel.Model Ix.Kernel.Semantics Ix.Kernel.Open
open PartitionGlue ClaimVerify

private def absent (owners : Index) (cs : Batch) : Bool :=
  cs.all fun c => (owners.find? c.name).isNone

private def tablesFresh (owners : Index) (cs : Batch) : Bool :=
  cs.all fun c => match c with
    | .indInfo cv _ => (owners.find? (projTableName cv.name)).isNone
    | _ => true

private def fieldsFresh (owners : Index) (block : Batch) (n : Nat) : Bool :=
  match blockParts? n block with
  | none => true
  | some parts =>
    parts.members.all fun m =>
      if m.nIdx = 0 then
        match m.ctors with
        | [c] => (List.range c.2).all fun j => (owners.find? (projFnName m.cvT.name j)).isNone
        | _ => true
      else true

private theorem absent_sound {X : Env .anon} {cs : Batch} (h : absent (mkFEnv X) cs = true) :
    ∀ ci ∈ cs, X.find? ci.name = none := by
  simpa only [absent, List.all_eq_true, mkFEnv_find?, Option.isNone_iff_eq_none] using h

private theorem tablesFresh_sound {X : Env .anon} {cs : Batch}
    (h : tablesFresh (mkFEnv X) cs = true) :
    ∀ ci ∈ cs, ∀ cv caps, ci = .indInfo cv caps → X.find? (projTableName cv.name) = none := by
  rintro _ hc cv caps rfl
  simpa only [mkFEnv_find?, Option.isNone_iff_eq_none] using List.all_eq_true.mp h _ hc

private theorem fieldsFresh_sound {X : Env .anon} {cs : Batch} {n : Nat}
    (h : fieldsFresh (mkFEnv X) cs n = true) : BlockProjFnsFresh X cs n := by
  intro parts hp m hm h0 c hc j hj
  unfold fieldsFresh at h
  rw [hp] at h
  have all := List.all_eq_true.mp h m hm
  simp only [h0, ↓reduceIte, hc, List.all_eq_true, List.mem_range, mkFEnv_find?,
    Option.isNone_iff_eq_none] at all
  exact all j hj

private def freshDecl (owners : Index) : Declaration .anon → Bool
  | .defnDecl cv .. | .thmDecl cv .. | .opaqueDecl cv .. | .axiomDecl cv =>
    (owners.find? cv.name).isNone
  | .basisDecl kind => absent owners kind.declsA
  | .quotDecl .type _ => absent owners BasisKind.quotK.declsA
  | .quotDecl _ _ => true
  | .indDecl block n =>
    match basisPinHit block with
    | some kind => absent owners kind.declsA
    | none => absent owners block && tablesFresh owners block && fieldsFresh owners block n

private theorem freshDecl_sound {X : Env .anon} {d : Declaration .anon} {cs : Batch}
    (h : freshDecl (mkFEnv X) d && tablesFresh (mkFEnv X) cs) :
    OwnedDeclFreshMove1 X d cs := by
  obtain ⟨fresh, tables⟩ := (Bool.and_eq_true _ _).mp h
  refine ⟨?_, ?_, tablesFresh_sound tables⟩
  · cases d with
    | defnDecl | thmDecl | opaqueDecl =>
      simpa only [DeclFresh, freshDecl, mkFEnv_find?, Option.isNone_iff_eq_none] using fresh
    | axiomDecl =>
      intro _
      simpa only [freshDecl, mkFEnv_find?, Option.isNone_iff_eq_none] using fresh
    | basisDecl => exact absent_sound fresh
    | quotDecl k =>
      cases k <;> first | exact True.intro | exact absent_sound fresh
    | indDecl block n =>
      simp only [freshDecl, DeclFresh] at fresh ⊢
      cases hit : basisPinHit block with
      | none => trivial
      | some kind => rw [hit] at fresh; exact absent_sound fresh
  · rintro block n rfl hit
    simp only [freshDecl, hit, Bool.and_eq_true] at fresh
    refine ⟨absent_sound fresh.1.1, ?_, fieldsFresh_sound fresh.2⟩
    rintro c hc ⟨cv, caps, rfl⟩
    exact tablesFresh_sound fresh.1.2 _ hc _ _ rfl

abbrev State := FinalEnv .anon × Nat × Env .anon

def declarations (pre : Bool) (ev : Evidences .anon) :
    State → Index → List DeclRec → Option (State × Index)
  | st, owners, [] => some (st, owners)
  | st, owners, (d, recs) :: ds =>
    match checkDeclTrieFinal claimKernelFuel pre ev st d recs with
    | .error _ => none
    | .ok st' =>
      let added := addedSlice st.2.2 st'.2.2
      if freshDecl owners d && tablesFresh owners added then
        declarations pre ev st' (prepend owners added) ds
      else if compareBatch (mkFEnv st.2.2) (prepend (mkFEnv st.2.2) added) owners added then
        declarations pre ev st' owners ds
      else none

theorem declarations_sound {pre : Bool} {ev : Evidences .anon}
    {ctx : FinalEnv .anon} {limit : Nat} {env X : Env .anon}
    {ds : List DeclRec} {out : State} {final : Index}
    (h : declarations pre ev (ctx, limit, env) (mkFEnv X) ds = some (out, final)) :
    checkDeclsTrieFinalLoop claimKernelFuel pre ev (ctx, limit, env) ds = .ok out ∧
    ∃ Y, final = mkFEnv Y ∧ DeclsMove1Covered claimKernelFuel pre ev ctx limit env X ds Y := by
  induction ds generalizing ctx limit env X with
  | nil =>
    simp only [declarations, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h.1 ▸ rfl, X, h.2.symm, .nil ..⟩
  | cons pair ds ih =>
    obtain ⟨d, recs⟩ := pair
    rw [declarations] at h
    rw [checkDeclsTrieFinalLoop]
    cases checked : checkDeclTrieFinal claimKernelFuel pre ev (ctx, limit, env) d recs with
    | error _ => rw [checked] at h; contradiction
    | ok s =>
      obtain ⟨next, n, leaf⟩ := s
      rw [checked] at h
      dsimp only at h
      split at h
      · rename_i fresh
        rw [prepend_mk] at h
        obtain ⟨run, Y, eq, cov⟩ := ih h
        exact ⟨run, Y, eq, .consFresh checked (freshDecl_sound fresh) cov⟩
      · split at h
        · rename_i same
          obtain ⟨run, Y, eq, cov⟩ := ih h
          exact ⟨run, Y, eq, .consIdemp checked ((checkAdded_iff ..).mp same) cov⟩
        · contradiction

def steps (ev : Evidences .anon) : State → Index → List InterleavedStep → Option Index
  | _, owners, [] => some owners
  | st, owners, .assumed cs :: rest =>
    if assumed (mkFEnv st.2.2) owners st.1.prim cs then
      match advanceAssumedListFinal st cs with
      | some st' => steps ev st' owners rest
      | none => none
    else none
  | st, owners, .owned ds pre :: rest =>
    match declarations pre ev st owners ds with
    | some (st', owners') => steps ev st' owners' rest
    | none => none

theorem steps_sound {ev : Evidences .anon} {ctx : FinalEnv .anon}
    {limit : Nat} {env X : Env .anon} {plan : List InterleavedStep} {final : Index}
    (h : steps ev (ctx, limit, env) (mkFEnv X) plan = some final) :
    ∃ Y, final = mkFEnv Y ∧ StepsMove1Covered ev ctx limit env X plan Y := by
  induction plan generalizing ctx limit env X with
  | nil => cases h; exact ⟨X, rfl, .nil ..⟩
  | cons item rest ih =>
    cases item with
    | assumed cs =>
      rw [steps] at h
      split at h
      · rename_i checked
        cases advanced : advanceAssumedListFinal (ctx, limit, env) cs with
        | none => rw [advanced] at h; contradiction
        | some st =>
          obtain ⟨next, n, leaf⟩ := st
          rw [advanced] at h
          obtain ⟨Y, eq, cov⟩ := ih h
          exact ⟨Y, eq, .assumed advanced (assumed_sound checked) cov⟩
      · contradiction
    | owned ds pre =>
      rw [steps] at h
      cases run : declarations pre ev (ctx, limit, env) (mkFEnv X) ds with
      | none => rw [run] at h; contradiction
      | some pair =>
        obtain ⟨⟨next, n, leaf⟩, owners⟩ := pair
        obtain ⟨checked, Z, rfl, dsCovered⟩ := declarations_sound run
        rw [run] at h
        obtain ⟨Y, eq, cov⟩ := ih h
        exact ⟨Y, eq, .owned checked dsCovered cov⟩

end IxCCAiur.IxVM.ShardCoherence

#guard_kernel_axioms IxCCAiur.IxVM.ShardCoherence.steps_sound [propext, Classical.choice, Quot.sound]
