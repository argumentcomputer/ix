module

public import IxCK.Kernel.Model.StoreRecShapeU

@[expose] public section

/-!
# The stored formers' records

The nested-positivity walk and gate G3 read a stored former's record
(`IndCaps.all`, `nparams`, `ctors`: `nestContainer`, `nestCtorsResolved`, `gateContainerView`)
as its block's member list, parameter count and complete constructor list. This file states
that the record is exactly that, syntactically, at every former a run stores:

* `blockRoute_formerCaps`: a former the uniform route stores carries `blockCapsAt` of the shape
  it is installed at, at its member's position and the block's `is_rec` (`blockRawRec`);
  `blockRoute_formerCaps_fields` reads off `all` (the block's former names), `nparams` (its
  parameter count) and `ctors` (the member's constructor names, in stored order).
* `basis_formerCaps`: a former a pinned basis block stores is one of the pin's constants, whose
  records `basisFormerCapsOk` decides (`basis_formerCaps_fields`): every pinned inductive but
  `Quot` lists itself as its block, the pin's constructors as its constructors, and their
  parameter count. `Quot` records no block and no constructors: the positivity walk refuses it
  as a container by name, and `gateContainerView` gives no view of it.
* `declsRunJU_find_keep`: a later step never changes a stored constant.
* `formerCaps_of_runU`: along a run from the empty environment, every stored former's record is
  its own block's or the basis'.
-/

namespace Ix.Kernel.Model

open Ix.Kernel.Semantics
open Ix.Kernel (Env Key Expr Level ConstantInfo ConstantVal IndCaps BlockShape BlockParts
  MemberShape BasisKind consBlockCtors consBlockInds consBlockRecsT blockCapsAt blockRawRec
  blockParts?)

variable {md : Ix.Kernel.Mode}

/-! ## The uniform route -/

/-- `blockCapsAt`'s block fields: the shape's member names and parameter count, and the
member's constructor names. -/
theorem blockCapsAt_fields (p : BlockShape md) (j : Nat) (isRec : Bool) :
    (blockCapsAt p j isRec).all = p.memberNames ∧ (blockCapsAt p j isRec).nparams = p.nP ∧
      (blockCapsAt p j isRec).ctors = (p.members.getD j default).ctors.map (·.1.name) := by
  unfold Ix.Kernel.blockCapsAt
  split
  · rename_i heq
    refine ⟨rfl, rfl, ?_⟩
    rw [heq]
    rfl
  · exact ⟨rfl, rfl, rfl⟩

/-- **A former the uniform route stores carries `blockCapsAt`** of the shape it is installed at
(the block's members and parameter count), at its member's position and the block's
`is_rec`. -/
theorem blockRoute_formerCaps {J : Judgements md} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} (hB : BlockRouteJ J env block nP env₂) :
    ∃ (p₀ : BlockParts md) (p : BlockShape md), blockParts? nP block = some p₀ ∧
      p.members = p₀.members ∧ p.nP = p₀.nP ∧
      ∀ T cv caps, env₂.find? T = some (.indInfo cv caps) → env.find? T = none →
        ∃ j ms, p₀.members[j]? = some ms ∧ T = ms.cvT.name ∧
          caps = blockCapsAt p j (blockRawRec p₀) := by
  obtain ⟨p₀, hdp, -, -, ops, -, isRec, env₁, cvTas, p₁, p, ctorsAs, sortsss, ctx, holes, rd, Ms,
    kinds, nfs, pos, st, isorts, out, out', hInd, hp, -, -, -, -, -, hRaw, -, -, -, -,
    hTbl, -⟩ := hB
  subst hp
  simp only [BlockParts.complete_toBlockShape] at hTbl
  obtain ⟨henv₁, ⟨s0, ss, hp₁⟩, hnT, -⟩ := checkBlockInds_freshAt hInd
  refine ⟨p₀, p₁, hdp, by rw [hp₁]; rfl, by rw [hp₁]; rfl, fun T cv caps hf hn => ?_⟩
  have hnew₂ := checkBlockTables_newSat (Q := fun x => ∃ t, x = .projInfo t)
    (fun t => ⟨t, rfl⟩) hTbl
  have h1 := (hnew₂ T _ hf).resolve_right fun ⟨_, ht⟩ => nomatch ht
  have h2 := (consBlockRecsT_find?_inv h1).resolve_right fun ⟨_, _, _, heq⟩ => nomatch heq
  have h3 := consBlockCtors_find?_indInfo h2
  rw [henv₁] at h3
  rcases Ix.Kernel.find?_consBlockInds_indInfo h3 with ⟨j, hj, hname, hcaps⟩ | h0
  · have hjm : (cvTas.map (·.name))[j]? = some cv.name := by simp [hj]
    rw [hnT] at hjm
    simp only [List.getElem?_map] at hjm
    cases hms : p₀.members[j]? with
    | none => rw [hms] at hjm; exact nomatch hjm
    | some ms =>
      rw [hms] at hjm
      refine ⟨j, ms, hms, ?_, ?_⟩
      · rw [← hname]; exact (Option.some.inj hjm).symm
      · rw [hcaps, Nat.zero_add, hRaw]
  · rw [hn] at h0
    exact nomatch h0

/-- **The record fields of a former the uniform route stores**: `all` is the block's former
names, `nparams` its parameter count, `ctors` the member's constructor names in stored order. -/
theorem blockRoute_formerCaps_fields {J : Judgements md} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} (hB : BlockRouteJ J env block nP env₂) :
    ∀ T cv caps, env₂.find? T = some (.indInfo cv caps) → env.find? T = none →
      ∃ (p₀ : BlockParts md) (j : Nat) (ms : MemberShape md), blockParts? nP block = some p₀ ∧ p₀.members[j]? = some ms ∧
        T = ms.cvT.name ∧ caps.all = p₀.memberNames ∧ caps.nparams = p₀.nP ∧
        caps.ctors = ms.ctors.map (·.1.name) := by
  obtain ⟨p₀, p, hdp, hmem, hnP, hcaps⟩ := blockRoute_formerCaps hB
  intro T cv caps hf hn
  obtain ⟨j, ms, hms, hT, rfl⟩ := hcaps T cv caps hf hn
  obtain ⟨ha, hn', hc⟩ := blockCapsAt_fields p j (blockRawRec p₀)
  refine ⟨p₀, j, ms, hdp, hms, hT, ?_, ?_, ?_⟩
  · rw [ha, Ix.Kernel.BlockShape.memberNames, hmem]; rfl
  · rw [hn', hnP]
  · rw [hc, hmem, List.getD_eq_getElem?_getD, hms, Option.getD_some]

/-! ## The pinned basis blocks -/

/-- The constructor names a list of constants stores, in order. -/
def ctorNamesOf : List (ConstantInfo md) → List (Key md)
  | [] => []
  | .ctorInfo cv _ _ :: cs => cv.name :: ctorNamesOf cs
  | _ :: cs => ctorNamesOf cs

/-- **A pinned block's formers' records**: at `Quot`, no block; at every other pin, each former
lists itself as its block, the pin's constructors as its constructors, and every pinned
constructor's parameter count as its own. -/
def basisFormerCapsOk (kind : BasisKind) : Bool :=
  (kind.declsA (md := md)).all fun
    | .indInfo cv caps =>
      if kind == .quotK then caps.all.isEmpty && caps.ctors.isEmpty
      else
        caps.all == [cv.name] && caps.ctors == ctorNamesOf (kind.declsA (md := md)) &&
          (kind.declsA (md := md)).all fun
            | .ctorInfo _ nPc _ => nPc == caps.nparams
            | _ => true
    | _ => true

theorem basisFormerCapsOk_all (kind : BasisKind) : basisFormerCapsOk (md := md) kind = true := by
  cases kind <;> (cases md <;> decide +kernel)

/-- The record fields of a pinned former: `Quot` records no block and no constructors; every
other pinned former lists itself as its block, the pin's constructors as its constructors, and
their parameter count. -/
theorem basis_formerCaps_fields {kind : BasisKind} {cv : ConstantVal md} {caps : IndCaps md}
    (h : ConstantInfo.indInfo cv caps ∈ kind.declsA) :
    (kind = .quotK → caps.all = [] ∧ caps.ctors = []) ∧
    (kind ≠ .quotK → caps.all = [cv.name] ∧ caps.ctors = ctorNamesOf kind.declsA ∧
      ∀ cvc nPc nF, ConstantInfo.ctorInfo cvc nPc nF ∈ kind.declsA (md := md) →
        nPc = caps.nparams) := by
  have hk := List.all_eq_true.mp (basisFormerCapsOk_all (md := md) kind) _ h
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · subst hq
    simpa using hk
  · have hq' : (kind == .quotK) = false := by simpa using hq
    simp only [hq', Bool.false_eq_true, if_false, Bool.and_eq_true, beq_iff_eq,
      List.all_eq_true] at hk
    obtain ⟨⟨ha, hc⟩, hn⟩ := hk
    refine ⟨ha, hc, fun cvc nPc nF hm => ?_⟩
    simpa using hn _ hm

/-- **A former a pinned basis block stores is one of the pin's constants.** -/
theorem basis_formerCaps {env env₂ : Env md} {kind : BasisKind}
    (hrun : DeclBasisRun env kind env₂) :
    ∀ T cv caps, env₂.find? T = some (.indInfo cv caps) → env.find? T = none →
      ConstantInfo.indInfo cv caps ∈ kind.declsA := by
  intro T cv caps hf hn
  rcases basis_newSat (Q := (· ∈ kind.declsA)) (fun _ hc => hc) hrun T _ hf with h | h
  · rw [hn] at h; exact nomatch h
  · exact h

/-! ## Along a run -/

/-- **A later step never changes a stored constant.** -/
theorem declsRunJU_find_keep {J : Judgements md} {env env' : Env md}
    {ds : List (Ix.Kernel.Declaration md)} (hds : DeclsRunJ J (BlockRouteJ J) env ds env')
    {k : Key md} {x : ConstantInfo md} : env.find? k = some x → env'.find? k = some x := by
  induction hds with
  | nil => exact id
  | cons hd _ ih => exact fun h => ih ((declRunJ_envExt_routesU hd).find h)

/-- Where a stored former's record comes from: a uniform block of `ds`, or a pinned basis
block. -/
def FormerCapsFrom (ds : List (Ix.Kernel.Declaration md)) (T : Key md) (cv : ConstantVal md)
    (caps : IndCaps md) : Prop :=
  (∃ (block : List (ConstantInfo md)) (nP : Nat) (p₀ : BlockParts md) (j : Nat)
    (ms : MemberShape md), Ix.Kernel.Declaration.indDecl block nP ∈ ds ∧
    blockParts? nP block = some p₀ ∧ p₀.members[j]? = some ms ∧ T = ms.cvT.name ∧
    caps.all = p₀.memberNames ∧ caps.nparams = p₀.nP ∧ caps.ctors = ms.ctors.map (·.1.name)) ∨
  ∃ kind : BasisKind, ConstantInfo.indInfo cv caps ∈ kind.declsA

theorem FormerCapsFrom.mono {ds ds' : List (Ix.Kernel.Declaration md)} (hs : ds ⊆ ds')
    {T : Key md} {cv : ConstantVal md} {caps : IndCaps md} :
    FormerCapsFrom ds T cv caps → FormerCapsFrom ds' T cv caps
  | .inl ⟨block, nP, p₀, j, ms, hm, h⟩ => .inl ⟨block, nP, p₀, j, ms, hs hm, h⟩
  | .inr h => .inr h

/-- One declaration step stores formers whose records come from the declaration. -/
theorem declRunJU_formerCaps {J : Judgements md} {env env₂ : Env md}
    {d : Ix.Kernel.Declaration md} (hrun : DeclRunJ J (BlockRouteJ J env) env d env₂) :
    ∀ T cv caps, env₂.find? T = some (.indInfo cv caps) → env.find? T = none →
      FormerCapsFrom [d] T cv caps := by
  intro T cv caps hf hn
  have noInd : NewSat env env₂ (fun x => ∀ cv caps, x ≠ .indInfo cv caps) → False := by
    intro hno
    rcases hno T _ hf with h | h
    · rw [hn] at h; exact nomatch h
    · exact h cv caps rfl
  cases d with
  | thmDecl cv' value =>
    obtain ⟨type', value', hcv, -, -, rfl⟩ := hrun
    exact (noInd (NewSat.cons (fun _ _ heq => nomatch heq))).elim
  | defnDecl cv' value hint =>
    obtain ⟨type', value', hcv, -, rfl, -, -⟩ := hrun
    exact (noInd (NewSat.cons (fun _ _ heq => nomatch heq))).elim
  | opaqueDecl cv' value =>
    obtain ⟨type', value', hcv, -, rfl⟩ := hrun
    exact (noInd (NewSat.cons (fun _ _ heq => nomatch heq))).elim
  | axiomDecl cv' =>
    rcases hrun with ⟨-, rfl⟩ | ⟨type', hcv, ⟨-, rfl⟩ | ⟨-, -, -, -, rfl⟩⟩
    · rw [hf] at hn; exact nomatch hn
    · exact (noInd (NewSat.cons (fun _ _ heq => nomatch heq))).elim
    · rw [hf] at hn; exact nomatch hn
  | basisDecl kind => exact .inr ⟨kind, basis_formerCaps hrun T cv caps hf hn⟩
  | indDecl block nP =>
    simp only [DeclRunJ] at hrun
    split at hrun
    · next kind _ => exact .inr ⟨kind, basis_formerCaps hrun T cv caps hf hn⟩
    · obtain ⟨p₀, j, ms, h⟩ := blockRoute_formerCaps_fields hrun T cv caps hf hn
      exact .inl ⟨block, nP, p₀, j, ms, List.mem_singleton_self _, h⟩
  | quotDecl k cv' =>
    simp only [DeclRunJ] at hrun
    split at hrun
    · exact .inr ⟨_, basis_formerCaps hrun T cv caps hf hn⟩
    · subst hrun
      rw [hf] at hn; exact nomatch hn

/-- **Along a run, every stored former's record comes from a declaration of the run**, given
that the start's do. -/
theorem declsRunJU_formerCaps {J : Judgements md} {env env' : Env md}
    {ds : List (Ix.Kernel.Declaration md)} (hds : DeclsRunJ J (BlockRouteJ J) env ds env') :
    ∀ L : List (Ix.Kernel.Declaration md),
      (∀ T cv caps, env.find? T = some (.indInfo cv caps) → FormerCapsFrom L T cv caps) →
      ∀ T cv caps, env'.find? T = some (.indInfo cv caps) → FormerCapsFrom (L ++ ds) T cv caps := by
  induction hds with
  | nil => intro L hL; simpa using hL
  | @cons e e₁ e' d ds hd _ ih =>
    intro L hL
    have h₁ : ∀ T cv caps, e₁.find? T = some (.indInfo cv caps) →
        FormerCapsFrom (L ++ [d]) T cv caps := by
      intro T cv caps hf
      cases ho : e.find? T with
      | none =>
        exact (declRunJU_formerCaps hd T cv caps hf ho).mono
          (fun x hx => List.mem_append_right L hx)
      | some x =>
        have hk := (declRunJ_envExt_routesU hd).find ho
        rw [hf] at hk
        obtain rfl := Option.some.inj hk
        exact (hL T cv caps ho).mono (fun y hy => List.mem_append_left [d] hy)
    have := ih (L ++ [d]) h₁
    simpa using this

/-- **Every stored former of a run from the empty environment carries its own block's record,
or a pinned basis block's.** -/
theorem formerCaps_of_runU {J : Judgements md} {env' : Env md}
    {ds : List (Ix.Kernel.Declaration md)}
    (h : DeclsRunJ J (BlockRouteJ J) Env.empty ds env') :
    ∀ T cv caps, env'.find? T = some (.indInfo cv caps) → FormerCapsFrom ds T cv caps := by
  have := declsRunJU_formerCaps h [] (fun _ _ _ hf => by
    simp [Env.find?, Env.empty] at hf)
  simpa using this

end Ix.Kernel.Model
