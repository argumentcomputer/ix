module

public import IxCK.Kernel.Model.Inductives.GenRecAssembly
import IxCK.Kernel.Model.Inductives.NestPosOut
import IxCK.Kernel.Verify.Inductives.ClassGenMinorSyn
import IxCK.Kernel.Verify.Inductives.ClassGenScope
import IxCK.Kernel.Verify.Abstract

import IxCK.Kernel.Verify.InferLemmas

public section

/-!
# The stored generated rule, as syntax

The kernel stores the ANNOTATION of the reset generated rule
(`classRuleOk`: `annotate … 0 gen.resetMeta`), where

    gen = λ (prefix) (f⃗ : fields), minor_s f⃗ ih⃗,
    ih_l = λ a⃗, rec_t (prefix vars) e⃗ (f_i a⃗)

(`classGenRule`).  What the rule's reading needs of the stored term,
read off the generator's syntax and the annotation pass alone
(`genRule_shape`): opened at its `rP + nF` λs it is the minor's variable
applied to the fields' variables and one term per recursive field, each
of which opens its telescope to the call of the callee's recursor
constant at the prefix variables and further arguments.  Everything
holds up to the annotations of free variables (`Expr.ErasedEq`), which
no reading consults.

The λ-twins of the Π lemmas the type side uses
(`annotateCore_closeTelescope_gen`, `open_of_erasedEq_closeTelescope`)
are proved here.
-/

namespace Ix.Kernel.Model

variable {md : Mode}
open Ix.Kernel.Term Ix.Kernel.Verify
open Ix.Kernel (Env Expr Key LevelParam Level ConstantVal BinderMeta ClassGen ClassCtor CheckMode
  closeLams TargetMajor ClassRead)
open Ix.Kernel.Semantics (AnnotTerm)

/-! ## The stored rule, opened and read -/

/-- Open `n` leading λs at the variables `j, j+1, …` (each binder's domain
instantiated at the earlier variables, exactly as `denoteMeta` reads a
λ): the binders and the body. -/
@[expose] def openLamsM : Nat → (Expr md) → Nat → Option (List ((Expr md) × Ix.Kernel.BinderMeta) × (Expr md))
  | 0, e, _ => some ([], e)
  | n + 1, .lam dom body m, j =>
    (openLamsM n (body.instantiate1 (.fvar j dom)) (j + 1)).map
      fun (o : List ((Expr md) × Ix.Kernel.BinderMeta) × (Expr md)) => ((dom, m) :: o.1, o.2)
  | _ + 1, _, _ => none

/-- An opened λ-telescope's binders (`openLamsM`, from depth `j`), read:
each binder's bit (its own datum) and its domain read at its depth. -/
@[expose] def readLamBs (acval : Key md → (LevelParam → Nat) → AnnotTerm) (env : (Env md)) (ψ : LevelParam → Nat) :
    Nat → List ((Expr md) × Ix.Kernel.BinderMeta) → List (Nat × AnnotTerm)
  | _, [] => []
  | j, b :: bs => (pwBit ψ b.2.pw, (denoteMeta acval env ψ j b.1).getD default) ::
      readLamBs acval env ψ (j + 1) bs

/-- The arguments of the STORED rule's body at its frame (`D` binders
opened): the minor premise applied to the fields and the `ih` λs. -/
@[expose] def genRuleArgs (out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))) (D c j : Nat) :
    List (Expr md) :=
  (((openLamsM D (tgtRhsOf out c j) 0).map
    fun (o : List ((Expr md) × Ix.Kernel.BinderMeta) × (Expr md)) => o.2).getD default).getAppArgs

/-- **The `ih` data of the generated rule**, read off the STORED
(annotated) rule at its frame (depth `rP + nF`): per recursive field
`(i, t, tele)` (`ClassCtor.recs`), the callee RECURSOR (`genRecIdx rd t`,
the graph's class index), the `ih` λ's telescope (its binders' own bits
and domains), and its call's index arguments and major argument (the
call's arguments past the prefix variables).  The recursor constant the
call names is not read: the chain variable stands for it (`genIhAV`). -/
@[expose] noncomputable def genIhdR (acval : Key md → (LevelParam → Nat) → AnnotTerm) (env : (Env md))
    (out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))) (g : (ClassGen md)) (rd : (ClassRead md))
    (ψ : LevelParam → Nat) (c j : Nat) : List IhDatum :=
  let x := genCtorAt g rd c j
  let rP := g.pre.length
  let D := rP + x.nF
  let args := genRuleArgs out D c j
  (List.range x.recs.length).map fun l =>
    let q := x.recs.getD l default
    let o := (openLamsM q.2.2 (args.getD (x.nF + l) default) D).getD ([], default)
    let cargs := o.2.getAppArgs.drop rP
    let E := D + o.1.length
    (genRecIdx rd q.2.1, readLamBs acval env ψ D o.1,
     cargs.dropLast.map fun e => (denoteMeta acval env ψ E e).getD default,
     (denoteMeta acval env ψ E (cargs.getLastD default)).getD default)

/-- **The `ih` terms** read off the STORED rule, in chain form (`genIhAV`:
the callee its chain variable below the frame). -/
@[expose] noncomputable def genIhsR (acval : Key md → (LevelParam → Nat) → AnnotTerm) (env : (Env md))
    (K : Nat) (out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))) (g : (ClassGen md))
    (rd : (ClassRead md)) (ψ : LevelParam → Nat) (c j : Nat) : List AnnotTerm :=
  (genIhdR acval env out g rd ψ c j).map
    (genIhAV K g.pre.length (g.pre.length + (genCtorAt g rd c j).nF))


variable {mode : CheckMode}

theorem openLamsM_length :
    ∀ (n : Nat) {e : (Expr md)} {j : Nat} {bs : List ((Expr md) × Ix.Kernel.BinderMeta)} {r : (Expr md)},
      openLamsM n e j = some (bs, r) → bs.length = n
  | 0, e, j, bs, r, h => by
    simp only [openLamsM, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | n + 1, .lam dom body m, j, bs, r, h => by
    simp only [openLamsM] at h
    cases hi : openLamsM n (body.instantiate1 (.fvar j dom)) (j + 1) with
    | none => rw [hi] at h; exact nomatch h
    | some o =>
      rw [hi] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, List.length_cons, openLamsM_length n (bs := o.1) (r := o.2) (by rw [hi])]
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, h | _ + 1, .app _ _, _, _, _, h
  | _ + 1, .forallE _ _ _, _, _, _, h | _ + 1, .letE _ _ _ _, _, _, _, h
  | _ + 1, .lit _, _, _, _, h | _ + 1, .proj _ _ _, _, _, _, h => nomatch h


/-! ## `closeLams`, bounded and reset -/

theorem closeLams_bounded :
    ∀ (nds : List ((Expr md) × BinderMeta)) (hi : Nat) (cur : (Expr md)),
      (∀ nd ∈ nds, nd.1.looseBVarsBounded 0 = true) → cur.looseBVarsBounded 0 = true →
      (closeLams nds hi cur).looseBVarsBounded 0 = true
  | [], _, _, _, hc => hc
  | (nd, bm) :: rest, hi, cur, hn, hc => by
    simp only [closeLams, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨hn _ List.mem_cons_self, Ix.Kernel.looseBVarsBounded_abstract1 _ 0
      (closeLams_bounded rest (hi + 1) cur (fun x hx => hn x (List.mem_cons_of_mem _ hx)) hc)⟩

/-! ## Opening a term erasure-equal to a closed λ-telescope -/

/-- **Opening a term erasure-equal to a closed λ-telescope**: it opens
its λs, its body is the telescope's body and its binders the closed
pieces, up to erasure (the binder data equal). -/
theorem open_of_erasedEq_closeLams :
    ∀ (nds : List ((Expr md) × BinderMeta)) (d : Nat) (body e : (Expr md)),
      (∀ p ∈ nds, p.1.looseBVarsBounded 0 = true) → body.looseBVarsBounded 0 = true →
      Expr.ErasedEq e (closeLams nds d body) →
      ∃ bs rest, openLamsM nds.length e d = some (bs, rest) ∧ Expr.ErasedEq rest body ∧
        ∀ (i : Nat) (b nd : (Expr md) × BinderMeta), bs[i]? = some b → nds[i]? = some nd →
          Expr.ErasedEq b.1 nd.1 ∧ b.2 = nd.2
  | [], d, body, e, _, _, he => by
    refine ⟨[], e, by simp [openLamsM], by simpa [closeLams] using he,
      fun i b nd hb _ => nomatch hb⟩
  | (dom, bm) :: nds, d, body, e, hcl, hb, he => by
    cases e with
    | lam a b bm' =>
      simp only [closeLams] at he
      obtain ⟨hm, ha, hbE⟩ := he
      have hcl' : ∀ p ∈ nds, p.1.looseBVarsBounded 0 = true :=
        fun p hp => hcl p (List.mem_cons_of_mem _ hp)
      have hC := closeLams_bounded nds (d + 1) body hcl' hb
      have hE : Expr.ErasedEq (b.instantiate1 (.fvar d a)) (closeLams nds (d + 1) body) :=
        Expr.ErasedEq.trans (Expr.ErasedEq.instantiate1 hbE (v' := .fvar d dom) rfl)
          (erasedEq_abstract1_instantiate1 _ 0 hC)
      obtain ⟨bs, rest, hop, hrest, hdoms⟩ :=
        open_of_erasedEq_closeLams nds (d + 1) body _ hcl' hb hE
      refine ⟨(a, bm') :: bs, rest, ?_, hrest, fun i b' nd hb' hnd => ?_⟩
      · simp only [List.length_cons, openLamsM, hop, Option.map_some]
      · cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hb' hnd
          subst hb' hnd
          exact ⟨ha, hm⟩
        | succ i =>
          simp only [List.getElem?_cons_succ] at hb' hnd
          exact hdoms i b' nd hb' hnd
    | _ => simp [closeLams, Expr.ErasedEq] at he

/-! ## Annotating a closed λ-telescope -/

/-! ## Lists: `find?` over an indexed zip, `filterMapM` against `filterMap` -/

theorem find?_congr_mem {α : Type} {p q : α → Bool} :
    ∀ (l : List α), (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.find?_cons, h a List.mem_cons_self,
      find?_congr_mem l (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem find?_zip_range' {α : Type} [Inhabited α] (P : α → Bool) :
    ∀ (L : List α) (o : Nat),
      ((List.range' o L.length).zip L).find? (fun q => P q.2)
        = ((List.range' o L.length).find? (fun s => P (L.getD (s - o) default))).map
            (fun s => (s, L.getD (s - o) default))
  | [], o => rfl
  | a :: L, o => by
    rw [List.length_cons, List.range'_succ, List.zip_cons_cons, List.find?_cons, List.find?_cons]
    simp only [Nat.sub_self, List.getD_cons_zero]
    cases hP : P a with
    | true => simp
    | false =>
      simp only
      rw [find?_zip_range' P L (o + 1)]
      have hpred : ∀ s ∈ List.range' (o + 1) L.length,
          P (L.getD (s - (o + 1)) default) = P ((a :: L).getD (s - o) default) := by
        intro s hs
        rw [List.mem_range'_1] at hs
        rw [show s - o = (s - (o + 1)) + 1 by omega, List.getD_cons_succ]
      rw [find?_congr_mem _ hpred]
      cases hf : (List.range' (o + 1) L.length).find? (fun s => P ((a :: L).getD (s - o) default)) with
      | none => rfl
      | some s =>
        have hs := List.mem_range'_1.mp (List.mem_of_find?_eq_some hf)
        simp only [Option.map_some]
        rw [show s - o = (s - (o + 1)) + 1 by omega, List.getD_cons_succ]

theorem find?_zip_range {α : Type} [Inhabited α] (P : α → Bool) (L : List α) :
    ((List.range L.length).zip L).find? (fun q => P q.2)
      = ((List.range L.length).find? (fun s => P (L.getD s default))).map
          (fun s => (s, L.getD s default)) := by
  have := find?_zip_range' P L 0
  simp only [Nat.sub_zero] at this
  rw [List.range_eq_range']
  exact this

/-- **`filterMapM` against the matching `filterMap`**: where the
`filterMap`'s selector keeps an element, the monadic map kept a value;
where it drops one, the map dropped one. -/
theorem filterMapM_sel {α β γ : Type} (f : α → Option (Option β)) (sel : α → Option γ)
    (hsel : ∀ a ob, f a = some ob → ob.isSome = (sel a).isSome) :
    ∀ (L : List α) (out : List β), L.filterMapM f = some out →
      out.length = (L.filterMap sel).length ∧
      ∀ (l : Nat) (c : γ), (L.filterMap sel)[l]? = some c →
        ∃ a ∈ L, sel a = some c ∧ ∃ v, out[l]? = some v ∧ f a = some (some v)
  | [], out, h => by
    simp only [List.filterMapM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun l c hc => by simp at hc⟩
  | a :: L, out, h => by
    rw [List.filterMapM_cons] at h
    simp only [bind, Option.bind] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some ob =>
      simp only [ha] at h
      have hs := hsel a ob ha
      cases ob with
      | none =>
        have hn : sel a = none := by
          cases hsa : sel a with
          | none => rfl
          | some _ => rw [hsa] at hs; exact nomatch hs
        obtain ⟨hl, hall⟩ := filterMapM_sel f sel hsel L out h
        rw [List.filterMap_cons_none hn]
        exact ⟨hl, fun l c hc => by
          obtain ⟨a', ha', h1, h2⟩ := hall l c hc
          exact ⟨a', List.mem_cons_of_mem _ ha', h1, h2⟩⟩
      | some b =>
        obtain ⟨c0, hc0⟩ : ∃ c0, sel a = some c0 := by
          cases hsa : sel a with
          | none => rw [hsa] at hs; exact nomatch hs
          | some c0 => exact ⟨c0, rfl⟩
        simp only at h
        cases hL : L.filterMapM f with
        | none => simp [hL] at h
        | some ys =>
          simp only [hL, pure, Option.some.injEq] at h
          subst h
          obtain ⟨hl, hall⟩ := filterMapM_sel f sel hsel L ys hL
          rw [List.filterMap_cons_some hc0]
          refine ⟨by simp [hl], fun l c hc => ?_⟩
          cases l with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
            subst hc
            exact ⟨a, List.mem_cons_self, hc0, b, rfl, ha⟩
          | succ l =>
            obtain ⟨a', ha', h1, v, hv, h2⟩ := hall l c (by simpa using hc)
            exact ⟨a', List.mem_cons_of_mem _ ha', h1, v, by simpa using hv, h2⟩

/-! ## The generated rule, spelled out -/

/-- The generated rule's prefix variables. -/
@[expose] def genPvars (g : (ClassGen md)) : List (Expr md) :=
  (List.range g.pre.length).map fun i =>
    if i < g.nP then g.params.getD i default else g.slotVar (i - g.nP)

/-- The minor premise's slot of class `c`'s constructor `C`, as the
generator searches it. -/
@[expose] def genSlotOf (g : (ClassGen md)) (c : Nat) (C : Key md) : Option Nat :=
  (List.range g.slots.length).find? fun s => match g.slots.getD s default with
    | .minor c' C' _ => c' == c && C' == C
    | _ => false

/-- **The generated rule, spelled out** (`classGenRule`): the λ-telescope
of the prefix and the declared fields over the minor's variable applied
to the fields and, per recursive field `(i, t, tele)` of `x.recs`, the
`ih` λ `λ a⃗, rec_t p⃗ e⃗ (f_i a⃗)`. -/
theorem classGenRule_spec {g : (ClassGen md)} {recOf : Nat → Option (Key md)} {rlvls : List Level}
    {c : Nat} {x : (ClassCtor md)} {gen : (Expr md)}
    (h : Ix.Kernel.classGenRule g recOf rlvls c x = some gen) :
    ∃ (s : Nat) (fvs : List (Expr md)) (res : (Expr md)) (ws ihs : List (Expr md)),
      genSlotOf g c x.cv.name = some s ∧ s < g.slots.length ∧
      Ix.Kernel.openPisAtFvars x.nF x.tyD g.pre.length = some (fvs, res) ∧
      Ix.Kernel.targetPiDomsWith fvs x.tyN = some ws ∧
      gen = closeLams (g.pre ++ fvs.map g.binder) 0
        (Expr.mkAppN (g.slotVar s) (fvs ++ ihs)) ∧
      ihs.length = x.recs.length ∧
      ∀ (l : Nat) (q : Nat × Nat × Nat), x.recs[l]? = some q →
        ∃ (xs idx : List (Expr md)) (r : Key md) (ih : (Expr md)), ihs[l]? = some ih ∧
          g.ihParts q.2.1 q.2.2 (ws.getD q.1 default) (g.pre.length + x.nF) = some (xs, idx) ∧
          recOf q.2.1 = some r ∧
          ih = closeLams (xs.map g.binder) (g.pre.length + x.nF)
            (Expr.mkAppN (.const r rlvls) (genPvars g ++ idx ++
              [Expr.mkAppN (fvs.getD q.1 default) xs])) := by
  unfold Ix.Kernel.classGenRule at h
  obtain ⟨⟨s, sl⟩, hs, h⟩ := Option.bind_eq_some_iff.mp h
  let P : Ix.Kernel.ClassSlot md → Bool := fun sl => match sl with
    | .minor c' C _ => c' == c && C == x.cv.name | _ => false
  have hs' : ((List.range g.slots.length).zip g.slots).find? (fun q => P q.2) = some (s, sl) := by
    rw [← hs]; exact find?_congr_mem _ (fun q _ => by cases q; rfl)
  rw [find?_zip_range P] at hs'
  obtain ⟨s', hs'', hss⟩ := Option.map_eq_some_iff.mp hs'
  obtain ⟨rfl, -⟩ := Prod.mk.inj hss
  have hsl : s' < g.slots.length := List.mem_range.mp (List.mem_of_find?_eq_some hs'')
  obtain ⟨⟨fvs, res⟩, hop, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ws, hws, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ihs, hihs, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def, Option.some.injEq] at h
  subst h
  obtain ⟨hlen, hall⟩ := filterMapM_sel _ (fun i => match x.kinds.getD i .ordinary with
      | .recursive t tele => some (i, t, tele)
      | .ordinary => none) (by
        intro a ob ha
        simp only at ha ⊢
        split at ha
        · next hk => simp only [hk, Option.some.injEq] at ha ⊢; subst ha; rfl
        · next t tele hk =>
          simp only [hk]
          obtain ⟨⟨xs, idx⟩, -, ha⟩ := Option.bind_eq_some_iff.mp ha
          obtain ⟨r, -, ha⟩ := Option.bind_eq_some_iff.mp ha
          simp only [Option.pure_def, Option.some.injEq] at ha
          subst ha; rfl) _ ihs hihs
  refine ⟨s', fvs, res, ws, ihs, ?_, hsl, hop, hws, rfl, by rw [hlen]; rfl, ?_⟩
  · unfold genSlotOf
    rw [← hs'']
    rfl
  · intro l q hq
    obtain ⟨i, -, hsel, v, hv, hfi⟩ := hall l q hq
    simp only at hsel hfi
    split at hsel
    · next t tele hk =>
      simp only [Option.some.injEq] at hsel
      subst hsel
      simp only [hk] at hfi
      obtain ⟨⟨xs, idx⟩, hparts, hfi⟩ := Option.bind_eq_some_iff.mp hfi
      obtain ⟨r, hr, hfi⟩ := Option.bind_eq_some_iff.mp hfi
      simp only [Option.pure_def, Option.some.injEq] at hfi
      exact ⟨xs, idx, r, v, hv, hparts, hr, hfi.symm⟩
    · exact nomatch hsel

/-! ## Erasure-equal to a variable or a constant -/

theorem erasedEq_fvar_inv {e : (Expr md)} {i : Nat} {T : (Expr md)} (h : Expr.ErasedEq e (.fvar i T)) :
    ∃ T', e = .fvar i T' := by
  cases e <;> simp_all [Expr.ErasedEq]

theorem erasedEq_const_inv {e : (Expr md)} {n : Key md} {us : List Level}
    (h : Expr.ErasedEq e (.const n us)) : e = .const n us := by
  cases e <;> simp_all [Expr.ErasedEq]

/-! ## The generated `ih`s are scoped -/

open Ix.Kernel (ScB ClassGenScoped) in
theorem genPvars_scoped {g : (ClassGen md)} (hg : ClassGenScoped g) :
    ∀ (k : Nat) (a : (Expr md)), (genPvars g)[k]? = some a → ∃ T, a = .fvar k T ∧ ScB k T := by
  intro k a hk
  unfold genPvars at hk
  rw [List.getElem?_map] at hk
  cases hr : (List.range g.pre.length)[k]? with
  | none => rw [hr] at hk; exact nomatch hk
  | some k' =>
    rw [hr] at hk
    obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hr
    simp only [List.getElem_range, Option.map_some, Option.some.injEq] at hk
    subst hk
    split
    · next hiP =>
      have hiP' : k < g.params.length := by rw [hg.params_len]; exact hiP
      obtain ⟨ty, hxe, hty⟩ := hg.params k _ (List.getElem?_eq_getElem hiP')
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiP', Option.getD_some, hxe]
      exact ⟨ty, rfl, hty⟩
    · next hiP =>
      refine ⟨.sort .zero, ?_, ScB.sort _ _⟩
      simp only [ClassGen.slotVar]
      congr 1; omega

theorem genPvars_length (g : (ClassGen md)) : (genPvars g).length = g.pre.length := by
  simp [genPvars]

/-! ## The stored generated rule's shape -/

/-- An application whose head is a variable or a constant: its spine's
arguments, the head itself. -/
theorem getApp_mkAppN_atom {h : (Expr md)} (hh : (∃ i T, h = .fvar i T) ∨ ∃ n us, h = .const n us)
    (as : List (Expr md)) :
    (Expr.mkAppN h as).getAppFn = h ∧ (Expr.mkAppN h as).getAppArgs = as := by
  rw [Ix.Kernel.Expr.getAppFn_mkAppN, Ix.Kernel.Expr.getAppArgs_mkAppN]
  rcases hh with ⟨i, T, rfl⟩ | ⟨n, us, rfl⟩ <;> exact ⟨rfl, rfl⟩

open Ix.Kernel (ScB ClassGenScoped) in
/-- **The stored generated rule, opened** (the rule stored AS GENERATED,
kernel D1): its binders are the generator's (up to the annotations of
free variables), its body the minor's variable over the fields' variables
and one `ih` λ per recursive field, each opening its telescope — the
walked field's, the generator's binder datum — to the call of the
callee's recursor constant at the prefix variables, the index arguments
and the applied field. -/
theorem genRule_shapeD {g : (ClassGen md)} (hg : ClassGenScoped g)
    {recOf : Nat → Option (Key md)} {rlvls : List Level} {c : Nat} {x : (ClassCtor md)}
    (hx : x ∈ g.ctors.getD c []) {gen : (Expr md)}
    (hgen : Ix.Kernel.classGenRule g recOf rlvls c x = some gen) {rhs : (Expr md)} (hrhs : rhs = gen) :
    ∃ (fvs : List (Expr md)) (res : (Expr md)) (ws : List (Expr md)) (s : Nat)
      (bs : List ((Expr md) × BinderMeta)) (body : (Expr md)),
      Ix.Kernel.openPisAtFvars x.nF x.tyD g.pre.length = some (fvs, res) ∧
      Ix.Kernel.targetPiDomsWith fvs x.tyN = some ws ∧
      genSlotOf g c x.cv.name = some s ∧ s < g.slots.length ∧
      openLamsM (g.pre.length + x.nF) rhs 0 = some (bs, body) ∧
      (∀ (k : Nat) (b nd : (Expr md) × BinderMeta), bs[k]? = some b →
        (g.pre ++ fvs.map g.binder)[k]? = some nd → Expr.ErasedEq b.1 nd.1 ∧ b.2 = nd.2) ∧
      (∃ T, body.getAppFn = .fvar (g.nP + s) T) ∧
      body.getAppArgs.length = x.nF + x.recs.length ∧
      (∀ k, k < x.nF → ∃ T, body.getAppArgs[k]? = some (.fvar (g.pre.length + k) T)) ∧
      ∀ (l : Nat) (q : Nat × Nat × Nat), x.recs[l]? = some q →
        ∃ (r : Key md) (xs idx : List (Expr md)) (bl : List ((Expr md) × BinderMeta)) (call : (Expr md)),
          recOf q.2.1 = some r ∧
          g.ihParts q.2.1 q.2.2 (ws.getD q.1 default) (g.pre.length + x.nF) = some (xs, idx) ∧
          openLamsM q.2.2 (body.getAppArgs.getD (x.nF + l) default) (g.pre.length + x.nF)
            = some (bl, call) ∧
          call.getAppFn = .const r rlvls ∧ g.pre.length < call.getAppArgs.length ∧
          (∀ k, k < g.pre.length → ∃ T, call.getAppArgs[k]? = some (.fvar k T)) ∧
          bl.length = xs.length ∧
          (∀ (k : Nat) (b : (Expr md) × BinderMeta) (y : (Expr md)), bl[k]? = some b → xs[k]? = some y →
            Expr.ErasedEq b.1 y.fvarTypeD ∧ b.2 = g.bm) ∧
          (call.getAppArgs.drop g.pre.length).length = idx.length + 1 ∧
          ∀ (k : Nat) (z a : (Expr md)), (call.getAppArgs.drop g.pre.length)[k]? = some z →
            (idx ++ [Expr.mkAppN (fvs.getD q.1 default) xs])[k]? = some a →
            Expr.ErasedEq z a := by
  subst hrhs
  obtain ⟨s, fvs, res, ws, ihs, hslot, hsl, hop, hws, rfl, hlen, hihs⟩ := classGenRule_spec hgen
  obtain ⟨hpl, hpre⟩ := Ix.Kernel.ClassGen.prefixBinders_scoped hg hg.pre
  have htyD : ScB g.pre.length x.tyD := (hg.tyD c x hx).mono (by omega)
  obtain ⟨hfl, hfvs, -⟩ := ScB.openPis hop htyD
  have hfvS : ∀ k, k < x.nF → ∃ ty, fvs.getD k default = .fvar (g.pre.length + k) ty ∧
      ScB (g.pre.length + k) ty := by
    intro k hk
    obtain ⟨ty, hxe, hty⟩ := hfvs k _ (List.getElem?_eq_getElem (by omega))
    exact ⟨ty, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some, hxe], hty⟩
  have hD : g.pre.length ≤ g.pre.length + x.nF := Nat.le_add_right _ _
  -- the `ih`s' parts, scoped
  have hihS : ∀ (l : Nat) (q : Nat × Nat × Nat), x.recs[l]? = some q →
      ∃ (xs idx : List (Expr md)) (r : Key md) (ih : (Expr md)), ihs[l]? = some ih ∧
        recOf q.2.1 = some r ∧
        g.ihParts q.2.1 q.2.2 (ws.getD q.1 default) (g.pre.length + x.nF) = some (xs, idx) ∧
        xs.length = q.2.2 ∧
        (∀ (k : Nat) (y : (Expr md)), xs[k]? = some y →
          ∃ ty, y = .fvar (g.pre.length + x.nF + k) ty ∧ ScB (g.pre.length + x.nF + k) ty) ∧
        (∀ a ∈ idx, ScB (g.pre.length + x.nF + q.2.2) a) ∧
        q.1 < x.nF ∧
        ScB (g.pre.length + x.nF + q.2.2) (Expr.mkAppN (.const r rlvls) (genPvars g ++ idx ++
              [Expr.mkAppN (fvs.getD q.1 default) xs])) ∧
        ih = closeLams (xs.map g.binder) (g.pre.length + x.nF)
            (Expr.mkAppN (.const r rlvls) (genPvars g ++ idx ++
              [Expr.mkAppN (fvs.getD q.1 default) xs])) := by
    intro l q hq
    obtain ⟨xs, idx, r, ih, hih, hparts, hr, rfl⟩ := hihs l q hq
    obtain ⟨i, t, tele⟩ := q
    obtain ⟨hi, -⟩ := Ix.Kernel.ClassGen.recs_mem (List.mem_of_getElem? hq)
    have hw : ScB (g.pre.length + x.nF) (ws.getD i default) :=
      ScB.targetPiDomsWith_getD hws ((hg.tyN c x hx).mono (by omega)) (fun a ha => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
        obtain ⟨ty, hxe, hty⟩ := hfvs k _ (List.getElem?_eq_getElem hk)
        rw [hxe]; exact ScB.fvar (by omega) hty) (by omega)
    obtain ⟨hxl, hxs, hidx⟩ := Ix.Kernel.ClassGen.ihParts_scoped hw (Nat.le_refl _) hparts
    refine ⟨xs, idx, r, _, hih, hr, hparts, hxl, hxs, hidx, hi, ?_, rfl⟩
    refine ScB.mkAppN (ScB.const _ _ _) fun b hb => ?_
    rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
        obtain ⟨T, hT, hTs⟩ := genPvars_scoped hg k _ (List.getElem?_eq_getElem hk)
        rw [genPvars_length] at hk
        rw [hT]
        exact ScB.fvar (by omega) hTs
      · exact hidx b hb
    · simp only [List.mem_singleton] at hb
      subst hb
      obtain ⟨ty, hfe, hty⟩ := hfvS i hi
      rw [hfe]
      refine ScB.mkAppN (ScB.fvar (by omega) hty) fun b hb => ?_
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
      obtain ⟨ty', hxe, hty'⟩ := hxs k _ (List.getElem?_eq_getElem hk)
      rw [hxe]
      exact ScB.fvar (by omega) hty'
  have hihB : ∀ ih ∈ ihs, ScB (g.pre.length + x.nF) ih := by
    intro ih hmem
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hmem
    obtain ⟨q, hq⟩ : ∃ q, x.recs[l]? = some q := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨xs, idx, r, ih, hih, -, -, hxl, hxs, -, -, hcB, hihE⟩ := hihS l q hq
    rw [List.getElem?_eq_getElem hl] at hih
    obtain rfl := Option.some.inj hih
    rw [hihE]
    refine ScB.of_closeLams (fun k nd hk => ?_) (by rw [List.length_map, hxl]; exact hcB)
    rw [List.getElem?_map] at hk
    cases hxk : xs[k]? with
    | none => rw [hxk] at hk; exact nomatch hk
    | some xk =>
      rw [hxk] at hk
      obtain rfl := (Option.some.inj hk).symm
      obtain ⟨ty', hxe, hty'⟩ := hxs k xk hxk
      exact ScB.binder g hxe hty'
  have hnds : ∀ p ∈ g.pre ++ fvs.map g.binder, p.1.looseBVarsBounded 0 = true := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      exact (hpre k _ (List.getElem?_eq_getElem hk)).2
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      exact (ScB.openPis_binders (fun _ => rfl) hop htyD k _ (List.getElem?_eq_getElem hk)).2
  have hBS : ScB (g.pre.length + x.nF)
      (Expr.mkAppN (g.slotVar s) (fvs ++ ihs)) := by
    refine ScB.mkAppN (ScB.fvar (by omega) (ScB.sort _ _)) fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨ty, hxe, hty⟩ := hfvs k _ (List.getElem?_eq_getElem hk)
      rw [hxe]; exact ScB.fvar (by omega) hty
    · exact hihB a ha
  obtain ⟨bs, R, hopR, hR, hbs⟩ := open_of_erasedEq_closeLams _ 0 _ _ hnds hBS.2
    (Expr.ErasedEq.rfl _)
  have hndsl : (g.pre ++ fvs.map g.binder).length = g.pre.length + x.nF := by simp [hfl]
  rw [hndsl] at hopR
  obtain ⟨hfn, hlenR, hpt⟩ := erasedEq_getApp R _ hR
  obtain ⟨hh1, hh2⟩ := getApp_mkAppN_atom (h := g.slotVar s)
    (Or.inl ⟨g.nP + s, .sort .zero, rfl⟩) (fvs ++ ihs)
  rw [hh1] at hfn
  rw [hh2] at hlenR hpt
  have hlenA : (fvs ++ ihs).length = x.nF + x.recs.length := by simp [hfl, hlen]
  refine ⟨fvs, res, ws, s, bs, R, hop, hws, hslot, hsl, hopR, hbs, ?_, by rw [hlenR, hlenA], ?_, ?_⟩
  · exact erasedEq_fvar_inv (i := g.nP + s) (T := .sort .zero) hfn
  · intro k hk
    obtain ⟨z, hz⟩ : ∃ z, R.getAppArgs[k]? = some z :=
      ⟨_, List.getElem?_eq_getElem (by rw [hlenR, hlenA]; omega)⟩
    have ha : (fvs ++ ihs)[k]? = some (fvs.getD k default) := by
      rw [List.getElem?_append_left (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)]; rfl
    obtain ⟨ty, hfe, -⟩ := hfvS k hk
    have hzE := hpt k z _ hz ha
    rw [hfe] at hzE
    obtain ⟨T'', rfl⟩ := erasedEq_fvar_inv hzE
    exact ⟨T'', hz⟩
  · intro l q hq
    obtain ⟨xs, idx, r, ih, hih, hr, hparts, hxl, hxs, hidx, -, hcB, hihE⟩ := hihS l q hq
    have hl : l < x.recs.length := (List.getElem?_eq_some_iff.mp hq).1
    obtain ⟨z, hz⟩ : ∃ z, R.getAppArgs[x.nF + l]? = some z :=
      ⟨_, List.getElem?_eq_getElem (by rw [hlenR, hlenA]; omega)⟩
    have ha : (fvs ++ ihs)[x.nF + l]? = some ih := by
      rw [List.getElem?_append_right (by omega), hfl, Nat.add_sub_cancel_left]; exact hih
    have hzE := hpt (x.nF + l) z ih hz ha
    rw [hihE] at hzE
    have hxsB : ∀ p ∈ xs.map g.binder, p.1.looseBVarsBounded 0 = true := by
      intro p hp
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
      obtain ⟨ty', hxe, hty'⟩ := hxs k _ (List.getElem?_eq_getElem hk)
      exact (ScB.binder g hxe hty').2
    obtain ⟨bl, call, hop2, hcall, hbl⟩ := open_of_erasedEq_closeLams _ _ _ z hxsB hcB.2 hzE
    rw [List.length_map, hxl] at hop2
    have hzD : R.getAppArgs.getD (x.nF + l) default = z := by
      rw [List.getD_eq_getElem?_getD, hz]; rfl
    obtain ⟨hfn2, hlen2, hpt2⟩ := erasedEq_getApp call _ hcall
    obtain ⟨hc1, hc2⟩ := getApp_mkAppN_atom (h := .const r rlvls) (Or.inr ⟨r, rlvls, rfl⟩)
      (genPvars g ++ idx ++ [Expr.mkAppN (fvs.getD q.1 default) xs])
    rw [hc1] at hfn2
    rw [hc2] at hlen2 hpt2
    have hbllen : bl.length = xs.length := by
      rw [openLamsM_length _ hop2, hxl]
    refine ⟨r, xs, idx, bl, call, hr, hparts, by rw [hzD]; exact hop2,
      erasedEq_const_inv hfn2, by rw [hlen2]; simp [genPvars_length], ?_, hbllen, ?_,
      by rw [List.length_drop, hlen2]; simp [genPvars_length], ?_⟩
    · intro k hk
      obtain ⟨z2, hz2⟩ : ∃ z2, call.getAppArgs[k]? = some z2 :=
        ⟨_, List.getElem?_eq_getElem (by rw [hlen2]; simp [genPvars_length]; omega)⟩
      obtain ⟨a, ha2⟩ : ∃ a, (genPvars g)[k]? = some a :=
        ⟨_, List.getElem?_eq_getElem (by rw [genPvars_length]; exact hk)⟩
      have ha3 : (genPvars g ++ idx ++ [Expr.mkAppN (fvs.getD q.1 default) xs])[k]? = some a := by
        rw [List.append_assoc, List.getElem?_append_left (by rw [genPvars_length]; exact hk)]
        exact ha2
      obtain ⟨T, rfl, -⟩ := genPvars_scoped hg k a ha2
      obtain ⟨T'', rfl⟩ := erasedEq_fvar_inv (hpt2 k z2 _ hz2 ha3)
      exact ⟨T'', hz2⟩
    · intro k b y hb hy
      obtain ⟨nd, hnd⟩ : ∃ nd, (xs.map g.binder)[k]? = some nd := ⟨_, by
        rw [List.getElem?_map, hy]; rfl⟩
      obtain ⟨h1, h2⟩ := hbl k b nd hb hnd
      rw [List.getElem?_map, hy] at hnd
      obtain rfl := (Option.some.inj hnd)
      exact ⟨h1, h2⟩
    · intro k z2 a hz2 ha2
      rw [List.getElem?_drop] at hz2
      refine hpt2 (g.pre.length + k) z2 a hz2 ?_
      rw [List.append_assoc, List.getElem?_append_right (by simp [genPvars_length]),
        genPvars_length, Nat.add_sub_cancel_left]
      exact ha2
