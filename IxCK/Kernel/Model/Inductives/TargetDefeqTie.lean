module

public import IxCK.Kernel.Model.Inductives.TargetCallKit
public import IxCK.Kernel.Model.Inductives.ContN2
public import IxCK.Kernel.Verify.Inductives.ClassMatchRun
import IxCK.Kernel.Model.Inductives.TargetFrame
import IxCK.Kernel.Model.Inductives.TargetIhSlot
import IxCK.Kernel.Model.Inductives.ContFrame
import IxCK.Kernel.Model.Inductives.StructFrameKit
import IxCK.Kernel.Model.Annot.BitClosed
import IxCK.Kernel.Model.Annot.BitInst
import IxCK.Kernel.Model.Annot.BitRename
import IxCK.Kernel.Model.Rules.Sound
import IxCK.Kernel.Semantics.Tower.TowerKit
import IxCK.Kernel.Semantics.Tower.SumTower
import IxCK.Kernel.Verify.Rules.Bridge
import IxCK.Kernel.Model.Rules.Reads
public import IxCK.Kernel.Model.Inductives.OpsRules
import IxCK.Kernel.Verify.Inductives.RecCheckScope
import IxCK.Kernel.Verify.InferLeaves
import IxCK.Kernel.Verify.Shift

public section

/-!
# The defeq tie: a class match reads alike

The recursor check matches a recursor class against an instantiation the
positivity check recorded PER COMPONENT (`targetClassMatch`): levels by `Level.isEquivList`, every parameter by the
kernel's defeq — over the class's recursor prefix `pfvs`, with the
block's members abstracted to holes on top.  At a `Prop`-valued class the
class induction reads DECODINGS (the hole fits at the class's parameter
FRAME), not merely readings of types: two instances whose majors read
alike need not share a frame (`P Nat`, `P Bool`: both `{pt}`), which is
why the match is per component and not one defeq of the two majors.

What the model needs is that the FRAMES agree: every parameter pair
reads alike at every valuation of the prefix.  The defeq ran over the
holes, so its soundness (`Rules.defeq_sound`) equates the two readings
at every valuation of the holes that carries values of the formers'
types — in particular at the members' own values, where the abstraction
reads as the concrete term (`targetAbs_read`); the holes sit above the
prefix, so the concrete readings are the prefix-depth ones lifted
(`denoteMeta_lift`).  A syntactically equal pair needs no defeq: the
abstraction read at the members' values gives it directly.

* `walkCtx_holes` — the prefix's walk context extended by the holes at
  values of the formers' types;
* `param_read_eq` — one matched pair (`ParamMatch`) reads alike at the
  prefix;
* `params_read_eq` — a matched parameter spine's readings, mapped;
* `keyFrame_eq_of_params` — spines reading alike give one key frame
  (whence one fit, one carrier, one index set).
-/

namespace Ix.Kernel.Model

variable {md : Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel.Term Ix.Kernel.Verify
open Ix.Kernel (Env Expr Name Level CheckMode)

universe w

variable {V : Type w} [SetTheory V]

/-! ## The canonical move, syntactically -/

/-- A frame list read backwards has the variable `i` at position `i`. -/
theorem fvarList_rev_getElem {E : Nat} {L : List (Expr md)} (hL : FvarList E L.reverse) {i : Nat}
    {x : (Expr md)} (hx : L[i]? = some x) : ∃ ty, x = .fvar i ty := by
  have hlen : L.length = E := by rw [← List.length_reverse]; exact hL.1
  have hi : i < E := by have := (List.getElem?_eq_some_iff.mp hx).1; omega
  obtain ⟨ty, hty⟩ := hL.2.1 (E - 1 - i) (by omega)
  rw [List.getElem?_reverse (by omega), show L.length - 1 - (E - 1 - i) = i by omega, hx,
    Option.some.injEq] at hty
  exact ⟨ty, by rw [hty]; congr 1; omega⟩

/-- Moving to openers at their own indices is invisible to erasure. -/
theorem canon_erasedEq {pfvs : List (Expr md)}
    (hp : ∀ (i : Nat) (x : (Expr md)), pfvs[i]? = some x → ∃ ty, x = .fvar i ty) :
    ∀ (a : (Expr md)), a.fvarsBelow pfvs.length →
      Expr.ErasedEq (Ix.Kernel.targetCanonParams pfvs a) a := by
  intro a
  induction a with
  | bvar i => intro _; exact Expr.ErasedEq.rfl _
  | fvar i ty =>
    intro h
    simp only [Expr.fvarsBelow] at h
    obtain ⟨ty', hty'⟩ := hp i _ (List.getElem?_eq_getElem h)
    simp only [Ix.Kernel.targetCanonParams, Ix.Kernel.Expr.replaceFVars, List.getElem?_eq_getElem h,
      Option.getD_some]
    rw [hty']
    simp [Expr.ErasedEq]
  | sort u => intro _; exact Expr.ErasedEq.rfl _
  | const n us => intro _; exact Expr.ErasedEq.rfl _
  | lit l => intro _; exact Expr.ErasedEq.rfl _
  | app f a ihf iha =>
    intro h
    simp only [Expr.fvarsBelow] at h
    have h1 := ihf h.1
    have h2 := iha h.2
    simp only [Ix.Kernel.targetCanonParams] at h1 h2 ⊢
    simp only [Ix.Kernel.Expr.replaceFVars, Expr.ErasedEq]
    exact ⟨h1, h2⟩
  | lam t b m iht ihb =>
    intro h
    simp only [Expr.fvarsBelow] at h
    have h1 := iht h.1
    have h2 := ihb h.2
    simp only [Ix.Kernel.targetCanonParams] at h1 h2 ⊢
    simp only [Ix.Kernel.Expr.replaceFVars, Expr.ErasedEq]
    exact ⟨trivial, h1, h2⟩
  | forallE t b m iht ihb =>
    intro h
    simp only [Expr.fvarsBelow] at h
    have h1 := iht h.1
    have h2 := ihb h.2
    simp only [Ix.Kernel.targetCanonParams] at h1 h2 ⊢
    simp only [Ix.Kernel.Expr.replaceFVars, Expr.ErasedEq]
    exact ⟨trivial, h1, h2⟩
  | letE t v b _ iht ihv ihb =>
    intro h
    simp only [Expr.fvarsBelow] at h
    have h1 := iht h.1
    have h2 := ihv h.2.1
    have h3 := ihb h.2.2
    simp only [Ix.Kernel.targetCanonParams] at h1 h2 h3 ⊢
    simp only [Ix.Kernel.Expr.replaceFVars, Expr.ErasedEq]
    exact ⟨h1, h2, h3⟩
  | proj s i e ih =>
    intro h
    simp only [Expr.fvarsBelow] at h
    have h1 := ih h
    simp only [Ix.Kernel.targetCanonParams] at h1 ⊢
    simp only [Ix.Kernel.Expr.replaceFVars, Expr.ErasedEq]
    exact ⟨trivial, trivial, h1⟩

/-- The canonical move's leaves are the openers'. -/
theorem canon_leaves {pfvs : List (Expr md)} :
    ∀ (a : (Expr md)), a.fvarsBelow pfvs.length →
      ∀ l ∈ (Ix.Kernel.targetCanonParams pfvs a).fvarLeaves, ∃ x ∈ pfvs, l ∈ x.fvarLeaves := by
  intro a
  induction a with
  | bvar i => intro _ l hl; simp [Ix.Kernel.targetCanonParams, Ix.Kernel.Expr.replaceFVars,
      Ix.Kernel.Expr.fvarLeaves] at hl
  | fvar i ty =>
    intro h l hl
    simp only [Expr.fvarsBelow] at h
    simp only [Ix.Kernel.targetCanonParams, Ix.Kernel.Expr.replaceFVars, List.getElem?_eq_getElem h,
      Option.getD_some] at hl
    exact ⟨_, List.getElem_mem h, hl⟩
  | sort u => intro _ l hl; simp [Ix.Kernel.targetCanonParams, Ix.Kernel.Expr.replaceFVars,
      Ix.Kernel.Expr.fvarLeaves] at hl
  | const n us => intro _ l hl; simp [Ix.Kernel.targetCanonParams, Ix.Kernel.Expr.replaceFVars,
      Ix.Kernel.Expr.fvarLeaves] at hl
  | lit v => intro _ l hl; simp [Ix.Kernel.targetCanonParams, Ix.Kernel.Expr.replaceFVars,
      Ix.Kernel.Expr.fvarLeaves] at hl
  | app f a ihf iha =>
    intro h l hl
    simp only [Expr.fvarsBelow] at h
    simp only [Ix.Kernel.targetCanonParams, Ix.Kernel.Expr.replaceFVars, Ix.Kernel.Expr.fvarLeaves,
      List.mem_append] at hl
    rcases hl with hl | hl
    · exact ihf h.1 l hl
    · exact iha h.2 l hl
  | lam t b m iht ihb =>
    intro h l hl
    simp only [Expr.fvarsBelow] at h
    simp only [Ix.Kernel.targetCanonParams, Ix.Kernel.Expr.replaceFVars, Ix.Kernel.Expr.fvarLeaves,
      List.mem_append] at hl
    rcases hl with hl | hl
    · exact iht h.1 l hl
    · exact ihb h.2 l hl
  | forallE t b m iht ihb =>
    intro h l hl
    simp only [Expr.fvarsBelow] at h
    simp only [Ix.Kernel.targetCanonParams, Ix.Kernel.Expr.replaceFVars, Ix.Kernel.Expr.fvarLeaves,
      List.mem_append] at hl
    rcases hl with hl | hl
    · exact iht h.1 l hl
    · exact ihb h.2 l hl
  | letE t v b _ iht ihv ihb =>
    intro h l hl
    simp only [Expr.fvarsBelow] at h
    simp only [Ix.Kernel.targetCanonParams, Ix.Kernel.Expr.replaceFVars, Ix.Kernel.Expr.fvarLeaves,
      List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    · exact iht h.1 l hl
    · exact ihv h.2.1 l hl
    · exact ihb h.2.2 l hl
  | proj s i e ih =>
    intro h l hl
    simp only [Expr.fvarsBelow] at h
    simp only [Ix.Kernel.targetCanonParams, Ix.Kernel.Expr.replaceFVars,
      Ix.Kernel.Expr.fvarLeaves] at hl
    exact ih h l hl

/-! ## The prefix extended by the holes -/

section Walk

variable {envT : (Env md)} {mT : EnvModel V envT} {φ : LevelParam → Nat}

/-- The holes' valuation slots: hole `t` of `k` sits at `k - 1 - t`. -/
theorem consList_hole {hv : List V} {σ : Nat → V} {t : Nat} (ht : t < hv.length) :
    consList hv σ (hv.length - 1 - t) = hv.getD t pt := by
  rw [consList_getD_of_lt _ _ _ (by omega), show hv.length - 1 - (hv.length - 1 - t) = t by omega]

/-- **The prefix's walk context extended by the holes**, at values `hv`
of the formers' (closed) types. -/
theorem walkCtx_holes
    (hacl : ∀ (n : Key md) (ψ : LevelParam → Nat) (m k : Nat), (mT.acval n ψ).liftN m k = mT.acval n ψ)
    {D : Nat} {L : List (Expr md)} (hL : FvarList D L) {σ : Nat → V} {Δ : List AnnotTerm}
    (hW : WalkCtx V mT φ D σ Δ L) {formerTys : List (Expr md)} {hv : List V}
    (hvl : hv.length = formerTys.length)
    (hformer : ∀ t, t < formerTys.length →
      (formerTys.getD t default).hasFvar = false ∧
      (formerTys.getD t default).looseBVarsBounded 0 = true ∧
      ConstsBound envT (formerTys.getD t default) ∧
      ∃ T : AnnotTerm, denoteMeta mT.acval envT φ 0 (formerTys.getD t default) = some T ∧
        (∀ σ : Nat → V, WellDenotedV V σ T) ∧ ∀ σ : Nat → V, hv.getD t pt ∈ˢ interp V σ T) :
    ∃ Δ', FvarList (D + formerTys.length) ((Ix.Kernel.targetHoles formerTys D).reverse ++ L) ∧
      WalkCtx V mT φ (D + formerTys.length) (consList hv σ) Δ'
        ((Ix.Kernel.targetHoles formerTys D).reverse ++ L) := by
  have hacl1 : ∀ (n : Key md) (ψ : LevelParam → Nat) (k : Nat), (mT.acval n ψ).liftN 1 k = mT.acval n ψ :=
    fun n ψ k => hacl n ψ 1 k
  generalize hk : formerTys.length = k at *
  let Ts : List AnnotTerm := (List.range k).map fun t =>
    (denoteMeta mT.acval envT φ 0 (formerTys.getD t default)).getD default
  have hTsLen : Ts.length = k := by simp [Ts]
  have hTsGet : ∀ t, t < k → ∃ T, Ts.getD t default = T ∧
      denoteMeta mT.acval envT φ 0 (formerTys.getD t default) = some T ∧
      Term.bvarsBelow 0 T.erase ∧ (∀ σ : Nat → V, WellDenotedV V σ T) ∧
      ∀ σ : Nat → V, hv.getD t pt ∈ˢ interp V σ T := by
    intro t ht
    obtain ⟨hf, hb, -, T, hT, hG, hvT⟩ := hformer t ht
    refine ⟨T, ?_, hT, bvarsBelow_of_reading (m := mT) (Expr.WScoped.of_not_hasFvar hf) hb hT,
      hG, hvT⟩
    have hT' := hT
    rw [List.getD_eq_getElem?_getD] at hT'
    simp [Ts, List.getD_eq_getElem?_getD, List.getElem?_range ht, hT']
  have hL0 : FvarList (D + k) ((Ix.Kernel.targetHoles formerTys D).reverse ++ L) := by
    have h := fvarList_ihs hL formerTys (fun t ht => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      have := (hformer i (by omega)).1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
      exact Expr.WScoped.of_not_hasFvar this)
    rw [hk] at h
    exact h
  have h := walkCtx_ihs hacl hL hW formerTys Ts hv (by rw [hTsLen, hk]) (by rw [hvl, hTsLen])
    (fun t ht => by
      rw [hTsLen] at ht
      obtain ⟨T, hTe, hT, hcl, hG, hvT⟩ := hTsGet t ht
      obtain ⟨hf, hb, hcb, -⟩ := hformer t ht
      have hnl : ∀ l ∈ (formerTys.getD t default).fvarLeaves, Expr.fvar l.1 l.2 ∈ L := by
        intro l hl
        rw [Ix.Kernel.Expr.fvarLeaves_eq_nil_of_not_hasFvar hf] at hl
        exact nomatch hl
      refine ⟨hnl, hb, hcb, ?_, fun σ _ => by rw [hTe]; exact hG σ, ?_⟩
      · rw [hTe]
        exact denoteMeta_depth_of_closed hacl1 hf (fun j => liftN_eq_self_of_closed hcl j 1) hT D
      · rw [hTe]
        exact hvT _)
  rw [hTsLen] at h
  exact ⟨_, hL0, h⟩

/-! ## One matched pair reads alike -/

/-- The concrete side of an abstraction read at the members' values. -/
theorem readAgree_lift
    (hacl1 : ∀ (n : Key md) (ψ : LevelParam → Nat) (k : Nat), (mT.acval n ψ).liftN 1 k = mT.acval n ψ)
    {D k : Nat} {hvC : Nat → V} {o : Option AnnotTerm} {A : (Expr md)} (hA : Expr.WScoped D A)
    (h : ReadAgree (AbsAgree V k 0 hvC) o (denoteMeta mT.acval envT φ (D + k) A))
    {hv : List V} (hvl : hv.length = k) (hvget : ∀ t, t < k → hv.getD t pt = hvC t)
    (σ : Nat → V) :
    o.map (interp V (consList hv σ)) = (denoteMeta mT.acval envT φ D A).map (interp V σ) := by
  rw [denoteMeta_lift hacl1 hA (D + k) (by omega), show D + k - D = k by omega] at h
  cases ho : o with
  | none =>
    rw [ho] at h
    cases hd : denoteMeta mT.acval envT φ D A with
    | none => rfl
    | some a => rw [hd] at h; exact nomatch h
  | some x =>
    rw [ho] at h
    cases hd : denoteMeta mT.acval envT φ D A with
    | none => rw [hd] at h; exact nomatch h
    | some a =>
      rw [hd] at h
      obtain ⟨hval, -⟩ := h [] (consList hv σ) rfl (fun t ht => by
        rw [← hvl] at ht ⊢
        rw [consList_hole ht, hvget t (by omega)])
      simp only [Option.map_some, Option.some.injEq]
      rw [consList_nil] at hval
      rw [hval, ← hvl, interp_liftN_consList]

set_option maxHeartbeats 4000000 in
/-- **One matched parameter pair reads alike at the prefix**: at a
prefix walk context over the openers
`pfvs`, with the holes valued at the members' own values `hv` (values of
the formers' types, `hformer`; the abstraction read back, `hnames`), a
pair the class match passed (`ParamMatch`) at operations judged by the rules
has one reading at the prefix's valuation. -/
theorem param_read_eqO {O : RulesOps md}
    (hacl : ∀ (n : Key md) (ψ : LevelParam → Nat) (m k : Nat), (mT.acval n ψ).liftN m k = mT.acval n ψ)
    (hin : ∀ ψ, Rules.RulesInputs V mT ψ) {D : Nat} {pfvs : List (Expr md)}
    (hL : FvarList D pfvs.reverse) {σ : Nat → V} {Δ : List AnnotTerm}
    (hW : WalkCtx V mT φ D σ Δ pfvs.reverse)
    {names : List (Key md)} {lvls : List Level} {formerTys : List (Expr md)} {hv : List V}
    (hvl : hv.length = formerTys.length)
    (hformer : ∀ t, t < formerTys.length →
      (formerTys.getD t default).hasFvar = false ∧
      (formerTys.getD t default).looseBVarsBounded 0 = true ∧
      ConstsBound envT (formerTys.getD t default) ∧
      ∃ T : AnnotTerm, denoteMeta mT.acval envT φ 0 (formerTys.getD t default) = some T ∧
        (∀ σ : Nat → V, WellDenotedV V σ T) ∧ ∀ σ : Nat → V, hv.getD t pt ∈ˢ interp V σ T)
    (hnames : ∀ (n : Key md) (t : Nat), names.findIdx? (· == n) = some t →
      t < formerTys.length ∧ ∃ ci : (Ix.Kernel.ConstantInfo md), envT.find? n = some ci ∧
        lvls.length = ci.toConstantVal.levelParams.length ∧
        ∀ σ : Nat → V, interp V σ (mT.acval n (Level.substFn φ ci.toConstantVal.levelParams lvls))
          = hv.getD t pt)
    {a b : (Expr md)}
    (hm : Ix.Kernel.ParamMatch O.ops envT (D + formerTys.length)
      (Ix.Kernel.targetAbs names lvls (Ix.Kernel.targetHoles formerTys D)) pfvs a b) :
    (denoteMeta mT.acval envT φ D a).map (interp V σ)
      = (denoteMeta mT.acval envT φ D b).map (interp V σ) := by
  have hacl1 : ∀ (n : Key md) (ψ : LevelParam → Nat) (k : Nat), (mT.acval n ψ).liftN 1 k = mT.acval n ψ :=
    fun n ψ k => hacl n ψ 1 k
  obtain ⟨-, -, haf, hbf, hcase⟩ := hm
  have hpl : pfvs.length = D := by rw [← List.length_reverse]; exact hL.1
  have hp := fun i x (hx : pfvs[i]? = some x) => fvarList_rev_getElem hL hx
  have haB : a.fvarsBelow pfvs.length := Ix.Kernel.Expr.fvarsBelow_iff.mpr (Ix.Kernel.Expr.fvarB_eq a ▸ haf)
  have hbB : b.fvarsBelow pfvs.length := Ix.Kernel.Expr.fvarsBelow_iff.mpr (Ix.Kernel.Expr.fvarB_eq b ▸ hbf)
  -- the canonical sides read as the parameters
  have hpW : ∀ x ∈ pfvs, Expr.WScoped D x := fun x hx => hL.2.2 x (List.mem_reverse.mpr hx)
  have hAW := Ix.Kernel.targetCanonParams_WScoped hpW a haB
  have hBW := Ix.Kernel.targetCanonParams_WScoped hpW b hbB
  have hAe := denoteMeta_erasedEq (acval := mT.acval) (env := envT) (φ := φ)
    (canon_erasedEq hp a haB) D
  have hBe := denoteMeta_erasedEq (acval := mT.acval) (env := envT) (φ := φ)
    (canon_erasedEq hp b hbB) D
  rw [← hAe, ← hBe]
  -- the abstraction read at the members' values
  generalize hA : Ix.Kernel.targetCanonParams pfvs a = A at *
  generalize hB : Ix.Kernel.targetCanonParams pfvs b = B at *
  have hread := fun (X : (Expr md)) => targetAbs_read (m := mT) (env := envT) (φ := φ) (names := names)
    (lvls := lvls) (formerTys := formerTys) (B := D) (hvC := fun t => hv.getD t pt) hnames X 0
    [] [] (LocList.nil _) (LocList.nil _)
  simp only [Ix.Kernel.Expr.instantiateList_nil, Nat.add_zero] at hread
  have hrA := readAgree_lift (φ := φ) hacl1 hAW (hread A) hvl (fun t _ => rfl) σ
  have hrB := readAgree_lift (φ := φ) hacl1 hBW (hread B) hvl (fun t _ => rfl) σ
  rw [← hrA, ← hrB]
  rcases hcase with heq | ⟨⟨ta, hta⟩, ⟨tb, htb⟩, hd⟩
  · rw [heq]
  -- the defeq branch: both sides read over the holes, and alike
  obtain ⟨Δ', hL0, hW0⟩ := walkCtx_holes (σ := σ) hacl hL hW hvl hformer
  have habsL : ∀ e : (Expr md), e.fvarsBelow pfvs.length →
      ∀ l ∈ (Ix.Kernel.targetAbs names lvls (Ix.Kernel.targetHoles formerTys D)
        (Ix.Kernel.targetCanonParams pfvs e)).fvarLeaves,
        Expr.fvar l.1 l.2 ∈ (Ix.Kernel.targetHoles formerTys D).reverse ++ pfvs.reverse := by
    intro e he l hl
    rcases Ix.Kernel.targetAbs_fvarLeaves _ l hl with h1 | ⟨h, hh, h1⟩
    · obtain ⟨x, hx, hlx⟩ := canon_leaves e he l h1
      refine List.mem_append_right _ (List.mem_reverse.mpr ?_)
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
      obtain ⟨ty, rfl⟩ := hp i x hi
      simp only [Ix.Kernel.Expr.fvarLeaves, List.mem_cons] at hlx
      rcases hlx with rfl | hlx
      · exact hx
      · exact List.mem_reverse.mp (hW.2.2.2.2.2.2 _ (List.mem_reverse.mpr hx) l hlx)
    · have hh' := hh
      simp only [Ix.Kernel.targetHoles, List.mem_map, List.mem_range] at hh'
      obtain ⟨t', ht', rfl⟩ := hh'
      have hcl := (hformer t' ht').1
      simp only [Ix.Kernel.Expr.fvarLeaves, List.mem_cons,
        Ix.Kernel.Expr.fvarLeaves_eq_nil_of_not_hasFvar hcl, List.not_mem_nil, or_false] at h1
      subst h1
      exact List.mem_append_left _ (List.mem_reverse.mpr hh)
  rw [← hA] at hta hd
  rw [← hB] at htb hd
  have hAL := habsL a haB
  have hBL := habsL b hbB
  have hWS0 := hW0.2.2.2.2.1
  have hAb := Ix.Kernel.infer_full_bvarClosed (O.judged.infer _ _ _ _ hta)
  have hBb := Ix.Kernel.infer_full_bvarClosed (O.judged.infer _ _ _ _ htb)
  obtain ⟨aa, haa⟩ := infer_reads mT φ (O.judged.infer _ _ _ _ hta) rfl (wscoped_of_leaves_mem hL0 _ hAL) hAb
    (fun l hl => hWS0 _ (hAL l hl))
  obtain ⟨ba, hba⟩ := infer_reads mT φ (O.judged.infer _ _ _ _ htb) rfl (wscoped_of_leaves_mem hL0 _ hBL) hBb
    (fun l hl => hWS0 _ (hBL l hl))
  obtain ⟨hFrA, hCA, hGA⟩ := WalkCtx.subjOkL hacl1 hin hL0 hW0 hAL hAb haa
    ⟨_, O.judged.infer _ _ _ _ hta⟩
  obtain ⟨hFrB, hCB, hGB⟩ := WalkCtx.subjOkL hacl1 hin hL0 hW0 hBL hBb hba
    ⟨_, O.judged.infer _ _ _ _ htb⟩
  have heq := Rules.defeq_sound hin (O.judged.defeq _ _ _ _ hd) hFrA hFrB hCA hCB haa hba
    hGA hGB _ hW0.2.1
  rw [hA] at haa
  rw [hB] at hba
  rw [haa, hba]
  simp only [Option.map_some, heq]

/-- **One matched parameter pair reads alike at the prefix**, at the kernel's
fueled runs. -/
theorem param_read_eq {μ : CheckMode} (hμ : μ.verifiedChecks = true)
    (hacl : ∀ (n : Key md) (ψ : LevelParam → Nat) (m k : Nat), (mT.acval n ψ).liftN m k = mT.acval n ψ)
    (hin : ∀ ψ, Rules.RulesInputs V mT ψ) {F D : Nat} {pfvs : List (Expr md)}
    (hL : FvarList D pfvs.reverse) {σ : Nat → V} {Δ : List AnnotTerm}
    (hW : WalkCtx V mT φ D σ Δ pfvs.reverse)
    {names : List (Key md)} {lvls : List Level} {formerTys : List (Expr md)} {hv : List V}
    (hvl : hv.length = formerTys.length)
    (hformer : ∀ t, t < formerTys.length →
      (formerTys.getD t default).hasFvar = false ∧
      (formerTys.getD t default).looseBVarsBounded 0 = true ∧
      ConstsBound envT (formerTys.getD t default) ∧
      ∃ T : AnnotTerm, denoteMeta mT.acval envT φ 0 (formerTys.getD t default) = some T ∧
        (∀ σ : Nat → V, WellDenotedV V σ T) ∧ ∀ σ : Nat → V, hv.getD t pt ∈ˢ interp V σ T)
    (hnames : ∀ (n : Key md) (t : Nat), names.findIdx? (· == n) = some t →
      t < formerTys.length ∧ ∃ ci : (Ix.Kernel.ConstantInfo md), envT.find? n = some ci ∧
        lvls.length = ci.toConstantVal.levelParams.length ∧
        ∀ σ : Nat → V, interp V σ (mT.acval n (Level.substFn φ ci.toConstantVal.levelParams lvls))
          = hv.getD t pt)
    {a b : (Expr md)}
    (hm : Ix.Kernel.ParamMatch (Ix.Kernel.fueledOps μ F) envT (D + formerTys.length)
      (Ix.Kernel.targetAbs names lvls (Ix.Kernel.targetHoles formerTys D)) pfvs a b) :
    (denoteMeta mT.acval envT φ D a).map (interp V σ)
      = (denoteMeta mT.acval envT φ D b).map (interp V σ) := by
  obtain rfl : μ = .verified := CheckMode.eq_verified hμ
  exact param_read_eqO (O := runOps F) hacl hin hL hW hvl hformer hnames hm

end Walk

/-! ## One key frame -/

/-- (Key md) frames of spines reading alike agree (whence one hole fit, one
carrier, one index set). -/
theorem keyFrame_eq_of_params {dsa₁ dsa₂ : List AnnotTerm} {hi : Nat} {ρ : Nat → V}
    (h : dsa₁.map (interp V ρ) = dsa₂.map (interp V ρ)) :
    keyFrame dsa₁ hi ρ = keyFrame dsa₂ hi ρ := by
  unfold keyFrame; rw [h]

end Ix.Kernel.Model
