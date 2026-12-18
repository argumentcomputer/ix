module

public import IxCK.Kernel.Model.Inductives.GenClsRows
import IxCK.Kernel.Model.Inductives.GenClsMinor
import IxCK.Kernel.Model.Inductives.GenRecRules
import IxCK.Kernel.Model.Inductives.GenRecPreRun
import IxCK.Kernel.Model.Inductives.NestedRecRest
import IxCK.Kernel.Model.Inductives.TargetResidue
import IxCK.Kernel.Model.Annot.LpDefF
import IxCK.Kernel.Model.Inductives.GenRecPins
import IxCK.Kernel.Model.Inductives.ClassGenRead
import IxCK.Kernel.Model.Inductives.NestPosOut
import IxCK.Kernel.Model.Inductives.StructFrameKit
import IxCK.Kernel.Model.Inductives.StructRecKit
import IxCK.Kernel.Model.Inductives.BlockRecPreRun
import IxCK.Kernel.Model.Inductives.BlockRecTyping
import IxCK.Kernel.Model.Rules.Sound
import IxCK.Kernel.Model.IndFrame
import IxCK.Kernel.Model.Tiers
import IxCK.Kernel.Model.Capstone
import IxCK.Kernel.Verify.Rules.Bridge
import IxCK.Kernel.Verify.Denote.IndFrame
import IxCK.Kernel.Verify.BridgeWfImp
import IxCK.Kernel.Verify.Deep
import IxCK.Kernel.Verify.Rules.InferBridge
import IxCK.Kernel.Verify.Inductives.ClassGenMinorSyn
import IxCK.Kernel.Semantics.Tower.FixTower
import IxCK.Kernel.Model.Inductives.TargetOutSat
import IxCK.Kernel.Model.Inductives.GenRecParams
import IxCK.Kernel.Verify.InferLeaves
import IxCK.Kernel.Model.Annot.BitRename
import IxCK.Kernel.Verify.Rules.InferPeel
import IxCK.Kernel.Rules.Inversion
import IxCK.Kernel.Rules.Transport
import IxCK.Kernel.Verify.Rules.StoreClosed
import IxCK.Kernel.Verify.Inductives.GenDepth
import IxCK.Kernel.Model.Inductives.FixRecRead
import IxCK.Kernel.Model.Inductives.BlockHoleRead
import IxCK.Kernel.Model.Inductives.ClassGenMinor
import IxCK.Kernel.Model.Inductives.BlockRecIdxConv
import IxCK.Kernel.Model.Inductives.StructRecKit2
import IxCK.Kernel.Model.WellDenotedTransport
import IxCK.Kernel.Model.Annot.Valid
import IxCK.Kernel.Semantics.WellDenoted
import IxCK.Kernel.SetTheory.Derive.Univ

public section

/-!
# Terms of the rule frame, graded by the stored type's inference

A term whose free variables are the rule frame's openers — the stored
recursor type's prefix openers and the declared fields opened at the rule
prefix — and which the kernel INFERS at the frame's depth is graded at
every spine fitting the frame (`graded_of_infer_openers`: the frame's
context is `CtxOk` by its openers' readings and the frame's own grading,
and the inference is sound).

The inferences come from the stored recursor type's own (`classConstOk`):
the minor premise's prefix entry is inferred at its slot, hence — it is
scoped there — at the rule prefix, where it opens to the declared fields,
the inductive hypotheses and the conclusion `motive es (C ds f⃗)`, each
inferred at its depth.
-/

namespace Ix.Kernel.Model

variable {md : Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Env Expr Name Level ConstantInfo ConstantVal BlockShape BlockParts TargetMajor
  ClassGen ClassCtor ClassRead FEnv GenRecRun ClassGenScoped RecShape NestState BinderMeta
  closeTelescope)

universe w

variable {V : Type w} [SetTheory V] {μ : CheckMode}

section Kit

/-- **A successful inference of a telescope infers every opened domain**,
at its own depth. -/
theorem inferTypeCore_openPis_dom (hμ : μ.verifiedChecks = true) {envK : (Env md)} {F : Nat}
    {n d : Nat} {e s : (Expr md)} {fvs : List (Expr md)} {o : (Expr md)}
    (hop : openPisAtFvars n e d = some (fvs, o))
    (hinf : Ix.Kernel.inferTypeCore μ envK F d e = .ok s) :
    ∀ (i : Nat) (x : (Expr md)), fvs[i]? = some x →
      ∃ t, Ix.Kernel.inferTypeCore μ envK F (d + i) x.fvarTypeD = .ok t := by
  intro i x hx
  have hi : i < fvs.length := (List.getElem?_eq_some_iff.mp hx).1
  have hn : fvs.length = n := Ix.Kernel.Verify.openPisAtFvars_length _ hop
  obtain ⟨fA, fB, o₀, hA, hB, hfe⟩ := openPisAtFvars_split i (m := n - i)
    (by rw [show i + (n - i) = n by omega]; exact hop)
  have hAl : fA.length = i := Ix.Kernel.Verify.openPisAtFvars_length _ hA
  have hBl : fB.length = n - i := Ix.Kernel.Verify.openPisAtFvars_length _ hB
  obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
  rw [hk] at hB
  obtain ⟨dom, bd, mb, rfl⟩ : ∃ dom bd mb, o₀ = .forallE dom bd mb := by
    match o₀, hB with
    | .forallE dom bd mb, _ => exact ⟨dom, bd, mb, rfl⟩
  have hxE : x = .fvar (d + i) dom := by
    simp only [openPisAtFvars] at hB
    split at hB
    · next fvs' o' _ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hB
      obtain ⟨rfl, -⟩ := hB
      rw [hfe, List.getElem?_append_right (by omega), hAl, Nat.sub_self] at hx
      simpa using hx.symm
    · exact nomatch hB
  have hdomInf : ∃ t, Ix.Kernel.inferTypeCore μ envK F (d + i) dom = .ok t := by
    cases i with
    | zero =>
      simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hA
      obtain ⟨-, rfl⟩ := hA
      rw [Nat.add_zero]
      exact Ix.Kernel.inferTypeCore_forallE_dom' hinf
    | succ k =>
      obtain ⟨bt, -, hbt, -⟩ := inferTypeCore_openPis_body hμ k hA hinf
      exact Ix.Kernel.inferTypeCore_forallE_dom' hbt
  rw [hxE]
  exact hdomInf

/-- **A term the kernel infers over a frame of openers is graded at every
spine fitting the frame**: the openers' types read as the frame's
domains, which are graded along their fitting spines. -/
theorem graded_of_infer_openers (hμ : μ.verifiedChecks = true) {envC : (Env md)}
    (mpC : EnvModelM V μ envC) (ψ : LevelParam → Nat) {F D : Nat} {fr : List (Expr md)}
    {doms : List AnnotTerm} (hdl : doms.length = D)
    (hshape : ∀ (i : Nat) (x : (Expr md)), fr[i]? = some x → ∃ ty, x = Expr.fvar i ty)
    (hws : ∀ x ∈ fr, Expr.WScoped D x)
    (hlb : ∀ x ∈ fr, (Expr.fvarTypeD x).looseBVarsBounded 0 = true)
    (hdoms : ∀ (i : Nat) (x : (Expr md)), fr[i]? = some x →
      denoteMeta mpC.base2.acval envC ψ i (Expr.fvarTypeD x) = some (doms.getD i default))
    (hok : ∀ l, l < D → ∀ (σ : Nat → V) (ys : List V), SpineFit σ (doms.take l) ys →
      WellDenotedV V (consList ys σ) (doms.getD l default))
    {e t : (Expr md)} (hinf : Ix.Kernel.inferTypeCore μ envC F D e = .ok t)
    (hwsE : Expr.WScoped D e) (hbE : e.looseBVarsBounded 0 = true)
    (hleaf : ∀ l ∈ e.fvarLeaves, Expr.fvar l.1 l.2 ∈ fr) :
    ∃ w, denoteMeta mpC.base2.acval envC ψ D e = some w ∧
      ∀ (σ : Nat → V) (ys : List V), SpineFit σ doms ys → WellDenotedV V (consList ys σ) w := by
  obtain rfl : μ = .verified := CheckMode.eq_verified hμ
  have hLX : Expr.LeavesBounded e := leavesBounded_of_openers hlb hleaf
  have hltE : ∀ l ∈ e.fvarLeaves, l.1 < D := fun l hl => Expr.fvarLeaves_lt_of_wscoped hwsE l hl
  have hent : ∀ i, i < D → doms.reverse[D - 1 - i]? = some (doms.getD i default) := by
    intro i hi
    rw [List.getElem?_reverse (by omega), hdl, show D - 1 - (D - 1 - i) = i by omega,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  have hCE : CtxOk mpC.base2 ψ D doms.reverse e :=
    ctxOk_of_openers mpC.base2.acval_closed (Aa := fun i => doms.getD i default)
      (by rw [List.length_reverse, hdl]) hshape hws hdoms hleaf hltE hent
      (fun i hi ρ hρ => by
        have hs := Sat_drop hρ (D - i)
        have hdrop : doms.reverse.drop (D - i) = (doms.take i).reverse := by
          rw [List.drop_reverse, hdl, show D - (D - i) = i by omega]
        rw [hdrop] at hs
        have hsp := spineFit_frameIdx_of_sat hs
        have hc := consList_frameIdx (V := V) (doms.take i).length (fun j => ρ (j + (D - i)))
        have hw := hok i hi _ _ hsp
        rw [hc] at hw
        rw [show (fun j => ρ (j + (D - 1 - i) + 1)) = (fun j => ρ (j + (D - i))) by
          funext j; congr 1; omega]
        exact hw)
  obtain ⟨wa, hwa⟩ := acceptedReads_of mpC.base2 ψ hinf hwsE hbE hLX
  obtain ⟨-, -, -, -, hgr, -⟩ :=
    Rules.infer_sound (fun ψ => Rules.RulesInputs.ofSem mpC ψ) (φ := ψ)
      (Rules.inferTypeCore_bridge hinf)
      ⟨hwsE, hbE, hLX⟩ hCE hwa
  refine ⟨wa, hwa, fun σ ys hys => hgr _ ?_⟩
  have := sat_of_spineFit (Δ₀ := ([] : List AnnotTerm)) (Sat_nil V σ) hys
  simpa using this

theorem list_getD_append_left {α : Type} {l l' : List α} {d : α} {n : Nat}
    (h : n < l.length) : (l ++ l').getD n d = l.getD n d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem list_getD_append_right {α : Type} {l l' : List α} {d : α} {n : Nat}
    (h : l.length ≤ n) : (l ++ l').getD n d = l'.getD (n - l.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-- **A successful inference of a Π infers its domain to a sort.** -/
theorem inferTypeCore_forallE_dom_sort {envK : (Env md)} {F d : Nat} {ty bd s : (Expr md)}
    {mb : BinderMeta} (h : Ix.Kernel.inferTypeCore μ envK F d (.forallE ty bd mb) = .ok s) :
    ∃ tty u, Ix.Kernel.inferTypeCore μ envK F d ty = .ok tty ∧
      Ix.Kernel.whnf μ envK F d tty = .ok (.sort u) := by
  cases F with
  | zero =>
    rw [Ix.Kernel.inferTypeCore_zero] at h
    simp [throw, throwThe, MonadExceptOf.throw] at h
  | succ F₀ =>
    rw [Ix.Kernel.inferTypeCore_forallE_eq] at h
    obtain ⟨tty, htty, h⟩ := Ix.Kernel.exceptBind_ok h
    obtain ⟨w0, hw0, h⟩ := Ix.Kernel.exceptBind_ok h
    cases w0 with
    | sort udom =>
      exact ⟨tty, udom, Ix.Kernel.inferTypeCore_mono (Nat.le_succ _) htty,
        Ix.Kernel.whnf_mono (Nat.le_succ _) hw0⟩
    | _ => simp [throw, throwThe, MonadExceptOf.throw] at h

/-- **Every opened domain of an inferred telescope is inferred to a sort.** -/
theorem inferTypeCore_openPis_dom_sort (hμ : μ.verifiedChecks = true) {envK : (Env md)} {F : Nat}
    {n d : Nat} {e s : (Expr md)} {fvs : List (Expr md)} {o : (Expr md)}
    (hop : openPisAtFvars n e d = some (fvs, o))
    (hinf : Ix.Kernel.inferTypeCore μ envK F d e = .ok s) :
    ∀ (i : Nat) (x : (Expr md)), fvs[i]? = some x →
      ∃ t u, Ix.Kernel.inferTypeCore μ envK F (d + i) x.fvarTypeD = .ok t ∧
        Ix.Kernel.whnf μ envK F (d + i) t = .ok (.sort u) := by
  intro i x hx
  have hi : i < fvs.length := (List.getElem?_eq_some_iff.mp hx).1
  have hn : fvs.length = n := Ix.Kernel.Verify.openPisAtFvars_length _ hop
  obtain ⟨fA, fB, o₀, hA, hB, hfe⟩ := openPisAtFvars_split i (m := n - i)
    (by rw [show i + (n - i) = n by omega]; exact hop)
  have hAl : fA.length = i := Ix.Kernel.Verify.openPisAtFvars_length _ hA
  obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
  rw [hk] at hB
  obtain ⟨dom, bd, mb, rfl⟩ : ∃ dom bd mb, o₀ = .forallE dom bd mb := by
    match o₀, hB with
    | .forallE dom bd mb, _ => exact ⟨dom, bd, mb, rfl⟩
  have hxE : x = .fvar (d + i) dom := by
    simp only [openPisAtFvars] at hB
    split at hB
    · next fvs' o' _ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hB
      obtain ⟨rfl, -⟩ := hB
      rw [hfe, List.getElem?_append_right (by omega), hAl, Nat.sub_self] at hx
      simpa using hx.symm
    · exact nomatch hB
  rw [hxE]
  cases i with
  | zero =>
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hA
    obtain ⟨-, rfl⟩ := hA
    rw [Nat.add_zero]
    exact inferTypeCore_forallE_dom_sort hinf
  | succ k' =>
    obtain ⟨bt, -, hbt, -⟩ := inferTypeCore_openPis_body hμ k' hA hinf
    exact inferTypeCore_forallE_dom_sort hbt

omit [SetTheory V] in
theorem EndsInSort.instantiate1' {u : Level} {v : (Expr md)} :
    ∀ (m : Nat) {e : (Expr md)} (k : Nat), Ix.Kernel.EndsInSort m u e →
      Ix.Kernel.EndsInSort m u (e.instantiate1 v k)
  | 0, e, k, h => by
    simp only [Ix.Kernel.EndsInSort] at h ⊢
    subst h; rfl
  | m + 1, .forallE A b mb, k, h => EndsInSort.instantiate1' m (k + 1) h

/-- **An application spine inferred to a sort applies a head whose type
ends in a sort after `m` binders to exactly `m` arguments.** -/
theorem inferTypeCore_mkAppN_endsInSort_len {envK : (Env md)} {F d : Nat} {s : Level} :
    ∀ (as : List (Expr md)) {f T t : (Expr md)} {m : Nat} {u : Level},
      Ix.Kernel.inferTypeCore μ envK F d f = .ok T → Ix.Kernel.EndsInSort m s T →
      Ix.Kernel.inferTypeCore μ envK F d (Expr.mkAppN f as) = .ok t →
      Ix.Kernel.whnf μ envK F d t = .ok (.sort u) → as.length = m
  | [], f, T, t, m, u, hf, hT, h, hw => by
    have hTt : T = t := Except.ok.inj (hf.symm.trans h)
    rw [← hTt] at hw
    cases m with
    | zero => rfl
    | succ m =>
      match T, hT, hw with
      | .forallE A b mb, _, hw =>
        have := Ix.Kernel.whnf_forallE_eq hw
        exact nomatch this
  | a :: as, f, T, t, m, u, hf, hT, h, hw => by
    obtain ⟨tfa, hfa⟩ := Model.inferTypeCore_mkAppN_fn_inv as (f := .app f a) h
    obtain ⟨tf, ty', body', m', hf', hwf, rfl, -⟩ := Ix.Kernel.inferTypeCore_app_inv' hfa
    have hTf : tf = T := Except.ok.inj (hf'.symm.trans hf)
    rw [hTf] at hwf
    cases m with
    | zero =>
      simp only [Ix.Kernel.EndsInSort] at hT
      subst hT
      have := Model.whnf_sort_eq hwf
      exact nomatch this
    | succ m =>
      match T, hT, hwf with
      | .forallE A b mb, hT, hwf =>
        obtain ⟨rfl, rfl, rfl⟩ : A = ty' ∧ b = body' ∧ mb = m' := by
          have := Ix.Kernel.whnf_forallE_eq hwf
          injection this with h1 h2 h3
          exact ⟨h1.symm, h2.symm, h3.symm⟩
        have := inferTypeCore_mkAppN_endsInSort_len as (f := .app f a) hfa
          (EndsInSort.instantiate1' m 0 hT) h hw
        simp [this]

/-- **A graded frame of openers** at depth `D`: positional variables,
scoped and bounded, their types reading as the frame's domains, which are
graded along their fitting spines. -/
structure GradedFrame {envC : (Env md)} (mpC : EnvModelM V μ envC) (ψ : LevelParam → Nat) (D : Nat)
    (fr : List (Expr md)) (doms : List AnnotTerm) : Prop where
  len : doms.length = D
  frLen : fr.length = D
  shape : ∀ (i : Nat) (x : (Expr md)), fr[i]? = some x → ∃ ty, x = Expr.fvar i ty
  ws : ∀ x ∈ fr, Expr.WScoped D x
  lb : ∀ x ∈ fr, (Expr.fvarTypeD x).looseBVarsBounded 0 = true
  rd : ∀ (i : Nat) (x : (Expr md)), fr[i]? = some x →
    denoteMeta mpC.base2.acval envC ψ i (Expr.fvarTypeD x) = some (doms.getD i default)
  ok : ∀ l, l < D → ∀ (σ : Nat → V) (ys : List V), SpineFit σ (doms.take l) ys →
    WellDenotedV V (consList ys σ) (doms.getD l default)

/-- `graded_of_infer_openers` at a graded frame. -/
theorem GradedFrame.graded (hμ : μ.verifiedChecks = true) {envC : (Env md)}
    {mpC : EnvModelM V μ envC} {ψ : LevelParam → Nat} {D : Nat} {fr : List (Expr md)}
    {doms : List AnnotTerm} (G : GradedFrame mpC ψ D fr doms) {F : Nat}
    {e t : (Expr md)} (hinf : Ix.Kernel.inferTypeCore μ envC F D e = .ok t)
    (hwsE : Expr.WScoped D e) (hbE : e.looseBVarsBounded 0 = true)
    (hleaf : ∀ l ∈ e.fvarLeaves, Expr.fvar l.1 l.2 ∈ fr) :
    ∃ w, denoteMeta mpC.base2.acval envC ψ D e = some w ∧
      ∀ (σ : Nat → V) (ys : List V), SpineFit σ doms ys → WellDenotedV V (consList ys σ) w :=
  graded_of_infer_openers hμ mpC ψ G.len G.shape G.ws G.lb G.rd G.ok hinf hwsE hbE hleaf

set_option maxHeartbeats 4000000 in
/-- **A graded frame extends by the openers of an inferred telescope over
it**: their types read (they are inferred), and each is graded along the
spines fitting the frame and the openers before it. -/
theorem GradedFrame.extend (hμ : μ.verifiedChecks = true) {envC : (Env md)}
    {mpC : EnvModelM V μ envC} {ψ : LevelParam → Nat} {D : Nat} {fr : List (Expr md)}
    {doms : List AnnotTerm} (G : GradedFrame mpC ψ D fr doms) {F n : Nat}
    {T body t : (Expr md)} {zs : List (Expr md)} (hop : Ix.Kernel.openPisAtFvars n T D = some (zs, body))
    (hinf : Ix.Kernel.inferTypeCore μ envC F D T = .ok t)
    (hwsT : Expr.WScoped D T) (hbT : T.looseBVarsBounded 0 = true)
    (hleaf : ∀ l ∈ T.fvarLeaves, Expr.fvar l.1 l.2 ∈ fr) :
    GradedFrame mpC ψ (D + n) (fr ++ zs) (doms ++ readOpenedDoms mpC.base2.acval envC ψ D zs) ∧
      (∃ tb, Ix.Kernel.inferTypeCore μ envC F (D + n) body = .ok tb) ∧
      Expr.WScoped (D + n) body ∧ body.looseBVarsBounded 0 = true ∧
      (∀ l ∈ body.fvarLeaves, Expr.fvar l.1 l.2 ∈ fr ++ zs) := by
  have hzl : zs.length = n := Ix.Kernel.Verify.openPisAtFvars_length _ hop
  have hsh : ∀ (k : Nat) (y : (Expr md)), zs[k]? = some y → ∃ ty, y = Expr.fvar (D + k) ty :=
    fun k y hy => openPisAtFvars_index _ _ _ hop k y hy
  obtain ⟨hwsZ, hwsB⟩ := openPisAtFvars_WScoped _ _ _ hop hwsT
  obtain ⟨hbB, hbZ⟩ := Ix.Kernel.Verify.openPisAtFvars_bounded _ hop hbT
  have hleafs : ∀ l, (l ∈ body.fvarLeaves ∨ ∃ z ∈ zs, l ∈ z.fvarLeaves) →
      Expr.fvar l.1 l.2 ∈ fr ++ zs := by
    intro l hl
    rcases openPisAtFvars_leaves _ hop l hl with h' | h'
    · exact List.mem_append_left _ (hleaf l h')
    · exact List.mem_append_right _ h'
  have hinfZ := inferTypeCore_openPis_dom hμ hop hinf
  have hwsZt : ∀ (k : Nat) (y : (Expr md)), zs[k]? = some y →
      Expr.WScoped (D + k) (Expr.fvarTypeD y) :=
    fun k y hy => openPisAtFvars_typeWScoped _ hop hwsT k y hy
  have hlbFZ : ∀ x ∈ fr ++ zs, (Expr.fvarTypeD x).looseBVarsBounded 0 = true := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact G.lb x hx
    · exact hbZ x hx
  -- the openers' types read
  have hread : ∀ (k : Nat) (y : (Expr md)), zs[k]? = some y →
      ∃ a, denoteMeta mpC.base2.acval envC ψ (D + k) (Expr.fvarTypeD y) = some a := by
    intro k y hy
    obtain ⟨tk, htk⟩ := hinfZ k y hy
    have hLk : Expr.LeavesBounded (Expr.fvarTypeD y) := fun l hl => by
      obtain ⟨ty, rfl⟩ := hsh k y hy
      have hm := hleafs l (Or.inr ⟨_, List.mem_of_getElem? hy, by
        simp only [Expr.fvarLeaves, Expr.fvarTypeD] at hl ⊢
        exact List.mem_cons_of_mem _ hl⟩)
      simpa [Expr.fvarTypeD] using hlbFZ _ hm
    exact acceptedReads_of mpC.base2 ψ htk (hwsZt k y hy)
      (hbZ y (List.mem_of_getElem? hy)) hLk
  have hrdl : (readOpenedDoms mpC.base2.acval envC ψ D zs).length = n := by
    rw [readOpenedDoms_length_eq, hzl]
  have hdomsZ : ∀ (k : Nat) (y : (Expr md)), zs[k]? = some y →
      denoteMeta mpC.base2.acval envC ψ (D + k) (Expr.fvarTypeD y)
        = some ((readOpenedDoms mpC.base2.acval envC ψ D zs).getD k default) := by
    intro k y hy
    obtain ⟨a, ha⟩ := hread k y hy
    have hk : k < zs.length := (List.getElem?_eq_some_iff.mp hy).1
    have hyE : zs[k] = y := (List.getElem?_eq_some_iff.mp hy).2
    have := readOpenedDoms_getElem (acval := mpC.base2.acval) (env := envC) (ψ := ψ) D zs k hk
    rw [hyE, ha] at this
    rw [ha, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk), this]
    rfl
  -- the extended frames, one opener at a time
  have hstep : ∀ k, k ≤ n →
      GradedFrame mpC ψ (D + k) (fr ++ zs.take k)
        (doms ++ (readOpenedDoms mpC.base2.acval envC ψ D zs).take k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using G
    | succ k ih =>
      intro hk
      have Gk := ih (by omega)
      obtain ⟨y, hy⟩ : ∃ y, zs[k]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨ty, hyE⟩ := hsh k y hy
      have hfrk : (fr ++ zs.take k).length = D + k := by
        simp [G.frLen, hzl]; omega
      have htk1 : zs.take (k + 1) = zs.take k ++ [y] := by
        rw [List.take_add_one, hy]; rfl
      have hdk1 : (readOpenedDoms mpC.base2.acval envC ψ D zs).take (k + 1)
          = (readOpenedDoms mpC.base2.acval envC ψ D zs).take k
            ++ [(readOpenedDoms mpC.base2.acval envC ψ D zs).getD k default] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega)]
        rfl
      -- the new opener's type, graded over the frame so far
      have hleafY : ∀ l ∈ (Expr.fvarTypeD y).fvarLeaves, Expr.fvar l.1 l.2 ∈ fr ++ zs.take k := by
        intro l hl
        have hm := hleafs l (Or.inr ⟨y, List.mem_of_getElem? hy, by
          rw [hyE] at hl ⊢
          simp only [Expr.fvarLeaves, Expr.fvarTypeD] at hl ⊢
          exact List.mem_cons_of_mem _ hl⟩)
        have hlt : l.1 < D + k := Expr.fvarLeaves_lt_of_wscoped (hwsZt k y hy) l hl
        rcases List.mem_append.mp hm with hm | hm
        · exact List.mem_append_left _ hm
        · refine List.mem_append_right _ ?_
          obtain ⟨pos, hpos⟩ := List.getElem?_of_mem hm
          obtain ⟨ty', hty'⟩ := hsh pos _ hpos
          have h1 : l.1 = D + pos := by injection hty'
          have hpt : (zs.take k)[pos]? = some (Expr.fvar l.1 l.2) := by
            rw [List.getElem?_take, if_pos (by omega)]; exact hpos
          exact List.mem_of_getElem? hpt
      obtain ⟨tk, htk⟩ := hinfZ k y hy
      obtain ⟨w, hw, hgw⟩ := Gk.graded hμ htk (hwsZt k y hy) (hbZ y (List.mem_of_getElem? hy))
        hleafY
      have hwE : w = (readOpenedDoms mpC.base2.acval envC ψ D zs).getD k default := by
        have := hdomsZ k y hy
        rw [hw] at this
        exact Option.some.inj this
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [G.len, hrdl]; omega
      · simp [G.frLen, hzl]; omega
      · intro i x hx
        rw [htk1, ← List.append_assoc] at hx
        rcases Nat.lt_or_ge i (D + k) with hi | hi
        · rw [List.getElem?_append_left (by rw [hfrk]; exact hi)] at hx
          exact Gk.shape i x hx
        · rw [List.getElem?_append_right (by rw [hfrk]; exact hi), hfrk] at hx
          have hi' : i - (D + k) = 0 := by
            have := (List.getElem?_eq_some_iff.mp hx).1; simp at this; omega
          rw [hi'] at hx
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
          rw [← hx]
          exact ⟨ty, by rw [hyE, show i = D + k by omega]⟩
      · intro x hx
        rw [htk1, ← List.append_assoc] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact (Gk.ws x hx).mono (by omega)
        · simp only [List.mem_singleton] at hx
          rw [hx, hyE]
          have := hwsZt k y hy
          rw [hyE] at this
          simp only [Expr.WScoped, Expr.fvarTypeD] at this ⊢
          exact ⟨by omega, this⟩
      · intro x hx
        rw [htk1, ← List.append_assoc] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact Gk.lb x hx
        · simp only [List.mem_singleton] at hx
          rw [hx]
          exact hbZ _ (List.mem_of_getElem? hy)
      · intro i x hx
        rw [htk1, ← List.append_assoc] at hx
        rw [hdk1, ← List.append_assoc]
        have hdl : (doms ++ (readOpenedDoms mpC.base2.acval envC ψ D zs).take k).length
            = D + k := Gk.len
        rcases Nat.lt_or_ge i (D + k) with hi | hi
        · rw [List.getElem?_append_left (by rw [hfrk]; exact hi)] at hx
          rw [Gk.rd i x hx, list_getD_append_left
            (l := doms ++ (readOpenedDoms mpC.base2.acval envC ψ D zs).take k) (by rw [hdl]; exact hi)]
        · rw [List.getElem?_append_right (by rw [hfrk]; exact hi), hfrk] at hx
          have hi' : i - (D + k) = 0 := by
            have := (List.getElem?_eq_some_iff.mp hx).1; simp at this; omega
          have hiE : i = D + k := by
            have := (List.getElem?_eq_some_iff.mp hx).1; simp at this; omega
          rw [hi'] at hx
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
          rw [← hx, hiE, hdomsZ k y hy, list_getD_append_right (Nat.le_of_eq hdl), hdl,
            Nat.sub_self]
          rfl
      · intro l hl σ ys hys
        rw [hdk1, ← List.append_assoc] at hys ⊢
        have hdl : (doms ++ (readOpenedDoms mpC.base2.acval envC ψ D zs).take k).length
            = D + k := Gk.len
        rcases Nat.lt_or_ge l (D + k) with hlk | hlk
        · rw [List.take_append_of_le_length (by rw [hdl]; omega)] at hys
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hdl]; exact hlk),
            ← List.getD_eq_getElem?_getD]
          exact Gk.ok l hlk σ ys hys
        · obtain rfl : l = D + k := by omega
          rw [List.take_append_of_le_length (Nat.le_of_eq hdl.symm), ← hdl,
            List.take_length] at hys
          rw [list_getD_append_right (Nat.le_of_eq hdl), hdl, Nat.sub_self]
          simp only [List.getD_cons_zero]
          rw [← hwE]
          exact hgw σ ys hys
  refine ⟨?_, ?_, hwsB, hbB, fun l hl => hleafs l (Or.inl hl)⟩
  · have := hstep n (Nat.le_refl _)
    rw [show zs.take n = zs by rw [← hzl, List.take_length],
      List.take_of_length_le (show (readOpenedDoms mpC.base2.acval envC ψ D zs).length ≤ n from
        Nat.le_of_eq hrdl)] at this
    exact this
  · rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0] at hop
      simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
      obtain ⟨-, rfl⟩ := hop
      exact ⟨t, by rw [h0, Nat.add_zero]; exact hinf⟩
    · obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
      rw [hk] at hop
      obtain ⟨bt, -, hbt, -⟩ := inferTypeCore_openPis_body hμ k hop hinf
      exact ⟨bt, by rw [hk]; exact hbt⟩

/-! ### The same kit over derivations

Each lemma above that reads a fuelled inference has a form here over a derivation
(`Rules.Infer … .full`), as the judged operations give it: no fuel, no mode. -/

/-- **Every opened domain of a derived telescope is derived, its type reducing to a
sort**, at its own depth. -/
theorem infer_openPis_dom_rules {envK : (Env md)} {n d : Nat} {e s : (Expr md)}
    {fvs : List (Expr md)} {o : (Expr md)}
    (hop : openPisAtFvars n e d = some (fvs, o))
    (hinf : Rules.Infer envK .full d e s) :
    ∀ (i : Nat) (x : (Expr md)), fvs[i]? = some x →
      ∃ t u, Rules.Infer envK .full (d + i) x.fvarTypeD t ∧
        Rules.Red envK (d + i) t (.sort u) := by
  intro i x hx
  have hi : i < fvs.length := (List.getElem?_eq_some_iff.mp hx).1
  have hn : fvs.length = n := Ix.Kernel.Verify.openPisAtFvars_length _ hop
  obtain ⟨fA, fB, o₀, hA, hB, hfe⟩ := openPisAtFvars_split i (m := n - i)
    (by rw [show i + (n - i) = n by omega]; exact hop)
  have hAl : fA.length = i := Ix.Kernel.Verify.openPisAtFvars_length _ hA
  obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
  rw [hk] at hB
  obtain ⟨dom, bd, mb, rfl⟩ : ∃ dom bd mb, o₀ = .forallE dom bd mb := by
    match o₀, hB with
    | .forallE dom bd mb, _ => exact ⟨dom, bd, mb, rfl⟩
  have hxE : x = .fvar (d + i) dom := by
    simp only [openPisAtFvars] at hB
    split at hB
    · next fvs' o' _ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hB
      obtain ⟨rfl, -⟩ := hB
      rw [hfe, List.getElem?_append_right (by omega), hAl, Nat.sub_self] at hx
      simpa using hx.symm
    · exact nomatch hB
  rw [hxE]
  have hdom : ∀ {d' : Nat} {s' : Expr md}, Rules.Infer envK .full d' (.forallE dom bd mb) s' →
      ∃ t u, Rules.Infer envK .full d' (Expr.fvarTypeD (.fvar d' dom)) t ∧
        Rules.Red envK d' t (.sort u) := by
    intro d' s' h
    obtain ⟨t, u, -, -, ht, hu, -⟩ := Rules.Infer.forallE_inv h
    exact ⟨t, u, ht, hu⟩
  cases i with
  | zero =>
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hA
    obtain ⟨-, rfl⟩ := hA
    rw [Nat.add_zero]
    exact hdom hinf
  | succ k' =>
    obtain ⟨bt, -, hbt, -⟩ := Rules.Infer.openPis_body k' hA hinf
    exact hdom hbt

/-- `graded_of_infer_openers` over a derivation. -/
theorem graded_of_infer_openers_rules {envC : (Env md)}
    (mpC : EnvModelM V μ envC) (ψ : LevelParam → Nat) {D : Nat} {fr : List (Expr md)}
    {doms : List AnnotTerm} (hdl : doms.length = D)
    (hshape : ∀ (i : Nat) (x : (Expr md)), fr[i]? = some x → ∃ ty, x = Expr.fvar i ty)
    (hws : ∀ x ∈ fr, Expr.WScoped D x)
    (hlb : ∀ x ∈ fr, (Expr.fvarTypeD x).looseBVarsBounded 0 = true)
    (hdoms : ∀ (i : Nat) (x : (Expr md)), fr[i]? = some x →
      denoteMeta mpC.base2.acval envC ψ i (Expr.fvarTypeD x) = some (doms.getD i default))
    (hok : ∀ l, l < D → ∀ (σ : Nat → V) (ys : List V), SpineFit σ (doms.take l) ys →
      WellDenotedV V (consList ys σ) (doms.getD l default))
    {e t : (Expr md)} (hinf : Rules.Infer envC .full D e t)
    (hwsE : Expr.WScoped D e) (hbE : e.looseBVarsBounded 0 = true)
    (hleaf : ∀ l ∈ e.fvarLeaves, Expr.fvar l.1 l.2 ∈ fr) :
    ∃ w, denoteMeta mpC.base2.acval envC ψ D e = some w ∧
      ∀ (σ : Nat → V) (ys : List V), SpineFit σ doms ys → WellDenotedV V (consList ys σ) w := by
  have hLX : Expr.LeavesBounded e := leavesBounded_of_openers hlb hleaf
  have hltE : ∀ l ∈ e.fvarLeaves, l.1 < D := fun l hl => Expr.fvarLeaves_lt_of_wscoped hwsE l hl
  have hent : ∀ i, i < D → doms.reverse[D - 1 - i]? = some (doms.getD i default) := by
    intro i hi
    rw [List.getElem?_reverse (by omega), hdl, show D - 1 - (D - 1 - i) = i by omega,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  have hCE : CtxOk mpC.base2 ψ D doms.reverse e :=
    ctxOk_of_openers mpC.base2.acval_closed (Aa := fun i => doms.getD i default)
      (by rw [List.length_reverse, hdl]) hshape hws hdoms hleaf hltE hent
      (fun i hi ρ hρ => by
        have hs := Sat_drop hρ (D - i)
        have hdrop : doms.reverse.drop (D - i) = (doms.take i).reverse := by
          rw [List.drop_reverse, hdl, show D - (D - i) = i by omega]
        rw [hdrop] at hs
        have hsp := spineFit_frameIdx_of_sat hs
        have hc := consList_frameIdx (V := V) (doms.take i).length (fun j => ρ (j + (D - i)))
        have hw := hok i hi _ _ hsp
        rw [hc] at hw
        rw [show (fun j => ρ (j + (D - 1 - i) + 1)) = (fun j => ρ (j + (D - i))) by
          funext j; congr 1; omega]
        exact hw)
  obtain ⟨wa, hwa⟩ := (judgeSound_rulesJ_of mpC).accepted ψ hinf hwsE hbE hLX
  obtain ⟨-, -, -, -, hgr, -⟩ :=
    Rules.infer_sound (φ := ψ) (fun ψ' => Rules.RulesInputs.ofSem mpC ψ') hinf
      ⟨hwsE, hbE, hLX⟩ hCE hwa
  refine ⟨wa, hwa, fun σ ys hys => hgr _ ?_⟩
  have := sat_of_spineFit (Δ₀ := ([] : List AnnotTerm)) (Sat_nil V σ) hys
  simpa using this

/-- `graded_of_infer_openers_rules` at a graded frame. -/
theorem GradedFrame.graded_rules {envC : (Env md)}
    {mpC : EnvModelM V μ envC} {ψ : LevelParam → Nat} {D : Nat} {fr : List (Expr md)}
    {doms : List AnnotTerm} (G : GradedFrame mpC ψ D fr doms)
    {e t : (Expr md)} (hinf : Rules.Infer envC .full D e t)
    (hwsE : Expr.WScoped D e) (hbE : e.looseBVarsBounded 0 = true)
    (hleaf : ∀ l ∈ e.fvarLeaves, Expr.fvar l.1 l.2 ∈ fr) :
    ∃ w, denoteMeta mpC.base2.acval envC ψ D e = some w ∧
      ∀ (σ : Nat → V) (ys : List V), SpineFit σ doms ys → WellDenotedV V (consList ys σ) w :=
  graded_of_infer_openers_rules mpC ψ G.len G.shape G.ws G.lb G.rd G.ok hinf hwsE hbE hleaf


set_option maxHeartbeats 4000000 in
/-- **A graded frame extends by the openers of a derived telescope over
it** (`GradedFrame.extend` over a derivation): their types read (they are inferred), and each is graded along the
spines fitting the frame and the openers before it. -/
theorem GradedFrame.extend_rules {envC : (Env md)}
    {mpC : EnvModelM V μ envC} {ψ : LevelParam → Nat} {D : Nat} {fr : List (Expr md)}
    {doms : List AnnotTerm} (G : GradedFrame mpC ψ D fr doms) {n : Nat}
    {T body t : (Expr md)} {zs : List (Expr md)} (hop : Ix.Kernel.openPisAtFvars n T D = some (zs, body))
    (hinf : Rules.Infer envC .full D T t)
    (hwsT : Expr.WScoped D T) (hbT : T.looseBVarsBounded 0 = true)
    (hleaf : ∀ l ∈ T.fvarLeaves, Expr.fvar l.1 l.2 ∈ fr) :
    GradedFrame mpC ψ (D + n) (fr ++ zs) (doms ++ readOpenedDoms mpC.base2.acval envC ψ D zs) ∧
      (∃ tb, Rules.Infer envC .full (D + n) body tb) ∧
      Expr.WScoped (D + n) body ∧ body.looseBVarsBounded 0 = true ∧
      (∀ l ∈ body.fvarLeaves, Expr.fvar l.1 l.2 ∈ fr ++ zs) := by
  have hzl : zs.length = n := Ix.Kernel.Verify.openPisAtFvars_length _ hop
  have hsh : ∀ (k : Nat) (y : (Expr md)), zs[k]? = some y → ∃ ty, y = Expr.fvar (D + k) ty :=
    fun k y hy => openPisAtFvars_index _ _ _ hop k y hy
  obtain ⟨hwsZ, hwsB⟩ := openPisAtFvars_WScoped _ _ _ hop hwsT
  obtain ⟨hbB, hbZ⟩ := Ix.Kernel.Verify.openPisAtFvars_bounded _ hop hbT
  have hleafs : ∀ l, (l ∈ body.fvarLeaves ∨ ∃ z ∈ zs, l ∈ z.fvarLeaves) →
      Expr.fvar l.1 l.2 ∈ fr ++ zs := by
    intro l hl
    rcases openPisAtFvars_leaves _ hop l hl with h' | h'
    · exact List.mem_append_left _ (hleaf l h')
    · exact List.mem_append_right _ h'
  have hinfZ := infer_openPis_dom_rules hop hinf
  have hwsZt : ∀ (k : Nat) (y : (Expr md)), zs[k]? = some y →
      Expr.WScoped (D + k) (Expr.fvarTypeD y) :=
    fun k y hy => openPisAtFvars_typeWScoped _ hop hwsT k y hy
  have hlbFZ : ∀ x ∈ fr ++ zs, (Expr.fvarTypeD x).looseBVarsBounded 0 = true := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact G.lb x hx
    · exact hbZ x hx
  -- the openers' types read
  have hread : ∀ (k : Nat) (y : (Expr md)), zs[k]? = some y →
      ∃ a, denoteMeta mpC.base2.acval envC ψ (D + k) (Expr.fvarTypeD y) = some a := by
    intro k y hy
    obtain ⟨tk, -, htk, -⟩ := hinfZ k y hy
    have hLk : Expr.LeavesBounded (Expr.fvarTypeD y) := fun l hl => by
      obtain ⟨ty, rfl⟩ := hsh k y hy
      have hm := hleafs l (Or.inr ⟨_, List.mem_of_getElem? hy, by
        simp only [Expr.fvarLeaves, Expr.fvarTypeD] at hl ⊢
        exact List.mem_cons_of_mem _ hl⟩)
      simpa [Expr.fvarTypeD] using hlbFZ _ hm
    exact (judgeSound_rulesJ_of mpC).accepted ψ htk (hwsZt k y hy)
      (hbZ y (List.mem_of_getElem? hy)) hLk
  have hrdl : (readOpenedDoms mpC.base2.acval envC ψ D zs).length = n := by
    rw [readOpenedDoms_length_eq, hzl]
  have hdomsZ : ∀ (k : Nat) (y : (Expr md)), zs[k]? = some y →
      denoteMeta mpC.base2.acval envC ψ (D + k) (Expr.fvarTypeD y)
        = some ((readOpenedDoms mpC.base2.acval envC ψ D zs).getD k default) := by
    intro k y hy
    obtain ⟨a, ha⟩ := hread k y hy
    have hk : k < zs.length := (List.getElem?_eq_some_iff.mp hy).1
    have hyE : zs[k] = y := (List.getElem?_eq_some_iff.mp hy).2
    have := readOpenedDoms_getElem (acval := mpC.base2.acval) (env := envC) (ψ := ψ) D zs k hk
    rw [hyE, ha] at this
    rw [ha, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk), this]
    rfl
  -- the extended frames, one opener at a time
  have hstep : ∀ k, k ≤ n →
      GradedFrame mpC ψ (D + k) (fr ++ zs.take k)
        (doms ++ (readOpenedDoms mpC.base2.acval envC ψ D zs).take k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using G
    | succ k ih =>
      intro hk
      have Gk := ih (by omega)
      obtain ⟨y, hy⟩ : ∃ y, zs[k]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨ty, hyE⟩ := hsh k y hy
      have hfrk : (fr ++ zs.take k).length = D + k := by
        simp [G.frLen, hzl]; omega
      have htk1 : zs.take (k + 1) = zs.take k ++ [y] := by
        rw [List.take_add_one, hy]; rfl
      have hdk1 : (readOpenedDoms mpC.base2.acval envC ψ D zs).take (k + 1)
          = (readOpenedDoms mpC.base2.acval envC ψ D zs).take k
            ++ [(readOpenedDoms mpC.base2.acval envC ψ D zs).getD k default] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega)]
        rfl
      -- the new opener's type, graded over the frame so far
      have hleafY : ∀ l ∈ (Expr.fvarTypeD y).fvarLeaves, Expr.fvar l.1 l.2 ∈ fr ++ zs.take k := by
        intro l hl
        have hm := hleafs l (Or.inr ⟨y, List.mem_of_getElem? hy, by
          rw [hyE] at hl ⊢
          simp only [Expr.fvarLeaves, Expr.fvarTypeD] at hl ⊢
          exact List.mem_cons_of_mem _ hl⟩)
        have hlt : l.1 < D + k := Expr.fvarLeaves_lt_of_wscoped (hwsZt k y hy) l hl
        rcases List.mem_append.mp hm with hm | hm
        · exact List.mem_append_left _ hm
        · refine List.mem_append_right _ ?_
          obtain ⟨pos, hpos⟩ := List.getElem?_of_mem hm
          obtain ⟨ty', hty'⟩ := hsh pos _ hpos
          have h1 : l.1 = D + pos := by injection hty'
          have hpt : (zs.take k)[pos]? = some (Expr.fvar l.1 l.2) := by
            rw [List.getElem?_take, if_pos (by omega)]; exact hpos
          exact List.mem_of_getElem? hpt
      obtain ⟨tk, -, htk, -⟩ := hinfZ k y hy
      obtain ⟨w, hw, hgw⟩ := Gk.graded_rules htk (hwsZt k y hy) (hbZ y (List.mem_of_getElem? hy))
        hleafY
      have hwE : w = (readOpenedDoms mpC.base2.acval envC ψ D zs).getD k default := by
        have := hdomsZ k y hy
        rw [hw] at this
        exact Option.some.inj this
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [G.len, hrdl]; omega
      · simp [G.frLen, hzl]; omega
      · intro i x hx
        rw [htk1, ← List.append_assoc] at hx
        rcases Nat.lt_or_ge i (D + k) with hi | hi
        · rw [List.getElem?_append_left (by rw [hfrk]; exact hi)] at hx
          exact Gk.shape i x hx
        · rw [List.getElem?_append_right (by rw [hfrk]; exact hi), hfrk] at hx
          have hi' : i - (D + k) = 0 := by
            have := (List.getElem?_eq_some_iff.mp hx).1; simp at this; omega
          rw [hi'] at hx
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
          rw [← hx]
          exact ⟨ty, by rw [hyE, show i = D + k by omega]⟩
      · intro x hx
        rw [htk1, ← List.append_assoc] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact (Gk.ws x hx).mono (by omega)
        · simp only [List.mem_singleton] at hx
          rw [hx, hyE]
          have := hwsZt k y hy
          rw [hyE] at this
          simp only [Expr.WScoped, Expr.fvarTypeD] at this ⊢
          exact ⟨by omega, this⟩
      · intro x hx
        rw [htk1, ← List.append_assoc] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact Gk.lb x hx
        · simp only [List.mem_singleton] at hx
          rw [hx]
          exact hbZ _ (List.mem_of_getElem? hy)
      · intro i x hx
        rw [htk1, ← List.append_assoc] at hx
        rw [hdk1, ← List.append_assoc]
        have hdl : (doms ++ (readOpenedDoms mpC.base2.acval envC ψ D zs).take k).length
            = D + k := Gk.len
        rcases Nat.lt_or_ge i (D + k) with hi | hi
        · rw [List.getElem?_append_left (by rw [hfrk]; exact hi)] at hx
          rw [Gk.rd i x hx, list_getD_append_left
            (l := doms ++ (readOpenedDoms mpC.base2.acval envC ψ D zs).take k) (by rw [hdl]; exact hi)]
        · rw [List.getElem?_append_right (by rw [hfrk]; exact hi), hfrk] at hx
          have hi' : i - (D + k) = 0 := by
            have := (List.getElem?_eq_some_iff.mp hx).1; simp at this; omega
          have hiE : i = D + k := by
            have := (List.getElem?_eq_some_iff.mp hx).1; simp at this; omega
          rw [hi'] at hx
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
          rw [← hx, hiE, hdomsZ k y hy, list_getD_append_right (Nat.le_of_eq hdl), hdl,
            Nat.sub_self]
          rfl
      · intro l hl σ ys hys
        rw [hdk1, ← List.append_assoc] at hys ⊢
        have hdl : (doms ++ (readOpenedDoms mpC.base2.acval envC ψ D zs).take k).length
            = D + k := Gk.len
        rcases Nat.lt_or_ge l (D + k) with hlk | hlk
        · rw [List.take_append_of_le_length (by rw [hdl]; omega)] at hys
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hdl]; exact hlk),
            ← List.getD_eq_getElem?_getD]
          exact Gk.ok l hlk σ ys hys
        · obtain rfl : l = D + k := by omega
          rw [List.take_append_of_le_length (Nat.le_of_eq hdl.symm), ← hdl,
            List.take_length] at hys
          rw [list_getD_append_right (Nat.le_of_eq hdl), hdl, Nat.sub_self]
          simp only [List.getD_cons_zero]
          rw [← hwE]
          exact hgw σ ys hys
  refine ⟨?_, ?_, hwsB, hbB, fun l hl => hleafs l (Or.inl hl)⟩
  · have := hstep n (Nat.le_refl _)
    rw [show zs.take n = zs by rw [← hzl, List.take_length],
      List.take_of_length_le (show (readOpenedDoms mpC.base2.acval envC ψ D zs).length ≤ n from
        Nat.le_of_eq hrdl)] at this
    exact this
  · rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0] at hop
      simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
      obtain ⟨-, rfl⟩ := hop
      exact ⟨t, by rw [h0, Nat.add_zero]; exact hinf⟩
    · obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
      rw [hk] at hop
      obtain ⟨bt, -, hbt, -⟩ := Rules.Infer.openPis_body k hop hinf
      exact ⟨bt, by rw [hk]; exact hbt⟩

/-! ### Derivations deeper than the frame

A derivation may sit at a greater depth than the frame grading its subject: the
subject was opened under binders the frame does not have, and the rules have no
strengthening. The slots in between are padded with `Sort 0`, which every spine
fills (with the empty set); the context discipline only reads the subject's own
leaves, so the padding is never inspected. The subject's reading at the padded
depth is its reading at the frame's depth, lifted over the padding
(`denoteMeta_shiftFromN`), and a lift is undone at the thinned spine
(`WellDenotedV_liftN`, `shiftE_consList`). -/

omit [SetTheory V] in
theorem shiftFromN_fvar_lt' {p i : Nat} (h : i < p) (ty : (Expr md)) :
    ∀ m, Expr.shiftFromN p m (.fvar i ty) = .fvar i ty
  | 0 => rfl
  | m + 1 => by
    show Expr.shiftFrom p (Expr.shiftFromN p m (.fvar i ty)) = _
    rw [shiftFromN_fvar_lt' h ty m]
    simp [Expr.shiftFrom, show ¬ p ≤ i by omega]

omit [SetTheory V] in
theorem shiftFromN_fvar_ge' {p i : Nat} (h : p ≤ i) (ty : (Expr md)) :
    ∀ m, Expr.shiftFromN p m (.fvar i ty) = .fvar (i + m) (Expr.shiftFromN p m ty)
  | 0 => rfl
  | m + 1 => by
    show Expr.shiftFrom p (Expr.shiftFromN p m (.fvar i ty))
      = .fvar (i + (m + 1)) (Expr.shiftFrom p (Expr.shiftFromN p m ty))
    rw [shiftFromN_fvar_ge' h ty m]
    simp only [Expr.shiftFrom, if_pos (show i + m ≥ p by omega), Nat.add_assoc]

omit [SetTheory V] in
theorem shiftFromN_mkAppN {p : Nat} (as : List (Expr md)) (f : (Expr md)) :
    ∀ m, Expr.shiftFromN p m (Expr.mkAppN f as)
      = Expr.mkAppN (Expr.shiftFromN p m f) (as.map (Expr.shiftFromN p m))
  | 0 => by
    show Expr.mkAppN f as = Expr.mkAppN f (as.map id)
    rw [List.map_id]
  | m + 1 => by
    show Expr.shiftFrom p (Expr.shiftFromN p m (Expr.mkAppN f as)) = _
    rw [shiftFromN_mkAppN as f m, Expr.shiftFrom_mkAppN, List.map_map]
    rfl

omit [SetTheory V] in
/-- **An opening at `d`, its subject shifted `m` slots from `p ≤ d`**, is the
opening at `d + m` of the shifted subject, its pieces shifted. -/
theorem openPisAtFvars_shiftFromN {p n d : Nat} {e : (Expr md)} {fvs : List (Expr md)} {o : (Expr md)}
    (hpd : p ≤ d) (h : Ix.Kernel.openPisAtFvars n e d = some (fvs, o)) :
    ∀ m, Ix.Kernel.openPisAtFvars n (Expr.shiftFromN p m e) (d + m)
      = some (fvs.map (Expr.shiftFromN p m), Expr.shiftFromN p m o)
  | 0 => by
    show Ix.Kernel.openPisAtFvars n e d = some (fvs.map id, o)
    rw [List.map_id]
    exact h
  | m + 1 => by
    have ih := openPisAtFvars_shiftFromN hpd h m
    have := Ix.Kernel.openPisAtFvars_shiftFrom (p := p) n (by omega : p ≤ d + m) ih
    rw [List.map_map] at this
    exact this

omit [SetTheory V] in
/-- `liftDomsK` commutes with `take`. -/
theorem liftDomsK_take (K : Nat) :
    ∀ (k j : Nat) (Ds : List AnnotTerm), (liftDomsK K k Ds).take j = liftDomsK K k (Ds.take j)
  | _, 0, Ds => by simp [liftDomsK]
  | _, _ + 1, [] => rfl
  | k, j + 1, D :: Ds => by
    simp only [liftDomsK, List.take_succ_cons]
    rw [liftDomsK_take K (k + 1) j Ds]

/-- **Reading openers shifted over a gap**: the readings of openers at
`D + k …`, shifted `m` slots from `D`, are their readings lifted by `m`. -/
theorem readOpenedDoms_shiftFromN {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : (Env md)} {ψ : LevelParam → Nat}
    (hacl : ∀ (n : Key md) (ψ : LevelParam → Nat) (k : Nat), (acval n ψ).liftN 1 k = acval n ψ)
    {D m : Nat} :
    ∀ (k : Nat) (zs : List (Expr md)),
      (∀ (i : Nat) (z : (Expr md)), zs[i]? = some z → ∃ ty, z = Expr.fvar (D + k + i) ty ∧
        Expr.WScoped (D + k + i) ty ∧ ∃ a, denoteMeta acval env ψ (D + k + i) ty = some a) →
      readOpenedDoms acval env ψ (D + m + k) (zs.map (Expr.shiftFromN D m))
        = liftDomsK m k (readOpenedDoms acval env ψ (D + k) zs)
  | _, [], _ => rfl
  | k, z :: zs, h => by
    obtain ⟨ty, hz, hws, a, ha⟩ := h 0 z rfl
    rw [Nat.add_zero] at hz hws ha
    subst hz
    have ih := readOpenedDoms_shiftFromN (env := env) (ψ := ψ) hacl (D := D) (m := m) (k + 1) zs
      (fun i z' hz' => by
        obtain ⟨ty', hz'', hws', a', ha'⟩ := h (i + 1) z' (by simpa using hz')
        rw [show D + k + (i + 1) = D + (k + 1) + i by omega] at hz'' hws' ha'
        exact ⟨ty', hz'', hws', a', ha'⟩)
    have hsh := denoteMeta_shiftFromN (env := env) (φ := ψ) hacl (p := D) m (d := D + k)
      (by omega) hws
    rw [ha, Option.map_some, Nat.add_sub_cancel_left] at hsh
    simp only [List.map_cons, readOpenedDoms, liftDomsK]
    rw [shiftFromN_fvar_ge' (show D ≤ D + k by omega)]
    simp only [Expr.fvarTypeD]
    rw [show D + m + k = D + k + m by omega, hsh, ha, Option.getD_some, Option.getD_some]
    congr 1
    rw [show D + k + m + 1 = D + m + (k + 1) by omega, show D + k + 1 = D + (k + 1) by omega]
    exact ih

/-- Empty values fit a padding of `Sort 0`s. -/
theorem spineFit_replicate_sort :
    ∀ (m : Nat) (ρ : Nat → V),
      SpineFit ρ (List.replicate m (AnnotTerm.sort 0)) (List.replicate m (empty : V))
  | 0, _ => trivial
  | m + 1, ρ => by
    simp only [List.replicate_succ]
    exact ⟨by rw [interp_sort]; exact empty_mem_univ 0, spineFit_replicate_sort m _⟩

/-- **Grading through a gap**: a term graded, lifted over a padding of `m`
slots, along the spines fitting a frame with the padding inserted before
`zd`, is graded along the spines fitting the frame without it. -/
theorem wellDenotedV_ungap {doms zd : List AnnotTerm} {m : Nat} {w : AnnotTerm}
    (h : ∀ (σ : Nat → V) (ys : List V),
      SpineFit σ (doms ++ List.replicate m (AnnotTerm.sort 0) ++ liftDomsK m 0 zd) ys →
      WellDenotedV V (consList ys σ) (w.liftN m zd.length)) :
    ∀ (σ : Nat → V) (ys : List V), SpineFit σ (doms ++ zd) ys →
      WellDenotedV V (consList ys σ) w := by
  intro σ ys hys
  obtain ⟨ps, qs, rfl, hps, hqs⟩ := spineFit_append_inv hys
  have hqd : SpineFit (consList (List.replicate m (empty : V)) (consList ps σ))
      (liftDomsK m 0 zd) qs := by
    have := (spineFit_liftDomsK_insert (us := List.replicate m (empty : V))
      (ρ := consList ps σ) zd [] qs).mpr (by simpa using hqs)
    simpa using this
  have hfit := SpineFit.append (SpineFit.append hps (spineFit_replicate_sort m _))
    (by rw [consList_append]; exact hqd)
  have hw := h σ _ hfit
  have hql : qs.length = zd.length := SpineFit.length_eq hqs
  rw [consList_append, consList_append, WellDenotedV_liftN, ← hql,
    shiftE_consList rfl (by simp)] at hw
  simpa [consList_append] using hw

/-- **A graded frame padded by `m` slots of `Sort 0`.** -/
theorem GradedFrame.pad {envC : (Env md)} {mpC : EnvModelM V μ envC} {ψ : LevelParam → Nat}
    {D : Nat} {fr : List (Expr md)} {doms : List AnnotTerm} (G : GradedFrame mpC ψ D fr doms)
    (m : Nat) :
    GradedFrame mpC ψ (D + m) (fr ++ (List.range m).map fun k => Expr.fvar (D + k) (.sort .zero))
      (doms ++ List.replicate m (AnnotTerm.sort 0)) := by
  have hfl := G.frLen
  have hdl := G.len
  have hpad : ∀ (i : Nat) (x : (Expr md)),
      (fr ++ (List.range m).map fun k => Expr.fvar (D + k) (.sort .zero))[i]? = some x →
      (i < D ∧ fr[i]? = some x) ∨ (D ≤ i ∧ i < D + m ∧ x = Expr.fvar i (.sort .zero)) := by
    intro i x hx
    rcases Nat.lt_or_ge i D with hi | hi
    · rw [List.getElem?_append_left (by omega)] at hx
      exact Or.inl ⟨hi, hx⟩
    · rw [List.getElem?_append_right (by omega), hfl, List.getElem?_map] at hx
      have him : i - D < m := by
        rcases Nat.lt_or_ge (i - D) m with h | h
        · exact h
        · rw [List.getElem?_eq_none (by simp; omega)] at hx
          exact nomatch hx
      rw [List.getElem?_range him] at hx
      simp only [Option.map_some, Option.some.injEq] at hx
      exact Or.inr ⟨hi, by omega, by rw [← hx, show D + (i - D) = i by omega]⟩
  refine ⟨by simp [hdl], by simp [hfl], ?_, ?_, ?_, ?_, ?_⟩
  · intro i x hx
    rcases hpad i x hx with ⟨-, hx⟩ | ⟨-, -, rfl⟩
    · exact G.shape i x hx
    · exact ⟨_, rfl⟩
  · intro x hx
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
    rcases hpad i x hi with ⟨-, hx'⟩ | ⟨-, hlt, rfl⟩
    · exact (G.ws x (List.mem_of_getElem? hx')).mono (by omega)
    · simp only [Expr.WScoped]
      exact ⟨hlt, trivial⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact G.lb x hx
    · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
      simp [Expr.fvarTypeD, Expr.looseBVarsBounded]
  · intro i x hx
    rcases hpad i x hx with ⟨hi, hx'⟩ | ⟨hi, hlt, rfl⟩
    · rw [G.rd i x hx', list_getD_append_left (by omega)]
    · rw [list_getD_append_right (by omega), hdl, List.getD_eq_getElem?_getD,
        List.getElem?_replicate, if_pos (by omega)]
      simp only [Expr.fvarTypeD]
      rw [denoteMeta_sortQ]
      rfl
  · intro l hl σ ys hys
    rcases Nat.lt_or_ge l D with hlD | hlD
    · rw [List.take_append_of_le_length (by omega)] at hys
      rw [list_getD_append_left (by omega)]
      exact G.ok l hlD σ ys hys
    · rw [list_getD_append_right (by omega), hdl, List.getD_eq_getElem?_getD,
        List.getElem?_replicate, if_pos (by omega)]
      exact ⟨by rw [Option.getD_some, WellDenoted_sort]; trivial,
        by rw [Option.getD_some, AnnotValid_sort]; trivial⟩

/-- **A term derived beyond a gap is graded at the frame without it**: a
frame of `D` slots, a padding of `m`, and `n` more slots whose domains are
`zd` lifted over the padding, grades the term shifted over the padding; the
term itself is then graded at the frame of `D` slots and `zd`. -/
theorem GradedFrame.graded_ungap_rules {envC : (Env md)} {mpC : EnvModelM V μ envC}
    {ψ : LevelParam → Nat} {D m n : Nat} {fr : List (Expr md)} {doms zd : List AnnotTerm}
    (hzl : zd.length = n)
    (G : GradedFrame mpC ψ (D + m + n) fr
      (doms ++ List.replicate m (AnnotTerm.sort 0) ++ liftDomsK m 0 zd))
    {e e' t : (Expr md)} (he' : Expr.shiftFromN D m e = e')
    (hinf : Rules.Infer envC .full (D + m + n) e' t)
    (hwsS : Expr.WScoped (D + m + n) e') (hbS : e'.looseBVarsBounded 0 = true)
    (hleaf : ∀ l ∈ e'.fvarLeaves, Expr.fvar l.1 l.2 ∈ fr)
    (hws : Expr.WScoped (D + n) e) :
    ∃ w, denoteMeta mpC.base2.acval envC ψ (D + n) e = some w ∧
      ∀ (σ : Nat → V) (ys : List V), SpineFit σ (doms ++ zd) ys →
        WellDenotedV V (consList ys σ) w := by
  subst he'
  obtain ⟨w', hw', hg⟩ := G.graded_rules hinf hwsS hbS hleaf
  have hsh := denoteMeta_shiftFromN (env := envC) (φ := ψ) mpC.base2.acval_closed (p := D) m
    (d := D + n) (by omega) hws
  rw [show D + n + m = D + m + n by omega, hw', Nat.add_sub_cancel_left] at hsh
  obtain ⟨w, hw, hwE⟩ := Option.map_eq_some_iff.mp hsh.symm
  refine ⟨w, hw, wellDenotedV_ungap (m := m) (zd := zd) fun σ ys hys => ?_⟩
  rw [hzl, hwE]
  exact hg σ ys hys

/-- **A term derived beyond the frame's depth is graded at the frame**, when
its leaves are the frame's openers. -/
theorem GradedFrame.graded_pad_rules {envC : (Env md)} {mpC : EnvModelM V μ envC}
    {ψ : LevelParam → Nat} {D : Nat} {fr : List (Expr md)} {doms : List AnnotTerm}
    (G : GradedFrame mpC ψ D fr doms) {m : Nat} {e t : (Expr md)}
    (hinf : Rules.Infer envC .full (D + m) e t)
    (hwsE : Expr.WScoped D e) (hbE : e.looseBVarsBounded 0 = true)
    (hleaf : ∀ l ∈ e.fvarLeaves, Expr.fvar l.1 l.2 ∈ fr) :
    ∃ w, denoteMeta mpC.base2.acval envC ψ D e = some w ∧
      ∀ (σ : Nat → V) (ys : List V), SpineFit σ doms ys → WellDenotedV V (consList ys σ) w := by
  have hsh : Expr.shiftFromN D m e = e :=
    Expr.shiftFromN_eq_self_of_fvarsBelow m hwsE.fvarsBelow
  have G' : GradedFrame mpC ψ (D + m + 0)
      (fr ++ (List.range m).map fun k => Expr.fvar (D + k) (.sort .zero))
      (doms ++ List.replicate m (AnnotTerm.sort 0) ++ liftDomsK m 0 []) := by
    rw [show liftDomsK m 0 ([] : List AnnotTerm) = [] from rfl, List.append_nil]
    exact G.pad m
  have := GradedFrame.graded_ungap_rules (n := 0) (zd := []) rfl G' hsh hinf
    (hwsE.mono (by omega)) hbE (fun l hl => List.mem_append_left _ (hleaf l hl)) hwsE
  simpa using this

/-- **A graded frame extended past a gap**: a frame of `D` slots extended by
`n` openers `zs` at `D`, whose types read as `zd`, is graded when the frame
padded by `m` slots and extended by `zs` shifted over the padding is. -/
theorem GradedFrame.ungap {envC : (Env md)} {mpC : EnvModelM V μ envC}
    {ψ : LevelParam → Nat} {D m n : Nat} {fr fr' zs : List (Expr md)} {doms zd : List AnnotTerm}
    (G : GradedFrame mpC ψ D fr doms) (hzl : zs.length = n) (hzdl : zd.length = n)
    (hsh : ∀ (k : Nat) (z : (Expr md)), zs[k]? = some z → ∃ ty, z = Expr.fvar (D + k) ty)
    (hwsZ : ∀ z ∈ zs, Expr.WScoped (D + n) z)
    (hbZ : ∀ z ∈ zs, (Expr.fvarTypeD z).looseBVarsBounded 0 = true)
    (hrdZ : ∀ (k : Nat) (z : (Expr md)), zs[k]? = some z →
      denoteMeta mpC.base2.acval envC ψ (D + k) (Expr.fvarTypeD z) = some (zd.getD k default))
    (G' : GradedFrame mpC ψ (D + m + n) fr'
      (doms ++ List.replicate m (AnnotTerm.sort 0) ++ liftDomsK m 0 zd)) :
    GradedFrame mpC ψ (D + n) (fr ++ zs) (doms ++ zd) := by
  have hfl := G.frLen
  have hdl := G.len
  refine ⟨by simp [hdl, hzdl], by simp [hfl, hzl], ?_, ?_, ?_, ?_, ?_⟩
  · intro i x hx
    rcases Nat.lt_or_ge i D with hi | hi
    · rw [List.getElem?_append_left (by omega)] at hx
      exact G.shape i x hx
    · rw [List.getElem?_append_right (by omega), hfl] at hx
      obtain ⟨ty, rfl⟩ := hsh _ x hx
      exact ⟨ty, by rw [show D + (i - D) = i by omega]⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (G.ws x hx).mono (by omega)
    · exact hwsZ x hx
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact G.lb x hx
    · exact hbZ x hx
  · intro i x hx
    rcases Nat.lt_or_ge i D with hi | hi
    · rw [List.getElem?_append_left (by omega)] at hx
      rw [G.rd i x hx, list_getD_append_left (by omega)]
    · rw [List.getElem?_append_right (by omega), hfl] at hx
      rw [list_getD_append_right (by omega), hdl]
      have := hrdZ _ x hx
      rwa [show D + (i - D) = i by omega] at this
  · intro l hl σ ys hys
    rcases Nat.lt_or_ge l D with hlD | hlD
    · rw [List.take_append_of_le_length (by omega)] at hys
      rw [list_getD_append_left (by omega)]
      exact G.ok l hlD σ ys hys
    · obtain ⟨k, rfl⟩ : ∃ k, l = D + k := ⟨l - D, by omega⟩
      have hk : k < n := by omega
      rw [List.take_append, List.take_of_length_le (by omega),
        show D + k - doms.length = k by omega] at hys
      rw [list_getD_append_right (by omega), show D + k - doms.length = k by omega]
      have hrl : (doms ++ List.replicate m (AnnotTerm.sort 0)).length = D + m := by simp [hdl]
      refine wellDenotedV_ungap (m := m) (fun σ' ys' hys' => ?_) σ ys hys
      have hg := G'.ok (D + m + k) (by omega) σ' ys' (by
        rw [List.take_append, List.take_of_length_le (by omega), hrl,
          show D + m + k - (D + m) = k by omega, liftDomsK_take]
        exact hys')
      rw [list_getD_append_right (by omega), hrl, show D + m + k - (D + m) = k by omega,
        liftDomsK_getD m 0 zd k (by omega), Nat.zero_add] at hg
      rw [List.length_take, Nat.min_eq_left (by omega)]
      exact hg

/-- **An application spine derived to a sort applies a head whose every type
ends in a sort after `m` binders to exactly `m` arguments**
(`inferTypeCore_mkAppN_endsInSort_len` over derivations). -/
theorem infer_mkAppN_endsInSort_len_rules {envK : (Env md)} {d : Nat} {s : Level} :
    ∀ (as : List (Expr md)) {f T t : (Expr md)} {m : Nat} {u : Level},
      (∀ tf, Rules.Infer envK .full d f tf → tf = T) → Ix.Kernel.EndsInSort m s T →
      Rules.Infer envK .full d (Expr.mkAppN f as) t →
      Rules.Red envK d t (.sort u) → as.length = m
  | [], f, T, t, m, u, hf, hT, h, hw => by
    have hTt : t = T := hf t h
    rw [hTt] at hw
    cases m with
    | zero => rfl
    | succ m =>
      match T, hT, hw with
      | .forallE A b mb, _, hw =>
        have := Rules.Red.rigid hw rfl
        cases this
  | a :: as, f, T, t, m, u, hf, hT, h, hw => by
    obtain ⟨tfa, hfa⟩ := Rules.Infer.mkAppN_fn as (f := .app f a) h
    obtain ⟨tf, ty', body', m', -, hf', hwf, -, -, -⟩ := Rules.Infer.app_inv hfa
    have hTf : tf = T := hf _ hf'
    rw [hTf] at hwf
    cases m with
    | zero =>
      simp only [Ix.Kernel.EndsInSort] at hT
      subst hT
      have := Rules.Red.rigid hwf rfl
      cases this
    | succ m =>
      match T, hT, hwf, hf with
      | .forallE A b mb, hT, hwf, hf =>
        have hfa' : ∀ tf, Rules.Infer envK .full d (.app f a) tf → tf = b.instantiate1 a := by
          intro tf htf
          obtain ⟨tf₁, ty₁, body₁, m₁, -, hf₁, hw₁, -, -, rfl⟩ := Rules.Infer.app_inv htf
          obtain rfl := hf _ hf₁
          obtain ⟨-, hB₁, -⟩ := Expr.forallE.inj (Rules.Red.rigid hw₁ rfl)
          rw [hB₁]
        have := infer_mkAppN_endsInSort_len_rules as (f := .app f a) hfa'
          (EndsInSort.instantiate1' m 0 hT) h hw
        simp [this]

end Kit

/-! ## The minor premise, opened at the rule frame -/

section Open

variable {F : Nat} {env₁ envC : (Env md)} {pp : (BlockParts md)} {nestedBit : Bool} {pos : (NestState md)}
  {cvTas : List (ConstantVal md)} {block : List (ConstantInfo md)}
  {ctorsAs : List (List ((ConstantVal md) × Nat))}
  {out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))}

set_option maxHeartbeats 8000000 in
/-- **The minor premise of `(c, j)`, opened at the rule frame, with its
inferences**: the stored type's openers (their readings the rule
prefix's domains), and the minor premise's prefix entry — inferred at its
slot, hence at the rule prefix — opened there to the declared fields and
the inductive hypotheses (their types erasure-equal to the generator's)
and the conclusion; every opened domain and the conclusion inferred, all
leaves among the openers. -/
theorem genMinorOpen (hμ : μ.verifiedChecks = true)
    (R : GenRecRun (Ix.Kernel.fueledOps μ F) (mkFEnv env₁) env₁ (mkFEnv envC) pp.toBlockShape nestedBit pos cvTas
      block ctorsAs out) (hg : ClassGenScoped R.g) {memR : Nat → Prop}
    (h : Ix.Kernel.RecStageG (Ix.Kernel.fueledOps μ F) envC pp cvTas ctorsAs (tgtRs out) memR) (mpC : EnvModelM V μ envC)
    (hfind : ∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
      (tgtRs out)[j]? = some r → ∀ (i : Nat) (cA : (ConstantVal md) × Nat), r.2.2.2[i]? = some cA →
        envC.find? cA.1.name = some (.ctorInfo cA.1 (Ix.Kernel.tgtMajorsOf out j).nPc cA.2))
    (ψ : LevelParam → Nat) {c j : Nat} (hc : c < (tgtRs out).length)
    (hj : j < blockRecNCt (tgtRs out) c) :
    ∃ (cls s : Nat) (x : (ClassCtor md)) (res : (Expr md)) (ws : List (Expr md))
      (ihs : List ((Expr md) × BinderMeta)) (fvs1 : List (Expr md)) (o1 : (Expr md)) (xs' : List (Expr md))
      (rest : (Expr md)),
      genClsOf R.rd c = cls ∧ genCtorAt R.g R.rd c j = x ∧ genMinorSlot R.g R.rd c j = s ∧
      x ∈ R.g.ctors.getD cls [] ∧ tgtMajor out c = R.g.cls.getD cls default ∧
      pp.toBlockShape.rulePrefixAt c = R.g.pre.length ∧ R.g.nP + s < R.g.pre.length ∧
      Ix.Kernel.openPisAtFvars x.nF x.tyD R.g.pre.length
        = some (tgtFieldFvs pp.toBlockShape out c j, res) ∧
      tgtCbody pp.toBlockShape out c j = res ∧ (tgtCtorOf out c j).2 = x.nF ∧
      (tgtCtorOf out c j).1 = x.cv ∧
      Ix.Kernel.targetPiDomsWith (tgtFieldFvs pp.toBlockShape out c j) x.tyN = some ws ∧
      ihs.length = x.recs.length ∧
      (∀ (l i t tele : Nat), x.recs[l]? = some (i, t, tele) →
        (∃ ty, R.g.ihTy t tele (ws.getD i default)
          ((tgtFieldFvs pp.toBlockShape out c j).getD i default)
          (R.g.pre.length + x.nF + l) = some ty ∧ ihs[l]? = some (ty, R.g.bm)) ∧
        (∃ n, Ix.Kernel.classRecOf R.rd.recCls R.cvGs t = some n) ∧
        (∃ xs idx, R.g.ihParts t tele (ws.getD i default) (R.g.pre.length + x.nF)
          = some (xs, idx)) ∧
        ∃ st, Ix.Kernel.ClassRead.motiveSlot ⟨R.g.slots, []⟩ t = some st ∧ st < s) ∧
      (∃ sc, Ix.Kernel.ClassRead.motiveSlot ⟨R.g.slots, []⟩ cls = some sc ∧ sc < s) ∧
      -- the stored type's openers
      Ix.Kernel.openPisAtFvars (pp.toBlockShape.majorIdxAt c + 1) ((tgtRs out)[c]'hc).1.type 0
        = some (fvs1, o1) ∧
      R.g.pre.length ≤ pp.toBlockShape.majorIdxAt c ∧
      fvs1.length = pp.toBlockShape.majorIdxAt c + 1 ∧
      (∀ (i : Nat) (y : (Expr md)), fvs1[i]? = some y → ∃ ty, y = Expr.fvar i ty) ∧
      (∀ y ∈ fvs1, Expr.WScoped (pp.toBlockShape.majorIdxAt c + 1) y ∧
        (Expr.fvarTypeD y).looseBVarsBounded 0 = true) ∧
      (∀ (i : Nat) (y : (Expr md)), i < R.g.pre.length → fvs1[i]? = some y →
        denoteMeta mpC.base2.acval envC ψ i (Expr.fvarTypeD y)
          = some ((blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c).getD i
              default)) ∧
      -- the minor premise, opened at the rule prefix
      xs'.length = x.nF + ihs.length ∧
      (∀ (k : Nat) (y : (Expr md)), xs'[k]? = some y → ∃ ty, y = Expr.fvar (R.g.pre.length + k) ty) ∧
      (∀ y ∈ xs', Expr.WScoped (R.g.pre.length + x.nF + ihs.length) y ∧
        (Expr.fvarTypeD y).looseBVarsBounded 0 = true) ∧
      (∀ (k : Nat) (y : (Expr md)), k < x.nF → xs'[k]? = some y →
        Expr.ErasedEq (Expr.fvarTypeD y)
          (Expr.fvarTypeD ((tgtFieldFvs pp.toBlockShape out c j).getD k default))) ∧
      (∀ (l : Nat) (y : (Expr md)), xs'[x.nF + l]? = some y →
        Expr.ErasedEq (Expr.fvarTypeD y) ((ihs.getD l default).1)) ∧
      Expr.ErasedEq rest
        (Expr.mkAppN (R.g.motVar cls) (res.getAppArgs.drop (R.g.cls.getD cls default).nPc ++
          [Expr.mkAppN (.const x.cv.name (R.g.cls.getD cls default).lvls)
            ((R.g.cls.getD cls default).ds ++ tgtFieldFvs pp.toBlockShape out c j)])) ∧
      Ix.Kernel.ScB (R.g.pre.length + x.nF)
        (Expr.mkAppN (R.g.motVar cls) (res.getAppArgs.drop (R.g.cls.getD cls default).nPc ++
          [Expr.mkAppN (.const x.cv.name (R.g.cls.getD cls default).lvls)
            ((R.g.cls.getD cls default).ds ++ tgtFieldFvs pp.toBlockShape out c j)])) ∧
      (∀ (k : Nat) (y : (Expr md)), xs'[k]? = some y →
        ∃ t, Ix.Kernel.inferTypeCore μ envC F (R.g.pre.length + k) (Expr.fvarTypeD y) = .ok t) ∧
      (∃ t, Ix.Kernel.inferTypeCore μ envC F (R.g.pre.length + x.nF + ihs.length) rest = .ok t) ∧
      Expr.WScoped (R.g.pre.length + x.nF + ihs.length) rest ∧ rest.looseBVarsBounded 0 = true ∧
      (∀ l, (l ∈ rest.fvarLeaves ∨ ∃ y ∈ xs', l ∈ y.fvarLeaves) →
        Expr.fvar l.1 l.2 ∈ fvs1.take R.g.pre.length ++ xs') ∧
      (∃ y, fvs1[R.g.nP + s]? = some y ∧
        Ix.Kernel.openPisAtFvars (x.nF + ihs.length) (Expr.fvarTypeD y) R.g.pre.length
          = some (xs', rest)) ∧
      (∀ (i : Nat) (z nd : (Expr md)), i < R.g.pre.length → fvs1[i]? = some z →
        R.g.pre[i]?.map (·.1) = some nd → Expr.ErasedEq (Expr.fvarTypeD z) nd) ∧
      (∀ (k : Nat) (z : (Expr md)), xs'[k]? = some z →
        ∃ t u, Ix.Kernel.inferTypeCore μ envC F (R.g.pre.length + k) (Expr.fvarTypeD z) = .ok t ∧
          Ix.Kernel.whnf μ envC F (R.g.pre.length + k) t = .ok (.sort u)) := by
  obtain ⟨cls, s, x, T, res, ws, ihs, hgc, hgx, hms, hxmem, hMaj, ⟨ihs0, hsS⟩, hpreT, hTs, hrP,
    hopR, hCB, hnF, hcv, hwsR, hihl, hih, ⟨sc, hmc, hscl⟩, hTE⟩ := genMinorSetup R hg h hfind hc hj
  have hr : (tgtRs out)[c]? = some ((tgtRs out)[c]'hc) := List.getElem?_eq_getElem hc
  have hpl : R.g.pre.length = R.g.nP + R.g.slots.length :=
    (Ix.Kernel.ClassGen.prefixBinders_scoped hg hg.pre).1
  have hsl : s < R.g.slots.length := (List.getElem?_eq_some_iff.mp hsS).1
  have hmp : R.g.nP + s < R.g.pre.length := by omega
  -- the stored type's openers
  obtain ⟨cls', ty', ifs', body', -, -, -, -, -, -, -, -, -, -, fvs0, o0, hop0, hE⟩ :=
    genRun_binders hμ R hg h mpC ψ hc
  obtain ⟨fvs1, concl1, hop1, -, hTyE, hlenRds, -, hdomsR, -, hwdTy⟩ :=
    recStage_tyPis (V := V) hμ mpC h hr ψ
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hop1.symm.trans hop0))
  have hle := blockRecHrPle (p := pp) h hc
  have hlenF : fvs1.length = pp.toBlockShape.majorIdxAt c + 1 :=
    Ix.Kernel.Verify.openPisAtFvars_length _ hop1
  obtain ⟨hw0, hb0⟩ := recStage_tyClosed h hr
  have hwsF := (openPisAtFvars_WScoped _ _ 0 hop1 hw0).1
  have hbF := (Ix.Kernel.Verify.openPisAtFvars_bounded _ hop1 hb0).2
  have hshF : ∀ (i : Nat) (y : (Expr md)), fvs1[i]? = some y → ∃ ty, y = Expr.fvar i ty := by
    intro i y hy
    obtain ⟨ty, hty⟩ := openPisAtFvars_index _ _ 0 hop1 i y hy
    exact ⟨ty, by simpa using hty⟩
  have hlenPd := blockRulePdomsAV_length (V := V) hμ mpC h hr ψ
  have hPd : ∀ (i : Nat) (y : (Expr md)), i < R.g.pre.length → fvs1[i]? = some y →
      denoteMeta mpC.base2.acval envC ψ i (Expr.fvarTypeD y)
        = some ((blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c).getD i
            default) := by
    intro i y hi hy
    obtain ⟨pd, hpd, -, hrd⟩ := hdomsR i y hy
    rw [hrd, blockRulePdomsAV, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take,
      if_pos (by rw [hrP]; exact hi), hpd]
    rfl
  -- the minor's entry: erasure-equal to the generator's, inferred at its slot
  obtain ⟨y, hy⟩ : ∃ y, fvs1[R.g.nP + s]? = some y :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hyE := hE _ y T hy (by
    rw [List.append_assoc, List.getElem?_append_left (by omega), hpreT]; rfl)
  obtain ⟨_, _, -, ⟨TE⟩⟩ := Ix.Kernel.recStageG_tyGen h hr
  obtain ⟨stype, -, hinfT, -⟩ := TE.hcv.sorted
  obtain ⟨tT, htT⟩ := inferTypeCore_openPis_dom hμ hop1 hinfT (R.g.nP + s) y hy
  rw [Nat.zero_add] at htT
  have hwsY : Expr.WScoped (R.g.nP + s) (Expr.fvarTypeD y) := by
    have := openPisAtFvars_typeWScoped _ hop1 hw0 (R.g.nP + s) y hy
    rwa [Nat.zero_add] at this
  have htT' : Ix.Kernel.inferTypeCore μ envC F R.g.pre.length (Expr.fvarTypeD y) = .ok tT := by
    rw [Ix.Kernel.inferTypeCore_depth_inv mpC.base2.wf F
      (Expr.WScoped.to_wscopedB (hwsY.mono (by omega)))
      (Expr.WScoped.to_wscopedB hwsY)]
    exact htT
  -- the generator's pieces are scoped and bounded
  obtain ⟨hfl, hfvsS, hresS⟩ := Ix.Kernel.ScB.openPis hopR
    ((hg.tyD cls x hxmem).mono (by omega))
  have hwsS : ∀ i, i < x.nF → Ix.Kernel.ScB (R.g.pre.length + x.nF) (ws.getD i default) :=
    fun i hi => Ix.Kernel.ScB.targetPiDomsWith_getD hwsR
      ((hg.tyN cls x hxmem).mono (by omega)) (fun a ha => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
        obtain ⟨ty, hxe, hty⟩ := hfvsS k _ (List.getElem?_eq_getElem hk)
        rw [hxe]; exact Ix.Kernel.ScB.fvar (by omega) hty) (by omega)
  have hihS : ∀ l ty bm', ihs[l]? = some (ty, bm') →
      Ix.Kernel.ScB (R.g.pre.length + x.nF + l) ty := by
    intro l ty bm' hl
    have hl' : l < x.recs.length := by
      rw [← hihl]; exact (List.getElem?_eq_some_iff.mp hl).1
    obtain ⟨⟨i, t, tele⟩, hq⟩ : ∃ q, x.recs[l]? = some q :=
      ⟨_, List.getElem?_eq_getElem hl'⟩
    obtain ⟨⟨ty', hty', hl2⟩, -, -, st, hst, hstl⟩ := hih l i t tele hq
    rw [hl] at hl2
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hl2)
    obtain ⟨hiF, -⟩ := Ix.Kernel.ClassGen.recs_mem (List.mem_of_getElem? hq)
    have hi : i < (tgtFieldFvs pp.toBlockShape out c j).length := by rw [hfl]; exact hiF
    obtain ⟨tyf, hxe, htyf⟩ := hfvsS i _ (List.getElem?_eq_getElem hi)
    refine genIhTy_scb hst (by omega) ((hwsS i hiF).mono (by omega)) ?_ hty'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hxe]
    exact Ix.Kernel.ScB.fvar (by omega) (htyf.mono (by omega))
  have hcl : ∀ p ∈ (tgtFieldFvs pp.toBlockShape out c j).map R.g.binder ++ ihs,
      p.1.looseBVarsBounded 0 = true := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hp
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy'
      obtain ⟨ty, hxe, hty⟩ := hfvsS k _ (List.getElem?_eq_getElem hk)
      rw [hxe]; exact hty.2
    · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hp
      exact (hihS l _ _ (List.getElem?_eq_getElem hl)).2
  have hbbS : Ix.Kernel.ScB (R.g.pre.length + x.nF)
      (Expr.mkAppN (R.g.motVar cls) (res.getAppArgs.drop (R.g.cls.getD cls default).nPc ++
        [Expr.mkAppN (.const x.cv.name (R.g.cls.getD cls default).lvls)
          ((R.g.cls.getD cls default).ds ++ tgtFieldFvs pp.toBlockShape out c j)])) := by
    rw [Ix.Kernel.ClassGen.motVar_eq hmc]
    refine Ix.Kernel.ScB.mkAppN (Ix.Kernel.ScB.fvar (by omega) (Ix.Kernel.ScB.sort _ _))
      fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · exact Ix.Kernel.ScB.getAppArgs hresS a (List.mem_of_mem_drop ha)
    · simp only [List.mem_singleton] at ha
      subst ha
      refine Ix.Kernel.ScB.mkAppN (Ix.Kernel.ScB.const _ _ _) fun b hb => ?_
      rcases List.mem_append.mp hb with hb | hb
      · exact (hg.ds cls b hb).mono (by omega)
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
        obtain ⟨ty, hxe, hty⟩ := hfvsS k _ (List.getElem?_eq_getElem hk)
        rw [hxe]; exact Ix.Kernel.ScB.fvar (by omega) (hty.mono (by omega))
  -- open the entry at the rule prefix
  obtain ⟨xs', rest, hop', hrest, hdoms'⟩ := open_of_erasedEq_closeTelescope _ R.g.pre.length _
    (Expr.fvarTypeD y) hcl hbbS.2 (by rw [← hTE]; exact hyE)
  have hxl' : xs'.length = x.nF + ihs.length := by
    rw [Ix.Kernel.Verify.openPisAtFvars_length _ hop']; simp [hfl]
  rw [show ((tgtFieldFvs pp.toBlockShape out c j).map R.g.binder ++ ihs).length
    = x.nF + ihs.length by simp [hfl]] at hop'
  have hwsY' : Expr.WScoped R.g.pre.length (Expr.fvarTypeD y) := hwsY.mono (by omega)
  obtain ⟨hwsX', hwsR'⟩ := openPisAtFvars_WScoped _ _ _ hop' hwsY'
  have hbY : (Expr.fvarTypeD y).looseBVarsBounded 0 = true := hbF y (List.mem_of_getElem? hy)
  obtain ⟨hbR', hbX'⟩ := Ix.Kernel.Verify.openPisAtFvars_bounded _ hop' hbY
  have hshX : ∀ (k : Nat) (z : (Expr md)), xs'[k]? = some z →
      ∃ ty, z = Expr.fvar (R.g.pre.length + k) ty :=
    fun k z hz => openPisAtFvars_index _ _ _ hop' k z hz
  have hinfX := inferTypeCore_openPis_dom hμ hop' htT'
  have hinfR : ∃ t, Ix.Kernel.inferTypeCore μ envC F (R.g.pre.length + x.nF + ihs.length) rest
      = .ok t := by
    rcases Nat.eq_zero_or_pos (x.nF + ihs.length) with h0 | hpos
    · rw [h0] at hop'
      simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop'
      obtain ⟨-, rfl⟩ := hop'
      exact ⟨tT, by rw [Nat.add_assoc, h0, Nat.add_zero]; exact htT'⟩
    · obtain ⟨k, hk⟩ : ∃ k, x.nF + ihs.length = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
      rw [hk] at hop'
      obtain ⟨bt, -, hbt, -⟩ := inferTypeCore_openPis_body hμ k hop' htT'
      exact ⟨bt, by rw [Nat.add_assoc, hk]; exact hbt⟩
  -- leaves
  have hnil : ((tgtRs out)[c]'hc).1.type.fvarLeaves = [] := fvarLeaves_nil_of_wscoped_zero hw0
  have hleafY : ∀ l ∈ (Expr.fvarTypeD y).fvarLeaves,
      Expr.fvar l.1 l.2 ∈ fvs1.take R.g.pre.length := by
    intro l hl
    have hmem : Expr.fvar l.1 l.2 ∈ fvs1 := by
      rcases openPisAtFvars_leaves _ hop1 l (Or.inr ⟨y, List.mem_of_getElem? hy, by
        obtain ⟨ty, rfl⟩ := hshF _ y hy
        simp only [Expr.fvarLeaves, Expr.fvarTypeD] at hl ⊢
        exact List.mem_cons_of_mem _ hl⟩) with h' | h'
      · rw [hnil] at h'; exact nomatch h'
      · exact h'
    obtain ⟨pos, hpos⟩ := List.getElem?_of_mem hmem
    obtain ⟨ty', hty'⟩ := hshF pos _ hpos
    have h1 : l.1 = pos := by injection hty'
    have hlt : l.1 < R.g.nP + s := Expr.fvarLeaves_lt_of_wscoped hwsY l hl
    have hpt : (fvs1.take R.g.pre.length)[pos]? = some (Expr.fvar l.1 l.2) := by
      rw [List.getElem?_take, if_pos (by omega)]; exact hpos
    exact List.mem_of_getElem? hpt
  have hleafs : ∀ l, (l ∈ rest.fvarLeaves ∨ ∃ z ∈ xs', l ∈ z.fvarLeaves) →
      Expr.fvar l.1 l.2 ∈ fvs1.take R.g.pre.length ++ xs' := by
    intro l hl
    rcases openPisAtFvars_leaves _ hop' l hl with h' | h'
    · exact List.mem_append_left _ (hleafY l h')
    · exact List.mem_append_right _ h'
  refine ⟨cls, s, x, res, ws, ihs, fvs1, _, xs', rest, hgc, hgx, hms, hxmem, hMaj, hrP, hmp,
    hopR, hCB, hnF, hcv, hwsR, hihl, hih, ⟨sc, hmc, hscl⟩, hop1, by rw [← hrP]; exact hle, hlenF,
    hshF, fun z hz => ⟨by simpa using hwsF z hz, hbF z hz⟩, hPd, hxl', hshX,
    fun z hz => ⟨by rw [Nat.add_assoc]; exact hwsX' z hz, hbX' z hz⟩, ?_, ?_, hrest, hbbS, hinfX,
    hinfR, by rw [Nat.add_assoc]; exact hwsR', hbR', hleafs, ⟨y, hy, hop'⟩,
    fun i z nd hi hz hnd => hE i z nd hz (by
      rw [List.append_assoc, List.getElem?_append_left hi]; exact hnd),
    inferTypeCore_openPis_dom_sort hμ hop' htT'⟩
  · intro k z hk hz
    have hkf : k < (tgtFieldFvs pp.toBlockShape out c j).length := by rw [hfl]; exact hk
    have := hdoms' k z _ hz (by
      rw [List.getElem?_append_left (by simpa using hkf), List.getElem?_map,
        List.getElem?_eq_getElem hkf]; rfl)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkf]
    simpa [ClassGen.binder] using this
  · intro l z hz
    have hl : l < ihs.length := by
      have := (List.getElem?_eq_some_iff.mp hz).1; omega
    have := hdoms' (x.nF + l) z _ hz (by
      rw [List.getElem?_append_right (by simp [hfl]), List.length_map, hfl,
        Nat.add_sub_cancel_left, List.getElem?_eq_getElem hl]; rfl)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
    exact this

set_option maxHeartbeats 8000000 in
/-- **The minor premise of `(c, j)`, opened at the rule frame, with its
inferences**: the stored type's openers (their readings the rule
prefix's domains), and the minor premise's prefix entry — inferred at its
slot, hence at the rule prefix — opened there to the declared fields and
the inductive hypotheses (their types erasure-equal to the generator's)
and the conclusion; every opened domain and the conclusion inferred, all
leaves among the openers. The minor's entry is derived at its slot and
weakened to the rule prefix (`Rules.Infer.lift`). -/
theorem genMinorOpen_ops {O : RulesOps md}
    (R : GenRecRun O.ops (mkFEnv env₁) env₁ (mkFEnv envC) pp.toBlockShape nestedBit pos cvTas
      block ctorsAs out) (hg : ClassGenScoped R.g) {memR : Nat → Prop}
    (h : Ix.Kernel.RecStageG O.ops envC pp cvTas ctorsAs (tgtRs out) memR) (mpC : EnvModelM V μ envC)
    (hfind : ∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
      (tgtRs out)[j]? = some r → ∀ (i : Nat) (cA : (ConstantVal md) × Nat), r.2.2.2[i]? = some cA →
        envC.find? cA.1.name = some (.ctorInfo cA.1 (Ix.Kernel.tgtMajorsOf out j).nPc cA.2))
    (ψ : LevelParam → Nat) {c j : Nat} (hc : c < (tgtRs out).length)
    (hj : j < blockRecNCt (tgtRs out) c) :
    ∃ (cls s : Nat) (x : (ClassCtor md)) (res : (Expr md)) (ws : List (Expr md))
      (ihs : List ((Expr md) × BinderMeta)) (fvs1 : List (Expr md)) (o1 : (Expr md)) (xs' : List (Expr md))
      (rest : (Expr md)),
      genClsOf R.rd c = cls ∧ genCtorAt R.g R.rd c j = x ∧ genMinorSlot R.g R.rd c j = s ∧
      x ∈ R.g.ctors.getD cls [] ∧ tgtMajor out c = R.g.cls.getD cls default ∧
      pp.toBlockShape.rulePrefixAt c = R.g.pre.length ∧ R.g.nP + s < R.g.pre.length ∧
      Ix.Kernel.openPisAtFvars x.nF x.tyD R.g.pre.length
        = some (tgtFieldFvs pp.toBlockShape out c j, res) ∧
      tgtCbody pp.toBlockShape out c j = res ∧ (tgtCtorOf out c j).2 = x.nF ∧
      (tgtCtorOf out c j).1 = x.cv ∧
      Ix.Kernel.targetPiDomsWith (tgtFieldFvs pp.toBlockShape out c j) x.tyN = some ws ∧
      ihs.length = x.recs.length ∧
      (∀ (l i t tele : Nat), x.recs[l]? = some (i, t, tele) →
        (∃ ty, R.g.ihTy t tele (ws.getD i default)
          ((tgtFieldFvs pp.toBlockShape out c j).getD i default)
          (R.g.pre.length + x.nF + l) = some ty ∧ ihs[l]? = some (ty, R.g.bm)) ∧
        (∃ n, Ix.Kernel.classRecOf R.rd.recCls R.cvGs t = some n) ∧
        (∃ xs idx, R.g.ihParts t tele (ws.getD i default) (R.g.pre.length + x.nF)
          = some (xs, idx)) ∧
        ∃ st, Ix.Kernel.ClassRead.motiveSlot ⟨R.g.slots, []⟩ t = some st ∧ st < s) ∧
      (∃ sc, Ix.Kernel.ClassRead.motiveSlot ⟨R.g.slots, []⟩ cls = some sc ∧ sc < s) ∧
      -- the stored type's openers
      Ix.Kernel.openPisAtFvars (pp.toBlockShape.majorIdxAt c + 1) ((tgtRs out)[c]'hc).1.type 0
        = some (fvs1, o1) ∧
      R.g.pre.length ≤ pp.toBlockShape.majorIdxAt c ∧
      fvs1.length = pp.toBlockShape.majorIdxAt c + 1 ∧
      (∀ (i : Nat) (y : (Expr md)), fvs1[i]? = some y → ∃ ty, y = Expr.fvar i ty) ∧
      (∀ y ∈ fvs1, Expr.WScoped (pp.toBlockShape.majorIdxAt c + 1) y ∧
        (Expr.fvarTypeD y).looseBVarsBounded 0 = true) ∧
      (∀ (i : Nat) (y : (Expr md)), i < R.g.pre.length → fvs1[i]? = some y →
        denoteMeta mpC.base2.acval envC ψ i (Expr.fvarTypeD y)
          = some ((blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c).getD i
              default)) ∧
      -- the minor premise, opened at the rule prefix
      xs'.length = x.nF + ihs.length ∧
      (∀ (k : Nat) (y : (Expr md)), xs'[k]? = some y → ∃ ty, y = Expr.fvar (R.g.pre.length + k) ty) ∧
      (∀ y ∈ xs', Expr.WScoped (R.g.pre.length + x.nF + ihs.length) y ∧
        (Expr.fvarTypeD y).looseBVarsBounded 0 = true) ∧
      (∀ (k : Nat) (y : (Expr md)), k < x.nF → xs'[k]? = some y →
        Expr.ErasedEq (Expr.fvarTypeD y)
          (Expr.fvarTypeD ((tgtFieldFvs pp.toBlockShape out c j).getD k default))) ∧
      (∀ (l : Nat) (y : (Expr md)), xs'[x.nF + l]? = some y →
        Expr.ErasedEq (Expr.fvarTypeD y) ((ihs.getD l default).1)) ∧
      Expr.ErasedEq rest
        (Expr.mkAppN (R.g.motVar cls) (res.getAppArgs.drop (R.g.cls.getD cls default).nPc ++
          [Expr.mkAppN (.const x.cv.name (R.g.cls.getD cls default).lvls)
            ((R.g.cls.getD cls default).ds ++ tgtFieldFvs pp.toBlockShape out c j)])) ∧
      Ix.Kernel.ScB (R.g.pre.length + x.nF)
        (Expr.mkAppN (R.g.motVar cls) (res.getAppArgs.drop (R.g.cls.getD cls default).nPc ++
          [Expr.mkAppN (.const x.cv.name (R.g.cls.getD cls default).lvls)
            ((R.g.cls.getD cls default).ds ++ tgtFieldFvs pp.toBlockShape out c j)])) ∧
      (∀ (k : Nat) (y : (Expr md)), xs'[k]? = some y →
        ∃ t, Rules.Infer envC .full (R.g.pre.length + k) (Expr.fvarTypeD y) t) ∧
      (∃ t, Rules.Infer envC .full (R.g.pre.length + x.nF + ihs.length) rest t) ∧
      Expr.WScoped (R.g.pre.length + x.nF + ihs.length) rest ∧ rest.looseBVarsBounded 0 = true ∧
      (∀ l, (l ∈ rest.fvarLeaves ∨ ∃ y ∈ xs', l ∈ y.fvarLeaves) →
        Expr.fvar l.1 l.2 ∈ fvs1.take R.g.pre.length ++ xs') ∧
      (∃ y, fvs1[R.g.nP + s]? = some y ∧
        Ix.Kernel.openPisAtFvars (x.nF + ihs.length) (Expr.fvarTypeD y) R.g.pre.length
          = some (xs', rest)) ∧
      (∀ (i : Nat) (z nd : (Expr md)), i < R.g.pre.length → fvs1[i]? = some z →
        R.g.pre[i]?.map (·.1) = some nd → Expr.ErasedEq (Expr.fvarTypeD z) nd) ∧
      (∀ (k : Nat) (z : (Expr md)), xs'[k]? = some z →
        ∃ t u, Rules.Infer envC .full (R.g.pre.length + k) (Expr.fvarTypeD z) t ∧
          Rules.Red envC (R.g.pre.length + k) t (.sort u)) := by
  obtain ⟨cls, s, x, T, res, ws, ihs, hgc, hgx, hms, hxmem, hMaj, ⟨ihs0, hsS⟩, hpreT, hTs, hrP,
    hopR, hCB, hnF, hcv, hwsR, hihl, hih, ⟨sc, hmc, hscl⟩, hTE⟩ := genMinorSetup R hg h hfind hc hj
  have hr : (tgtRs out)[c]? = some ((tgtRs out)[c]'hc) := List.getElem?_eq_getElem hc
  have hpl : R.g.pre.length = R.g.nP + R.g.slots.length :=
    (Ix.Kernel.ClassGen.prefixBinders_scoped hg hg.pre).1
  have hsl : s < R.g.slots.length := (List.getElem?_eq_some_iff.mp hsS).1
  have hmp : R.g.nP + s < R.g.pre.length := by omega
  -- the stored type's openers
  obtain ⟨cls', ty', ifs', body', -, -, -, -, -, -, -, -, -, -, fvs0, o0, hop0, hE⟩ :=
    genRun_binders_ops R hg h mpC ψ hc
  obtain ⟨fvs1, concl1, hop1, -, hTyE, hlenRds, -, hdomsR, -, hwdTy⟩ :=
    recStage_tyPis_ops (V := V) mpC h hr ψ
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hop1.symm.trans hop0))
  have hle := blockRecHrPle (p := pp) h hc
  have hlenF : fvs1.length = pp.toBlockShape.majorIdxAt c + 1 :=
    Ix.Kernel.Verify.openPisAtFvars_length _ hop1
  obtain ⟨hw0, hb0⟩ := recStage_tyClosed h hr
  have hwsF := (openPisAtFvars_WScoped _ _ 0 hop1 hw0).1
  have hbF := (Ix.Kernel.Verify.openPisAtFvars_bounded _ hop1 hb0).2
  have hshF : ∀ (i : Nat) (y : (Expr md)), fvs1[i]? = some y → ∃ ty, y = Expr.fvar i ty := by
    intro i y hy
    obtain ⟨ty, hty⟩ := openPisAtFvars_index _ _ 0 hop1 i y hy
    exact ⟨ty, by simpa using hty⟩
  have hPd : ∀ (i : Nat) (y : (Expr md)), i < R.g.pre.length → fvs1[i]? = some y →
      denoteMeta mpC.base2.acval envC ψ i (Expr.fvarTypeD y)
        = some ((blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c).getD i
            default) := by
    intro i y hi hy
    obtain ⟨pd, hpd, -, hrd⟩ := hdomsR i y hy
    rw [hrd, blockRulePdomsAV, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take,
      if_pos (by rw [hrP]; exact hi), hpd]
    rfl
  -- the minor's entry: erasure-equal to the generator's, inferred at its slot
  obtain ⟨y, hy⟩ : ∃ y, fvs1[R.g.nP + s]? = some y :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hyE := hE _ y T hy (by
    rw [List.append_assoc, List.getElem?_append_left (by omega), hpreT]; rfl)
  obtain ⟨_, _, -, ⟨TE⟩⟩ := Ix.Kernel.recStageG_tyGen h hr
  obtain ⟨stype, -, hinfT, -⟩ := TE.hcv.sorted
  have hinfT' := O.judged.infer _ _ _ _ hinfT
  obtain ⟨tT0, -, htT, -⟩ := infer_openPis_dom_rules hop1 hinfT' (R.g.nP + s) y hy
  rw [Nat.zero_add] at htT
  have hwsY : Expr.WScoped (R.g.nP + s) (Expr.fvarTypeD y) := by
    have := openPisAtFvars_typeWScoped _ hop1 hw0 (R.g.nP + s) y hy
    rwa [Nat.zero_add] at this
  obtain ⟨tT, htT'⟩ : ∃ t, Rules.Infer envC .full R.g.pre.length (Expr.fvarTypeD y) t := by
    have := Rules.Infer.lift (Ix.Kernel.EnvExt.refl envC)
      (Ix.Kernel.StoreClosed.of_envWF mpC.base2.wf) (g := R.g.pre.length - (R.g.nP + s)) htT
    rw [Rules.renFV_lift_of_wscoped (Nat.le_refl _) (Expr.WScoped.to_wscopedB hwsY),
      show R.g.nP + s + (R.g.pre.length - (R.g.nP + s)) = R.g.pre.length by omega] at this
    exact ⟨_, this⟩
  -- the generator's pieces are scoped and bounded
  obtain ⟨hfl, hfvsS, hresS⟩ := Ix.Kernel.ScB.openPis hopR
    ((hg.tyD cls x hxmem).mono (by omega))
  have hwsS : ∀ i, i < x.nF → Ix.Kernel.ScB (R.g.pre.length + x.nF) (ws.getD i default) :=
    fun i hi => Ix.Kernel.ScB.targetPiDomsWith_getD hwsR
      ((hg.tyN cls x hxmem).mono (by omega)) (fun a ha => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
        obtain ⟨ty, hxe, hty⟩ := hfvsS k _ (List.getElem?_eq_getElem hk)
        rw [hxe]; exact Ix.Kernel.ScB.fvar (by omega) hty) (by omega)
  have hihS : ∀ l ty bm', ihs[l]? = some (ty, bm') →
      Ix.Kernel.ScB (R.g.pre.length + x.nF + l) ty := by
    intro l ty bm' hl
    have hl' : l < x.recs.length := by
      rw [← hihl]; exact (List.getElem?_eq_some_iff.mp hl).1
    obtain ⟨⟨i, t, tele⟩, hq⟩ : ∃ q, x.recs[l]? = some q :=
      ⟨_, List.getElem?_eq_getElem hl'⟩
    obtain ⟨⟨ty', hty', hl2⟩, -, -, st, hst, hstl⟩ := hih l i t tele hq
    rw [hl] at hl2
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hl2)
    obtain ⟨hiF, -⟩ := Ix.Kernel.ClassGen.recs_mem (List.mem_of_getElem? hq)
    have hi : i < (tgtFieldFvs pp.toBlockShape out c j).length := by rw [hfl]; exact hiF
    obtain ⟨tyf, hxe, htyf⟩ := hfvsS i _ (List.getElem?_eq_getElem hi)
    refine genIhTy_scb hst (by omega) ((hwsS i hiF).mono (by omega)) ?_ hty'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hxe]
    exact Ix.Kernel.ScB.fvar (by omega) (htyf.mono (by omega))
  have hcl : ∀ p ∈ (tgtFieldFvs pp.toBlockShape out c j).map R.g.binder ++ ihs,
      p.1.looseBVarsBounded 0 = true := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hp
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy'
      obtain ⟨ty, hxe, hty⟩ := hfvsS k _ (List.getElem?_eq_getElem hk)
      rw [hxe]; exact hty.2
    · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hp
      exact (hihS l _ _ (List.getElem?_eq_getElem hl)).2
  have hbbS : Ix.Kernel.ScB (R.g.pre.length + x.nF)
      (Expr.mkAppN (R.g.motVar cls) (res.getAppArgs.drop (R.g.cls.getD cls default).nPc ++
        [Expr.mkAppN (.const x.cv.name (R.g.cls.getD cls default).lvls)
          ((R.g.cls.getD cls default).ds ++ tgtFieldFvs pp.toBlockShape out c j)])) := by
    rw [Ix.Kernel.ClassGen.motVar_eq hmc]
    refine Ix.Kernel.ScB.mkAppN (Ix.Kernel.ScB.fvar (by omega) (Ix.Kernel.ScB.sort _ _))
      fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · exact Ix.Kernel.ScB.getAppArgs hresS a (List.mem_of_mem_drop ha)
    · simp only [List.mem_singleton] at ha
      subst ha
      refine Ix.Kernel.ScB.mkAppN (Ix.Kernel.ScB.const _ _ _) fun b hb => ?_
      rcases List.mem_append.mp hb with hb | hb
      · exact (hg.ds cls b hb).mono (by omega)
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
        obtain ⟨ty, hxe, hty⟩ := hfvsS k _ (List.getElem?_eq_getElem hk)
        rw [hxe]; exact Ix.Kernel.ScB.fvar (by omega) (hty.mono (by omega))
  -- open the entry at the rule prefix
  obtain ⟨xs', rest, hop', hrest, hdoms'⟩ := open_of_erasedEq_closeTelescope _ R.g.pre.length _
    (Expr.fvarTypeD y) hcl hbbS.2 (by rw [← hTE]; exact hyE)
  have hxl' : xs'.length = x.nF + ihs.length := by
    rw [Ix.Kernel.Verify.openPisAtFvars_length _ hop']; simp [hfl]
  rw [show ((tgtFieldFvs pp.toBlockShape out c j).map R.g.binder ++ ihs).length
    = x.nF + ihs.length by simp [hfl]] at hop'
  have hwsY' : Expr.WScoped R.g.pre.length (Expr.fvarTypeD y) := hwsY.mono (by omega)
  obtain ⟨hwsX', hwsR'⟩ := openPisAtFvars_WScoped _ _ _ hop' hwsY'
  have hbY : (Expr.fvarTypeD y).looseBVarsBounded 0 = true := hbF y (List.mem_of_getElem? hy)
  obtain ⟨hbR', hbX'⟩ := Ix.Kernel.Verify.openPisAtFvars_bounded _ hop' hbY
  have hshX : ∀ (k : Nat) (z : (Expr md)), xs'[k]? = some z →
      ∃ ty, z = Expr.fvar (R.g.pre.length + k) ty :=
    fun k z hz => openPisAtFvars_index _ _ _ hop' k z hz
  have hinfX := infer_openPis_dom_rules hop' htT'
  have hinfR : ∃ t, Rules.Infer envC .full (R.g.pre.length + x.nF + ihs.length) rest t := by
    rcases Nat.eq_zero_or_pos (x.nF + ihs.length) with h0 | hpos
    · rw [h0] at hop'
      simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop'
      obtain ⟨-, rfl⟩ := hop'
      exact ⟨tT, by rw [Nat.add_assoc, h0, Nat.add_zero]; exact htT'⟩
    · obtain ⟨k, hk⟩ : ∃ k, x.nF + ihs.length = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
      rw [hk] at hop'
      obtain ⟨bt, -, hbt, -⟩ := Rules.Infer.openPis_body k hop' htT'
      exact ⟨bt, by rw [Nat.add_assoc, hk]; exact hbt⟩
  -- leaves
  have hnil : ((tgtRs out)[c]'hc).1.type.fvarLeaves = [] := fvarLeaves_nil_of_wscoped_zero hw0
  have hleafY : ∀ l ∈ (Expr.fvarTypeD y).fvarLeaves,
      Expr.fvar l.1 l.2 ∈ fvs1.take R.g.pre.length := by
    intro l hl
    have hmem : Expr.fvar l.1 l.2 ∈ fvs1 := by
      rcases openPisAtFvars_leaves _ hop1 l (Or.inr ⟨y, List.mem_of_getElem? hy, by
        obtain ⟨ty, rfl⟩ := hshF _ y hy
        simp only [Expr.fvarLeaves, Expr.fvarTypeD] at hl ⊢
        exact List.mem_cons_of_mem _ hl⟩) with h' | h'
      · rw [hnil] at h'; exact nomatch h'
      · exact h'
    obtain ⟨pos, hpos⟩ := List.getElem?_of_mem hmem
    obtain ⟨ty', hty'⟩ := hshF pos _ hpos
    have h1 : l.1 = pos := by injection hty'
    have hlt : l.1 < R.g.nP + s := Expr.fvarLeaves_lt_of_wscoped hwsY l hl
    have hpt : (fvs1.take R.g.pre.length)[pos]? = some (Expr.fvar l.1 l.2) := by
      rw [List.getElem?_take, if_pos (by omega)]; exact hpos
    exact List.mem_of_getElem? hpt
  have hleafs : ∀ l, (l ∈ rest.fvarLeaves ∨ ∃ z ∈ xs', l ∈ z.fvarLeaves) →
      Expr.fvar l.1 l.2 ∈ fvs1.take R.g.pre.length ++ xs' := by
    intro l hl
    rcases openPisAtFvars_leaves _ hop' l hl with h' | h'
    · exact List.mem_append_left _ (hleafY l h')
    · exact List.mem_append_right _ h'
  refine ⟨cls, s, x, res, ws, ihs, fvs1, _, xs', rest, hgc, hgx, hms, hxmem, hMaj, hrP, hmp,
    hopR, hCB, hnF, hcv, hwsR, hihl, hih, ⟨sc, hmc, hscl⟩, hop1, by rw [← hrP]; exact hle, hlenF,
    hshF, fun z hz => ⟨by simpa using hwsF z hz, hbF z hz⟩, hPd, hxl', hshX,
    fun z hz => ⟨by rw [Nat.add_assoc]; exact hwsX' z hz, hbX' z hz⟩, ?_, ?_, hrest, hbbS,
    fun k z hz => (hinfX k z hz).elim fun t ht => ⟨t, ht.elim fun _ h => h.1⟩, hinfR, by rw [Nat.add_assoc]; exact hwsR', hbR', hleafs, ⟨y, hy, hop'⟩,
    fun i z nd hi hz hnd => hE i z nd hz (by
      rw [List.append_assoc, List.getElem?_append_left hi]; exact hnd),
    hinfX⟩
  · intro k z hk hz
    have hkf : k < (tgtFieldFvs pp.toBlockShape out c j).length := by rw [hfl]; exact hk
    have := hdoms' k z _ hz (by
      rw [List.getElem?_append_left (by simpa using hkf), List.getElem?_map,
        List.getElem?_eq_getElem hkf]; rfl)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkf]
    simpa [ClassGen.binder] using this
  · intro l z hz
    have hl : l < ihs.length := by
      have := (List.getElem?_eq_some_iff.mp hz).1; omega
    have := hdoms' (x.nF + l) z _ hz (by
      rw [List.getElem?_append_right (by simp [hfl]), List.length_map, hfl,
        Nat.add_sub_cancel_left, List.getElem?_eq_getElem hl]; rfl)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
    exact this


/-- A leaf of a positional opener list below `b + n` is among its first `n`. -/
theorem mem_take_of_fvar_lt {L : List (Expr md)} {b n : Nat}
    (hsh : ∀ (k : Nat) (y : (Expr md)), L[k]? = some y → ∃ ty, y = Expr.fvar (b + k) ty)
    {l : Nat × (Expr md)} (hm : Expr.fvar l.1 l.2 ∈ L) (hlt : l.1 < b + n) :
    Expr.fvar l.1 l.2 ∈ L.take n := by
  obtain ⟨pos, hpos⟩ := List.getElem?_of_mem hm
  obtain ⟨ty, hty⟩ := hsh pos _ hpos
  have h1 : l.1 = b + pos := by injection hty
  have hpt : (L.take n)[pos]? = some (Expr.fvar l.1 l.2) := by
    rw [List.getElem?_take, if_pos (by omega)]; exact hpos
  exact List.mem_of_getElem? hpt

set_option maxHeartbeats 8000000 in
/-- **The rule frame is a graded frame of openers**: the stored type's
prefix openers, then the minor premise's field openers at the rule prefix
(`genMinorOpen`'s data), over the rule frame's domains. -/
theorem genFieldFrame_ops {O : RulesOps md}
    (R : GenRecRun O.ops (mkFEnv env₁) env₁ (mkFEnv envC) pp.toBlockShape nestedBit pos cvTas
      block ctorsAs out) (hg : ClassGenScoped R.g) {memR : Nat → Prop}
    (h : Ix.Kernel.RecStageG O.ops envC pp cvTas ctorsAs (tgtRs out) memR) (mpC : EnvModelM V μ envC)
    (hfind : ∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
      (tgtRs out)[j]? = some r → ∀ (i : Nat) (cA : (ConstantVal md) × Nat), r.2.2.2[i]? = some cA →
        envC.find? cA.1.name = some (.ctorInfo cA.1 (Ix.Kernel.tgtMajorsOf out j).nPc cA.2))
    (ψ : LevelParam → Nat) {c j : Nat} (hc : c < (tgtRs out).length)
    (hj : j < blockRecNCt (tgtRs out) c) {x : (ClassCtor md)} {res : (Expr md)}
    {ihs : List ((Expr md) × BinderMeta)} {fvs1 xs' : List (Expr md)} {rest : (Expr md)}
    (hrP : pp.toBlockShape.rulePrefixAt c = R.g.pre.length)
    (hopR : Ix.Kernel.openPisAtFvars x.nF x.tyD R.g.pre.length
        = some (tgtFieldFvs pp.toBlockShape out c j, res))
    (hle : R.g.pre.length ≤ pp.toBlockShape.majorIdxAt c)
    (hlenF : fvs1.length = pp.toBlockShape.majorIdxAt c + 1)
    (hshF : ∀ (i : Nat) (y : (Expr md)), fvs1[i]? = some y → ∃ ty, y = Expr.fvar i ty)
    (hwbF : ∀ y ∈ fvs1, Expr.WScoped (pp.toBlockShape.majorIdxAt c + 1) y ∧
        (Expr.fvarTypeD y).looseBVarsBounded 0 = true)
    (hPd : ∀ (i : Nat) (y : (Expr md)), i < R.g.pre.length → fvs1[i]? = some y →
        denoteMeta mpC.base2.acval envC ψ i (Expr.fvarTypeD y)
          = some ((blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c).getD i
              default))
    (hxl' : xs'.length = x.nF + ihs.length)
    (hshX : ∀ (k : Nat) (y : (Expr md)), xs'[k]? = some y → ∃ ty, y = Expr.fvar (R.g.pre.length + k) ty)
    (hwbX : ∀ y ∈ xs', Expr.WScoped (R.g.pre.length + x.nF + ihs.length) y ∧
        (Expr.fvarTypeD y).looseBVarsBounded 0 = true)
    (hdF : ∀ (k : Nat) (y : (Expr md)), k < x.nF → xs'[k]? = some y →
        Expr.ErasedEq (Expr.fvarTypeD y)
          (Expr.fvarTypeD ((tgtFieldFvs pp.toBlockShape out c j).getD k default)))
    (hinfX : ∀ (k : Nat) (y : (Expr md)), xs'[k]? = some y →
        ∃ t, Rules.Infer envC .full (R.g.pre.length + k) (Expr.fvarTypeD y) t)
    (hleafs : ∀ l, (l ∈ rest.fvarLeaves ∨ ∃ y ∈ xs', l ∈ y.fvarLeaves) →
        Expr.fvar l.1 l.2 ∈ fvs1.take R.g.pre.length ++ xs') :
    GradedFrame mpC ψ (R.g.pre.length + x.nF)
      (fvs1.take R.g.pre.length ++ xs'.take x.nF)
      (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
        ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j) := by
  have hr : (tgtRs out)[c]? = some ((tgtRs out)[c]'hc) := List.getElem?_eq_getElem hc
  generalize hPd0 : blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c = pdoms
    at hPd ⊢
  generalize hFd0 : tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j = fdoms
  have hlenPd : pdoms.length = R.g.pre.length := by
    rw [← hPd0, blockRulePdomsAV_length_ops mpC h hr ψ, hrP]
  have hfl : (tgtFieldFvs pp.toBlockShape out c j).length = x.nF :=
    Ix.Kernel.Verify.openPisAtFvars_length _ hopR
  have hlenFd : fdoms.length = x.nF := by
    rw [← hFd0, tgtFdomsAV, readOpenedDoms_length_eq, hfl]
  -- the frame
  let fr : List (Expr md) := fvs1.take R.g.pre.length ++ xs'.take x.nF
  have hfrl : fr.length = R.g.pre.length + x.nF := by
    simp only [fr, List.length_append, List.length_take, hlenF, hxl']; omega
  have hfrE : ∀ (i : Nat) (z : (Expr md)), fr[i]? = some z →
      (i < R.g.pre.length ∧ fvs1[i]? = some z) ∨
        (R.g.pre.length ≤ i ∧ i - R.g.pre.length < x.nF ∧ xs'[i - R.g.pre.length]? = some z) := by
    intro i z hz
    simp only [fr] at hz
    rcases Nat.lt_or_ge i R.g.pre.length with hi | hi
    · rw [List.getElem?_append_left (by simp [hlenF]; omega), List.getElem?_take,
        if_pos hi] at hz
      exact Or.inl ⟨hi, hz⟩
    · rw [List.getElem?_append_right (by simp [hlenF]; omega),
        show (fvs1.take R.g.pre.length).length = R.g.pre.length by simp [hlenF]; omega,
        List.getElem?_take] at hz
      split at hz
      · exact Or.inr ⟨hi, by omega, hz⟩
      · exact nomatch hz
  have hshape : ∀ (i : Nat) (z : (Expr md)), fr[i]? = some z → ∃ ty, z = Expr.fvar i ty := by
    intro i z hz
    rcases hfrE i z hz with ⟨-, hz⟩ | ⟨hi, -, hz⟩
    · exact hshF i z hz
    · obtain ⟨ty, hty⟩ := hshX _ z hz
      exact ⟨ty, by rw [hty, show R.g.pre.length + (i - R.g.pre.length) = i by omega]⟩
  have hwsfr : ∀ z ∈ fr, Expr.WScoped (R.g.pre.length + x.nF) z := by
    intro z hz
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hz
    obtain ⟨ty, rfl⟩ := hshape i z hi
    have hil : i < R.g.pre.length + x.nF := by
      have := (List.getElem?_eq_some_iff.mp hi).1; omega
    rcases hfrE i _ hi with ⟨-, hz'⟩ | ⟨-, -, hz'⟩
    · have := (hwbF _ (List.mem_of_getElem? hz')).1
      simp only [Expr.WScoped] at this ⊢
      exact ⟨hil, this.2⟩
    · have := (hwbX _ (List.mem_of_getElem? hz')).1
      simp only [Expr.WScoped] at this ⊢
      exact ⟨hil, this.2⟩
  have hlbfr : ∀ z ∈ fr, (Expr.fvarTypeD z).looseBVarsBounded 0 = true := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact (hwbF z (List.mem_of_mem_take hz)).2
    · exact (hwbX z (List.mem_of_mem_take hz)).2
  have hdomsfr : ∀ (i : Nat) (z : (Expr md)), fr[i]? = some z →
      denoteMeta mpC.base2.acval envC ψ i (Expr.fvarTypeD z)
        = some ((pdoms ++ fdoms).getD i default) := by
    intro i z hz
    rcases hfrE i z hz with ⟨hi, hz'⟩ | ⟨hi, hk, hz'⟩
    · rw [hPd i z hi hz']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < pdoms.length by omega)]
    · generalize hk' : i - R.g.pre.length = k at hk hz'
      obtain rfl : i = R.g.pre.length + k := by omega
      -- the field type reads (it is inferred), as the rule frame's field domain
      obtain ⟨tk, htk⟩ := hinfX k z hz'
      have hwk : Expr.WScoped (R.g.pre.length + k) (Expr.fvarTypeD z) := by
        obtain ⟨ty, rfl⟩ := hshX k z hz'
        have := (hwbX _ (List.mem_of_getElem? hz')).1
        simp only [Expr.WScoped, Expr.fvarTypeD] at this ⊢
        exact this.2
      have hbk := (hwbX _ (List.mem_of_getElem? hz')).2
      have hLk : Expr.LeavesBounded (Expr.fvarTypeD z) := fun l hl => by
        have hm := hleafs l (Or.inr ⟨z, List.mem_of_getElem? hz', by
          obtain ⟨ty, rfl⟩ := hshX k z hz'
          simp only [Expr.fvarLeaves, Expr.fvarTypeD] at hl ⊢
          exact List.mem_cons_of_mem _ hl⟩)
        rcases List.mem_append.mp hm with hm | hm
        · have := (hwbF _ (List.mem_of_mem_take hm)).2
          simpa [Expr.fvarTypeD] using this
        · have := (hwbX _ hm).2
          simpa [Expr.fvarTypeD] using this
      obtain ⟨a, ha⟩ := (judgeSound_rulesJ_of mpC).accepted ψ htk hwk hbk hLk
      have hkf : k < (tgtFieldFvs pp.toBlockShape out c j).length := by rw [hfl]; exact hk
      have hE := hdF k z hk hz'
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkf, Option.getD_some] at hE
      have hrd := readOpenedDoms_getElem (acval := mpC.base2.acval) (env := envC) (ψ := ψ)
        R.g.pre.length _ k hkf
      rw [ha, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlenPd,
        Nat.add_sub_cancel_left, ← hFd0]
      rw [← denoteMeta_erasedEq hE, ha] at hrd
      simp only [tgtFdomsAV, tgtRP] at hrd ⊢
      have hrP' : (pp.recs.getD c default).rP = R.g.pre.length := hrP
      rw [hrP', List.getElem?_eq_getElem (by simpa using hkf), hrd]
      rfl
  have hok : ∀ l, l < R.g.pre.length + x.nF → ∀ (σ : Nat → V) (zs : List V),
      SpineFit σ ((pdoms ++ fdoms).take l) zs →
      WellDenotedV V (consList zs σ) ((pdoms ++ fdoms).getD l default) := by
    intro l hl σ zs hzs
    have := genCls_frameV_ops R hg h mpC hfind ψ hc hj l (by
      rw [List.length_append, blockRulePdomsAV_length_ops mpC h hr ψ, hrP, tgtFdomsAV,
        readOpenedDoms_length_eq, hfl]; exact hl) σ zs (by rw [hPd0, hFd0]; exact hzs)
    rwa [hPd0, hFd0] at this
  have hDl : (pdoms ++ fdoms).length = R.g.pre.length + x.nF := by
    rw [List.length_append, hlenPd, hlenFd]
  exact ⟨hDl, hfrl, hshape, hwsfr, hlbfr, hdomsfr, hok⟩

/-- `genFieldFrame_ops` at the verified runs. -/
theorem genFieldFrame (hμ : μ.verifiedChecks = true)
    (R : GenRecRun (Ix.Kernel.fueledOps μ F) (mkFEnv env₁) env₁ (mkFEnv envC) pp.toBlockShape nestedBit pos cvTas
      block ctorsAs out) (hg : ClassGenScoped R.g) {memR : Nat → Prop}
    (h : Ix.Kernel.RecStageG (Ix.Kernel.fueledOps μ F) envC pp cvTas ctorsAs (tgtRs out) memR) (mpC : EnvModelM V μ envC)
    (hfind : ∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
      (tgtRs out)[j]? = some r → ∀ (i : Nat) (cA : (ConstantVal md) × Nat), r.2.2.2[i]? = some cA →
        envC.find? cA.1.name = some (.ctorInfo cA.1 (Ix.Kernel.tgtMajorsOf out j).nPc cA.2))
    (ψ : LevelParam → Nat) {c j : Nat} (hc : c < (tgtRs out).length)
    (hj : j < blockRecNCt (tgtRs out) c) {x : (ClassCtor md)} {res : (Expr md)}
    {ihs : List ((Expr md) × BinderMeta)} {fvs1 xs' : List (Expr md)} {rest : (Expr md)}
    (hrP : pp.toBlockShape.rulePrefixAt c = R.g.pre.length)
    (hopR : Ix.Kernel.openPisAtFvars x.nF x.tyD R.g.pre.length
        = some (tgtFieldFvs pp.toBlockShape out c j, res))
    (hle : R.g.pre.length ≤ pp.toBlockShape.majorIdxAt c)
    (hlenF : fvs1.length = pp.toBlockShape.majorIdxAt c + 1)
    (hshF : ∀ (i : Nat) (y : (Expr md)), fvs1[i]? = some y → ∃ ty, y = Expr.fvar i ty)
    (hwbF : ∀ y ∈ fvs1, Expr.WScoped (pp.toBlockShape.majorIdxAt c + 1) y ∧
        (Expr.fvarTypeD y).looseBVarsBounded 0 = true)
    (hPd : ∀ (i : Nat) (y : (Expr md)), i < R.g.pre.length → fvs1[i]? = some y →
        denoteMeta mpC.base2.acval envC ψ i (Expr.fvarTypeD y)
          = some ((blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c).getD i
              default))
    (hxl' : xs'.length = x.nF + ihs.length)
    (hshX : ∀ (k : Nat) (y : (Expr md)), xs'[k]? = some y → ∃ ty, y = Expr.fvar (R.g.pre.length + k) ty)
    (hwbX : ∀ y ∈ xs', Expr.WScoped (R.g.pre.length + x.nF + ihs.length) y ∧
        (Expr.fvarTypeD y).looseBVarsBounded 0 = true)
    (hdF : ∀ (k : Nat) (y : (Expr md)), k < x.nF → xs'[k]? = some y →
        Expr.ErasedEq (Expr.fvarTypeD y)
          (Expr.fvarTypeD ((tgtFieldFvs pp.toBlockShape out c j).getD k default)))
    (hinfX : ∀ (k : Nat) (y : (Expr md)), xs'[k]? = some y →
        ∃ t, Ix.Kernel.inferTypeCore μ envC F (R.g.pre.length + k) (Expr.fvarTypeD y) = .ok t)
    (hleafs : ∀ l, (l ∈ rest.fvarLeaves ∨ ∃ y ∈ xs', l ∈ y.fvarLeaves) →
        Expr.fvar l.1 l.2 ∈ fvs1.take R.g.pre.length ++ xs') :
    GradedFrame mpC ψ (R.g.pre.length + x.nF)
      (fvs1.take R.g.pre.length ++ xs'.take x.nF)
      (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
        ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j) := by
  obtain rfl := Ix.Kernel.CheckMode.eq_verified hμ
  exact genFieldFrame_ops (O := runOps F) R hg h mpC hfind ψ hc hj hrP hopR hle hlenF hshF hwbF hPd
    hxl' hshX hwbX hdF
    (fun k y hy => (hinfX k y hy).elim fun t ht => ⟨t, Rules.inferTypeCore_bridge ht⟩) hleafs

set_option maxHeartbeats 8000000 in
/-- **The declared index expressions and the fired spine are graded** at
every spine fitting the rule frame (`hargs` of the family premise; the
validity half of `hrowV`): each is erasure-equal to an argument of the
minor premise's conclusion, which the stored type's inference derives
under the inductive hypotheses too, past the rule frame (`graded_pad_rules`). -/
theorem genArgs_graded_ops {O : RulesOps md}
    (R : GenRecRun O.ops (mkFEnv env₁) env₁ (mkFEnv envC) pp.toBlockShape nestedBit pos cvTas
      block ctorsAs out) (hg : ClassGenScoped R.g) {memR : Nat → Prop}
    (h : Ix.Kernel.RecStageG O.ops envC pp cvTas ctorsAs (tgtRs out) memR) (mpC : EnvModelM V μ envC)
    (hfind : ∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
      (tgtRs out)[j]? = some r → ∀ (i : Nat) (cA : (ConstantVal md) × Nat), r.2.2.2[i]? = some cA →
        envC.find? cA.1.name = some (.ctorInfo cA.1 (Ix.Kernel.tgtMajorsOf out j).nPc cA.2))
    (ψ : LevelParam → Nat) (ρ : Nat → V) {c j : Nat} (hc : c < (tgtRs out).length)
    (hj : j < blockRecNCt (tgtRs out) c) (ys : List V)
    (hys : SpineFit ρ (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
      ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j) ys) :
    (∀ e ∈ tgtEsAV pp.toBlockShape out mpC.base2.acval envC ψ c j,
      WellDenotedV V (consList ys ρ) e) ∧
    WellDenotedV V (consList ys ρ) (tgtMkAV pp.toBlockShape out mpC.base2.acval envC ψ c j) := by
  obtain ⟨cls, s, x, res, ws, ihs, fvs1, o1, xs', rest, hgc, hgx, hms, hxmem, hMaj, hrP, hmp,
    hopR, hCB, hnF, hcv, hwsR, hihl, hih, -, hop1, hle, hlenF, hshF, hwbF, hPd, hxl', hshX,
    hwbX, hdF, -, hrest, hbbS, hinfX, ⟨tR, hinfR⟩, hwsRest, hbRest, hleafs, -, -, -⟩ :=
    genMinorOpen_ops R hg h mpC hfind ψ hc hj
  have G := genFieldFrame_ops R hg h mpC hfind ψ hc hj hrP hopR hle hlenF hshF hwbF hPd hxl' hshX
    hwbX hdF hinfX hleafs
  -- one argument of the conclusion, graded
  have hconcl := hrest
  obtain ⟨f', as', hrE, -, hasl⟩ := erasedEq_mkAppN_inv _ hconcl
  rw [hrE] at hconcl hinfR hwsRest hbRest hleafs
  obtain ⟨-, hargE⟩ := Ix.Kernel.erasedEq_mkAppN_args _ hasl hconcl
  have harg : ∀ (m : Nat) (a e : (Expr md)), as'[m]? = some a →
      (res.getAppArgs.drop (R.g.cls.getD cls default).nPc ++
        [Expr.mkAppN (.const x.cv.name (R.g.cls.getD cls default).lvls)
          ((R.g.cls.getD cls default).ds ++ tgtFieldFvs pp.toBlockShape out c j)])[m]? = some e →
      ∃ w, denoteMeta mpC.base2.acval envC ψ (R.g.pre.length + x.nF) e = some w ∧
        WellDenotedV V (consList ys ρ) w := by
    intro m a e ha he
    have hEa := hargE m e a he ha
    have haA : a ∈ (Expr.mkAppN f' as').getAppArgs := by
      rw [Expr.getAppArgs_mkAppN]; exact List.mem_append_right _ (List.mem_of_getElem? ha)
    have heS : Ix.Kernel.ScB (R.g.pre.length + x.nF) e :=
      Ix.Kernel.ScB.getAppArgs hbbS e (by
        rw [Expr.getAppArgs_mkAppN]
        exact List.mem_append_right _ (List.mem_of_getElem? he))
    have hwa : Expr.WScoped (R.g.pre.length + x.nF) a :=
      WScoped.of_erasedEq a hEa (wscoped_of_getAppArgs hwsRest a haA) heS.1
    have hba : a.looseBVarsBounded 0 = true := looseBVarsBounded_getAppArgs hbRest a haA
    obtain ⟨ta, hta⟩ := Rules.Infer.mkAppN_args as' hinfR a (List.mem_of_getElem? ha)
    have hleafA : ∀ l ∈ a.fvarLeaves,
        Expr.fvar l.1 l.2 ∈ fvs1.take R.g.pre.length ++ xs'.take x.nF := by
      intro l hl
      have hm := hleafs l (Or.inl (fvarLeaves_getAppArgs haA l hl))
      have hlt : l.1 < R.g.pre.length + x.nF := Expr.fvarLeaves_lt_of_wscoped hwa l hl
      rcases List.mem_append.mp hm with hm | hm
      · exact List.mem_append_left _ hm
      · exact List.mem_append_right _ (mem_take_of_fvar_lt hshX hm hlt)
    obtain ⟨w, hw, hgr⟩ := G.graded_pad_rules hta hwa hba hleafA
    exact ⟨w, by rw [denoteMeta_erasedEq hEa] at hw; exact hw, hgr ρ ys hys⟩
  have hB : tgtB pp.toBlockShape out c j = R.g.pre.length + x.nF := by
    simp only [tgtB, tgtRP]
    have hrP' : (pp.recs.getD c default).rP = R.g.pre.length := hrP
    rw [hrP', hnF]
  have hnpc : (tgtMajor out c).nPc = (R.g.cls.getD cls default).nPc := by rw [hMaj]
  have hlenA : as'.length = (res.getAppArgs.drop (R.g.cls.getD cls default).nPc).length + 1 := by
    rw [hasl]; simp
  refine ⟨fun e he => ?_, ?_⟩
  · rw [tgtEsAV, hCB, hnpc, hB] at he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem he0
    obtain ⟨a, ha⟩ : ∃ a, as'[m]? = some a := ⟨_, List.getElem?_eq_getElem (by rw [hlenA]; omega)⟩
    obtain ⟨w, hw, hg'⟩ := harg m a _ ha (by
      rw [List.getElem?_append_left hm, List.getElem?_eq_getElem hm])
    rw [hw]; exact hg'
  · have hm := (res.getAppArgs.drop (R.g.cls.getD cls default).nPc).length
    obtain ⟨a, ha⟩ : ∃ a, as'[(res.getAppArgs.drop (R.g.cls.getD cls default).nPc).length]?
        = some a := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨w, hw, hg'⟩ := harg _ a _ ha (by
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl)
    rw [tgtMkAV, hB, show (tgtCtorOf out c j).1.name = x.cv.name by rw [hcv], hMaj, hw]
    exact hg'

/-- `genArgs_graded_ops` at the verified runs. -/
theorem genArgs_graded (hμ : μ.verifiedChecks = true)
    (R : GenRecRun (Ix.Kernel.fueledOps μ F) (mkFEnv env₁) env₁ (mkFEnv envC) pp.toBlockShape nestedBit pos cvTas
      block ctorsAs out) (hg : ClassGenScoped R.g) {memR : Nat → Prop}
    (h : Ix.Kernel.RecStageG (Ix.Kernel.fueledOps μ F) envC pp cvTas ctorsAs (tgtRs out) memR) (mpC : EnvModelM V μ envC)
    (hfind : ∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
      (tgtRs out)[j]? = some r → ∀ (i : Nat) (cA : (ConstantVal md) × Nat), r.2.2.2[i]? = some cA →
        envC.find? cA.1.name = some (.ctorInfo cA.1 (Ix.Kernel.tgtMajorsOf out j).nPc cA.2))
    (ψ : LevelParam → Nat) (ρ : Nat → V) {c j : Nat} (hc : c < (tgtRs out).length)
    (hj : j < blockRecNCt (tgtRs out) c) (ys : List V)
    (hys : SpineFit ρ (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
      ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j) ys) :
    (∀ e ∈ tgtEsAV pp.toBlockShape out mpC.base2.acval envC ψ c j,
      WellDenotedV V (consList ys ρ) e) ∧
    WellDenotedV V (consList ys ρ) (tgtMkAV pp.toBlockShape out mpC.base2.acval envC ψ c j) := by
  obtain rfl := Ix.Kernel.CheckMode.eq_verified hμ
  exact genArgs_graded_ops (O := runOps F) R hg h mpC hfind ψ ρ hc hj ys hys

theorem readOpenedDoms_congr_erasedEq {acval : Key md → (LevelParam → Nat) → AnnotTerm} {env : (Env md)}
    {ψ : LevelParam → Nat} :
    ∀ (d : Nat) (zs xs : List (Expr md)), zs.length = xs.length →
      (∀ (k : Nat) (z x : (Expr md)), zs[k]? = some z → xs[k]? = some x →
        Expr.ErasedEq (Expr.fvarTypeD z) (Expr.fvarTypeD x)) →
      readOpenedDoms acval env ψ d zs = readOpenedDoms acval env ψ d xs
  | _, [], [], _, _ => rfl
  | d, z :: zs, x :: xs, hl, h => by
    simp only [readOpenedDoms]
    rw [denoteMeta_erasedEq (h 0 z x rfl rfl),
      readOpenedDoms_congr_erasedEq (d + 1) zs xs (by simpa using hl)
        (fun k z' x' hz hx => h (k + 1) z' x' (by simpa using hz) (by simpa using hx))]
  | _, [], _ :: _, hl, _ => by simp at hl
  | _, _ :: _, [], hl, _ => by simp at hl

theorem denoteMetaSpine_of_some {acval : Key md → (LevelParam → Nat) → AnnotTerm} {env : (Env md)}
    {φ : LevelParam → Nat} {d : Nat} :
    ∀ (as : List (Expr md)), (∀ a ∈ as, ∃ v, denoteMeta acval env φ d a = some v) →
      DenoteMetaSpine acval env φ d as (as.map fun a => (denoteMeta acval env φ d a).getD default)
  | [], _ => .nil
  | a :: as, h => by
    obtain ⟨v, hv⟩ := h a List.mem_cons_self
    refine .cons (by simp only [hv, Option.getD_some]) (denoteMetaSpine_of_some as fun b hb =>
      h b (List.mem_cons_of_mem _ hb))

theorem genIhdAV_length' {acval : Key md → (LevelParam → Nat) → AnnotTerm} {env : (Env md)} {g : (ClassGen md)}
    {rd : (ClassRead md)} {bit : Nat} {ψ : LevelParam → Nat} {c j : Nat} :
    (genIhdAV acval env g rd bit ψ c j).length = (genCtorAt g rd c j).recs.length := by
  simp [genIhdAV]

theorem genRecIdx_cls {rd : (ClassRead md)} {cvGs : List (ConstantVal md)} {t : Nat} {n : Key md}
    (hl : cvGs.length ≤ rd.recCls.length) (h : Ix.Kernel.classRecOf rd.recCls cvGs t = some n) :
    genClsOf rd (genRecIdx rd t) = t := by
  unfold Ix.Kernel.classRecOf at h
  obtain ⟨r, hr, -⟩ := Option.map_eq_some_iff.mp h
  have hpr := List.find?_some hr
  have hrm := List.mem_of_find?_eq_some hr
  rw [List.mem_range] at hrm
  have hsome : ((List.range rd.recCls.length).find? fun r => rd.recCls.getD r 0 == t).isSome :=
    List.find?_isSome.mpr ⟨r, List.mem_range.mpr (by omega), hpr⟩
  obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp hsome
  have hpr' := List.find?_some hr'
  unfold genRecIdx genClsOf
  rw [hr', Option.getD_some]
  simpa using hpr'

set_option maxHeartbeats 16000000 in
/-- **The `l`-th inductive hypothesis of `(c, j)`, opened at the rule
frame**: the rule frame extended by the `ih`'s telescope is a graded
frame of openers (its domains the `ih` datum's telescope), over which the
`ih`'s index arguments, applied field, and its motive application are
graded — all from the stored type's inference of the `ih` binder. That
derivation sits at the `ih` binder's own slot, past the rule frame: the frame
is padded up to it (`GradedFrame.pad`), extended there by the `ih`'s
telescope, and the padding taken out again (`GradedFrame.ungap`,
`GradedFrame.graded_ungap_rules`). -/
theorem genIhFrame_ops {O : RulesOps md}
    (R : GenRecRun O.ops (mkFEnv env₁) env₁ (mkFEnv envC) pp.toBlockShape nestedBit pos cvTas
      block ctorsAs out) (hg : ClassGenScoped R.g) {memR : Nat → Prop}
    (h : Ix.Kernel.RecStageG O.ops envC pp cvTas ctorsAs (tgtRs out) memR) (mpC : EnvModelM V μ envC)
    (hfind : ∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
      (tgtRs out)[j]? = some r → ∀ (i : Nat) (cA : (ConstantVal md) × Nat), r.2.2.2[i]? = some cA →
        envC.find? cA.1.name = some (.ctorInfo cA.1 (Ix.Kernel.tgtMajorsOf out j).nPc cA.2))
    (ψ : LevelParam → Nat) {c j : Nat} (hc : c < (tgtRs out).length)
    (hj : j < blockRecNCt (tgtRs out) c) {bit l : Nat} {q : IhDatum}
    (hql : (genIhdAV mpC.base2.acval envC R.g R.rd bit ψ c j)[l]? = some q) :
    ∃ (t st : Nat) (fr : List (Expr md)),
      q.1 = genRecIdx R.rd t ∧ Ix.Kernel.ClassRead.motiveSlot ⟨R.g.slots, []⟩ t = some st ∧
      R.g.nP + st < R.g.pre.length ∧ q.2.2.1.length = (R.g.cls.getD t default).nIdx ∧
      genClsOf R.rd q.1 = t ∧
      GradedFrame mpC ψ (R.g.pre.length + (genCtorAt R.g R.rd c j).nF + q.2.1.length) fr
        (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
          ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j ++ q.2.1.map (·.2)) ∧
      (∀ e ∈ q.2.2.1 ++ [q.2.2.2], ∀ (σ : Nat → V) (ys : List V),
        SpineFit σ (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
          ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j ++ q.2.1.map (·.2)) ys →
        WellDenotedV V (consList ys σ) e) ∧
      (∀ (σ : Nat → V) (ys : List V),
        SpineFit σ (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
          ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j ++ q.2.1.map (·.2)) ys →
        WellDenotedV V (consList ys σ)
          (AnnotTerm.mkAppN (.bvar (R.g.pre.length + (genCtorAt R.g R.rd c j).nF + q.2.1.length
              - 1 - (R.g.nP + st)))
            (q.2.2.1 ++ [q.2.2.2]))) := by
  obtain ⟨cls, s, x, res, ws, ihs, fvs1, o1, xs', rest, hgc, hgx, hms, hxmem, hMaj, hrP, hmp,
    hopR, hCB, hnF, hcv, hwsR, hihl, hih, -, hop1, hle, hlenF, hshF, hwbF, hPd, hxl', hshX,
    hwbX, hdF, hdIh, hrest, hbbS, hinfX, -, hwsRest, hbRest, hleafs, -, hpreE, hsortX⟩ :=
    genMinorOpen_ops R hg h mpC hfind ψ hc hj
  have G := genFieldFrame_ops R hg h mpC hfind ψ hc hj hrP hopR hle hlenF hshF hwbF hPd hxl' hshX
    hwbX hdF hinfX hleafs
  subst hgx
  -- the `ih` datum
  have hll : l < (genCtorAt R.g R.rd c j).recs.length := by
    have := (List.getElem?_eq_some_iff.mp hql).1
    rwa [genIhdAV_length'] at this
  obtain ⟨⟨i, t, tele⟩, hrec⟩ : ∃ r, (genCtorAt R.g R.rd c j).recs[l]? = some r :=
    ⟨_, List.getElem?_eq_getElem hll⟩
  obtain ⟨⟨ty, hty, hihsl⟩, ⟨nrec, hrn⟩, ⟨xs, idx, hip⟩, st, hst, hstl⟩ := hih l i t tele hrec
  have hcvl : R.cvGs.length ≤ R.rd.recCls.length := by
    rw [(genRun_lengths R).2, genRun_recCls_length R]; exact Nat.le_refl _
  have hq := genIhdAV_getElem (acval := mpC.base2.acval) (env := envC) (bit := bit) (ψ := ψ)
    hrec hopR hwsR hip
  rw [hql] at hq
  obtain rfl := Option.some.inj hq
  generalize hD : R.g.pre.length + (genCtorAt R.g R.rd c j).nF = D at G hip hty ⊢
  have hiF : i < (genCtorAt R.g R.rd c j).nF :=
    (Ix.Kernel.ClassGen.recs_mem (List.mem_of_getElem? hrec)).1
  obtain ⟨hfl, hfvsS, hresS⟩ := Ix.Kernel.ScB.openPis hopR
    ((hg.tyD cls _ hxmem).mono (by omega))
  have hi : i < (tgtFieldFvs pp.toBlockShape out c j).length := by rw [hfl]; exact hiF
  have hwsS : Ix.Kernel.ScB D (ws.getD i default) := by
    rw [← hD]
    exact Ix.Kernel.ScB.targetPiDomsWith_getD hwsR
      ((hg.tyN cls _ hxmem).mono (by omega)) (fun a ha => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
        obtain ⟨ty, hxe, hty⟩ := hfvsS k _ (List.getElem?_eq_getElem hk)
        rw [hxe]; exact Ix.Kernel.ScB.fvar (by omega) hty) (by omega)
  have hfS : Ix.Kernel.ScB D ((tgtFieldFvs pp.toBlockShape out c j).getD i default) := by
    obtain ⟨tyf, hxe, htyf⟩ := hfvsS i _ (List.getElem?_eq_getElem hi)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hxe]
    exact Ix.Kernel.ScB.fvar (by omega) (htyf.mono (by omega))
  have hstD : R.g.nP + st < D := by omega
  -- the `ih`'s type, as built at the rule frame
  generalize hfE : (tgtFieldFvs pp.toBlockShape out c j).getD i default = f at hfS hty
  have hty0 : R.g.ihTy t tele (ws.getD i default) f D = some (closeTelescope (xs.map R.g.binder) D
      (Expr.mkAppN (R.g.motVar t) (idx ++ [Expr.mkAppN f xs]))) := by
    unfold ClassGen.ihTy
    rw [hip]; rfl
  have hT0S := genIhTy_scb hst hstD hwsS hfS hty0
  have htyE : ty = closeTelescope (xs.map R.g.binder) D
      (Expr.mkAppN (R.g.motVar t) (idx ++ [Expr.mkAppN f xs])) := by
    have := Ix.Kernel.ClassGen.ihTy_depth hwsS.1.fvarsBelow hfS.1.fvarsBelow
      (by rw [hst]; exact hstD) hT0S.1.fvarsBelow hty0 l
    exact Option.some.inj (hty.symm.trans this)
  -- the stored `ih` binder, erasure-equal to it
  have hlI : l < ihs.length := by rw [hihl]; exact hll
  obtain ⟨y, hy⟩ : ∃ y, xs'[(genCtorAt R.g R.rd c j).nF + l]? = some y :=
    ⟨_, List.getElem?_eq_getElem (by rw [hxl']; omega)⟩
  have hyE : Expr.ErasedEq (Expr.fvarTypeD y) (closeTelescope (xs.map R.g.binder) D
      (Expr.mkAppN (R.g.motVar t) (idx ++ [Expr.mkAppN f xs]))) := by
    have := hdIh l y hy
    rwa [List.getD_eq_getElem?_getD, hihsl, Option.getD_some, htyE] at this
  obtain ⟨ty', hyF⟩ := hshX _ y hy
  have hwsY : Expr.WScoped (D + l) (Expr.fvarTypeD y) := by
    have := (hwbX y (List.mem_of_getElem? hy)).1
    rw [hyF] at this ⊢
    simp only [Expr.WScoped, Expr.fvarTypeD] at this ⊢
    rw [← hD]; rw [← Nat.add_assoc] at this; exact this.2
  have hwsYD : Expr.WScoped D (Expr.fvarTypeD y) :=
    WScoped.of_erasedEq _ hyE hwsY hT0S.1
  have hbY : (Expr.fvarTypeD y).looseBVarsBounded 0 = true := (hwbX y (List.mem_of_getElem? hy)).2
  obtain ⟨tY, uY, htY, hsY⟩ := hsortX _ y hy
  rw [← Nat.add_assoc, hD] at htY hsY
  have hleafY : ∀ l' ∈ (Expr.fvarTypeD y).fvarLeaves,
      Expr.fvar l'.1 l'.2 ∈ fvs1.take R.g.pre.length ++ xs'.take (genCtorAt R.g R.rd c j).nF := by
    intro l' hl'
    have hm := hleafs l' (Or.inr ⟨y, List.mem_of_getElem? hy, by
      rw [hyF] at hl' ⊢
      simp only [Expr.fvarLeaves, Expr.fvarTypeD] at hl' ⊢
      exact List.mem_cons_of_mem _ hl'⟩)
    have hlt : l'.1 < D := Expr.fvarLeaves_lt_of_wscoped hwsYD l' hl'
    rcases List.mem_append.mp hm with hm | hm
    · exact List.mem_append_left _ hm
    · exact List.mem_append_right _ (mem_take_of_fvar_lt hshX hm (by omega))
  -- open it at the rule frame
  obtain ⟨hxsl, hxsS, hidxS⟩ := Ix.Kernel.ClassGen.ihParts_scoped hwsS (Nat.le_refl _) hip
  have hcl : ∀ p ∈ xs.map R.g.binder, p.1.looseBVarsBounded 0 = true := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    obtain ⟨tz, hxe, htz⟩ := hxsS k _ (List.getElem?_eq_getElem hk)
    rw [hxe]; exact htz.2
  have hbS : Ix.Kernel.ScB (D + tele) (Expr.mkAppN (R.g.motVar t) (idx ++ [Expr.mkAppN f xs])) := by
    rw [Ix.Kernel.ClassGen.motVar_eq hst]
    refine Ix.Kernel.ScB.mkAppN (Ix.Kernel.ScB.fvar (by omega) (Ix.Kernel.ScB.sort _ _))
      fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · exact hidxS a ha
    · simp only [List.mem_singleton] at ha
      subst ha
      refine Ix.Kernel.ScB.mkAppN (hfS.mono (by omega)) fun b hb => ?_
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
      obtain ⟨tz, hxe, htz⟩ := hxsS k _ (List.getElem?_eq_getElem hk)
      rw [hxe]; exact Ix.Kernel.ScB.fvar (by omega) (htz.mono (by omega))
  obtain ⟨zs, rest2, hopZ, hrest2, hdz⟩ := open_of_erasedEq_closeTelescope _ D _
    (Expr.fvarTypeD y) hcl hbS.2 hyE
  have hzl : zs.length = (xs.map R.g.binder).length :=
    Ix.Kernel.Verify.openPisAtFvars_length _ hopZ
  obtain ⟨hwsZ, hwsR2⟩ := openPisAtFvars_WScoped _ _ _ hopZ hwsYD
  obtain ⟨hbR2, hbZ⟩ := Ix.Kernel.Verify.openPisAtFvars_bounded _ hopZ hbY
  have hzsh : ∀ (k : Nat) (z : (Expr md)), zs[k]? = some z → ∃ ty, z = Expr.fvar (D + k) ty :=
    fun k z hz => openPisAtFvars_index _ _ _ hopZ k z hz
  have hzws : ∀ (k : Nat) (z : (Expr md)), zs[k]? = some z →
      Expr.WScoped (D + k) (Expr.fvarTypeD z) :=
    fun k z hz => openPisAtFvars_typeWScoped _ hopZ hwsYD k z hz
  -- the same telescope, opened at the `ih` binder's own slot past a padding
  have hopZ' := openPisAtFvars_shiftFromN (p := D) (Nat.le_refl D) hopZ l
  rw [Expr.shiftFromN_eq_self_of_fvarsBelow l hwsYD.fvarsBelow] at hopZ'
  obtain ⟨G2', ⟨tb, hinfB'⟩, hwsB', hbB', hleafB'⟩ := (G.pad l).extend_rules hopZ' htY
    (hwsYD.mono (by omega)) hbY (fun l' hl' => List.mem_append_left _ (hleafY l' hl'))
  have hfrl : ((fvs1.take R.g.pre.length ++ xs'.take (genCtorAt R.g R.rd c j).nF) ++
      (List.range l).map fun k => Expr.fvar (D + k) (.sort .zero)).length = D + l := by
    rw [List.length_append, G.frLen, List.length_map, List.length_range]
  -- the telescope's domains read at the rule frame
  have hzrd : ∀ (k : Nat) (z : (Expr md)), zs[k]? = some z →
      ∃ a, denoteMeta mpC.base2.acval envC ψ (D + k) (Expr.fvarTypeD z) = some a := by
    intro k z hz
    obtain ⟨ty, rfl⟩ := hzsh k z hz
    have hwk : Expr.WScoped (D + k) ty := by simpa [Expr.fvarTypeD] using hzws k _ hz
    have h1 := G2'.rd (D + l + k) (Expr.fvar (D + k + l) (Expr.shiftFromN D l ty)) (by
      rw [List.getElem?_append_right (by rw [hfrl]; omega), hfrl,
        show D + l + k - (D + l) = k by omega, List.getElem?_map, hz, Option.map_some,
        shiftFromN_fvar_ge' (show D ≤ D + k by omega)])
    simp only [Expr.fvarTypeD] at h1
    have h3 := denoteMeta_shiftFromN (env := envC) (φ := ψ) mpC.base2.acval_closed (p := D) l
      (d := D + k) (by omega) hwk
    rw [show D + k + l = D + l + k by omega, h1] at h3
    obtain ⟨a, ha, -⟩ := Option.map_eq_some_iff.mp h3.symm
    exact ⟨a, by simpa [Expr.fvarTypeD] using ha⟩
  have hrdS : readOpenedDoms mpC.base2.acval envC ψ (D + l) (zs.map (Expr.shiftFromN D l))
      = liftDomsK l 0 (readOpenedDoms mpC.base2.acval envC ψ D zs) := by
    have := readOpenedDoms_shiftFromN (acval := mpC.base2.acval) (env := envC) (ψ := ψ)
      mpC.base2.acval_closed (D := D) (m := l) 0 zs (fun i z hz => by
        obtain ⟨ty, rfl⟩ := hzsh i z hz
        obtain ⟨a, ha⟩ := hzrd i _ hz
        exact ⟨ty, by rw [Nat.add_zero], by simpa [Expr.fvarTypeD] using hzws i _ hz,
          a, by simpa [Expr.fvarTypeD] using ha⟩)
    rw [Nat.add_zero, Nat.add_zero] at this
    exact this
  have hrdZ : ∀ (k : Nat) (z : (Expr md)), zs[k]? = some z →
      denoteMeta mpC.base2.acval envC ψ (D + k) (Expr.fvarTypeD z)
        = some ((readOpenedDoms mpC.base2.acval envC ψ D zs).getD k default) := by
    intro k z hz
    obtain ⟨a, ha⟩ := hzrd k z hz
    have hk : k < zs.length := (List.getElem?_eq_some_iff.mp hz).1
    have hzE : zs[k] = z := (List.getElem?_eq_some_iff.mp hz).2
    have := readOpenedDoms_getElem (acval := mpC.base2.acval) (env := envC) (ψ := ψ) D zs k hk
    rw [hzE, ha] at this
    rw [ha, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk), this]
    rfl
  rw [hrdS] at G2'
  have G2 := GradedFrame.ungap G hzl (by rw [readOpenedDoms_length_eq, hzl]) hzsh hwsZ hbZ hrdZ
    G2'
  have hzl' : zs.length = xs.length := by rw [hzl, List.length_map]
  have hrdE : readOpenedDoms mpC.base2.acval envC ψ D zs
      = readOpenedDoms mpC.base2.acval envC ψ D xs :=
    readOpenedDoms_congr_erasedEq D zs xs hzl' fun k z x hz hx => by
      have := hdz k z x.fvarTypeD hz (by rw [List.getElem?_map, hx]; rfl)
      exact this
  -- the conclusion's arguments and the conclusion, graded
  have hq2l : ((readOpenedDoms mpC.base2.acval envC ψ D xs).map fun b => (bit, b)).length
      = (xs.map R.g.binder).length := by simp
  have hmap : ((readOpenedDoms mpC.base2.acval envC ψ D xs).map fun b => (bit, b)).map (·.2)
      = readOpenedDoms mpC.base2.acval envC ψ D zs := by
    rw [hrdE, List.map_map]; exact List.map_id _
  rw [hq2l, hmap]
  have hrest2' := hrest2
  obtain ⟨f2, as2, hr2E, hf2E, has2l⟩ := erasedEq_mkAppN_inv _ hrest2'
  -- the conclusion's type is a sort
  have hsortB : ∃ bt u, Rules.Infer envC .full (D + l + (xs.map R.g.binder).length)
      (Expr.shiftFromN D l rest2) bt ∧
      Rules.Red envC (D + l + (xs.map R.g.binder).length) bt (.sort u) := by
    rcases Nat.eq_zero_or_pos (xs.map R.g.binder).length with h0 | hpos
    · rw [h0] at hopZ' ⊢
      simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hopZ'
      rw [← hopZ'.2]
      exact ⟨tY, uY, htY, hsY⟩
    · obtain ⟨k, hk⟩ : ∃ k, (xs.map R.g.binder).length = k + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
      rw [hk] at hopZ' ⊢
      exact Rules.Infer.openPis_body k hopZ' htY
  have hstD' : R.g.nP + st < D := hstD
  rw [Ix.Kernel.ClassGen.motVar_eq hst] at hf2E
  obtain ⟨T2, hf2⟩ : ∃ T2, f2 = .fvar (R.g.nP + st) T2 := by
    match f2, hf2E with
    | .fvar i T2, hf => exact ⟨T2, by rw [show i = R.g.nP + st from hf]⟩
  subst hf2
  have hshR2 : Expr.shiftFromN D l (Expr.mkAppN (.fvar (R.g.nP + st) T2) as2)
      = Expr.mkAppN (.fvar (R.g.nP + st) T2) (as2.map (Expr.shiftFromN D l)) := by
    rw [shiftFromN_mkAppN, shiftFromN_fvar_lt' hstD']
  rw [hr2E, hshR2] at hsortB hinfB' hwsB' hbB' hleafB'
  rw [hr2E] at hrest2 hwsR2
  obtain ⟨-, hargE⟩ := Ix.Kernel.erasedEq_mkAppN_args _ has2l hrest2
  -- the motive is applied to its whole telescope
  obtain ⟨bt, u, hbt, hwbt⟩ := hsortB
  have hmemT2 := hleafB' _ (fvarLeaves_mkAppN_head (as2.map (Expr.shiftFromN D l))
    (i := R.g.nP + st) (T := T2) (by simp [Expr.fvarLeaves]))
  obtain ⟨pos2, hpos2⟩ := List.getElem?_of_mem hmemT2
  obtain ⟨ty2, hty2⟩ := G2'.shape pos2 _ hpos2
  obtain ⟨rfl, rfl⟩ : R.g.nP + st = pos2 ∧ T2 = ty2 := by injection hty2 with a b; exact ⟨a, b⟩
  have hfv1 : fvs1[R.g.nP + st]? = some (.fvar (R.g.nP + st) T2) := by
    have hl1 : (fvs1.take R.g.pre.length).length = R.g.pre.length := by
      simp [hlenF]; omega
    rw [List.getElem?_append_left (by rw [hfrl]; omega),
      List.getElem?_append_left (by rw [G.frLen]; omega),
      List.getElem?_append_left (by rw [hl1]; omega), List.getElem?_take,
      if_pos (by omega)] at hpos2
    exact hpos2
  obtain ⟨hcount, key, hkey⟩ := motiveSlot_count hst
  obtain ⟨Tm, hTm, hpreT⟩ := Ix.Kernel.ClassGen.prefixBinders_motive hg hkey
  rw [hcount] at hTm
  have hT2E := hpreE _ _ Tm (by omega) hfv1 (by rw [hpreT]; rfl)
  have hEnds := EndsInSort.of_erasedEq _ hT2E (ClassGen.motiveTy_endsInSort hTm)
  have hlenA := infer_mkAppN_endsInSort_len_rules (as2.map (Expr.shiftFromN D l))
    (fun tf htf => Rules.Infer.fvar_inv htf) hEnds hbt hwbt
  have hidxl : idx.length = (R.g.cls.getD t default).nIdx := by
    rw [List.length_map, has2l] at hlenA; simpa using hlenA
  have harg : ∀ (m : Nat) (e : (Expr md)), (idx ++ [Expr.mkAppN f xs])[m]? = some e →
      ∃ w, denoteMeta mpC.base2.acval envC ψ (D + (xs.map R.g.binder).length) e = some w ∧
        ∀ (σ : Nat → V) (ys : List V),
          SpineFit σ (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
            ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j
            ++ readOpenedDoms mpC.base2.acval envC ψ D zs) ys →
          WellDenotedV V (consList ys σ) w := by
    intro m e he
    obtain ⟨a, ha⟩ : ∃ a, as2[m]? = some a :=
      ⟨_, List.getElem?_eq_getElem (by rw [has2l]; exact (List.getElem?_eq_some_iff.mp he).1)⟩
    have hEa := hargE m e a he ha
    have haA : a ∈ (Expr.mkAppN (.fvar (R.g.nP + st) T2) as2).getAppArgs := by
      rw [Expr.getAppArgs_mkAppN]; exact List.mem_append_right _ (List.mem_of_getElem? ha)
    have haM : Expr.shiftFromN D l a ∈ as2.map (Expr.shiftFromN D l) :=
      List.mem_map_of_mem (List.mem_of_getElem? ha)
    have haS : Expr.shiftFromN D l a
        ∈ (Expr.mkAppN (.fvar (R.g.nP + st) T2) (as2.map (Expr.shiftFromN D l))).getAppArgs := by
      rw [Expr.getAppArgs_mkAppN]; exact List.mem_append_right _ haM
    obtain ⟨ta, hta⟩ := Rules.Infer.mkAppN_args _ hinfB' _ haM
    obtain ⟨w, hw, hgw⟩ := GradedFrame.graded_ungap_rules
      (by rw [readOpenedDoms_length_eq, hzl]) G2' rfl hta
      (wscoped_of_getAppArgs hwsB' _ haS) (looseBVarsBounded_getAppArgs hbB' _ haS)
      (fun l' hl' => hleafB' l' (fvarLeaves_getAppArgs haS l' hl'))
      (wscoped_of_getAppArgs hwsR2 _ haA)
    exact ⟨w, by rw [denoteMeta_erasedEq hEa] at hw; exact hw, hgw⟩
  have hsome : ∀ e ∈ idx ++ [Expr.mkAppN f xs],
      ∃ v, denoteMeta mpC.base2.acval envC ψ (D + (xs.map R.g.binder).length) e = some v := by
    intro e he
    obtain ⟨m, hm⟩ := List.getElem?_of_mem he
    obtain ⟨w, hw, -⟩ := harg m e hm
    exact ⟨w, hw⟩
  have hbl : (xs.map R.g.binder).length = xs.length := List.length_map _
  refine ⟨t, st, _, rfl, hst, by omega, by simp [hidxl], genRecIdx_cls hcvl hrn, G2,
    fun e he σ ys hys => ?_,
    fun σ ys hys => ?_⟩
  · rw [hbl] at harg
    have he' : e ∈ (idx ++ [Expr.mkAppN f xs]).map fun e =>
        (denoteMeta mpC.base2.acval envC ψ (D + xs.length) e).getD default := by
      rw [List.map_append]; simpa using he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he'
    obtain ⟨m, hm⟩ := List.getElem?_of_mem he0
    obtain ⟨w, hw, hgw⟩ := harg m e0 hm
    rw [hw]
    exact hgw σ ys hys
  · -- the conclusion itself
    obtain ⟨w, hw, hgw⟩ := GradedFrame.graded_ungap_rules
      (by rw [readOpenedDoms_length_eq, hzl]) G2' hshR2 hinfB' hwsB' hbB' hleafB' hwsR2
    rw [denoteMeta_erasedEq hrest2, Ix.Kernel.ClassGen.motVar_eq hst,
      denoteMeta_mkAppN (denoteMetaSpine_of_some _ hsome) (denoteMeta_fvar _ _ _ _)] at hw
    obtain rfl := Option.some.inj hw
    have := hgw σ ys hys
    rw [hbl, List.map_append] at this
    simpa using this

/-- `genIhFrame_ops` at the verified runs. -/
theorem genIhFrame (hμ : μ.verifiedChecks = true)
    (R : GenRecRun (Ix.Kernel.fueledOps μ F) (mkFEnv env₁) env₁ (mkFEnv envC) pp.toBlockShape nestedBit pos cvTas
      block ctorsAs out) (hg : ClassGenScoped R.g) {memR : Nat → Prop}
    (h : Ix.Kernel.RecStageG (Ix.Kernel.fueledOps μ F) envC pp cvTas ctorsAs (tgtRs out) memR) (mpC : EnvModelM V μ envC)
    (hfind : ∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
      (tgtRs out)[j]? = some r → ∀ (i : Nat) (cA : (ConstantVal md) × Nat), r.2.2.2[i]? = some cA →
        envC.find? cA.1.name = some (.ctorInfo cA.1 (Ix.Kernel.tgtMajorsOf out j).nPc cA.2))
    (ψ : LevelParam → Nat) {c j : Nat} (hc : c < (tgtRs out).length)
    (hj : j < blockRecNCt (tgtRs out) c) {bit l : Nat} {q : IhDatum}
    (hql : (genIhdAV mpC.base2.acval envC R.g R.rd bit ψ c j)[l]? = some q) :
    ∃ (t st : Nat) (fr : List (Expr md)),
      q.1 = genRecIdx R.rd t ∧ Ix.Kernel.ClassRead.motiveSlot ⟨R.g.slots, []⟩ t = some st ∧
      R.g.nP + st < R.g.pre.length ∧ q.2.2.1.length = (R.g.cls.getD t default).nIdx ∧
      genClsOf R.rd q.1 = t ∧
      GradedFrame mpC ψ (R.g.pre.length + (genCtorAt R.g R.rd c j).nF + q.2.1.length) fr
        (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
          ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j ++ q.2.1.map (·.2)) ∧
      (∀ e ∈ q.2.2.1 ++ [q.2.2.2], ∀ (σ : Nat → V) (ys : List V),
        SpineFit σ (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
          ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j ++ q.2.1.map (·.2)) ys →
        WellDenotedV V (consList ys σ) e) ∧
      (∀ (σ : Nat → V) (ys : List V),
        SpineFit σ (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
          ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j ++ q.2.1.map (·.2)) ys →
        WellDenotedV V (consList ys σ)
          (AnnotTerm.mkAppN (.bvar (R.g.pre.length + (genCtorAt R.g R.rd c j).nF + q.2.1.length
              - 1 - (R.g.nP + st)))
            (q.2.2.1 ++ [q.2.2.2]))) := by
  obtain rfl := Ix.Kernel.CheckMode.eq_verified hμ
  exact genIhFrame_ops (O := runOps F) R hg h mpC hfind ψ hc hj hql

set_option maxHeartbeats 4000000 in
/-- **A generated `ih` datum's pieces are valid** at a spine fitting the
rule frame: its telescope, and its arguments along the telescope's
fitting spines (`genIhFrame`). -/
theorem genIhValid_ops {O : RulesOps md}
    (R : GenRecRun O.ops (mkFEnv env₁) env₁ (mkFEnv envC) pp.toBlockShape nestedBit pos cvTas
      block ctorsAs out) (hg : ClassGenScoped R.g) {memR : Nat → Prop}
    (h : Ix.Kernel.RecStageG O.ops envC pp cvTas ctorsAs (tgtRs out) memR) (mpC : EnvModelM V μ envC)
    (hfind : ∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
      (tgtRs out)[j]? = some r → ∀ (i : Nat) (cA : (ConstantVal md) × Nat), r.2.2.2[i]? = some cA →
        envC.find? cA.1.name = some (.ctorInfo cA.1 (Ix.Kernel.tgtMajorsOf out j).nPc cA.2))
    (ψ : LevelParam → Nat) (ρ : Nat → V) {bit c j : Nat} (hc : c < (tgtRs out).length)
    (hj : j < blockRecNCt (tgtRs out) c) {ys : List V}
    (hys : SpineFit ρ (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
      ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j) ys)
    {q : IhDatum} (hq : q ∈ genIhdAV mpC.base2.acval envC R.g R.rd bit ψ c j) :
    FieldsValid (consList ys ρ) (q.2.1.map (·.2)) ∧
      ∀ bs : List V, SpineFit (consList ys ρ) (q.2.1.map (·.2)) bs →
        ∀ e ∈ q.2.2.1 ++ [q.2.2.2], AnnotValid V (consList bs (consList ys ρ)) e := by
  obtain ⟨l, hl⟩ := List.getElem?_of_mem hq
  obtain ⟨t, st, fr, -, -, -, -, -, G2, hA, -⟩ := genIhFrame_ops R hg h mpC hfind ψ hc hj hl
  have hyl : ys.length = (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
      ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j).length := hys.length_eq
  refine ⟨fieldsValid_of_graded fun m hm zs hzs => ?_, fun bs hbs e he => ?_⟩
  · have hlen2 := G2.len
    simp only [List.length_append, List.length_map] at hlen2 hm hyl
    have hfit : SpineFit ρ ((blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
        ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j
        ++ q.2.1.map (·.2)).take (ys.length + m)) (ys ++ zs) := by
      rw [show ys.length = (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
          ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j).length by simp [hyl],
        List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
      exact SpineFit.append hys hzs
    have := (G2.ok (ys.length + m) (by omega) ρ (ys ++ zs) hfit).2
    rw [list_getD_append_right (by simp [hyl]), show ys.length + m
        - (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
          ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j).length = m by
        simp [hyl], consList_append] at this
    exact this
  · have := hA e he ρ (ys ++ bs) (SpineFit.append hys hbs)
    rw [consList_append] at this
    exact this.2

/-- `genIhValid_ops` at the verified runs. -/
theorem genIhValid (hμ : μ.verifiedChecks = true)
    (R : GenRecRun (Ix.Kernel.fueledOps μ F) (mkFEnv env₁) env₁ (mkFEnv envC) pp.toBlockShape nestedBit pos cvTas
      block ctorsAs out) (hg : ClassGenScoped R.g) {memR : Nat → Prop}
    (h : Ix.Kernel.RecStageG (Ix.Kernel.fueledOps μ F) envC pp cvTas ctorsAs (tgtRs out) memR) (mpC : EnvModelM V μ envC)
    (hfind : ∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
      (tgtRs out)[j]? = some r → ∀ (i : Nat) (cA : (ConstantVal md) × Nat), r.2.2.2[i]? = some cA →
        envC.find? cA.1.name = some (.ctorInfo cA.1 (Ix.Kernel.tgtMajorsOf out j).nPc cA.2))
    (ψ : LevelParam → Nat) (ρ : Nat → V) {bit c j : Nat} (hc : c < (tgtRs out).length)
    (hj : j < blockRecNCt (tgtRs out) c) {ys : List V}
    (hys : SpineFit ρ (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
      ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j) ys)
    {q : IhDatum} (hq : q ∈ genIhdAV mpC.base2.acval envC R.g R.rd bit ψ c j) :
    FieldsValid (consList ys ρ) (q.2.1.map (·.2)) ∧
      ∀ bs : List V, SpineFit (consList ys ρ) (q.2.1.map (·.2)) bs →
        ∀ e ∈ q.2.2.1 ++ [q.2.2.2], AnnotValid V (consList bs (consList ys ρ)) e := by
  obtain rfl := Ix.Kernel.CheckMode.eq_verified hμ
  exact genIhValid_ops (O := runOps F) R hg h mpC hfind ψ ρ hc hj hys hq

/-- **The stored rule's `ih` pieces are valid** (`GenIhPiecesValid`, the
`hihV` premise): the `ih` data are the generated ones (`genIhdAV_eq_R`),
`genIhValid_ops`. -/
theorem genIhPiecesValid_run_ops {O : RulesOps md}
    (R : GenRecRun O.ops (mkFEnv env₁) env₁ (mkFEnv envC) pp.toBlockShape nestedBit pos cvTas
      block ctorsAs out) (hg : ClassGenScoped R.g) {memR : Nat → Prop}
    (h : Ix.Kernel.RecStageG O.ops envC pp cvTas ctorsAs (tgtRs out) memR) (mpC : EnvModelM V μ envC)
    (hfind : ∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
      (tgtRs out)[j]? = some r → ∀ (i : Nat) (cA : (ConstantVal md) × Nat), r.2.2.2[i]? = some cA →
        envC.find? cA.1.name = some (.ctorInfo cA.1 (Ix.Kernel.tgtMajorsOf out j).nPc cA.2)) :
    GenIhPiecesValid (V := V) (envC := envC) mpC.base2.acval out R.g R.rd
      (fun ψ => blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ)
      (fun ψ => tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ) := by
  intro ψ ρ c j r cA rhs hr hcA hrhs ys hys q hq
  have hc : c < (tgtRs out).length := (List.getElem?_eq_some_iff.mp hr).1
  have hj : j < blockRecNCt (tgtRs out) c :=
    Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hcA).1 (blockRecNCt_ge hr)
  rw [← genIhdAV_eq_R R hg hr hcA hrhs] at hq
  exact genIhValid_ops R hg h mpC hfind ψ ρ hc hj hys hq

/-- `genIhPiecesValid_run_ops` at the verified runs. -/
theorem genIhPiecesValid_run (hμ : μ.verifiedChecks = true)
    (R : GenRecRun (Ix.Kernel.fueledOps μ F) (mkFEnv env₁) env₁ (mkFEnv envC) pp.toBlockShape nestedBit pos cvTas
      block ctorsAs out) (hg : ClassGenScoped R.g) {memR : Nat → Prop}
    (h : Ix.Kernel.RecStageG (Ix.Kernel.fueledOps μ F) envC pp cvTas ctorsAs (tgtRs out) memR) (mpC : EnvModelM V μ envC)
    (hfind : ∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
      (tgtRs out)[j]? = some r → ∀ (i : Nat) (cA : (ConstantVal md) × Nat), r.2.2.2[i]? = some cA →
        envC.find? cA.1.name = some (.ctorInfo cA.1 (Ix.Kernel.tgtMajorsOf out j).nPc cA.2)) :
    GenIhPiecesValid (V := V) (envC := envC) mpC.base2.acval out R.g R.rd
      (fun ψ => blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ)
      (fun ψ => tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ) := by
  obtain rfl := Ix.Kernel.CheckMode.eq_verified hμ
  exact genIhPiecesValid_run_ops (O := runOps F) R hg h mpC hfind

omit [SetTheory V] in
/-- The level footprint does not see the variables' annotations. -/
theorem lpDefF_of_erasedEq {ps : List LevelParam} :
    ∀ (a : (Expr md)) {b : (Expr md)}, Expr.ErasedEq a b → lpDefF ps b = true → lpDefF ps a = true := by
  intro a
  induction a with
  | bvar i => intro b _ _; rfl
  | fvar i ty => intro b _ _; rfl
  | sort u =>
    intro b h hb
    match b, h with
    | .sort v, h => subst h; exact hb
  | const n us =>
    intro b h hb
    match b, h with
    | .const n' us', h => obtain ⟨-, rfl⟩ := h; exact hb
  | app f a ihf iha =>
    intro b h hb
    match b, h with
    | .app g c, h =>
      simp only [lpDefF, Bool.and_eq_true] at hb ⊢
      exact ⟨ihf h.1 hb.1, iha h.2 hb.2⟩
  | lam t bd m iht ihb =>
    intro b h hb
    match b, h with
    | .lam t' bd' m', h =>
      obtain ⟨rfl, h1, h2⟩ := h
      simp only [lpDefF, Bool.and_eq_true] at hb ⊢
      exact ⟨⟨iht h1 hb.1.1, ihb h2 hb.1.2⟩, hb.2⟩
  | forallE t bd m iht ihb =>
    intro b h hb
    match b, h with
    | .forallE t' bd' m', h =>
      obtain ⟨rfl, h1, h2⟩ := h
      simp only [lpDefF, Bool.and_eq_true] at hb ⊢
      exact ⟨⟨iht h1 hb.1.1, ihb h2 hb.1.2⟩, hb.2⟩
  | letE t v bd _ iht ihv ihb =>
    intro b h hb
    match b, h with
    | .letE t' v' bd' _, h =>
      simp only [lpDefF, Bool.and_eq_true] at hb ⊢
      exact ⟨⟨iht h.1 hb.1.1, ihv h.2.1 hb.1.2⟩, ihb h.2.2 hb.2⟩
  | lit l => intro b _ _; rfl
  | proj s i e ih =>
    intro b h hb
    match b, h with
    | .proj s' i' e', h =>
      simp only [lpDefF] at hb ⊢
      exact ih h.2.2 hb

set_option maxHeartbeats 8000000 in
/-- **The rule frame's field domains, index expressions and fired spine
name only the recursor's level parameters** (the `hrowP` premise): they are
erasure-equal to pieces of the stored recursor type, which is checked to
name only its own level parameters. -/
theorem genRowParams_ops {O : RulesOps md}
    (R : GenRecRun O.ops (mkFEnv env₁) env₁ (mkFEnv envC) pp.toBlockShape nestedBit pos cvTas
      block ctorsAs out) (hg : ClassGenScoped R.g) {memR : Nat → Prop}
    (h : Ix.Kernel.RecStageG O.ops envC pp cvTas ctorsAs (tgtRs out) memR) (mpC : EnvModelM V μ envC)
    (hfind : ∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
      (tgtRs out)[j]? = some r → ∀ (i : Nat) (cA : (ConstantVal md) × Nat), r.2.2.2[i]? = some cA →
        envC.find? cA.1.name = some (.ctorInfo cA.1 (Ix.Kernel.tgtMajorsOf out j).nPc cA.2)) :
    ∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
      (tgtRs out)[j]? = some r → ∀ (i : Nat) (cA : (ConstantVal md) × Nat) (rhs : (Expr md)),
      r.2.2.2[i]? = some cA → r.2.1[i]? = some rhs → ∀ (ψ₁ ψ₂ : LevelParam → Nat),
      (∀ q ∈ r.1.levelParams, ψ₁ q = ψ₂ q) →
        tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ₁ j i
            = tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ₂ j i ∧
          tgtEsAV pp.toBlockShape out mpC.base2.acval envC ψ₁ j i
            = tgtEsAV pp.toBlockShape out mpC.base2.acval envC ψ₂ j i ∧
          tgtMkAV pp.toBlockShape out mpC.base2.acval envC ψ₁ j i
            = tgtMkAV pp.toBlockShape out mpC.base2.acval envC ψ₂ j i := by
  intro c r hr j cA rhs hcA _ ψ₁ ψ₂ hq
  have hc : c < (tgtRs out).length := (List.getElem?_eq_some_iff.mp hr).1
  have hj : j < blockRecNCt (tgtRs out) c :=
    Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hcA).1 (blockRecNCt_ge hr)
  obtain ⟨cls, s, x, res, ws, ihs, fvs1, o1, xs', rest, hgc, hgx, hms, hxmem, hMaj, hrP, hmp,
    hopR, hCB, hnF, hcv, hwsR, hihl, hih, -, hop1, hle, hlenF, hshF, hwbF, hPd, hxl', hshX,
    hwbX, hdF, -, hrest, hbbS, hinfX, -, hwsRest, hbRest, hleafs, ⟨y, hy, hopY⟩, -, -⟩ :=
    genMinorOpen_ops R hg h mpC hfind ψ₁ hc hj
  have hrE : (tgtRs out)[c]'hc = r := Option.some.inj ((List.getElem?_eq_getElem hc).symm.trans hr)
  -- the stored type's footprint
  obtain ⟨_, _, -, ⟨TE⟩⟩ := Ix.Kernel.recStageG_tyGen h hr
  have hlpT : lpDefF r.1.levelParams r.1.type = true :=
    lpDefF_of_allLevelParamsDefined _ TE.hcv.lpsDef
  rw [hrE] at hop1
  obtain ⟨hlpF, -⟩ := lpDefF_openPisAtFvars _ _ _ hop1 hlpT
  obtain ⟨hlpX, hlpR⟩ := lpDefF_openPisAtFvars _ _ _ hopY (hlpF y (List.mem_of_getElem? hy))
  have hfl : (tgtFieldFvs pp.toBlockShape out c j).length = x.nF :=
    Ix.Kernel.Verify.openPisAtFvars_length _ hopR
  -- the fields
  have hlpFld : ∀ z ∈ tgtFieldFvs pp.toBlockShape out c j, lpDefF r.1.levelParams z.fvarTypeD = true := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    obtain ⟨y', hy'⟩ : ∃ y', xs'[k]? = some y' :=
      ⟨_, List.getElem?_eq_getElem (by rw [hxl']; rw [hfl] at hk; omega)⟩
    have hE := hdF k y' (by rw [hfl] at hk; exact hk) hy'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hE
    exact lpDefF_of_erasedEq _ (Expr.ErasedEq.symm hE) (hlpX y' (List.mem_of_getElem? hy'))
  -- the conclusion's arguments
  obtain ⟨f', as', hrE', -, hasl⟩ := erasedEq_mkAppN_inv _ hrest
  rw [hrE'] at hrest hlpR
  obtain ⟨-, hargE⟩ := Ix.Kernel.erasedEq_mkAppN_args _ hasl hrest
  have hlpA := (lpDefF_mkAppN_args as' hlpR).2
  have hlpArg : ∀ (m : Nat) (e : (Expr md)), (res.getAppArgs.drop (R.g.cls.getD cls default).nPc ++
      [Expr.mkAppN (.const x.cv.name (R.g.cls.getD cls default).lvls)
        ((R.g.cls.getD cls default).ds ++ tgtFieldFvs pp.toBlockShape out c j)])[m]? = some e →
      lpDefF r.1.levelParams e = true := by
    intro m e he
    obtain ⟨a, ha⟩ : ∃ a, as'[m]? = some a :=
      ⟨_, List.getElem?_eq_getElem (by rw [hasl]; exact (List.getElem?_eq_some_iff.mp he).1)⟩
    exact lpDefF_of_erasedEq _ (Expr.ErasedEq.symm (hargE m e a he ha))
      (hlpA a (List.mem_of_getElem? ha))
  have hnpc : (tgtMajor out c).nPc = (R.g.cls.getD cls default).nPc := by rw [hMaj]
  refine ⟨?_, ?_, ?_⟩
  · rw [tgtFdomsAV, tgtFdomsAV]
    exact readOpenedDoms_params mpC.base2 hq _ _ hlpFld
  · rw [tgtEsAV, tgtEsAV, hCB, hnpc]
    refine List.map_congr_left fun e he => ?_
    obtain ⟨m, hm⟩ := List.getElem?_of_mem he
    rw [denoteMeta_params_extF mpC.base2 hq _ _ (hlpArg m e (by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hm).1]; exact hm))]
  · rw [tgtMkAV, tgtMkAV, show (tgtCtorOf out c j).1.name = x.cv.name by rw [hcv], hMaj]
    rw [denoteMeta_params_extF mpC.base2 hq _ _ (hlpArg _ _ (by
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl))]

/-- `genRowParams_ops` at the verified runs. -/
theorem genRowParams (hμ : μ.verifiedChecks = true)
    (R : GenRecRun (Ix.Kernel.fueledOps μ F) (mkFEnv env₁) env₁ (mkFEnv envC) pp.toBlockShape nestedBit pos cvTas
      block ctorsAs out) (hg : ClassGenScoped R.g) {memR : Nat → Prop}
    (h : Ix.Kernel.RecStageG (Ix.Kernel.fueledOps μ F) envC pp cvTas ctorsAs (tgtRs out) memR) (mpC : EnvModelM V μ envC)
    (hfind : ∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
      (tgtRs out)[j]? = some r → ∀ (i : Nat) (cA : (ConstantVal md) × Nat), r.2.2.2[i]? = some cA →
        envC.find? cA.1.name = some (.ctorInfo cA.1 (Ix.Kernel.tgtMajorsOf out j).nPc cA.2)) :
    ∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
      (tgtRs out)[j]? = some r → ∀ (i : Nat) (cA : (ConstantVal md) × Nat) (rhs : (Expr md)),
      r.2.2.2[i]? = some cA → r.2.1[i]? = some rhs → ∀ (ψ₁ ψ₂ : LevelParam → Nat),
      (∀ q ∈ r.1.levelParams, ψ₁ q = ψ₂ q) →
        tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ₁ j i
            = tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ₂ j i ∧
          tgtEsAV pp.toBlockShape out mpC.base2.acval envC ψ₁ j i
            = tgtEsAV pp.toBlockShape out mpC.base2.acval envC ψ₂ j i ∧
          tgtMkAV pp.toBlockShape out mpC.base2.acval envC ψ₁ j i
            = tgtMkAV pp.toBlockShape out mpC.base2.acval envC ψ₂ j i := by
  obtain rfl := Ix.Kernel.CheckMode.eq_verified hμ
  exact genRowParams_ops (O := runOps F) R hg h mpC hfind

end Open

end Ix.Kernel.Model
