module

public import IxCK.Kernel.Verify.Inductives.ClassGenAnnot
public import IxCK.Kernel.Inductives.GenRec
public import IxCK.Kernel.Rules.Inversion
public import IxCK.Kernel.Rules.Transport
public import IxCK.Kernel.Verify.InferProjSlots
public import IxCK.Kernel.Verify.Inductives.GenRecRun
import IxCK.Kernel.Verify.EnvWF
import IxCK.Kernel.Verify.Rules.Bridge
import IxCK.Kernel.Verify.BetaGate
import IxCK.Kernel.Verify.Extend.Inversions

public section

/-!
# A generated rule, typed opened at the recursor's prefix

`classRuleOk` (`Inductives/GenRec.lean`) does not infer a generated rule
closed: it opens the rule's first `rP` λs (the recursor's prefix) at
variables (`openLamsAtFvars`), infers the opened body at depth `rP`, and
validates the innermost prefix λ's datum (`classRuleDatumOk`).  The prefix
domains are the generated recursor type's first `rP` Π-domains (both close
the generator's `ClassGen.pre`), and that type's inference is a derivation
of every one of them.  This file puts the pieces back together:

* **the shared prefix** (`LamPiDoms`): a λ-telescope and a ∀-telescope
  with the same first `n` domains keep them through `abstract1` and
  `instantiate1`, and `closeLams`/`closeTelescope` over the same prefix
  have them (`LamPiDoms.close_append`);
* **the prefix data** (`LamsPw`), read off `stripLams`;
* **the closed derivation** (`infer_openLams`, at any number of opened
  λs whose domains are derived, `LamDomsOk`; `infer_closed_of_open` at the
  prefix, its domains the ∀-telescope's, `LamDomsOk.of_pi`): the domains'
  derivations, the opened body's and the datum give a derivation of the
  closed rule (`Rules.Infer.lam` at each prefix λ, `Rules.Infer.lamPW` at
  an innermost one whose body is no λ);
* **no projection at an empty slot** from a derivation
  (`Rules.Infer.noProjAt`, the twin of `inferTypeCore_noProjAt`);
* the rule-less recursors' environment extends the constructors'
  (`envExt_consBlockRecsBare`), so the type's derivation moves up to it;
* **at a rule's run** (`ClassRuleRun.infer_closed`), at any operations
  whose accepted inferences are derivations.
-/

namespace Ix.Kernel

variable {md : Mode}

open Expr

/-! ## The shared prefix -/

/-- The first `n` binders of a λ-telescope and a ∀-telescope have the same
domains (the binder data may differ). -/
@[expose] def LamPiDoms : Nat → (Expr md) → (Expr md) → Prop
  | 0, _, _ => True
  | n + 1, .lam A b _, .forallE A' b' _ => A = A' ∧ LamPiDoms n b b'
  | _ + 1, _, _ => False

theorem LamPiDoms.abstract1 {d : Nat} :
    ∀ (n : Nat) {e₁ e₂ : (Expr md)} (k : Nat), LamPiDoms n e₁ e₂ →
      LamPiDoms n (e₁.abstract1 d k) (e₂.abstract1 d k)
  | 0, _, _, _, _ => trivial
  | n + 1, .lam A b m, .forallE A' b' m', k, h => by
    obtain ⟨rfl, h⟩ := h
    exact ⟨rfl, LamPiDoms.abstract1 n (k + 1) h⟩

theorem LamPiDoms.instantiate1 {v : (Expr md)} :
    ∀ (n : Nat) {e₁ e₂ : (Expr md)} (k : Nat), LamPiDoms n e₁ e₂ →
      LamPiDoms n (e₁.instantiate1 v k) (e₂.instantiate1 v k)
  | 0, _, _, _, _ => trivial
  | n + 1, .lam A b m, .forallE A' b' m', k, h => by
    obtain ⟨rfl, h⟩ := h
    exact ⟨rfl, LamPiDoms.instantiate1 n (k + 1) h⟩

/-- A λ-telescope and a ∀-telescope over the same prefix have the same
first domains. -/
theorem LamPiDoms.close_append :
    ∀ (P : List ((Expr md) × BinderMeta)) (X₁ X₂ : List ((Expr md) × BinderMeta)) (i : Nat)
      (B₁ B₂ : (Expr md)),
      LamPiDoms P.length (closeLams (P ++ X₁) i B₁) (closeTelescope (P ++ X₂) i B₂)
  | [], _, _, _, _, _ => trivial
  | (dom, bm) :: P, X₁, X₂, i, B₁, B₂ => by
    simp only [List.cons_append, closeLams, closeTelescope, List.length_cons]
    exact ⟨rfl, LamPiDoms.abstract1 _ 0 (LamPiDoms.close_append P X₁ X₂ (i + 1) B₁ B₂)⟩

/-! ## The prefix data -/

/-- Each of the first `n` λs carries the datum `pw`. -/
@[expose] def LamsPw (pw : PropWhen) : Nat → (Expr md) → Prop
  | 0, _ => True
  | n + 1, .lam _ b m => m.pw = pw ∧ LamsPw pw n b
  | _ + 1, _ => False

theorem LamsPw.instantiate1 {v : (Expr md)} {pw : PropWhen} :
    ∀ (n : Nat) {e : (Expr md)} (k : Nat), LamsPw pw n e → LamsPw pw n (e.instantiate1 v k)
  | 0, _, _, _ => trivial
  | n + 1, .lam _ _ _, k, h => ⟨h.1, LamsPw.instantiate1 n (k + 1) h.2⟩

/-- The λs `stripLams` strips carry the data it returns. -/
theorem LamsPw.of_stripLams {pw : PropWhen} :
    ∀ (n k : Nat) {e : (Expr md)} {rbs : List ((Expr md) × BinderMeta)} {body : (Expr md)},
      e.stripLams n = some (rbs, body) → (∀ b ∈ rbs, b.2.pw = pw) → k ≤ n → LamsPw pw k e
  | _, 0, _, _, _, _, _, _ => trivial
  | 0, _ + 1, _, _, _, _, _, hk => absurd hk (by omega)
  | n + 1, k + 1, e, rbs, body, h, hpw, hk => by
    cases e with
    | lam A b m =>
      simp only [Expr.stripLams] at h
      cases hs : b.stripLams n with
      | none => rw [hs] at h; exact nomatch h
      | some o =>
        rw [hs] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hpw _ List.mem_cons_self,
          LamsPw.of_stripLams n k (e := b) (rbs := o.1) (body := o.2) hs
            (fun x hx => hpw x (List.mem_cons_of_mem _ hx)) (by omega)⟩
    | _ => simp [Expr.stripLams] at h

/-- Instantiating at a variable keeps a term's λ datum. -/
theorem lamPw_instantiate1_fvar {i : Nat} {A : (Expr md)} :
    ∀ (e : (Expr md)) (k : Nat), (e.instantiate1 (.fvar i A) k).lamPw = e.lamPw
  | .bvar j, k => by
    simp only [Expr.instantiate1]
    split
    · rfl
    · split <;> rfl
  | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .app _ _, _ | .lam _ _ _, _
  | .forallE _ _ _, _ | .letE _ _ _ _, _ | .lit _, _ | .proj _ _ _, _ => rfl

/-! ## The closed derivation -/

open Rules in
/-- **The innermost opened λ's datum**, as `classRuleDatumOk` validates it:
no λ opened, or the opened body `rest` is a λ carrying `pw`, or the sort
of the body's type `ty` (at depth `D`) has `pw`'s zero-ness. -/
@[expose] def RuleDatum (env : Env md) (pw : PropWhen) (D k : Nat) (rest ty : (Expr md)) : Prop :=
  k = 0 ∨ rest.lamPw = some pw ∨
    (rest.lamPw = none ∧ ∃ tt v, Infer env .io D ty tt ∧ Red env D tt (.sort v) ∧
      Level.zeronessOf v = pw)

open Rules in
/-- **A derivation at the full grade is one at the io grade**: every rule
of the full grade is one of the io grade, the λ's domain premises vacuous
there. -/
theorem _root_.Ix.Kernel.Rules.Infer.toIO {env : Env md} :
    ∀ {g : Grade} {d : Nat} {e t : (Expr md)}, Infer env g d e t → Infer env .io d e t
  | _, _, _, _, .sort => .sort
  | _, _, _, _, .fvar h => .fvar h
  | _, _, _, _, .const hf ht hus => .const hf ht hus
  | _, _, _, _, .natLit h => .natLit h
  | _, _, _, _, .strLit h => .strLit h
  | _, _, _, _, .forallE hs hu hbs hv hz => .forallE (Infer.toIO hs) hu (Infer.toIO hbs) hv hz
  | _, _, _, _, .lam (s := s) (u := u) _ _ hbt hc hio hred hz =>
    .lam (s := s) (u := u) (fun h => nomatch h) (fun h => nomatch h) (Infer.toIO hbt) hc hio
      hred hz
  | _, _, _, _, .lamPW (s := s) (u := u) _ _ hbt hn hts =>
    .lamPW (s := s) (u := u) (fun h => nomatch h) (fun h => nomatch h) (Infer.toIO hbt) hn hts
  | _, _, _, _, .app hf hr ha hd => .app (Infer.toIO hf) hr (Infer.toIO ha) hd
  | _, _, _, _, .appSkip hf hr hn => .appSkip hf hr hn
  | _, _, _, _, .proj h1 hr hfn hent hn hus hf => .proj (Infer.toIO h1) hr hfn hent hn hus hf

open Rules in
/-- **The opened λs' domains, derived**: the first `k` λs of `e`, opened at
the variables `d, d+1, …` (as `openLamsAtFvars` opens them), have domains
derived at their depths, each reducing to a sort. -/
@[expose] def LamDomsOk (env : Env md) : Nat → Nat → (Expr md) → Prop
  | 0, _, _ => True
  | k + 1, d, .lam A b _ =>
    (∃ s u, Infer env .full d A s ∧ Red env d s (.sort u)) ∧
      LamDomsOk env k (d + 1) (b.instantiate1 (.fvar d A))
  | _ + 1, _, _ => False

open Rules in
/-- The first `k` domains of a derived ∀-telescope, shared by a λ-telescope,
are derived. -/
theorem LamDomsOk.of_pi {env : Env md} :
    ∀ (k d : Nat) {eL eP tP : (Expr md)}, LamPiDoms k eL eP → Infer env .full d eP tP →
      LamDomsOk env k d eL
  | 0, _, _, _, _, _, _ => trivial
  | k + 1, d, .lam A bL m, .forallE A' bP m', _, hdoms, hP => by
    obtain ⟨rfl, hdoms⟩ := hdoms
    obtain ⟨s, u, bs, -, hs, hu, hbs, -, -, -⟩ := Infer.forallE_inv hP
    exact ⟨⟨s, u, hs, hu⟩, LamDomsOk.of_pi k (d + 1) (LamPiDoms.instantiate1 k 0 hdoms) hbs⟩

open Rules in
/-- **The opened derivation, closed**: at `k` leading λs of `eL` whose
domains are derived (`LamDomsOk`) and carry the datum `pw`, with the body
opened at the variables `d, d+1, …` derived at depth `d + k` and its datum
(`classRuleDatumOk`), `eL` is derived at depth `d` (at type `ty` itself
when `k = 0`). -/
theorem infer_openLams {env : Env md} {pw : PropWhen} {ty : (Expr md)} :
    ∀ (k d : Nat) {eL : (Expr md)} {fvs : List (Expr md)} {rest : (Expr md)},
      LamDomsOk env k d eL → LamsPw pw k eL →
      openLamsAtFvars k eL d = some (fvs, rest) →
      Infer env .full (d + k) rest ty →
      RuleDatum env pw (d + k) k rest ty →
      ∃ t, Infer env .full d eL t ∧ (k = 0 → t = ty)
  | 0, d, eL, _, rest, _, _, hop, hrest, _ => by
    simp only [openLamsAtFvars, Option.some.injEq, Prod.mk.injEq] at hop
    obtain ⟨-, rfl⟩ := hop
    exact ⟨ty, by simpa using hrest, fun _ => rfl⟩
  | k + 1, d, .lam A bL m, _, rest, hdom, hpw, hop, hrest, hdat => by
    obtain ⟨⟨s, u, hs, hu⟩, hdom⟩ := hdom
    obtain ⟨hm, hpw⟩ := hpw
    simp only [openLamsAtFvars] at hop
    split at hop
    · next fvs' rest' hop' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hop
      obtain ⟨-, rfl⟩ := hop
      have hdat' : RuleDatum env pw (d + 1 + k) k rest' ty := by
        rw [show d + 1 + k = d + (k + 1) by omega]
        rcases hdat with h0 | h1 | h2
        · exact absurd h0 (by omega)
        · exact .inr (.inl h1)
        · exact .inr (.inr h2)
      have hM : (∀ pwI, rest'.lamPw = some pwI → pwI = pw) ∧
          (rest'.lamPw = none → ∃ tt v, Infer env .io (d + (k + 1)) ty tt ∧
            Red env (d + (k + 1)) tt (.sort v) ∧ Level.zeronessOf v = pw) := by
        rcases hdat with h0 | h1 | h2
        · exact absurd h0 (by omega)
        · exact ⟨fun _ e => by rw [h1] at e; cases e; rfl, fun e => by rw [h1] at e; cases e⟩
        · exact ⟨fun _ e => (by rw [h2.1] at e; cases e), fun _ => h2.2⟩
      obtain ⟨t', ht', hk0⟩ := infer_openLams k (d + 1) hdom
        (LamsPw.instantiate1 k 0 hpw) hop' (by rwa [show d + 1 + k = d + (k + 1) by omega])
        hdat'
      -- the body's own datum: the next prefix λ's, or (innermost) the opened body's
      have hchain : ∀ pwI, bL.lamPw = some pwI → pwI = pw := by
        intro pwI hI
        cases k with
        | zero =>
          simp only [openLamsAtFvars, Option.some.injEq, Prod.mk.injEq] at hop'
          obtain ⟨-, rfl⟩ := hop'
          exact hM.1 pwI (by rw [lamPw_instantiate1_fvar, hI])
        | succ k' =>
          cases bL with
          | lam _ _ m'' =>
            simp only [Expr.lamPw, Option.some.injEq] at hI
            rw [← hI]; exact hpw.1
          | _ => exact hpw.elim
      have hleaf : bL.lamPw = none → ∃ tt v, Infer env .io (d + 1) t' tt ∧
          Red env (d + 1) tt (.sort v) ∧ Level.zeronessOf v = pw := by
        intro hN
        cases k with
        | zero =>
          simp only [openLamsAtFvars, Option.some.injEq, Prod.mk.injEq] at hop'
          obtain ⟨-, rfl⟩ := hop'
          rw [hk0 rfl]
          exact hM.2 (by rw [lamPw_instantiate1_fvar, hN])
        | succ k' =>
          cases bL with
          | lam _ _ _ => simp [Expr.lamPw] at hN
          | _ => exact hpw.elim
      cases hL : bL.lamPw with
      | some pwI =>
        exact ⟨_, Infer.lam (btt := t') (v := .zero) (fun _ => hs) (fun _ => hu) ht'
          (fun pwI' h => by rw [hL] at h; cases h; rw [hm, hchain pwI hL])
          (fun h => by rw [hL] at h; exact nomatch h) (fun h => by rw [hL] at h; exact nomatch h)
          (fun h => by rw [hL] at h; exact nomatch h), fun h => absurd h (by omega)⟩
      | none =>
        obtain ⟨tt, v, htt, hv, hz⟩ := hleaf hL
        exact ⟨_, Infer.lam (fun _ => hs) (fun _ => hu) ht'
          (fun pwI' h => by rw [hL] at h; exact nomatch h) (fun _ => htt) (fun _ => hv)
          (fun _ => by rw [hz, hm]), fun h => absurd h (by omega)⟩
    · exact nomatch hop

open Rules in
/-- **A generated rule typed opened is typed closed**: the rule `out` and a
∀-telescope `eP` derived at depth `0` share their first `rP` domains, the
rule's first `n ≥ rP` λs carry `pw` (`stripLams`), and the rule's body
opened at its first `rP` λs is derived at depth `rP` with its datum. -/
theorem infer_closed_of_open {env : Env md} {pw : PropWhen} {rP n : Nat}
    {out eP tP rest ty body : (Expr md)} {pfx : List (Expr md)}
    {rbs : List ((Expr md) × BinderMeta)}
    (hdoms : LamPiDoms rP out eP) (hP : Infer env .full 0 eP tP)
    (hstrip : out.stripLams n = some (rbs, body)) (hpw : ∀ b ∈ rbs, b.2.pw = pw) (hle : rP ≤ n)
    (hopen : openLamsAtFvars rP out 0 = some (pfx, rest))
    (hrest : Infer env .full rP rest ty)
    (hdat : RuleDatum env pw rP rP rest ty) :
    ∃ t, Infer env .full 0 out t := by
  obtain ⟨t, ht, -⟩ := infer_openLams rP 0 (LamDomsOk.of_pi rP 0 hdoms hP)
    (LamsPw.of_stripLams n rP hstrip hpw hle) hopen (by simpa using hrest) (by simpa using hdat)
  exact ⟨t, ht⟩

/-! ## No projection at an empty slot, from a derivation -/

open Rules in
/-- **A full-grade derivation names only occupied slots** (the twin of
`inferTypeCore_projSlotsOk`), given slot-correct fvar annotations. -/
theorem _root_.Ix.Kernel.Rules.Infer.projSlotsOk {env : Env md} :
    ∀ {g : Grade} {d : Nat} {e t : (Expr md)}, Infer env g d e t → g = .full →
      FvarTysOk env e → ProjSlotsOk env e
  | _, _, _, _, .sort, _, _ => by simp
  | _, _, _, _, .fvar _, _, hf => projSlotsOk_fvar.mpr (fvarTysOk_fvar.mp hf)
  | _, _, _, _, .const _ _ _, _, _ => by simp
  | _, _, _, _, .natLit _, _, _ => by simp
  | _, _, _, _, .strLit _, _, _ => by simp
  | _, _, _, _, .forallE (body := body) hs _ hbs _ _, hg, hf => by
    rw [fvarTysOk_forallE] at hf
    have hty := Infer.projSlotsOk hs hg hf.1
    have hb := Infer.projSlotsOk hbs hg
      (FvarTysOk.instantiate1 (fvarTysOk_fvar.mpr hty) body 0 hf.2)
    exact projSlotsOk_forallE.mpr ⟨hty, ProjSlotsOk.of_instantiate1 body 0 hb⟩
  | _, _, _, _, .lam (body := body) hs _ hbt _ _ _ _, hg, hf => by
    rw [fvarTysOk_lam] at hf
    have hty := Infer.projSlotsOk (hs hg) rfl hf.1
    have hb := Infer.projSlotsOk hbt hg
      (FvarTysOk.instantiate1 (fvarTysOk_fvar.mpr hty) body 0 hf.2)
    exact projSlotsOk_lam.mpr ⟨hty, ProjSlotsOk.of_instantiate1 body 0 hb⟩
  | _, _, _, _, .lamPW (body := body) hs _ hbt _ _, hg, hf => by
    rw [fvarTysOk_lam] at hf
    have hty := Infer.projSlotsOk (hs hg) rfl hf.1
    have hb := Infer.projSlotsOk hbt hg
      (FvarTysOk.instantiate1 (fvarTysOk_fvar.mpr hty) body 0 hf.2)
    exact projSlotsOk_lam.mpr ⟨hty, ProjSlotsOk.of_instantiate1 body 0 hb⟩
  | _, _, _, _, .app h1 _ h2 _, hg, hf => by
    rw [fvarTysOk_app] at hf
    exact projSlotsOk_app.mpr ⟨Infer.projSlotsOk h1 hg hf.1, Infer.projSlotsOk h2 hg hf.2⟩
  | _, _, _, _, .appSkip _ _ _, hg, _ => nomatch hg
  | _, _, _, _, .proj h1 _ _ hent _ _ _, hg, hf =>
    projSlotsOk_proj.mpr ⟨⟨_, hent⟩, Infer.projSlotsOk h1 hg (fvarTysOk_proj.mp hf)⟩

open Rules in
/-- **No `.proj` node at an empty slot**, for a closed subject with a
full-grade derivation. -/
theorem _root_.Ix.Kernel.Rules.Infer.noProjAt {env : Env md} {d : Nat} {e t : (Expr md)}
    (h : Infer env .full d e t) (hfv : e.hasFvar = false)
    {T : Key md} {i : Nat} (hslot : env.findProj? T i = none) : Expr.NoProjAt T i e :=
  ProjSlotsOk.noProjAt hslot e (Infer.projSlotsOk h rfl (FvarTysOk.of_not_hasFvar e hfv))

/-! ## The rule-less recursors' environment extends the constructors' -/

/-- A cons fresh at the base, not named as a projection table, extends any
extension of the base. -/
theorem envExt_cons_base {env X : Env md} {c : ConstantInfo md} (hX : EnvExt env X)
    (hfresh : env.find? c.name = none) (hsh : c.name.isProjFnShape = false) :
    EnvExt env ⟨c :: X.consts⟩ where
  find := fun {k} {c'} h => by
    have hne : c.name ≠ k := fun e => by
      rw [e, h] at hfresh
      exact nomatch hfresh
    rw [Env.find?_cons, if_neg hne]
    exact hX.find h
  tables := fun {T} {_} {_} h => by
    have hne : c.name ≠ projTableName T := fun e => by
      have hT : (projTableName T).isProjFnShape = true := rfl
      rw [e, hT] at hsh
      exact nomatch hsh
    rw [Env.find?_cons, if_neg hne]
    exact hX.tables h

/-- **The rule-less recursors' environment extends its base**, at fresh
names that are not projection-shaped. -/
theorem envExt_consBlockRecsBare {env : Env md} (p : (BlockShape md)) :
    ∀ (m : Nat) (cvRas : List ((ConstantVal md) × Nat)) {X : Env md}, EnvExt env X →
      (∀ c ∈ cvRas, env.find? c.1.name = none ∧ c.1.name.isProjFnShape = false) →
      EnvExt env (consBlockRecsBare p m cvRas X)
  | _, [], _, hX, _ => hX
  | m, (cvRa, nIdx) :: rest, X, hX, hf => by
    simp only [consBlockRecsBare]
    exact envExt_consBlockRecsBare p (m + 1) rest
      (envExt_cons_base (c := .recInfo cvRa (p.majorIdxAt m) (p.rulePrefixAt m) []) hX
        (hf _ List.mem_cons_self).1 (hf _ List.mem_cons_self).2)
      (fun x hx => hf x (List.mem_cons_of_mem _ hx))

/-! ## At a rule's run -/

open Rules in
/-- The generator's rule closes its prefix. -/
theorem classGenRule_prefix {g : (ClassGen md)} {recOf : Nat → Option (Key md)}
    {rlvls : List Level} {c : Nat} {x : (ClassCtor md)} {gen : (Expr md)}
    (h : classGenRule g recOf rlvls c x = some gen) :
    ∃ Z b, gen = closeLams (g.pre ++ Z) 0 b := by
  unfold classGenRule at h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def, Option.some.injEq] at h
  exact ⟨_, _, h.symm⟩

open Rules in
/-- **A generated rule's run gives its closed derivation**: at operations
whose accepted inferences are full-grade derivations (`hJ`) and whose
accepted sorts are reductions to a sort (`hS`), the rule sharing its first
`rP ≤ n` domains with a ∀-telescope `eP` derived at the rule-less
recursors' environment is derived there, closed. -/
theorem ClassRuleRun.infer_closed {ops : CheckerOps md (CheckM md)} {w : StructWalkers md}
    {feT feR : FEnv md} {cvR : (ConstantVal md)} {pw : PropWhen} {rP n : Nat}
    {gen out eP tP : (Expr md)}
    (hJ : ∀ env d e t, ops.inferType env d e = .ok t → Infer env .full d e t)
    (hS : ∀ env d t u, ops.ensureSort env d t = .ok u → Red env d t (.sort u))
    (Q : ClassRuleRun ops w feT feR cvR pw rP n gen out)
    (hdoms : LamPiDoms rP out eP) (hP : Infer feR.env .full 0 eP tP) (hle : rP ≤ n) :
    ∃ t, Infer feR.env .full 0 out t := by
  refine infer_closed_of_open hdoms hP Q.hstrip Q.hpw hle Q.hopen (hJ _ _ _ _ Q.htyR) ?_
  rcases Q.hdatum with h0 | h1 | ⟨hN, tt, v, htt, hv, hz⟩
  · exact .inl h0
  · exact .inr (.inl h1)
  · exact .inr (.inr ⟨hN, tt, v, (hJ _ _ _ _ htt).toIO, hS _ _ _ _ hv, hz⟩)

open Rules in
/-- The verified runs' accepted sorts are reductions to a sort. -/
theorem sort_of_fueled {μ : CheckMode} (hμ : μ.verifiedChecks = true) {F : Nat} {env : Env md}
    {d : Nat} {t : (Expr md)} {u : Level} (h : (fueledOps μ F).ensureSort env d t = .ok u) :
    Red env d t (.sort u) := by
  obtain rfl := CheckMode.eq_verified hμ
  rw [fueledOps_ensureSort] at h
  exact ensureSort_bridge (bridge env F).2.1 h

open Rules in
/-- The verified runs' accepted inferences are full-grade derivations. -/
theorem infer_of_fueled {μ : CheckMode} (hμ : μ.verifiedChecks = true) {F : Nat} {env : Env md}
    {d : Nat} {e t : (Expr md)} (h : (fueledOps μ F).inferType env d e = .ok t) :
    Infer env .full d e t := by
  obtain rfl := CheckMode.eq_verified hμ
  rw [fueledOps_inferType] at h
  exact inferTypeCore_bridge h

end Ix.Kernel
