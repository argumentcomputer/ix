module

public import IxCK.Kernel.Verify.Inductives.PosDeriv
public import IxCK.Kernel.Model.Inductives.NestPosOut
import IxCK.Kernel.Verify.Inductives.PosNodes
public import IxCK.Kernel.Verify.EnvWF
import IxCK.Kernel.Verify.Denote.IndFrame
import IxCK.Kernel.Verify.InferLeaves
public import IxCK.Kernel.Model.Inductives.OpsRules

public section

/-!
# The positivity derivation's SHAPE

Syntactic facts read off the derivation `PosD` by induction, never off
the run:

* `posD_field_out`: a derived field's output is bvar-closed, hole-free at
  an ordinary kind, and — at no frames — never `inProgress`;
* `fields_open`: a closed normal form opens onto its outputs;
* `memberCtorD_open`: a member constructor's normal form, opened, each
  domain erasure-equal to its field's output.
-/

namespace Ix.Kernel.Model

variable {md : Ix.Kernel.Mode}
open Ix.Kernel.Semantics (OpsJudged)

open Ix.Kernel (Env Expr Name NestCtx NestHole BinderMeta PosD PosJ NestFieldKind PosTree closeTelescope
  NestCtorNf openPisAtFvars)

/-- **A derived field's output**: bvar-closed (for a bvar-closed input),
hole-free at an ordinary kind, and — at no frames — never `inProgress`
(a frame's hole needs a frame). -/
theorem posD_field_out {env : (Env md)} (henv : Ix.Kernel.EnvWF env)
    {O : RulesOps md} {Rc : NestCtorNf md → Prop} {ctx : (NestCtx md)} :
    ∀ {J : (PosJ md)} {ts : List (PosTree md)}, PosD (Ix.Kernel.opsJ O.ops) env ctx Rc J ts → match J with
      | .field prog dep _ e k nf => e.looseBVarsBounded 0 = true → ctx.hiAt prog.length ≤ dep →
          nf.looseBVarsBounded 0 = true ∧
          (k = .ordinary → nf.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) ∧
          (prog = [] → k ≠ .inProgress)
      | _ => True := by
  intro J ts h
  have hwb : ∀ {dep : Nat} {e w : (Expr md)}, (Ix.Kernel.opsJ O.ops).whnf env dep e w →
      e.looseBVarsBounded 0 = true → w.looseBVarsBounded 0 = true :=
    fun hw hcl => O.judged.whnf_looseBVars henv hw hcl
  induction h with
  | @const prog dep kb e w hw hocc =>
    intro hcl _
    refine ⟨?_, fun _ => ?_, fun _ => nofun⟩
    · split
      · exact hwb hw hcl
      · exact hcl
    · split
      · exact hocc
      · rename_i h; simpa using h
  | @pi prog dep kb e a b bm k nb ts hw hocc ha hb ihb =>
    intro hcl hhi
    have hwcl := hwb hw hcl
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hwcl
    obtain ⟨h1, h2, h3⟩ := ihb (Ix.Kernel.looseBVarsBounded_instantiate1 (d := dep) (ty := a) b 0
      hwcl.2) (by omega)
    refine ⟨?_, fun ho => ?_, h3⟩
    · simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
      exact ⟨hwcl.1, Ix.Kernel.looseBVarsBounded_abstract1 nb 0 h1⟩
    · simp only [Expr.nestOcc, ha, Bool.false_or]
      rw [nestOcc_abstract1 (by omega) nb 0]
      exact h2 ho
  | @hole prog dep kb e w i ty hw =>
    intro hcl _
    refine ⟨hwb hw hcl, fun hk => ?_, fun _ hk => ?_⟩ <;> split at hk <;> exact nomatch hk
  | @frameHole prog dep kb e w i ty h hw hocc hfn hlo hhi' =>
    intro hcl _
    refine ⟨hwb hw hcl, (fun hk => nomatch hk), fun hp => ?_⟩
    subst hp
    simp only [List.length_nil] at hhi'
    omega
  | contNew hw => intro hcl _; exact ⟨hwb hw hcl, nofun, fun _ => nofun⟩
  | contHit hw => intro hcl _; exact ⟨hwb hw hcl, nofun, fun _ => nofun⟩
  | _ => trivial

/-- **A walked telescope's normal form, opened** (any frames, any base
depth): the closed normal form opens at the base; every opened domain is
erasure-equal to its field's output. -/
theorem fields_open {base nF : Nat} {res : (Expr md)} {nds : List ((Expr md) × BinderMeta)}
    (hrescl : res.looseBVarsBounded 0 = true) (hnl : nds.length = nF)
    (hndcl : ∀ p ∈ nds, p.1.looseBVarsBounded 0 = true) :
    ∃ (xs : List (Expr md)) (rest : (Expr md)),
      openPisAtFvars nF (closeTelescope nds base res) base = some (xs, rest) ∧
      ∀ (i : Nat) (x : (Expr md)), xs[i]? = some x → ∃ nd,
        nds[i]?.map (·.1) = some nd ∧ Expr.ErasedEq x.fvarTypeD nd := by
  obtain ⟨xs, rest, hop, -, hdoms⟩ := open_of_erasedEq_closeTelescope nds base res
    (closeTelescope nds base res) hndcl hrescl (Expr.ErasedEq.rfl _)
  rw [hnl] at hop
  have hxl : xs.length = nF := Ix.Kernel.Verify.openPisAtFvars_length nF hop
  refine ⟨xs, rest, hop, fun i x hx => ?_⟩
  have hi : i < nF := by rw [← hxl]; exact (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨p, hp⟩ : ∃ p, nds[i]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  exact ⟨p.1, by rw [hp]; rfl, hdoms i x p.1 hx (by rw [hp]; rfl)⟩

/-- **A member constructor's normal form, opened** (its derivation's
telescope): it opens at the block's depth; every opened domain is
erasure-equal to its field's output, hole-free at an ordinary kind, and no
kind is `inProgress`. -/
theorem memberCtorD_open {env : (Env md)} (henv : Ix.Kernel.EnvWF env)
    {O : RulesOps md} {ctx : (NestCtx md)} {Rc : NestCtorNf md → Prop}
    {nF : Nat} {crest tyN cur : (Expr md)} {ks : List NestFieldKind} {nds : List ((Expr md) × BinderMeta)}
    {ts : List (PosTree md)} (hcl : crest.looseBVarsBounded 0 = true)
    (htele : PosD (Ix.Kernel.opsJ O.ops) env ctx Rc (.tele [] (ctx.hiAt 0) nF 0 crest ks nds cur) ts)
    (htyN : tyN = closeTelescope nds (ctx.hiAt 0) cur) :
    ∃ (xs : List (Expr md)) (rest : (Expr md)),
      openPisAtFvars nF tyN (ctx.hiAt 0) = some (xs, rest) ∧ ks.length = nF ∧
      nds.length = nF ∧
      ∀ (i : Nat) (x : (Expr md)), xs[i]? = some x → ∃ k nd, ks[i]? = some k ∧
        nds[i]?.map (·.1) = some nd ∧ Expr.ErasedEq x.fvarTypeD nd ∧
        (k = .ordinary → nd.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false) ∧
        k ≠ .inProgress := by
  obtain ⟨hkl, hnl, xs₀, hop₀, hall⟩ := posD_tele_open htele
  rw [Nat.add_zero] at hop₀
  obtain ⟨hcurcl, hxcl⟩ := Ix.Kernel.Verify.openPisAtFvars_bounded nF hop₀ hcl
  have hxl₀ : xs₀.length = nF := Ix.Kernel.Verify.openPisAtFvars_length nF hop₀
  -- every field's output, read off its derivation
  have hfield : ∀ (i : Nat) (x : (Expr md)), xs₀[i]? = some x → ∃ k nd,
      ks[i]? = some k ∧ nds[i]?.map (·.1) = some nd ∧ nd.looseBVarsBounded 0 = true ∧
      (k = .ordinary → nd.nestOcc ctx.names ctx.nP (ctx.hiAt 0) = false) ∧
      k ≠ .inProgress := by
    intro i x hx
    obtain ⟨k, nd, ts', hk, hnd, hd, -⟩ := hall i x hx
    obtain ⟨h1, h2, h3⟩ := posD_field_out henv hd (hxcl x (List.mem_of_getElem? hx))
      (by simp only [List.length_nil]; omega)
    exact ⟨k, nd, hk, hnd, h1, h2, h3 rfl⟩
  have hndcl : ∀ p ∈ nds, p.1.looseBVarsBounded 0 = true := by
    intro p hp
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hp
    have hil : i < xs₀.length := by
      rw [hxl₀, ← hnl]; exact (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨k, nd, -, hnd, hcl', -, -⟩ := hfield i _ (List.getElem?_eq_getElem hil)
    rw [hi, Option.map_some, Option.some.injEq] at hnd
    rw [hnd]; exact hcl'
  subst htyN
  obtain ⟨xs, rest, hop, hdoms⟩ := fields_open hcurcl hnl hndcl
  have hxl : xs.length = nF := Ix.Kernel.Verify.openPisAtFvars_length nF hop
  refine ⟨xs, rest, hop, hkl, hnl, fun i x hx => ?_⟩
  have hi : i < nF := by rw [← hxl]; exact (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, xs₀[i]? = some x₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨k, nd, hk, hnd, -, hord, hnip⟩ := hfield i x₀ hx₀
  obtain ⟨nd', hnd', hE⟩ := hdoms i x hx
  rw [hnd] at hnd'
  obtain rfl := Option.some.inj hnd'
  exact ⟨k, nd, hk, hnd, hE, hord, hnip⟩

end Ix.Kernel.Model
