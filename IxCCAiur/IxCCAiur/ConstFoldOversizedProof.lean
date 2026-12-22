import IxCCAiur.GuessLowerProof
import IxCCAiur.ShapesRefine
import IxCC.Fir.Proof.Shape
import IxCC.Fir.Proof.Mono
import Batteries.Tactic.OpenPrivate

/-! # Whole-Program Backward Simulation for `GuessLower.foldOversizedNatCmp`

Proves whole-program backward soundness for `GuessLower.foldOversizedNatCmp P cert` under
`Fir.Shape.check P cert = true` and decidable variable scoping `scopedProgram P = true`:
every accepted call at clock `k` lifts to `P` at clock `k + GuessLower.closedCallFuel`.
Also provides shared body-mapping and join-stack utilities reused by `ConstFoldProof`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.ConstFoldProof

open IxCC.Fir (Program Fun FunId Var JoinId Arg Rhs Code Alt CtorInfo Env JEntry
  evalArgs evalRhs evalAlts evalCall bindAll lookupJ jweight boolVal primResult)
open IxCC.Key
open IxCC.Lam (Lit Prim)
open IxCC.Shape (Shape)
open IxCC.Fir.Shape (ShapeCert FunShapes ValOk ValsOk EnvOk JStackOk Checked CodeOk RhsOk AltsOk OptOk arrEnc)
open IxCC.AiurBackend.Lower (natLimit)
open IxCC.AiurBackend.GuessLower
open private GuessLowerProof.boolCtorInfo?_spec GuessLowerProof.eval_congr_unused
  from IxCCAiur.GuessLowerProof

/-! ## Section 1: Shared Program Body Mapping & Join-Stack Utilities -/

theorem litNatArgs?_eval {ρ : Env} :
    ∀ {as : List Arg} {vs : List Fir.Val}, litNatArgs? as = some vs → evalArgs ρ as = some vs
  | [], [], _ => rfl
  | .lit (.nat n) :: rest, vs, h => by
    simp only [litNatArgs?, Option.map_eq_some_iff] at h
    obtain ⟨vs', h', rfl⟩ := h
    simp only [evalArgs, Arg.eval, litNatArgs?_eval h']
  | .lit (.str _) :: _, _, h | .var _ :: _, _, h | .erased :: _, _, h => by simp [litNatArgs?] at h
  | [], _ :: _, h => by simp [litNatArgs?] at h

private theorem foldl_insert_get?_not_mem (tr : FunId → Code → Code) :
    ∀ (l : List (FunId × Fun)) (acc : IxCC.Src.NatMap Fun) (f : FunId),
      f ∉ l.map Prod.fst →
      (l.foldl (fun a (p : FunId × Fun) => a.insert p.1 { p.2 with body := tr p.1 p.2.body }) acc).get? f =
      acc.get? f
  | [], _, _, _ => rfl
  | (_, _) :: rest, acc, f, hnot => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    rw [List.foldl_cons, foldl_insert_get?_not_mem tr rest _ f hnot.2,
      IxCC.Src.NatMap.get?_insert_ne _ _ hnot.1]

private theorem foldl_insert_get?_mem (tr : FunId → Code → Code) :
    ∀ (l : List (FunId × Fun)) (acc : IxCC.Src.NatMap Fun) (f : FunId) (fd : Fun),
      (l.map Prod.fst).Nodup →
      (f, fd) ∈ l →
      (l.foldl (fun a (p : FunId × Fun) => a.insert p.1 { p.2 with body := tr p.1 p.2.body }) acc).get? f =
      some { fd with body := tr f fd.body }
  | [], _, _, _, _, hmem => nomatch hmem
  | (fid, fd0) :: rest, acc, f, fd, hnd, hmem => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead
      rw [foldl_insert_get?_not_mem tr rest _ fid hnd.1, IxCC.Src.NatMap.get?_insert_self]
    · exact foldl_insert_get?_mem tr rest _ f fd hnd.2 htail

private theorem funList_fst_nodup (P : Program) : (P.funList.map Prod.fst).Nodup := by
  unfold Program.funList
  have hsub : ∀ (xs : List Nat), xs.Nodup →
      ((xs.filterMap fun g => (P.fun? g).map (g, ·)).map Prod.fst).Nodup := by
    intro xs hnd
    induction xs with
    | nil => exact .nil
    | cons x rest ih =>
      rw [List.nodup_cons] at hnd
      cases hfx : P.fun? x with
      | none =>
        simp only [List.filterMap_cons, hfx, Option.map_none]
        exact ih hnd.2
      | some fd =>
        simp only [List.filterMap_cons, hfx, Option.map_some, List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hnd.2⟩
        intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨⟨y, gy⟩, hfm, hyx⟩ := hmem
        dsimp only at hyx
        rw [List.mem_filterMap] at hfm
        obtain ⟨z, hz, hzm⟩ := hfm
        cases hfz : P.fun? z with
        | none => simp [hfz] at hzm
        | some fdz =>
          simp only [hfz, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hzm
          exact hnd.1 (hyx ▸ hzm.1 ▸ hz)
  exact hsub (List.range P.size) List.nodup_range

theorem mem_funList_iff (P : Program) (f : FunId) (fd : Fun) :
    (f, fd) ∈ P.funList ↔ f < P.size ∧ P.fun? f = some fd := by
  unfold Program.funList
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨g, hg, hmap⟩
    rw [List.mem_range] at hg
    cases hfg : P.fun? g with
    | none => simp [hfg] at hmap
    | some gd =>
      simp only [hfg, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
      obtain ⟨rfl, rfl⟩ := hmap
      exact ⟨hg, hfg⟩
  · rintro ⟨hlt, hfun⟩
    exact ⟨f, List.mem_range.mpr hlt, by simp [hfun]⟩

private theorem mem_funList_fst_iff (P : Program) (f : FunId) :
    f ∈ P.funList.map Prod.fst ↔ f < P.size ∧ (P.fun? f).isSome := by
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨g, gd⟩, hmem, rfl⟩
    obtain ⟨hlt, hfun⟩ := (mem_funList_iff P g gd).mp hmem
    exact ⟨hlt, by simp [hfun]⟩
  · rintro ⟨hlt, hsome⟩
    cases hfun : P.fun? f with
    | none => simp [hfun] at hsome
    | some fd =>
      exact ⟨(f, fd), (mem_funList_iff P f fd).mpr ⟨hlt, hfun⟩, rfl⟩

theorem fun?_mapBodies (P : Program) (tr : FunId → Code → Code) (f : FunId) :
    let P' : Program :=
      { P with funs := P.funList.foldl (init := P.funs) fun acc (fid, fd) =>
          acc.insert fid { fd with body := tr fid fd.body } }
    P'.fun? f = if f < P.size then (P.fun? f).map (fun fd => { fd with body := tr f fd.body }) else P.fun? f := by
  dsimp only [Program.fun?]
  split
  · next hlt =>
    cases hfun : P.funs.get? f with
    | none =>
      have hnot : f ∉ P.funList.map Prod.fst := by
        rw [mem_funList_fst_iff]; intro h; simp [Program.fun?, hfun] at h
      rw [foldl_insert_get?_not_mem tr P.funList P.funs f hnot, hfun]
      rfl
    | some fd =>
      simpa [hfun] using foldl_insert_get?_mem tr P.funList P.funs f fd (funList_fst_nodup P)
        ((mem_funList_iff P f fd).mpr ⟨hlt, hfun⟩)
  · next hnlt =>
    have hnot : f ∉ P.funList.map Prod.fst := by
      rw [mem_funList_fst_iff]; intro h; exact hnlt h.1
    exact foldl_insert_get?_not_mem tr P.funList P.funs f hnot

theorem foldOversizedNatCmp_fun? (P : Program) (cert : ShapeCert) (f : FunId) :
    (foldOversizedNatCmp P cert).fun? f =
      if f < P.size then
        (P.fun? f).map fun fd => { fd with body := foldOversizedNatCmpCode P (cert.fn f) fd.body }
      else P.fun? f :=
  fun?_mapBodies P (fun fid c => foldOversizedNatCmpCode P (cert.fn fid) c) f

theorem foldWord64_fun? (P : Program) (cert : ShapeCert) (f : FunId) :
    (foldWord64 P cert).fun? f =
      if f < P.size then
        (P.fun? f).map fun fd => { fd with body := foldWord64Code (cert.fn f) fd.body }
      else P.fun? f :=
  fun?_mapBodies P (fun fid c => foldWord64Code (cert.fn fid) c) f

inductive JStackRel (tr : Code → Code) : List JEntry → List JEntry → Prop
  | nil : JStackRel tr [] []
  | cons {e : JEntry} {rest rest' : List JEntry} :
      JStackRel tr rest rest' →
      JStackRel tr (e :: rest) ({ e with body := tr e.body } :: rest')

theorem jStackRel_lookupJ {tr : Code → Code} {j : JoinId} {J J' : List JEntry}
    (hrel : JStackRel tr J J') {e' : JEntry} {rest' : List JEntry}
    (hL : lookupJ j J' = some (e', rest')) :
    ∃ e rest, lookupJ j J = some (e, rest) ∧ e' = { e with body := tr e.body } ∧ JStackRel tr rest rest' := by
  induction hrel with
  | nil => simp [lookupJ] at hL
  | cons hrest ih =>
    unfold lookupJ at hL ⊢
    dsimp only at hL
    split at hL
    · next heq =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hL
      obtain ⟨rfl, rfl⟩ := hL
      simp only [heq, ↓reduceIte]
      exact ⟨_, _, rfl, by simp [heq], hrest⟩
    · next hne =>
      simp only [hne, ↓reduceIte]
      exact ih hL

theorem jStackRel_after {tr : Code → Code} {e : JEntry} {rest rest' : List JEntry}
    (hrel : JStackRel tr rest rest') :
    JStackRel tr (e.after rest) ({ e with body := tr e.body }.after rest') := by
  unfold JEntry.after
  dsimp only
  split
  · exact .cons hrel
  · exact hrel

theorem evalRhs_same_meta {P₁ P₂ : Program}
    (hK : P₁.known = P₂.known) (hC : P₁.ctors = P₂.ctors) (ρ : Env) (r : Rhs) :
    evalRhs P₁ ρ r = evalRhs P₂ ρ r := by
  cases r with
  | arg _ | ctor _ _ | call _ _ => rfl
  | proj _ _ _ => simp only [evalRhs, hK]
  | prim op as =>
    cases op <;> simp only [evalRhs, primResult, boolVal, Program.ctorInfo?, hK, hC]

theorem jStackOk_after {P : Program} {cert : ShapeCert} {fsh : FunShapes}
    {e : JEntry} {rest : List JEntry}
    (he : EnvOk cert arrEnc fsh e.env) (hp : Fir.Shape.ParamsOk fsh e.params (fsh.join e.id))
    (hb : CodeOk P cert fsh e.body) (hrest : JStackOk P cert arrEnc fsh rest) :
    JStackOk P cert arrEnc fsh (e.after rest) := by
  unfold JEntry.after
  split
  · exact .cons rfl rfl he hp hb hrest
  · exact hrest

theorem jStackRefines_after {P : Program} {cert : ShapeCert} {fsh fs_e : FunShapes}
    {e : JEntry} {rest : List JEntry} (hR : ShapesRefine cert arrEnc fs_e fsh)
    (he : EnvOk cert arrEnc fs_e e.env) (hp : Fir.Shape.ParamsOk fs_e e.params (fs_e.join e.id))
    (hb : CodeOk P cert fs_e e.body) (hrest : JStackRefines P cert arrEnc fsh rest) :
    JStackRefines P cert arrEnc fsh (e.after rest) := by
  unfold JEntry.after
  split
  · exact .cons hR he hp hb hrest
  · exact hrest

theorem codeOk_of_altsOk_mem {P : Program} {cert : ShapeCert} {fs : FunShapes}
    {key : CtorKey} {b : Code} :
    ∀ {alts : List Alt}, AltsOk P cert fs alts → Alt.mk key b ∈ alts → CodeOk P cert fs b
  | [], _, h => by cases h
  | _ :: _, .cons hb hr, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; exact hb
    · exact codeOk_of_altsOk_mem hr h

theorem codeOk_of_altsOkBound_mem {P : Program} {cert : ShapeCert} {fs : FunShapes}
    {fact : Fir.Shape.NatBoundFact} {key : CtorKey} {b : Code} :
    ∀ {alts : List Alt}, Fir.Shape.AltsOkBound P cert fs fact alts → Alt.mk key b ∈ alts →
      CodeOk P cert
        (if fact.matchesKey P.known key then fs.refineVar fact.var fact.bound else fs) b
  | [], _, h => by cases h
  | _ :: _, .cons hb hr, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; exact hb
    · exact codeOk_of_altsOkBound_mem hr h

/-- The arm of a `caseNatBound` case selected by the value bound to its scrutinee is checked
under shapes refining `fsh` that the environment after the binding has. -/
theorem caseNatBound_arm_refines {P : Program} {cert : ShapeCert} {fsc fsh : FunShapes}
    {ρ : Env} {x : Var} {op : Prim} {args : List Arg} {fact : Fir.Shape.NatBoundFact}
    {alts : List Alt} {rv : Fir.Val} {key : CtorKey} {flds : List Fir.Val} {b : Code}
    (hR : ShapesRefine cert arrEnc fsc fsh)
    (hEnv : EnvOk cert arrEnc fsc (ρ.insert x rv))
    (hfact : Fir.Shape.natBoundOfPrim op args = some fact) (hne : fact.var ≠ x)
    (hboolNe : P.known.boolTrue ≠ P.known.boolFalse)
    (hRes : evalRhs P ρ (.prim op args) = .ok rv)
    (hct : rv.asCtor P.known = some (key, flds))
    (halts : Fir.Shape.AltsOkBound P cert fsc fact alts) (hmem : Alt.mk key b ∈ alts) :
    ∃ fsa, ShapesRefine cert arrEnc fsa fsh ∧ EnvOk cert arrEnc fsa (ρ.insert x rv) ∧
      CodeOk P cert fsa b := by
  have hb' := codeOk_of_altsOkBound_mem halts hmem
  cases hmatch : fact.matchesKey P.known key with
  | false =>
    simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at hb'
    exact ⟨fsc, hR, hEnv, hb'⟩
  | true =>
    simp only [hmatch, ↓reduceIte] at hb'
    obtain ⟨n, hget, hltN⟩ := Fir.Proof.Shape.natBound_sound hfact hboolNe hRes hct hmatch
    have hget' : (ρ.insert x rv).get? fact.var = some (.lit (.nat n)) := by
      rw [IxCC.Src.NatMap.get?_insert_ne _ _ hne]
      exact hget
    exact ⟨_, hR.refineVar _ _, Fir.Proof.Shape.envOk_refineVar hEnv hget' hltN, hb'⟩
theorem callSound_checked {P : Program} {cert : ShapeCert} (hchk : Checked P cert)
    {k : Nat} {g : FunId} {vs : List Fir.Val} {rv : Fir.Val}
    (hvs : ValsOk cert arrEnc (cert.fn g).params vs)
    (hcall : evalCall P k g vs = .ok rv) : ValOk cert arrEnc (cert.fn g).ret rv :=
  Fir.Proof.Shape.callSound hchk
    (fun _ _ _ _ _ _ hρ hc he => Fir.Proof.Shape.evalSound hchk hρ .nil hc he) hvs hcall

theorem evalCall_mono_ok {P : Program} {k₁ k₂ : Nat} {f : FunId}
    {vs : List Fir.Val} {v : Fir.Val} (hle : k₁ ≤ k₂) (h : evalCall P k₁ f vs = .ok v) :
    evalCall P k₂ f vs = .ok v := by
  have hag := Fir.evalCall_mono P f vs hle
  dsimp only at hag
  exact (hag (by rw [h]; intro c; cases c)).trans h

theorem eval_bind_nonCall {P : Program} {k : Nat} {ρ : Env} {J : List JEntry}
    {x : Var} {r : Rhs} {c' : Code} (hnr : ∀ g as, r ≠ .call g as) :
    Fir.eval P k ρ J (.bind x r c') = (evalRhs P ρ r).bind fun v => Fir.eval P k (ρ.insert x v) J c' := by
  cases r with
  | call g as => exact absurd rfl (hnr g as)
  | arg _ => exact Fir.eval_bind_arg P k ρ J x _ c'
  | ctor _ _ => exact Fir.eval_bind_ctor P k ρ J x _ _ c'
  | proj _ _ _ => exact Fir.eval_bind_proj P k ρ J x _ _ _ c'
  | prim _ _ => exact Fir.eval_bind_prim P k ρ J x _ _ c'

/-! ## Section 2: Decidable Variable Scoping & `foldOversizedNatCmp` Backward Soundness -/

def scopedArg (bound : List Var) : Arg → Bool
  | .var x => bound.contains x
  | .lit _ | .erased => true

def scopedRhs (bound : List Var) : Rhs → Bool
  | .arg a => scopedArg bound a
  | .ctor _ as | .prim _ as | .call _ as => as.all (scopedArg bound)
  | .proj x _ _ => bound.contains x

mutual

def scopedCode (bound : List Var) : Code → Bool
  | .bind x r k => scopedRhs bound r && scopedCode (x :: bound) k
  | .jp _ ps _ b k => scopedCode (ps ++ bound) b && scopedCode bound k
  | .jmp _ as | .tcall _ as => as.all (scopedArg bound)
  | .case x alts d => bound.contains x && scopedAlts bound alts && scopedOpt bound d
  | .ret a => scopedArg bound a
  | .trap => true

def scopedAlts (bound : List Var) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => scopedCode bound b && scopedAlts bound rest

def scopedOpt (bound : List Var) : Option Code → Bool
  | none => true
  | some c => scopedCode bound c

end

/-- Every function in `P.funList` reads only variables bound by its parameters, `bind`, or `jp`. -/
def scopedProgram (P : Program) : Bool :=
  P.funList.all fun (_, fd) => scopedCode (fd.params.map Prod.fst) fd.body

private def EnvBound (bound : List Var) (ρ : Env) : Prop :=
  ∀ x ∈ bound, ∃ v, ρ.get? x = some v

private theorem envBound_insert {bound : List Var} {ρ : Env} (h : EnvBound bound ρ) (x : Var) (v : Fir.Val) :
    EnvBound (x :: bound) (ρ.insert x v) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy'
  · exact ⟨v, IxCC.Src.NatMap.get?_insert_self _ _ _⟩
  · by_cases hyx : y = x
    · subst hyx; exact ⟨v, IxCC.Src.NatMap.get?_insert_self _ _ _⟩
    · rw [IxCC.Src.NatMap.get?_insert_ne _ _ hyx]; exact h y hy'

private theorem envBound_bindAll :
    ∀ {bound ps : List Var} {ρ : Env} {vs : List Fir.Val},
      EnvBound bound ρ → vs.length = ps.length → EnvBound (ps ++ bound) (bindAll ρ ps vs)
  | _, [], _, [], h, _ => h
  | _, _ :: _, _, [], _, hlen => by simp at hlen
  | _, [], _, _ :: _, _, hlen => by simp at hlen
  | bound, p :: ps, ρ, v :: vs, h, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have h1 : EnvBound (ps ++ (p :: bound)) (bindAll (ρ.insert p v) ps vs) :=
      envBound_bindAll (envBound_insert h p v) hlen
    intro y hy
    apply h1 y
    simp only [List.mem_append, List.mem_cons] at hy ⊢
    rcases hy with (rfl | hps) | hb
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl hps
    · exact Or.inr (Or.inr hb)

private inductive JStackScoped : List JEntry → Prop
  | nil : JStackScoped []
  | cons {e : JEntry} {rest : List JEntry} {bound : List Var} :
      EnvBound bound e.env → scopedCode (e.params ++ bound) e.body = true →
      JStackScoped rest → JStackScoped (e :: rest)

private theorem jStackScoped_lookupJ {j : JoinId} {J : List JEntry} (h : JStackScoped J)
    {e : JEntry} {rest : List JEntry} (hL : lookupJ j J = some (e, rest)) :
    (∃ bound, EnvBound bound e.env ∧ scopedCode (e.params ++ bound) e.body = true) ∧
    JStackScoped rest := by
  induction h with
  | nil => simp [lookupJ] at hL
  | cons hb hsc hrest ih =>
    unfold lookupJ at hL
    split at hL
    · simp only [Option.some.injEq, Prod.mk.injEq] at hL
      obtain ⟨rfl, rfl⟩ := hL
      exact ⟨⟨_, hb, hsc⟩, hrest⟩
    · exact ih hL

private theorem jStackScoped_after {e : JEntry} {rest : List JEntry} {bound : List Var}
    (hb : EnvBound bound e.env) (hsc : scopedCode (e.params ++ bound) e.body = true)
    (hrest : JStackScoped rest) :
    JStackScoped (e.after rest) := by
  unfold JEntry.after
  split
  · exact .cons hb hsc hrest
  · exact hrest

private theorem smallNatArg_eval_scoped {cert : ShapeCert} {fsh : FunShapes}
    {bound : List Var} {ρ : Env} {a : Arg}
    (hρ : EnvOk cert arrEnc fsh ρ) (hb : EnvBound bound ρ)
    (hSc : scopedArg bound a = true) (hSm : isSmallNatArg fsh a = true) :
    ∃ n : Nat, n < natLimit ∧ a.eval ρ = some (.lit (.nat n)) := by
  cases a with
  | lit l =>
    cases l with
    | nat n =>
      simp only [isSmallNatArg, decide_eq_true_eq] at hSm
      exact ⟨n, hSm, rfl⟩
    | str _ => simp [isSmallNatArg] at hSm
  | var x =>
    simp only [scopedArg, List.contains_eq_mem, decide_eq_true_eq] at hSc
    simp only [isSmallNatArg] at hSm
    obtain ⟨v, hv⟩ := hb x hSc
    obtain ⟨n, hlt, rfl⟩ := GuessLowerProof.smallNatShape_bound (hρ x v hv) hSm
    exact ⟨n, hlt, hv⟩
  | erased => simp [isSmallNatArg] at hSm

private theorem evalRhs_foldOversizedNatCmpRhs_scoped {P : Program} {cert : ShapeCert}
    {fsh : FunShapes} {bound : List Var} {ρ : Env} {r : Rhs}
    (hρ : EnvOk cert arrEnc fsh ρ) (hb : EnvBound bound ρ)
    (hSc : scopedRhs bound r = true) :
    evalRhs P ρ (foldOversizedNatCmpRhs P fsh r) = evalRhs P ρ r := by
  cases r with
  | arg _ | ctor _ _ | proj _ _ _ | call _ _ => rfl
  | prim op as =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · rfl
    · rfl
    · simp only [scopedRhs, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hSc
      unfold foldOversizedNatCmpRhs
      dsimp only
      have hAux : ∀ (foldOpt : Option Bool),
          (∀ bl, foldOpt = some bl →
            evalRhs P ρ (.prim op [a, b]) = (boolVal P bl).elim .stuck .ok) →
          evalRhs P ρ (match foldOpt.bind (boolCtorInfo? P) with
            | some cInfo => .ctor cInfo []
            | none => .prim op [a, b]) = evalRhs P ρ (.prim op [a, b]) := by
        intro foldOpt hImpl
        cases foldOpt with
        | none => rfl
        | some bl =>
          simp only [Option.bind_some]
          cases hc : boolCtorInfo? P bl with
          | none => rfl
          | some cInfo =>
            obtain ⟨hbool, har⟩ := GuessLowerProof.boolCtorInfo?_spec hc
            have hOrig := hImpl bl rfl
            rw [hbool] at hOrig
            simp only [Option.elim_some] at hOrig
            rw [hOrig]
            simp [evalRhs, evalArgs, har]
      apply hAux
      intro bl hEq
      split at hEq
      · next x m =>
        split at hEq
        · next hc =>
          cases hEq
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨n, hlt, hev⟩ := smallNatArg_eval_scoped hρ hb hSc.1 hc.2
          have hlt' : decide (n < m) = true := decide_eq_true (by omega)
          simp only [evalRhs, evalArgs]
          rw [hev]
          simp only [Arg.eval, primResult, Fir.natArgs, Option.map_some, Prim.sem, hlt']
          cases boolVal P true <;> rfl
        · cases hEq
      · next x m =>
        split at hEq
        · next hc =>
          cases hEq
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨n, hlt, hev⟩ := smallNatArg_eval_scoped hρ hb hSc.1 hc.2
          have hle' : decide (n ≤ m) = true := decide_eq_true (by omega)
          simp only [evalRhs, evalArgs]
          rw [hev]
          simp only [Arg.eval, primResult, Fir.natArgs, Option.map_some, Prim.sem,
            Prim.sem.srcOp, IxCC.Src.PrimOp.eval2, hle']
          cases boolVal P true <;> rfl
        · cases hEq
      · next m x =>
        split at hEq
        · next hc =>
          cases hEq
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨n, hlt, hev⟩ := smallNatArg_eval_scoped hρ hb hSc.2 hc.2
          have hlt' : decide (m < n) = false := decide_eq_false (by omega)
          simp only [evalRhs, evalArgs]
          rw [hev]
          simp only [Arg.eval, primResult, Fir.natArgs, Option.map_some, Prim.sem, hlt']
          cases boolVal P false <;> rfl
        · cases hEq
      · next m x =>
        split at hEq
        · next hc =>
          cases hEq
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨n, hlt, hev⟩ := smallNatArg_eval_scoped hρ hb hSc.2 hc.2
          have hle' : decide (m ≤ n) = false := decide_eq_false (by omega)
          simp only [evalRhs, evalArgs]
          rw [hev]
          simp only [Arg.eval, primResult, Fir.natArgs, Option.map_some, Prim.sem,
            Prim.sem.srcOp, IxCC.Src.PrimOp.eval2, hle']
          cases boolVal P false <;> rfl
        · cases hEq
      · next x m =>
        split at hEq
        · next hc =>
          cases hEq
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨n, hlt, hev⟩ := smallNatArg_eval_scoped hρ hb hSc.1 hc.2
          have hne : (n == m) = false := beq_eq_false_iff_ne.mpr (by omega)
          simp only [evalRhs, evalArgs]
          rw [hev]
          simp only [Arg.eval, primResult, Fir.natArgs, Option.map_some, Prim.sem,
            Prim.sem.srcOp, IxCC.Src.PrimOp.eval2, hne]
          cases boolVal P false <;> rfl
        · cases hEq
      · next m x =>
        split at hEq
        · next hc =>
          cases hEq
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨n, hlt, hev⟩ := smallNatArg_eval_scoped hρ hb hSc.2 hc.2
          have hne : (m == n) = false := beq_eq_false_iff_ne.mpr (by omega)
          simp only [evalRhs, evalArgs]
          rw [hev]
          simp only [Arg.eval, primResult, Fir.natArgs, Option.map_some, Prim.sem,
            Prim.sem.srcOp, IxCC.Src.PrimOp.eval2, hne]
          cases boolVal P false <;> rfl
        · cases hEq
      · cases hEq
    · rfl

private theorem foldOversizedNatCmpRhs_ctor_arity {P : Program} {fsh : FunShapes}
    {op : Prim} {a b : Arg} {ci : CtorInfo}
    (h : foldOversizedNatCmpRhs P fsh (.prim op [a, b]) = .ctor ci []) : ci.arity = 0 := by
  unfold foldOversizedNatCmpRhs at h; dsimp only at h
  split at h
  · next cInfo hc =>
    cases h
    obtain ⟨bl, _, hbc⟩ := Option.bind_eq_some_iff.mp hc
    exact (GuessLowerProof.boolCtorInfo?_spec hbc).2
  · cases h

private theorem rhsReadsVar_foldOversizedNatCmpRhs (P : Program) (fsh : FunShapes) (z : Var) (r : Rhs)
    (h : rhsReadsVar z r = false) :
    rhsReadsVar z (foldOversizedNatCmpRhs P fsh r) = false := by
  unfold foldOversizedNatCmpRhs
  cases r with
  | arg _ | ctor _ _ | proj _ _ _ | call _ _ => exact h
  | prim op as =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · exact h
    · exact h
    · dsimp only
      split
      · rfl
      · exact h
    · exact h

private theorem rhsReadsVar_foldSmallClosedCallRhs (P : Program) (fsh : FunShapes) (x z : Var) (r : Rhs)
    (h : rhsReadsVar z r = false) :
    rhsReadsVar z (foldSmallClosedCallRhs P fsh x r) = false := by
  cases r with
  | arg _ | ctor _ _ | proj _ _ _ | prim _ _ => exact h
  | call g as =>
    unfold foldSmallClosedCallRhs
    split
    · split
      · split
        · rfl
        · exact h
      · exact h
    · exact h

private theorem foldSmallClosedCallRhs_nonCall (P : Program) (fsh : FunShapes) (x : Var) {r : Rhs}
    (hnr : ∀ g as, r ≠ .call g as) :
    foldSmallClosedCallRhs P fsh x r = r := by
  cases r with
  | call g as => exact absurd rfl (hnr g as)
  | arg _ | ctor _ _ | proj _ _ _ | prim _ _ => rfl

private theorem foldSmallClosedCallRhs_cases (P : Program) (fsh : FunShapes) (x : Var)
    (g : FunId) (as : List Arg) :
    foldSmallClosedCallRhs P fsh x (.call g as) = .call g as ∨
    ∃ (vs : List Fir.Val) (m : Nat),
      litNatArgs? as = some vs ∧
      evalCall P smallClosedCallFuel g vs = .ok (.lit (.nat m)) ∧
      foldSmallClosedCallRhs P fsh x (.call g as) = .arg (.lit (.nat m)) := by
  cases hLit : litNatArgs? as with
  | none => exact Or.inl (by simp [foldSmallClosedCallRhs, hLit])
  | some vs =>
    cases hCal : evalCall P smallClosedCallFuel g vs with
    | ok val =>
      cases val with
      | lit l =>
        cases l with
        | nat m =>
          by_cases hc : (decide (m < natLimit) && IxCC.Fir.Shape.argOk fsh (.lit (.nat m)) (fsh.var x)) = true
          · exact Or.inr ⟨vs, m, rfl, hCal, by simp [foldSmallClosedCallRhs, hLit, hCal, hc]⟩
          · exact Or.inl (by simp [foldSmallClosedCallRhs, hLit, hCal, hc])
        | str _ => exact Or.inl (by simp [foldSmallClosedCallRhs, hLit, hCal])
      | ctor _ _ | erased => exact Or.inl (by simp [foldSmallClosedCallRhs, hLit, hCal])
    | timeout | resource _ | trap | stuck => exact Or.inl (by simp [foldSmallClosedCallRhs, hLit, hCal])

private inductive FoldOversizedCodeView (P : Program) (fsh : FunShapes) : Code → Code → Prop
  | callFold (x : Var) (g : FunId) (as : List Arg) (y : Var) (op : Prim) (a b : Arg) (k' : Code) (ci : CtorInfo) :
      foldOversizedCallStep? P fsh x g as y op a b k' = some ci →
      FoldOversizedCodeView P fsh (.bind x (.call g as) (.bind y (.prim op [a, b]) k'))
        (.bind y (.ctor ci []) (foldOversizedNatCmpCode P fsh k'))
  | callNoFold (x : Var) (g : FunId) (as : List Arg) (y : Var) (op : Prim) (a b : Arg) (k' : Code) :
      FoldOversizedCodeView P fsh (.bind x (.call g as) (.bind y (.prim op [a, b]) k'))
        (.bind x (foldSmallClosedCallRhs P fsh x (.call g as))
          (.bind y (foldOversizedNatCmpRhs P fsh (.prim op [a, b]))
            (foldOversizedNatCmpCode P fsh k')))
  | bind (x : Var) (r : Rhs) (k : Code) :
      FoldOversizedCodeView P fsh (.bind x r k)
        (.bind x (foldSmallClosedCallRhs P fsh x (foldOversizedNatCmpRhs P fsh r))
          (foldOversizedNatCmpCode P fsh k))
  | jp (j : JoinId) (ps : List Var) (isRec : Bool) (b k : Code) :
      FoldOversizedCodeView P fsh (.jp j ps isRec b k)
        (.jp j ps isRec (foldOversizedNatCmpCode P fsh b) (foldOversizedNatCmpCode P fsh k))
  | case (x : Var) (alts : List Alt) (d : Option Code) :
      FoldOversizedCodeView P fsh (.case x alts d)
        (.case x (foldOversizedNatCmpAlts P fsh alts) (foldOversizedNatCmpOpt P fsh d))
  | leaf (c : Code) : FoldOversizedCodeView P fsh c c

private theorem foldOversizedNatCmpCode_view (P : Program) (fsh : FunShapes) (c : Code) :
    FoldOversizedCodeView P fsh c (foldOversizedNatCmpCode P fsh c) := by
  unfold foldOversizedNatCmpCode
  split
  · next x g as y op a b k' =>
    cases h : foldOversizedCallStep? P fsh x g as y op a b k' with
    | some ci => exact .callFold x g as y op a b k' ci h
    | none => exact .callNoFold x g as y op a b k'
  · next x r k _ => exact .bind x r k
  · next j ps isRec b k => exact .jp j ps isRec b k
  · next x alts d => exact .case x alts d
  · exact .leaf c

private theorem readsVar_foldOversizedNatCmp_aux (P : Program) (fsh : FunShapes) (z : Var) :
    ∀ (n : Nat),
      (∀ c : Code, c.size ≤ n → codeReadsVar z c = false →
        codeReadsVar z (foldOversizedNatCmpCode P fsh c) = false) ∧
      (∀ alts : List Alt, Code.altsSize alts + 1 ≤ n → altsReadsVar z alts = false →
        altsReadsVar z (foldOversizedNatCmpAlts P fsh alts) = false) ∧
      (∀ d : Option Code, Code.optSize d + 1 ≤ n → optReadsVar z d = false →
        optReadsVar z (foldOversizedNatCmpOpt P fsh d) = false)
  | 0 => ⟨fun c hle _ => by have := Code.size_pos c; omega,
          fun _ hle _ => by omega, fun _ hle _ => by omega⟩
  | n + 1 =>
    let ⟨ihC, ihA, ihO⟩ := readsVar_foldOversizedNatCmp_aux P fsh z n
    ⟨fun c hle h => by
      have hV := foldOversizedNatCmpCode_view P fsh c
      generalize hc' : foldOversizedNatCmpCode P fsh c = c' at hV ⊢
      clear hc'
      cases hV with
      | callFold x g as y op a b k' ci _ =>
        simp only [codeReadsVar, rhsReadsVar, List.any_nil, Bool.false_or]
        simp only [codeReadsVar, Bool.or_eq_false_iff] at h
        exact ihC k' (by simp only [Code.size] at hle; omega) h.2.2
      | callNoFold x g as y op a b k' =>
        simp only [codeReadsVar, Bool.or_eq_false_iff] at h ⊢
        exact ⟨rhsReadsVar_foldSmallClosedCallRhs P fsh x z _ h.1,
          rhsReadsVar_foldOversizedNatCmpRhs P fsh z _ h.2.1,
          ihC k' (by simp only [Code.size] at hle; omega) h.2.2⟩
      | bind x r k =>
        simp only [codeReadsVar, Bool.or_eq_false_iff] at h ⊢
        exact ⟨rhsReadsVar_foldSmallClosedCallRhs P fsh x z _ (rhsReadsVar_foldOversizedNatCmpRhs P fsh z r h.1),
          ihC k (by simp only [Code.size] at hle; omega) h.2⟩
      | jp j ps isRec b k =>
        simp only [codeReadsVar, Bool.or_eq_false_iff] at h ⊢
        exact ⟨ihC b (by simp only [Code.size] at hle; omega) h.1,
          ihC k (by simp only [Code.size] at hle; omega) h.2⟩
      | case x alts d =>
        simp only [codeReadsVar, Bool.or_eq_false_iff] at h ⊢
        exact ⟨⟨h.1.1, ihA alts (by simp only [Code.size] at hle; omega) h.1.2⟩,
          ihO d (by simp only [Code.size] at hle; omega) h.2⟩
      | leaf _ => exact h,
     fun alts hle h => by
      cases alts with
      | nil => rfl
      | cons alt rest =>
        cases alt with
        | mk k b =>
          simp only [foldOversizedNatCmpAlts, altsReadsVar, Bool.or_eq_false_iff] at h ⊢
          exact ⟨ihC b (by simp only [Code.altsSize] at hle; omega) h.1,
            ihA rest (by have := Code.size_pos b; simp only [Code.altsSize] at hle; omega) h.2⟩,
     fun d hle h => by
      cases d with
      | none => rfl
      | some c =>
        simp only [foldOversizedNatCmpOpt, optReadsVar] at h ⊢
        exact ihC c (by simp only [Code.optSize] at hle; omega) h⟩

private theorem codeReadsVar_foldOversizedNatCmpCode (P : Program) (fsh : FunShapes) (z : Var)
    (c : Code) (h : codeReadsVar z c = false) :
    codeReadsVar z (foldOversizedNatCmpCode P fsh c) = false :=
  (readsVar_foldOversizedNatCmp_aux P fsh z c.size).1 c (Nat.le_refl _) h

private theorem foldOversizedNatCmp_backward_aux
    {P : Program} {cert : ShapeCert}
    (hchecked : Checked P cert)
    (hscope : scopedProgram P = true) :
    ∀ (k : Nat),
      (∀ (f : FunId) (vs : List Fir.Val) (v : Fir.Val),
        ValsOk cert arrEnc (cert.fn f).params vs →
        evalCall (foldOversizedNatCmp P cert) k f vs = .ok v →
        evalCall P (k + closedCallFuel) f vs = .ok v) ∧
      (∀ (n : Nat) (folded : Bool) (fsh fsc : FunShapes) (bound : List Var)
         (ρ : Env) (J J' : List JEntry) (c c' : Code) (v : Fir.Val),
        c'.size + jweight J' ≤ n →
        ShapesRefine cert arrEnc fsc fsh →
        EnvOk cert arrEnc fsc ρ →
        JStackRefines P cert arrEnc fsh J →
        CodeOk P cert fsc c →
        (if folded then
          EnvBound bound ρ ∧ JStackScoped J ∧ scopedCode bound c = true ∧
          c' = foldOversizedNatCmpCode P fsh c ∧ JStackRel (foldOversizedNatCmpCode P fsh) J J'
        else
          c' = c ∧ J' = J) →
        Fir.eval (foldOversizedNatCmp P cert) k ρ J' c' = .ok v →
        Fir.eval P (k + closedCallFuel) ρ J c = .ok v) ∧
      (∀ (n : Nat) (folded : Bool) (fsh fsc : FunShapes) (bound : List Var)
         (ρ : Env) (J J' : List JEntry) (key : CtorKey) (alts alts' : List Alt)
         (d d' : Option Code) (v : Fir.Val),
        Code.altsSize alts' + Code.optSize d' + jweight J' + 1 ≤ n →
        ShapesRefine cert arrEnc fsc fsh →
        EnvOk cert arrEnc fsc ρ →
        JStackRefines P cert arrEnc fsh J →
        (∀ b, Alt.mk key b ∈ alts → ∃ fsa, ShapesRefine cert arrEnc fsa fsh ∧
          EnvOk cert arrEnc fsa ρ ∧ CodeOk P cert fsa b) →
        OptOk P cert fsc d →
        (if folded then
          EnvBound bound ρ ∧ JStackScoped J ∧ scopedAlts bound alts = true ∧
          scopedOpt bound d = true ∧
          alts' = foldOversizedNatCmpAlts P fsh alts ∧ d' = foldOversizedNatCmpOpt P fsh d ∧
          JStackRel (foldOversizedNatCmpCode P fsh) J J'
        else
          alts' = alts ∧ d' = d ∧ J' = J) →
        evalAlts (foldOversizedNatCmp P cert) k ρ J' key alts' d' = .ok v →
        evalAlts P (k + closedCallFuel) ρ J key alts d = .ok v) := by
  set P_ov := foldOversizedNatCmp P cert
  have hK : P_ov.known = P.known := rfl
  have hC : P_ov.ctors = P.ctors := rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ihK =>
    have hCall : ∀ (f : FunId) (vs : List Fir.Val) (v : Fir.Val),
        ValsOk cert arrEnc (cert.fn f).params vs →
        evalCall P_ov k f vs = .ok v →
        evalCall P (k + closedCallFuel) f vs = .ok v := by
      intro f vs v hvs hcall
      cases k with
      | zero =>
        rw [evalCall.eq_def] at hcall
        cases hf : P_ov.fun? f with
        | none => simp [hf] at hcall
        | some fd => simp only [hf] at hcall; split at hcall <;> cases hcall
      | succ k' =>
        rw [evalCall.eq_def] at hcall
        rw [foldOversizedNatCmp_fun?] at hcall
        by_cases hlt : f < P.size
        · simp only [hlt, ↓reduceIte] at hcall
          cases hfun : P.fun? f with
          | none => simp [hfun] at hcall
          | some fd =>
            simp only [hfun, Option.map_some] at hcall
            split at hcall
            · next hlen =>
              obtain ⟨hPOk, hBodyOk⟩ := hchecked.funs f fd hfun
              have hEnv0 : EnvOk cert arrEnc (cert.fn f) (bindAll .leaf (fd.params.map Prod.fst) vs) :=
                Fir.Proof.Shape.envOk_bindAll _ _ _ .leaf (Fir.Proof.Shape.envOk_leaf _ _ _) hPOk hvs
              have hScFd : scopedCode (fd.params.map Prod.fst) fd.body = true :=
                List.all_eq_true.mp hscope (f, fd) ((mem_funList_iff P f fd).mpr ⟨hlt, hfun⟩)
              have hBnd0 : EnvBound (fd.params.map Prod.fst) (bindAll .leaf (fd.params.map Prod.fst) vs) := by
                have := envBound_bindAll (bound := []) (ps := fd.params.map Prod.fst) (ρ := .leaf)
                  (vs := vs) (fun _ h => nomatch h) (by simpa using hlen)
                simpa using this
              have hEval := (ihK k' (Nat.lt_succ_self k')).2.1
                ((foldOversizedNatCmpCode P (cert.fn f) fd.body).size + jweight []) true
                (cert.fn f) (cert.fn f) (fd.params.map Prod.fst) _ [] [] fd.body
                (foldOversizedNatCmpCode P (cert.fn f) fd.body) v (Nat.le_refl _)
                (ShapesRefine.refl _) hEnv0 .nil hBodyOk ⟨hBnd0, .nil, hScFd, rfl, .nil⟩ hcall
              rw [evalCall.eq_def, hfun]
              simp only [hlen, ↓reduceIte]
              have hkEq : k' + 1 + closedCallFuel = (k' + closedCallFuel) + 1 := by omega
              rw [hkEq]
              exact hEval
            · simp at hcall
        · simp only [hlt, ↓reduceIte] at hcall
          cases hfun : P.fun? f with
          | none => simp [hfun] at hcall
          | some fd =>
            simp only [hfun] at hcall
            split at hcall
            · next hlen =>
              obtain ⟨hPOk, hBodyOk⟩ := hchecked.funs f fd hfun
              have hEnv0 : EnvOk cert arrEnc (cert.fn f) (bindAll .leaf (fd.params.map Prod.fst) vs) :=
                Fir.Proof.Shape.envOk_bindAll _ _ _ .leaf (Fir.Proof.Shape.envOk_leaf _ _ _) hPOk hvs
              have hEval := (ihK k' (Nat.lt_succ_self k')).2.1
                (fd.body.size + jweight []) false
                (cert.fn f) (cert.fn f) [] _ [] [] fd.body fd.body v (Nat.le_refl _)
                (ShapesRefine.refl _) hEnv0 .nil hBodyOk ⟨rfl, rfl⟩ hcall
              rw [evalCall.eq_def, hfun]
              simp only [hlen, ↓reduceIte]
              have hkEq : k' + 1 + closedCallFuel = (k' + closedCallFuel) + 1 := by omega
              rw [hkEq]
              exact hEval
            · simp at hcall
    refine ⟨hCall, ?_⟩
    have hInner : ∀ (n : Nat),
        (∀ (folded : Bool) (fsh fsc : FunShapes) (bound : List Var)
           (ρ : Env) (J J' : List JEntry) (c c' : Code) (v : Fir.Val),
          c'.size + jweight J' ≤ n →
          ShapesRefine cert arrEnc fsc fsh →
          EnvOk cert arrEnc fsc ρ →
          JStackRefines P cert arrEnc fsh J →
          CodeOk P cert fsc c →
          (if folded then
            EnvBound bound ρ ∧ JStackScoped J ∧ scopedCode bound c = true ∧
            c' = foldOversizedNatCmpCode P fsh c ∧ JStackRel (foldOversizedNatCmpCode P fsh) J J'
          else
            c' = c ∧ J' = J) →
          Fir.eval P_ov k ρ J' c' = .ok v →
          Fir.eval P (k + closedCallFuel) ρ J c = .ok v) ∧
        (∀ (folded : Bool) (fsh fsc : FunShapes) (bound : List Var)
           (ρ : Env) (J J' : List JEntry) (key : CtorKey) (alts alts' : List Alt)
           (d d' : Option Code) (v : Fir.Val),
          Code.altsSize alts' + Code.optSize d' + jweight J' + 1 ≤ n →
          ShapesRefine cert arrEnc fsc fsh →
          EnvOk cert arrEnc fsc ρ →
          JStackRefines P cert arrEnc fsh J →
          (∀ b, Alt.mk key b ∈ alts → ∃ fsa, ShapesRefine cert arrEnc fsa fsh ∧
            EnvOk cert arrEnc fsa ρ ∧ CodeOk P cert fsa b) →
          OptOk P cert fsc d →
          (if folded then
            EnvBound bound ρ ∧ JStackScoped J ∧ scopedAlts bound alts = true ∧
            scopedOpt bound d = true ∧
            alts' = foldOversizedNatCmpAlts P fsh alts ∧ d' = foldOversizedNatCmpOpt P fsh d ∧
            JStackRel (foldOversizedNatCmpCode P fsh) J J'
          else
            alts' = alts ∧ d' = d ∧ J' = J) →
          evalAlts P_ov k ρ J' key alts' d' = .ok v →
          evalAlts P (k + closedCallFuel) ρ J key alts d = .ok v) := by
      intro n
      induction n with
      | zero =>
        refine ⟨fun _ _ _ _ _ _ _ _ c' _ hle _ _ _ _ _ _ => by have := Code.size_pos c'; omega,
                fun _ _ _ _ _ _ _ _ _ _ _ _ _ hle _ _ _ _ _ _ _ => by omega⟩
      | succ n ih =>
        constructor
        · intro folded fsh fsc bound ρ J J' c c' v hle hR hρ hJ hOk hRel hEv
          have hBodyAfter : ∀ (fl : Bool) (bnd : List Var) (ρ1 : Env) (y : Var) (r : Rhs)
              (kBody kBody' : Code) (rv : Fir.Val),
              kBody'.size + jweight J' ≤ n →
              EnvOk cert arrEnc fsc ρ1 →
              CodeOk P cert fsc (.bind y r kBody) →
              evalRhs P ρ1 r = .ok rv →
              (if fl then
                EnvBound (y :: bnd) (ρ1.insert y rv) ∧ JStackScoped J ∧
                scopedCode (y :: bnd) kBody = true ∧
                kBody' = foldOversizedNatCmpCode P fsh kBody ∧ JStackRel (foldOversizedNatCmpCode P fsh) J J'
              else
                kBody' = kBody ∧ J' = J) →
              Fir.eval P_ov k (ρ1.insert y rv) J' kBody' = .ok v →
              Fir.eval P (k + closedCallFuel) (ρ1.insert y rv) J kBody = .ok v := by
            intro fl bnd ρ1 y r kBody kBody' rv hle1 hρ1 hOk1 hEvR hSub hEv1
            cases hOk1 with
            | bind hRhsOk hKOk =>
              have hρ' := Fir.Proof.Shape.envOk_insert hρ1
                (Fir.Proof.Shape.rhsSound hchecked.wf hρ1 hRhsOk hEvR)
              exact ih.1 fl fsh fsc (y :: bnd) (ρ1.insert y rv) J J' kBody kBody' v hle1 hR hρ' hJ
                hKOk hSub hEv1
            | @caseNatBound _ _ op args fact alts d hfact hne hboolNe hRhsOk halts hd =>
              have hρ' := Fir.Proof.Shape.envOk_insert hρ1
                (Fir.Proof.Shape.rhsSound hchecked.wf hρ1 hRhsOk hEvR)
              have hk' : ∃ alts' d', kBody' = .case y alts' d' ∧
                  (if fl then
                    EnvBound (y :: bnd) (ρ1.insert y rv) ∧ JStackScoped J ∧
                    scopedAlts (y :: bnd) alts = true ∧ scopedOpt (y :: bnd) d = true ∧
                    alts' = foldOversizedNatCmpAlts P fsh alts ∧ d' = foldOversizedNatCmpOpt P fsh d ∧
                    JStackRel (foldOversizedNatCmpCode P fsh) J J'
                  else
                    alts' = alts ∧ d' = d ∧ J' = J) := by
                cases fl with
                | false =>
                  obtain ⟨rfl, hJeq⟩ := hSub
                  exact ⟨alts, d, rfl, rfl, rfl, hJeq⟩
                | true =>
                  obtain ⟨hb1, hJS, hSc, rfl, hJR⟩ := hSub
                  simp only [scopedCode, Bool.and_eq_true] at hSc
                  exact ⟨_, _, by simp only [foldOversizedNatCmpCode], hb1, hJS, hSc.1.2, hSc.2, rfl,
                    rfl, hJR⟩
              obtain ⟨alts', d', rfl, hRel'⟩ := hk'
              rw [Fir.eval.eq_def] at hEv1 ⊢
              dsimp only at hEv1 ⊢
              simp only [IxCC.Src.NatMap.get?_insert_self, hK] at hEv1 ⊢
              cases hct : rv.asCtor P.known with
              | none => simp [hct] at hEv1
              | some kf =>
                simp only [hct] at hEv1 ⊢
                exact ih.2 fl fsh fsc (y :: bnd) (ρ1.insert y rv) J J' kf.1 alts alts' d d' v
                  (by simp only [Code.size] at hle1; omega) hR hρ' hJ
                  (fun _ hmem => caseNatBound_arm_refines hR hρ' hfact hne hboolNe hEvR hct halts hmem)
                  hd hRel' hEv1
          have hCallBind : ∀ (x : Var) (g : FunId) (as : List Arg) (kBody kBody' : Code),
              c = .bind x (.call g as) kBody →
              c' = .bind x (.call g as) kBody' →
              (if folded then
                EnvBound bound ρ ∧ JStackScoped J ∧ scopedCode (x :: bound) kBody = true ∧
                kBody' = foldOversizedNatCmpCode P fsh kBody ∧ JStackRel (foldOversizedNatCmpCode P fsh) J J'
              else
                kBody' = kBody ∧ J' = J) →
              Fir.eval P (k + closedCallFuel) ρ J c = .ok v := by
            intro x g as kBody kBody' hc hc' hSub
            subst hc hc'
            cases hOk with
            | bind hRhsOk hKOk =>
              rw [Fir.eval.eq_def] at hEv ⊢
              dsimp only at hEv ⊢
              cases hArgs : evalArgs ρ as with
              | none => simp [hArgs] at hEv
              | some vsArgs =>
                simp only [hArgs] at hEv ⊢
                cases hCalOv : evalCall P_ov k g vsArgs with
                | ok rv =>
                  simp only [hCalOv] at hEv
                  obtain ⟨hArgsOk, hRetImp⟩ := Fir.Proof.Shape.rhsOk_call_inv arrEnc hRhsOk
                  have hValsArgs := Fir.Proof.Shape.argsSound hρ _ _ _ hArgsOk hArgs
                  have hCalOrig := hCall g vsArgs rv hValsArgs hCalOv
                  rw [hCalOrig]
                  have hRvOk : ValOk cert arrEnc (fsc.var x) rv :=
                    hRetImp rv (callSound_checked hchecked hValsArgs hCalOrig)
                  have hρ' := Fir.Proof.Shape.envOk_insert hρ hRvOk
                  refine ih.1 folded fsh fsc (x :: bound) (ρ.insert x rv) J J' kBody kBody' v
                    (by simp only [Code.size] at hle; omega) hR hρ' hJ hKOk ?_ hEv
                  cases folded
                  · exact hSub
                  · obtain ⟨hb, hJS, hScK, hEqK, hJR⟩ := hSub
                    exact ⟨envBound_insert hb x rv, hJS, hScK, hEqK, hJR⟩
                | timeout | resource _ | trap | stuck => simp [hCalOv] at hEv
          have hPlainBind : ∀ (x : Var) (r r' : Rhs) (kBody kBody' : Code),
              (∀ g as, r ≠ .call g as) →
              (∀ g as, r' ≠ .call g as) →
              c = .bind x r kBody →
              c' = .bind x r' kBody' →
              (evalRhs P_ov ρ r' = evalRhs P ρ r) →
              (if folded then
                EnvBound bound ρ ∧ JStackScoped J ∧ scopedCode (x :: bound) kBody = true ∧
                kBody' = foldOversizedNatCmpCode P fsh kBody ∧ JStackRel (foldOversizedNatCmpCode P fsh) J J'
              else
                kBody' = kBody ∧ J' = J) →
              Fir.eval P (k + closedCallFuel) ρ J c = .ok v := by
            intro x r r' kBody kBody' hnr hnr' hc hc' hRhsEq hSub
            subst hc hc'
            rw [eval_bind_nonCall hnr', hRhsEq] at hEv
            rw [eval_bind_nonCall hnr]
            cases hEvR : evalRhs P ρ r with
            | ok rv =>
              simp only [hEvR, IxCC.Sem.Result.bind_ok] at hEv ⊢
              refine hBodyAfter folded bound ρ x r kBody kBody' rv
                (by simp only [Code.size] at hle; omega) hρ hOk hEvR ?_ hEv
              cases folded
              · exact hSub
              · obtain ⟨hb, hJS, hScK, hEqK, hJR⟩ := hSub
                exact ⟨envBound_insert hb x rv, hJS, hScK, hEqK, hJR⟩
            | timeout | resource _ | trap | stuck =>
              rw [hEvR] at hEv; simp [IxCC.Sem.Result.bind] at hEv
          cases folded with
          | false =>
            obtain ⟨hEqC, hEqJ⟩ := hRel
            subst c'; subst J'
            cases c with
            | bind x r kBody =>
              cases r with
              | call g as => exact hCallBind x g as kBody kBody rfl rfl ⟨rfl, rfl⟩
              | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
                exact hPlainBind x _ _ kBody kBody (by intro _ _ h; cases h) (by intro _ _ h; cases h)
                  rfl rfl (evalRhs_same_meta hK hC ρ _) ⟨rfl, rfl⟩
            | jp j ps isRec b kBody =>
              cases hOk with
              | jp hPOk hBOk hKOk =>
                rw [Fir.eval.eq_def] at hEv ⊢
                dsimp only at hEv ⊢
                refine ih.1 false fsh fsc bound ρ _ _ kBody kBody v ?_ hR hρ (.cons hR hρ hPOk hBOk hJ) hKOk ⟨rfl, rfl⟩ hEv
                simp only [jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte, Code.size] at hle ⊢
                omega
            | jmp j as =>
              cases hOk with
              | jmp hArgsOk =>
                rw [Fir.eval.eq_def] at hEv ⊢
                dsimp only at hEv ⊢
                split at hEv
                · next e rest vsArgs hL hArgs =>
                  split at hEv
                  · next hlen =>
                    simp only [hlen, ↓reduceIte]
                    obtain ⟨fsE, hRE, heId, heEnv, heP, heB, hRestOk⟩ := JStackRefines.lookupJ hJ hL
                    have hValsArgs : ValsOk cert arrEnc (fsE.join j) vsArgs := by
                      rw [hRE.join j, ← hR.join j]; exact Fir.Proof.Shape.argsSound hρ _ _ _ hArgsOk hArgs
                    have hEnvBody := Fir.Proof.Shape.envOk_bindAll _ _ _ _ heEnv heP hValsArgs
                    have hAfterOk := jStackRefines_after hRE heEnv (heId.symm ▸ heP) heB hRestOk
                    split at hEv
                    · next hch =>
                      simp only [hch]
                      cases k with
                      | zero => simp at hEv
                      | succ k' =>
                        have hkEq : k' + 1 + closedCallFuel = (k' + closedCallFuel) + 1 := by omega
                        rw [hkEq]
                        exact (ihK k' (Nat.lt_succ_self k')).2.1
                          (e.body.size + jweight (e.after rest)) false fsh fsE [] _ _ _ e.body e.body v
                          (Nat.le_refl _) hRE hEnvBody hAfterOk heB ⟨rfl, rfl⟩ hEv
                    · next hch =>
                      simp only [hch]
                      have hm := Fir.jump_measure hL (by simpa using hch)
                      exact ih.1 false fsh fsE [] _ _ _ e.body e.body v
                        (by simp only [Code.size] at hle hm; omega) hRE hEnvBody hAfterOk heB ⟨rfl, rfl⟩ hEv
                  · simp at hEv
                · cases hEv
            | case x alts d =>
              cases hOk with
              | case hAOk hDOk =>
                rw [Fir.eval.eq_def] at hEv ⊢
                dsimp only at hEv ⊢
                cases hx : ρ.get? x with
                | none => simp [hx] at hEv
                | some vx =>
                  simp only [hx, hK] at hEv ⊢
                  cases hct : vx.asCtor P.known with
                  | none => simp [hct] at hEv
                  | some kf =>
                    simp only [hct] at hEv ⊢
                    exact ih.2 false fsh fsc bound ρ J J kf.1 alts alts d d v
                      (by simp only [Code.size] at hle; omega) hR hρ hJ
                      (fun _ hmem => ⟨fsc, hR, hρ, codeOk_of_altsOk_mem hAOk hmem⟩) hDOk ⟨rfl, rfl, rfl⟩ hEv
            | ret a => rw [Fir.eval.eq_def] at hEv ⊢; exact hEv
            | tcall g as =>
              cases hOk with
              | tcall hArgsOk _ =>
                rw [Fir.eval.eq_def] at hEv ⊢
                dsimp only at hEv ⊢
                cases hArgs : evalArgs ρ as with
                | none => simp [hArgs] at hEv
                | some vsArgs =>
                  simp only [hArgs] at hEv ⊢
                  exact hCall g vsArgs v (Fir.Proof.Shape.argsSound hρ _ _ _ hArgsOk hArgs) hEv
            | trap => rw [Fir.eval.eq_def] at hEv; cases hEv
          | true =>
            obtain ⟨hb, hJS, hSc, hEqC, hJR⟩ := hRel
            subst hEqC
            have hnrFold : ∀ r, (∀ g as, r ≠ .call g as) → ∀ g as, foldOversizedNatCmpRhs P fsh r ≠ .call g as := by
              intro r hnr g as heq
              cases r with
              | call g' as' => exact hnr g' as' rfl
              | arg _ | ctor _ _ | proj _ _ _ => simp [foldOversizedNatCmpRhs] at heq
              | prim op ab =>
                rcases ab with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
                · simp [foldOversizedNatCmpRhs] at heq
                · simp [foldOversizedNatCmpRhs] at heq
                · unfold foldOversizedNatCmpRhs at heq; dsimp only at heq
                  split at heq <;> cases heq
                · simp [foldOversizedNatCmpRhs] at heq
            cases c with
            | bind x r kBody =>
              cases r with
              | call g as =>
                have hDefaultCall :
                    foldOversizedNatCmpCode P fsh (.bind x (.call g as) kBody) =
                      .bind x (foldSmallClosedCallRhs P fsh x (.call g as))
                        (foldOversizedNatCmpCode P fsh kBody) →
                    Fir.eval P (k + closedCallFuel) ρ J (.bind x (.call g as) kBody) = .ok v := by
                  intro hEq
                  simp only [scopedCode, Bool.and_eq_true] at hSc
                  rcases foldSmallClosedCallRhs_cases P fsh x g as with
                    hUnch | ⟨vsLit, m, hLit, hCalClosed, hFolded⟩
                  · rw [hUnch] at hEq
                    exact hCallBind x g as kBody (foldOversizedNatCmpCode P fsh kBody) rfl hEq
                      ⟨hb, hJS, hSc.2, rfl, hJR⟩
                  · rw [hEq, hFolded] at hle hEv
                    cases hOk with
                    | bind hCallOk hKOk =>
                      rw [Fir.eval_bind_arg] at hEv
                      simp only [evalRhs, Arg.eval, IxCC.Sem.Result.ofOption,
                        IxCC.Sem.Result.bind_ok] at hEv
                      have hArgsLit : evalArgs ρ as = some vsLit := litNatArgs?_eval hLit
                      have hCalOrig : evalCall P (k + closedCallFuel) g vsLit = .ok (.lit (.nat m)) :=
                        evalCall_mono_ok (by unfold smallClosedCallFuel closedCallFuel; omega) hCalClosed
                      obtain ⟨hArgsOk, hRetImp⟩ := Fir.Proof.Shape.rhsOk_call_inv arrEnc hCallOk
                      have hValsLit := Fir.Proof.Shape.argsSound hρ _ _ _ hArgsOk hArgsLit
                      have hMOk : ValOk cert arrEnc (fsc.var x) (.lit (.nat m)) :=
                        hRetImp _ (callSound_checked hchecked hValsLit hCalOrig)
                      rw [Fir.eval_bindCall, hArgsLit]
                      simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, hCalOrig]
                      exact ih.1 true fsh fsc (x :: bound) (ρ.insert x (.lit (.nat m))) J J' kBody
                        (foldOversizedNatCmpCode P fsh kBody) v
                        (by simp only [Code.size] at hle; omega)
                        hR (Fir.Proof.Shape.envOk_insert hρ hMOk) hJ hKOk
                        ⟨envBound_insert hb x (.lit (.nat m)), hJS, hSc.2, rfl, hJR⟩ hEv
                cases kBody with
                | bind y r2 k' =>
                  cases r2 with
                  | prim op args =>
                    rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
                    · exact hDefaultCall rfl
                    · exact hDefaultCall rfl
                    · simp only [foldOversizedNatCmpCode] at hle hEv
                      cases hStep : foldOversizedCallStep? P fsh x g as y op a b k' with
                      | some cInfo =>
                        simp only [hStep] at hle hEv
                        cases hOk with
                        | bind hCallOk hK1Ok =>
                          simp only [scopedCode, Bool.and_eq_true] at hSc
                          obtain ⟨_, hScPrim, hScK'⟩ := hSc
                          have hStepDef := hStep
                          unfold foldOversizedCallStep? at hStepDef
                          simp only [guard, bind, Option.bind_eq_some_iff, pure, failure,
                            Option.ite_none_right_eq_some, Bool.and_eq_true, bne_iff_ne,
                            Bool.not_eq_true'] at hStepDef
                          obtain ⟨_, ⟨⟨hxy, hNoX⟩, _⟩, vsLit, hLit, hCallRest⟩ := hStepDef
                          cases hCalClosed : evalCall P closedCallFuel g vsLit with
                          | ok val =>
                            rw [hCalClosed] at hCallRest
                            cases val with
                            | lit l =>
                              cases l with
                              | nat m =>
                                dsimp only at hCallRest
                                simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at hCallRest
                                obtain ⟨_, ⟨_, _⟩, hFold⟩ := hCallRest
                                set substX : Arg → Arg := fun arg => if arg == .var x then Arg.lit (.nat m) else arg
                                cases hFoldEq : foldOversizedNatCmpRhs P fsh (.prim op [substX a, substX b]) with
                                | ctor ci args =>
                                  rw [hFoldEq] at hFold
                                  cases args with
                                  | nil =>
                                    simp only [Option.some.injEq] at hFold
                                    subst hFold
                                    have hCiAr : ci.arity = 0 := foldOversizedNatCmpRhs_ctor_arity hFoldEq
                                    have hArgsLit : evalArgs ρ as = some vsLit := litNatArgs?_eval hLit
                                    have hCalOrig : evalCall P (k + closedCallFuel) g vsLit = .ok (.lit (.nat m)) :=
                                      evalCall_mono_ok (Nat.le_add_left closedCallFuel k) hCalClosed
                                    obtain ⟨hArgsOk, hRetImp⟩ := Fir.Proof.Shape.rhsOk_call_inv arrEnc hCallOk
                                    have hValsLit := Fir.Proof.Shape.argsSound hρ _ _ _ hArgsOk hArgsLit
                                    have hMOk : ValOk cert arrEnc (fsc.var x) (.lit (.nat m)) :=
                                      hRetImp _ (callSound_checked hchecked hValsLit hCalOrig)
                                    set ρ₁ : Env := ρ.insert x (.lit (.nat m))
                                    have hρ₁ : EnvOk cert arrEnc fsc ρ₁ := Fir.Proof.Shape.envOk_insert hρ hMOk
                                    have hb₁ : EnvBound (x :: bound) ρ₁ := envBound_insert hb x (.lit (.nat m))
                                    have hSubstEval : ∀ arg : Arg, (substX arg).eval ρ₁ = arg.eval ρ₁ := by
                                      intro arg
                                      cases arg with
                                      | var v =>
                                        dsimp only [substX]
                                        by_cases hvx : v = x
                                        · subst hvx
                                          simp [Arg.eval, ρ₁, IxCC.Src.NatMap.get?_insert_self]
                                        · have hne : (Arg.var v == Arg.var x) = false :=
                                            beq_eq_false_iff_ne.mpr fun h => hvx (Arg.var.inj h)
                                          simp [hne]
                                      | lit _ | erased => rfl
                                    have hScSubst : ∀ arg : Arg, scopedArg (x :: bound) arg = true →
                                        scopedArg (x :: bound) (substX arg) = true := by
                                      intro arg hA
                                      cases arg with
                                      | var v => dsimp only [substX]; split <;> first | rfl | exact hA
                                      | lit _ | erased => rfl
                                    simp only [scopedRhs, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hScPrim
                                    have hScSubRhs : scopedRhs (x :: bound) (.prim op [substX a, substX b]) = true := by
                                      simp only [scopedRhs, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
                                      exact ⟨hScSubst a hScPrim.1, hScSubst b hScPrim.2⟩
                                    have hPrimEq : evalRhs P ρ₁ (.prim op [a, b]) = .ok (.ctor ci []) := by
                                      have h1 : evalRhs P ρ₁ (.prim op [a, b]) = evalRhs P ρ₁ (.prim op [substX a, substX b]) := by
                                        simp only [evalRhs, evalArgs, hSubstEval a, hSubstEval b]
                                      rw [h1, ← evalRhs_foldOversizedNatCmpRhs_scoped (hR.envOk hρ₁) hb₁ hScSubRhs, hFoldEq]
                                      simp [evalRhs, evalArgs, hCiAr]
                                    set ρ₂ : Env := ρ₁.insert y (.ctor ci [])
                                    have hb₂ : EnvBound (y :: x :: bound) ρ₂ := envBound_insert hb₁ y (.ctor ci [])
                                    rw [Fir.eval_bind_ctor] at hEv
                                    simp only [evalRhs, evalArgs, hCiAr, List.length_nil,
                                      ↓reduceIte, IxCC.Sem.Result.bind_ok] at hEv
                                    have hEvCongr : Fir.eval P_ov k ρ₂ J' (foldOversizedNatCmpCode P fsh k') = .ok v := by
                                      rw [← hEv]
                                      apply GuessLowerProof.eval_congr_unused (x := x)
                                      · intro u hux
                                        by_cases huy : u = y
                                        · subst huy; simp [ρ₂, IxCC.Src.NatMap.get?_insert_self]
                                        · simp only [ρ₂, ρ₁, IxCC.Src.NatMap.get?_insert_ne _ _ huy,
                                            IxCC.Src.NatMap.get?_insert_ne _ _ hux]
                                      · exact codeReadsVar_foldOversizedNatCmpCode P fsh x k' hNoX
                                    have hOrigK' := hBodyAfter true (x :: bound) ρ₁ y (.prim op [a, b]) k'
                                      (foldOversizedNatCmpCode P fsh k') (.ctor ci [])
                                      (by simp only [Code.size] at hle; omega) hρ₁ hK1Ok hPrimEq
                                      ⟨hb₂, hJS, hScK', rfl, hJR⟩ hEvCongr
                                    rw [Fir.eval_bindCall, hArgsLit]; simp only [IxCC.Sem.Result.ofOption,
                                      IxCC.Sem.Result.bind_ok, hCalOrig]
                                    rw [Fir.eval_bind_prim, hPrimEq]
                                    exact hOrigK'
                                  | cons _ _ => cases hFold
                                | arg _ | proj _ _ _ | prim _ _ | call _ _ => rw [hFoldEq] at hFold; cases hFold
                              | str _ => cases hCallRest
                            | ctor _ _ | erased => cases hCallRest
                          | timeout | resource _ | trap | stuck => rw [hCalClosed] at hCallRest; cases hCallRest
                      | none =>
                        simp only [hStep] at hle hEv
                        cases hOk with
                        | bind hCallOk hK1Ok =>
                          simp only [scopedCode, Bool.and_eq_true] at hSc
                          obtain ⟨_, hScPrim, hScK'⟩ := hSc
                          have hCont : ∀ rv, ValOk cert arrEnc (fsc.var x) rv →
                              Fir.eval P_ov k (ρ.insert x rv) J'
                                (.bind y (foldOversizedNatCmpRhs P fsh (.prim op [a, b]))
                                  (foldOversizedNatCmpCode P fsh k')) = .ok v →
                              Fir.eval P (k + closedCallFuel) (ρ.insert x rv) J
                                (.bind y (.prim op [a, b]) k') = .ok v := by
                            intro rv hRvOk hEv1
                            set ρ₁ : Env := ρ.insert x rv
                            have hρ₁ := Fir.Proof.Shape.envOk_insert hρ hRvOk
                            have hb₁ := envBound_insert hb x rv
                            rw [eval_bind_nonCall (hnrFold _ (by intro _ _ h; cases h)),
                              evalRhs_same_meta hK hC ρ₁,
                              evalRhs_foldOversizedNatCmpRhs_scoped (hR.envOk hρ₁) hb₁ hScPrim] at hEv1
                            rw [Fir.eval_bind_prim]
                            cases hEvP : evalRhs P ρ₁ (.prim op [a, b]) with
                            | ok rvy =>
                              rw [hEvP] at hEv1
                              simp only [IxCC.Sem.Result.bind_ok] at hEv1 ⊢
                              exact hBodyAfter true (x :: bound) ρ₁ y (.prim op [a, b]) k'
                                (foldOversizedNatCmpCode P fsh k') rvy
                                (by simp only [Code.size] at hle; omega) hρ₁ hK1Ok hEvP
                                ⟨envBound_insert hb₁ y rvy, hJS, hScK', rfl, hJR⟩ hEv1
                            | timeout | resource _ | trap | stuck =>
                              rw [hEvP] at hEv1; simp [IxCC.Sem.Result.bind] at hEv1
                          rcases foldSmallClosedCallRhs_cases P fsh x g as with
                            hUnch | ⟨vsLit, m, hLit, hCalClosed, hFolded⟩
                          · rw [hUnch] at hEv
                            rw [Fir.eval_bindCall] at hEv ⊢
                            cases hArgs : evalArgs ρ as with
                            | none => simp [hArgs, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind] at hEv
                            | some vsArgs =>
                              simp only [hArgs, IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok] at hEv ⊢
                              cases hCalOv : evalCall P_ov k g vsArgs with
                              | ok rv =>
                                simp only [hCalOv, IxCC.Sem.Result.bind_ok] at hEv
                                obtain ⟨hArgsOk, hRetImp⟩ := Fir.Proof.Shape.rhsOk_call_inv arrEnc hCallOk
                                have hValsArgs := Fir.Proof.Shape.argsSound hρ _ _ _ hArgsOk hArgs
                                have hCalOrig := hCall g vsArgs rv hValsArgs hCalOv
                                rw [hCalOrig, IxCC.Sem.Result.bind_ok]
                                exact hCont rv (hRetImp rv (callSound_checked hchecked hValsArgs hCalOrig)) hEv
                              | timeout | resource _ | trap | stuck =>
                                rw [hCalOv] at hEv; simp [IxCC.Sem.Result.bind] at hEv
                          · rw [hFolded, Fir.eval_bind_arg] at hEv
                            simp only [evalRhs, Arg.eval, IxCC.Sem.Result.ofOption,
                              IxCC.Sem.Result.bind_ok] at hEv
                            have hArgsLit : evalArgs ρ as = some vsLit := litNatArgs?_eval hLit
                            have hCalOrig : evalCall P (k + closedCallFuel) g vsLit = .ok (.lit (.nat m)) :=
                              evalCall_mono_ok (by unfold smallClosedCallFuel closedCallFuel; omega) hCalClosed
                            obtain ⟨hArgsOk, hRetImp⟩ := Fir.Proof.Shape.rhsOk_call_inv arrEnc hCallOk
                            have hValsLit := Fir.Proof.Shape.argsSound hρ _ _ _ hArgsOk hArgsLit
                            have hMOk : ValOk cert arrEnc (fsc.var x) (.lit (.nat m)) :=
                              hRetImp _ (callSound_checked hchecked hValsLit hCalOrig)
                            rw [Fir.eval_bindCall, hArgsLit]
                            simp only [IxCC.Sem.Result.ofOption, IxCC.Sem.Result.bind_ok, hCalOrig]
                            exact hCont (.lit (.nat m)) hMOk hEv
                    · exact hDefaultCall rfl
                  | arg _ | ctor _ _ | proj _ _ _ | call _ _ => exact hDefaultCall rfl
                | jp _ _ _ _ _ | jmp _ _ | case _ _ _ | ret _ | tcall _ _ | trap => exact hDefaultCall rfl
              | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
                simp only [scopedCode, Bool.and_eq_true] at hSc
                exact hPlainBind x _ (foldOversizedNatCmpRhs P fsh _) kBody
                  (foldOversizedNatCmpCode P fsh kBody)
                  (by intro _ _ h; cases h) (hnrFold _ (by intro _ _ h; cases h)) rfl
                  (by simp only [foldOversizedNatCmpCode]
                      first | rfl | (congr 1; exact foldSmallClosedCallRhs_nonCall P fsh x (hnrFold _ (by intro _ _ h; cases h))))
                  ((evalRhs_same_meta hK hC ρ _).trans (evalRhs_foldOversizedNatCmpRhs_scoped (hR.envOk hρ) hb hSc.1))
                  ⟨hb, hJS, hSc.2, rfl, hJR⟩
            | jp j ps isRec b kBody =>
              simp only [foldOversizedNatCmpCode] at hle hEv
              cases hOk with
              | jp hPOk hBOk hKOk =>
                simp only [scopedCode, Bool.and_eq_true] at hSc
                rw [Fir.eval.eq_def] at hEv ⊢
                dsimp only at hEv ⊢
                refine ih.1 true fsh fsc bound ρ _ _ kBody (foldOversizedNatCmpCode P fsh kBody) v ?_ hR hρ
                  (.cons hR hρ hPOk hBOk hJ) hKOk ⟨hb, .cons hb hSc.1 hJS, hSc.2, rfl, .cons hJR⟩ hEv
                simp only [jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte, Code.size] at hle ⊢
                omega
            | jmp j as =>
              simp only [foldOversizedNatCmpCode] at hle hEv
              cases hOk with
              | jmp hArgsOk =>
                rw [Fir.eval.eq_def] at hEv ⊢
                dsimp only at hEv ⊢
                split at hEv
                · next e' rest' vsArgs hL' hArgs =>
                  obtain ⟨e, rest, hL, rfl, hJRrest⟩ := jStackRel_lookupJ hJR hL'
                  split
                  · next e0 rest0 vs0 hL0 hArgs0 =>
                    rw [hL] at hL0; cases hL0
                    rw [hArgs] at hArgs0; cases hArgs0
                    split at hEv
                    · next hlen =>
                      simp only [hlen, ↓reduceIte]
                      obtain ⟨fsE, hRE, heId, heEnv, heP, heB, hRestOk⟩ := JStackRefines.lookupJ hJ hL
                      obtain ⟨⟨ebnd, heBnd, heSc⟩, hJSrest⟩ := jStackScoped_lookupJ hJS hL
                      have hValsArgs : ValsOk cert arrEnc (fsE.join j) vsArgs := by
                        rw [hRE.join j, ← hR.join j]; exact Fir.Proof.Shape.argsSound hρ _ _ _ hArgsOk hArgs
                      have hEnvBody := Fir.Proof.Shape.envOk_bindAll _ _ _ _ heEnv heP hValsArgs
                      have hBndBody := envBound_bindAll heBnd hlen
                      have hAfterOk := jStackRefines_after hRE heEnv (heId.symm ▸ heP) heB hRestOk
                      have hAfterSc := jStackScoped_after heBnd heSc hJSrest
                      have hAfterRel := jStackRel_after (e := e) hJRrest
                      split at hEv
                      · next hch =>
                        dsimp only at hch
                        simp only [hch]
                        cases k with
                        | zero => simp at hEv
                        | succ k' =>
                          have hkEq : k' + 1 + closedCallFuel = (k' + closedCallFuel) + 1 := by omega
                          rw [hkEq]
                          exact (ihK k' (Nat.lt_succ_self k')).2.1
                            ((foldOversizedNatCmpCode P fsh e.body).size + jweight ({ e with body := foldOversizedNatCmpCode P fsh e.body }.after rest'))
                            true fsh fsE (e.params ++ ebnd) _ _ _ e.body (foldOversizedNatCmpCode P fsh e.body) v
                            (Nat.le_refl _) hRE hEnvBody hAfterOk heB ⟨hBndBody, hAfterSc, heSc, rfl, hAfterRel⟩ hEv
                      · next hch =>
                        dsimp only at hch
                        simp only [hch]
                        have hm := Fir.jump_measure hL' (by simpa using hch)
                        exact ih.1 true fsh fsE (e.params ++ ebnd) _ _ _ e.body
                          (foldOversizedNatCmpCode P fsh e.body) v
                          (by simp only [Code.size] at hle hm; omega) hRE hEnvBody hAfterOk heB
                          ⟨hBndBody, hAfterSc, heSc, rfl, hAfterRel⟩ hEv
                    · simp at hEv
                  · next hContra => exact absurd hArgs (hContra e rest vsArgs hL)
                · cases hEv
            | case x alts d =>
              simp only [foldOversizedNatCmpCode] at hle hEv
              cases hOk with
              | case hAOk hDOk =>
                simp only [scopedCode, Bool.and_eq_true] at hSc
                rw [Fir.eval.eq_def] at hEv ⊢
                dsimp only at hEv ⊢
                cases hx : ρ.get? x with
                | none => simp [hx] at hEv
                | some vx =>
                  simp only [hx, hK] at hEv ⊢
                  cases hct : vx.asCtor P.known with
                  | none => simp [hct] at hEv
                  | some kf =>
                    simp only [hct] at hEv ⊢
                    exact ih.2 true fsh fsc bound ρ J J' kf.1 alts (foldOversizedNatCmpAlts P fsh alts)
                      d (foldOversizedNatCmpOpt P fsh d) v
                      (by simp only [Code.size] at hle; omega) hR hρ hJ
                      (fun _ hmem => ⟨fsc, hR, hρ, codeOk_of_altsOk_mem hAOk hmem⟩) hDOk
                      ⟨hb, hJS, hSc.1.2, hSc.2, rfl, rfl, hJR⟩ hEv
            | ret a => simp only [foldOversizedNatCmpCode] at hEv; rw [Fir.eval.eq_def] at hEv ⊢; exact hEv
            | tcall g as =>
              simp only [foldOversizedNatCmpCode] at hEv
              cases hOk with
              | tcall hArgsOk _ =>
                rw [Fir.eval.eq_def] at hEv ⊢
                dsimp only at hEv ⊢
                cases hArgs : evalArgs ρ as with
                | none => simp [hArgs] at hEv
                | some vsArgs =>
                  simp only [hArgs] at hEv ⊢
                  exact hCall g vsArgs v (Fir.Proof.Shape.argsSound hρ _ _ _ hArgsOk hArgs) hEv
            | trap => simp only [foldOversizedNatCmpCode] at hEv; rw [Fir.eval.eq_def] at hEv; cases hEv
        · intro folded fsh fsc bound ρ J J' key alts alts' d d' v hle hR hρ hJ hAOk hDOk hRel hEv
          cases alts with
          | nil =>
            have hNil : alts' = [] := by
              cases folded
              · exact hRel.1
              · exact hRel.2.2.2.2.1
            subst hNil
            rw [evalAlts.eq_def] at hEv ⊢
            dsimp only at hEv ⊢
            cases d with
            | none =>
              have hNone : d' = none := by
                cases folded
                · exact hRel.2.1
                · exact hRel.2.2.2.2.2.1
              subst hNone; cases hEv
            | some body =>
              cases hDOk with
              | present hBOk =>
                cases folded with
                | false =>
                  obtain ⟨_, hEqD, hEqJ⟩ := hRel
                  subst d'; subst J'
                  exact ih.1 false fsh fsc bound ρ J J body body v
                    (by simp only [Code.altsSize, Code.optSize] at hle; omega) hR hρ hJ hBOk
                    ⟨rfl, rfl⟩ hEv
                | true =>
                  obtain ⟨hb, hJS, _, hScD, _, hEqD, hJR⟩ := hRel
                  subst hEqD
                  exact ih.1 true fsh fsc bound ρ J J' body (foldOversizedNatCmpCode P fsh body) v
                    (by simp only [Code.altsSize, Code.optSize, foldOversizedNatCmpOpt] at hle; omega)
                    hR hρ hJ hBOk ⟨hb, hJS, hScD, rfl, hJR⟩ hEv
          | cons alt rest =>
            cases alt with
            | mk key' body =>
              have hRestMem : ∀ b, Alt.mk key b ∈ rest → ∃ fsa, ShapesRefine cert arrEnc fsa fsh ∧
                  EnvOk cert arrEnc fsa ρ ∧ CodeOk P cert fsa b :=
                fun b hb => hAOk b (List.mem_cons_of_mem _ hb)
              have hHead : key' = key → ∃ fsa, ShapesRefine cert arrEnc fsa fsh ∧
                  EnvOk cert arrEnc fsa ρ ∧ CodeOk P cert fsa body := fun hEqK =>
                hAOk body (by rw [← hEqK]; exact List.mem_cons.mpr (.inl rfl))
              cases folded with
              | false =>
                obtain ⟨hEqA, hEqD, hEqJ⟩ := hRel
                subst alts'; subst d'; subst J'
                rw [evalAlts.eq_def] at hEv ⊢
                dsimp only at hEv ⊢
                split at hEv
                · next hkEq =>
                  simp only [hkEq, ↓reduceIte]
                  obtain ⟨fsa, hRa, hρa, hBOk⟩ := hHead (by simpa using hkEq)
                  exact ih.1 false fsh fsa bound ρ J J body body v
                    (by simp only [Code.altsSize] at hle; omega) hRa hρa hJ hBOk ⟨rfl, rfl⟩ hEv
                · next hkNe =>
                  simp only [hkNe, ↓reduceIte]
                  exact ih.2 false fsh fsc bound ρ J J key rest rest d d v
                    (by have := Code.size_pos body; simp only [Code.altsSize] at hle; omega)
                    hR hρ hJ hRestMem hDOk ⟨rfl, rfl, rfl⟩ hEv
              | true =>
                obtain ⟨hb, hJS, hScA, hScD, hEqA, hEqD, hJR⟩ := hRel
                subst hEqA hEqD
                simp only [scopedAlts, Bool.and_eq_true] at hScA
                simp only [foldOversizedNatCmpAlts] at hle hEv
                rw [evalAlts.eq_def] at hEv ⊢
                dsimp only at hEv ⊢
                split at hEv
                · next hkEq =>
                  simp only [hkEq, ↓reduceIte]
                  obtain ⟨fsa, hRa, hρa, hBOk⟩ := hHead (by simpa using hkEq)
                  exact ih.1 true fsh fsa bound ρ J J' body (foldOversizedNatCmpCode P fsh body) v
                    (by simp only [Code.altsSize] at hle; omega) hRa hρa hJ hBOk
                    ⟨hb, hJS, hScA.1, rfl, hJR⟩ hEv
                · next hkNe =>
                  simp only [hkNe, ↓reduceIte]
                  exact ih.2 true fsh fsc bound ρ J J' key rest (foldOversizedNatCmpAlts P fsh rest)
                    d (foldOversizedNatCmpOpt P fsh d) v
                    (by have := Code.size_pos (foldOversizedNatCmpCode P fsh body); simp only [Code.altsSize] at hle; omega)
                    hR hρ hJ hRestMem hDOk ⟨hb, hJS, hScA.2, hScD, rfl, rfl, hJR⟩ hEv
    exact ⟨fun n => (hInner n).1, fun n => (hInner n).2⟩

/-- **Whole-program backward soundness of `GuessLower.foldOversizedNatCmp`**:
under `Fir.Shape.check P cert = true` and `scopedProgram P = true`, every accepted call of
`foldOversizedNatCmp P cert` at clock `k` lifts to `P` at clock `k + closedCallFuel`. -/
theorem evalCall_foldOversizedNatCmp_backward
    {P : Program} {cert : ShapeCert}
    (hchk : Fir.Shape.check P cert = true)
    (hscope : scopedProgram P = true)
    {k : Nat} {f : FunId} {vs : List Fir.Val} {v : Fir.Val}
    (hvs : ValsOk cert arrEnc (cert.fn f).params vs)
    (hcall : evalCall (foldOversizedNatCmp P cert) k f vs = .ok v) :
    evalCall P (k + closedCallFuel) f vs = .ok v :=
  (foldOversizedNatCmp_backward_aux (Fir.Proof.Shape.check_checked hchk) hscope k).1 f vs v hvs hcall

/-! ## Concrete Controls for `foldSmallClosedCallRhs` & Axiom Lock -/

private def samplePow2Fun : Fun :=
  { key := .const 0 []
    params := [(0, .tobj)]
    vars := 2
    body := .bind 1 (.prim .natPow [.lit (.nat 2), .var 0]) (.ret (.var 1)) }

private def samplePow2Prog : Program :=
  { funs := IxCC.Src.NatMap.leaf.insert 0 samplePow2Fun
    size := 1
    exports := [0]
    ctors := []
    known := default }

private def samplePow2Fsh : FunShapes :=
  { params := [.nat]
    ret := .nat
    vars := (IxCC.Src.NatMap.leaf.insert 0 Shape.nat).insert 1 Shape.nat }

-- Positive control: closed literal call `(fun w => 2 ^ w) 32` folds to `4294967296`.
#guard foldSmallClosedCallRhs samplePow2Prog samplePow2Fsh 1 (.call 0 [.lit (.nat 32)]) ==
  .arg (.lit (.nat 4294967296))
-- Negative control: closed literal call `(fun w => 2 ^ w) 64` (≥ 2^56) stays unfolded.
#guard foldSmallClosedCallRhs samplePow2Prog samplePow2Fsh 1 (.call 0 [.lit (.nat 64)]) ==
  .call 0 [.lit (.nat 64)]

/-- info: 'IxCC.AiurBackend.ConstFoldProof.evalCall_foldOversizedNatCmp_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_foldOversizedNatCmp_backward

end IxCC.AiurBackend.ConstFoldProof
