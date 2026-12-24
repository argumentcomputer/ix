import IxCC.Cfg.Rc.Proof.NatCtorFree
import IxCC.Cfg.Rc.Proof.NatCells.Library
import IxCC.Cfg.Rc.Raw

/-! # The calls, tail calls and primitives of a lowered function come from its body

`Cfg.Rc.lowerFunction limit f fd body` lowers the skeleton of the owned body `body`. Every call
below `limit` of an emitted instruction, every tail call of an emitted terminator, and every
primitive binding of an emitted instruction is one of the erased body `Own.Plain.eraseCode body`
(`lowerFunction_from`): the skeleton's own calls are the markers, at `limit` and above.

`HasBind c x r` says that `x := r` is a binding of `c`; it is read off by `AllBinds`
(`AllBinds.of_hasBind`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg IxCC.Cfg.Rc
open IxCC.Own.Plain (eraseCode eraseAlts eraseOpt)
open IxCC.Cfg.Rc.Raw (calleesCode calleesAlts calleesOpt)

/-! ## A binding of a body -/

/-- `x := r` is a binding of a body, in any join point, arm or default (the positions `AllBinds`
quantifies over). -/
inductive HasBind : Fir.Code → Fir.Var → Fir.Rhs → Prop
  | here {x : Fir.Var} {r : Fir.Rhs} {k : Fir.Code} : HasBind (.bind x r k) x r
  | bind {y : Fir.Var} {r' : Fir.Rhs} {k : Fir.Code} {x : Fir.Var} {r : Fir.Rhs} :
      HasBind k x r → HasBind (.bind y r' k) x r
  | jpBody {j : Fir.JoinId} {ps : List Fir.Var} {rec : Bool} {b k : Fir.Code} {x : Fir.Var}
      {r : Fir.Rhs} : HasBind b x r → HasBind (.jp j ps rec b k) x r
  | jpCont {j : Fir.JoinId} {ps : List Fir.Var} {rec : Bool} {b k : Fir.Code} {x : Fir.Var}
      {r : Fir.Rhs} : HasBind k x r → HasBind (.jp j ps rec b k) x r
  | alt {y : Fir.Var} {alts : List Fir.Alt} {d : Option Fir.Code} {a : Fir.Alt} {x : Fir.Var}
      {r : Fir.Rhs} : a ∈ alts → HasBind a.body x r → HasBind (.case y alts d) x r
  | dflt {y : Fir.Var} {alts : List Fir.Alt} {c : Fir.Code} {x : Fir.Var} {r : Fir.Rhs} :
      HasBind c x r → HasBind (.case y alts (some c)) x r

/-- What `AllBinds p` says of every binding of a body. -/
theorem _root_.IxCC.Cfg.Rc.NatCells.AllBinds.of_hasBind {p : Fir.Var → Fir.Rhs → Prop}
    {c : Fir.Code} {x : Fir.Var} {r : Fir.Rhs} (ha : NatCells.AllBinds p c) (h : HasBind c x r) :
    p x r := by
  induction h with
  | here => cases ha with | bind hp _ => exact hp
  | bind _ ih => cases ha with | bind _ hk => exact ih hk
  | jpBody _ ih => cases ha with | jp hb _ => exact ih hb
  | jpCont _ ih => cases ha with | jp _ hk => exact ih hk
  | alt hm _ ih => cases ha with | case hs _ => exact ih (hs _ hm)
  | dflt _ ih => cases ha with | case _ hd => exact ih (hd _ rfl)

/-! ## Tail calls of a lowered function -/

section lowering
open Cfg.Lower

mutual
/-- Every tail call of Own code is to a function satisfying `T`. -/
def TcallsOk (T : Fir.FunId → Prop) : Own.Code → Prop
  | .bind _ _ k => TcallsOk T k
  | .jp _ _ _ _ b k => TcallsOk T b ∧ TcallsOk T k
  | .case _ alts d => TcallsAltsOk T alts ∧ TcallsOptOk T d
  | .tcall g _ => T g
  | .jmp .. | .ret _ | .trap => True
def TcallsAltsOk (T : Fir.FunId → Prop) : List Own.Alt → Prop
  | [] => True
  | .mk _ b :: rest => TcallsOk T b ∧ TcallsAltsOk T rest
def TcallsOptOk (T : Fir.FunId → Prop) : Option Own.Code → Prop
  | none => True
  | some c => TcallsOk T c
end

/-- Every emitted block's tail call is to a function satisfying `T`. -/
def OutTermsOk (T : Fir.FunId → Prop) (out : Out) : Prop :=
  ∀ l b, out.get? l = some b → ∀ g as, b.term = .tcall g as → T g

theorem finish_terms {T : Fir.FunId → Prop} {out : Out} {cur : BlockId}
    {params : List (Fir.Var × Own.PSig)} {acc : List Instr} {t : Term} (ho : OutTermsOk T out)
    (ht : ∀ g as, t = .tcall g as → T g) : OutTermsOk T (finish out cur params acc t) := by
  intro l b hb g as hg
  unfold finish at hb
  rw [Src.NatMap.get?_insert] at hb
  split at hb
  · simp only [Option.some.injEq] at hb
    subst hb
    exact ht g as hg
  · exact ho l b hb g as hg

mutual
theorem code_terms {T : Fir.FunId → Prop} (self : Fir.FunId) :
    ∀ (J : JScope) (cur : BlockId) (params : List (Fir.Var × Own.PSig)) (acc : List Instr)
      (next : BlockId) (out : Out) (c : Own.Code),
      TcallsOk T c → OutTermsOk T out →
      OutTermsOk T (Lower.code self J cur params acc next out c)
  | J, cur, params, acc, next, out, .bind x r k, hc, ho => by
    simp only [TcallsOk] at hc
    simp only [Lower.code]
    exact code_terms self J cur params _ next out k hc ho
  | J, cur, params, acc, next, out, .jp j ps φ r b k, hc, ho => by
    simp only [TcallsOk] at hc
    simp only [Lower.code]
    exact code_terms self _ _ _ [] _ _ b hc.1
      (code_terms self _ cur params acc next out k hc.2 ho)
  | J, cur, params, acc, next, out, .jmp j args, _, ho => by
    simp only [Lower.code]
    split
    · exact finish_terms ho (fun _ _ e => by cases e)
    · exact finish_terms ho (fun _ _ e => by cases e)
  | J, cur, params, acc, next, out, .case x alts d, hc, ho => by
    simp only [TcallsOk] at hc
    have h₂ := arms_terms self J next _ alts hc.1
      (finish_terms (cur := cur) (params := params) (acc := acc) (t := .switch x (armEdges next alts)
        (d.map fun _ => ({ target := next + countAlts alts } : Edge))) ho
        (fun _ _ e => by cases e))
    cases d with
    | none =>
      rw [Lower.code.eq_def]
      exact h₂
    | some c =>
      simp only [TcallsOptOk] at hc
      rw [Lower.code.eq_def]
      exact code_terms self J _ [] [] _ _ c hc.2 h₂
  | J, cur, params, acc, next, out, .ret a, _, ho => by
    simp only [Lower.code]
    exact finish_terms ho (fun _ _ e => by cases e)
  | J, cur, params, acc, next, out, .tcall f args, hc, ho => by
    simp only [TcallsOk] at hc
    simp only [Lower.code]
    split
    · exact finish_terms ho (fun _ _ e => by cases e)
    · exact finish_terms ho (fun _ _ e => by cases e; exact hc)
  | J, cur, params, acc, next, out, .trap, _, ho => by
    simp only [Lower.code]
    exact finish_terms ho (fun _ _ e => by cases e)

theorem arms_terms {T : Fir.FunId → Prop} (self : Fir.FunId) :
    ∀ (J : JScope) (next : BlockId) (out : Out) (alts : List Own.Alt),
      TcallsAltsOk T alts → OutTermsOk T out → OutTermsOk T (Lower.arms self J next out alts)
  | _, _, _, [], _, ho => by simp only [Lower.arms]; exact ho
  | J, next, out, .mk _ b :: as, ha, ho => by
    simp only [TcallsAltsOk] at ha
    simp only [Lower.arms]
    exact arms_terms self J _ _ as ha.2 (code_terms self J next [] [] (next + 1) out b ha.1 ho)
end

/-- Every tail call ending a block of a lowered function is one of its body's tail calls. -/
theorem function_terms {T : Fir.FunId → Prop} (f : Fir.FunId) (fd : Own.Fun)
    (h : TcallsOk T fd.body) :
    ∀ b ∈ (Lower.function f fd).blocks, ∀ g as, b.term = .tcall g as → T g := by
  intro b hb g as hg
  simp only [Lower.function, List.mem_map] at hb
  obtain ⟨l, _, rfl⟩ := hb
  have ho := code_terms f [] 0 (fd.params.zip fd.sig.params) [] 1 .leaf fd.body h
    (fun _ _ hb => by simp [Src.NatMap.get?] at hb)
  simp only [Src.NatMap.getD] at hg
  cases hl : (Lower.code f [] 0 (fd.params.zip fd.sig.params) [] 1 .leaf fd.body).get? l with
  | none => rw [hl] at hg; cases hg
  | some b' => rw [hl] at hg; exact ho l b' hl g as hg

end lowering

/-! ## The skeleton of an owned body -/

/-- An instruction whose call, if below `limit`, is to a function of `C`, and whose primitive
binding is in `B`. -/
def InstrFrom (limit : Nat) (C : Fir.FunId → Prop) (B : Fir.Var → Fir.Rhs → Prop) (i : Instr) :
    Prop :=
  (∀ x g as, i = .bind x (.fir (.call g as)) → g < limit → C g) ∧
  (∀ x op as, i = .bind x (.fir (.prim op as)) → B x (.prim op as))

theorem instrFrom_call {limit : Nat} {C : Fir.FunId → Prop} {B : Fir.Var → Fir.Rhs → Prop}
    {y g : Nat} {as : List Fir.Arg} (hg : limit ≤ g) :
    InstrFrom limit C B (.bind y (.fir (.call g as))) := by
  refine ⟨fun _ _ _ e h => ?_, fun _ _ _ e => ?_⟩
  · simp only [Instr.bind.injEq, Own.Rhs.fir.injEq, Fir.Rhs.call.injEq] at e
    obtain ⟨-, rfl, -⟩ := e
    exact absurd h (Nat.not_lt.mpr hg)
  · simp at e

theorem instrFrom_marker {limit : Nat} {C : Fir.FunId → Prop} {B : Fir.Var → Fir.Rhs → Prop}
    {y : Nat} (a : Action) : InstrFrom limit C B (.bind y (markerRhs limit a)) := by
  cases a <;> (simp only [markerRhs]; exact instrFrom_call (by omega))

theorem instrFrom_imm {limit : Nat} {C : Fir.FunId → Prop} {B : Fir.Var → Fir.Rhs → Prop}
    {x : Nat} {r : Fir.Rhs} (hc : ∀ g as, r = .call g as → C g)
    (hb : ∀ op as, r = .prim op as → B x r) : InstrFrom limit C B (.bind x (Own.immRhs r)) := by
  refine ⟨fun _ g as e _ => ?_, fun _ op as e => ?_⟩
  · cases r <;> simp only [Own.immRhs, Instr.bind.injEq, Own.Rhs.fir.injEq, reduceCtorEq,
      and_false, Fir.Rhs.call.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact hc _ _ rfl
  · cases r <;> simp only [Own.immRhs, Instr.bind.injEq, Own.Rhs.fir.injEq, reduceCtorEq,
      and_false, Fir.Rhs.prim.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact hb _ _ rfl

theorem calleesCode_bind {g x : Nat} {r : Fir.Rhs} {k : Fir.Code} (h : g ∈ calleesCode k) :
    g ∈ calleesCode (.bind x r k) := by
  cases r <;> simp [calleesCode, h]

section skeleton
variable {limit : Nat} {ctors : List Lam.CtorInfo} {C : Fir.FunId → Prop}
  {B : Fir.Var → Fir.Rhs → Prop}

mutual
theorem skeleton_from : ∀ (first : Nat) (c : Own.Plain.Code) (sb : Nat),
    (∀ g ∈ calleesCode (eraseCode c), C g) → (∀ x r, HasBind (eraseCode c) x r → B x r) →
    BindsOk (InstrFrom limit C B) (skeleton limit first c ctors sb) ∧
      TcallsOk C (skeleton limit first c ctors sb)
  | first, .act a k, sb, hc, hb => by
    simp only [skeleton, BindsOk, TcallsOk]
    obtain ⟨h1, h2⟩ := skeleton_from (first + 1) k sb hc hb
    exact ⟨⟨instrFrom_marker a, h1⟩, h2⟩
  | first, .bind x r k, sb, hc, hb => by
    simp only [skeleton, BindsOk, TcallsOk]
    simp only [eraseCode] at hc hb
    obtain ⟨h1, h2⟩ := skeleton_from first k sb (fun g hg => hc g (calleesCode_bind hg))
      (fun y r' h => hb y r' (.bind h))
    refine ⟨⟨instrFrom_imm (fun g as e => hc g ?_) (fun _ _ _ => hb x r .here), h1⟩, h2⟩
    subst e
    simp [calleesCode]
  | first, .reset s x ctor fields uniq k, sb, hc, hb => by
    simp only [skeleton, BindsOk, TcallsOk]
    simp only [eraseCode] at hc hb
    obtain ⟨h1, h2⟩ := skeleton_from first k sb hc hb
    exact ⟨⟨instrFrom_call (by omega), h1⟩, h2⟩
  | first, .reuse x s ctor args uniq k, sb, hc, hb => by
    simp only [skeleton, BindsOk, TcallsOk]
    simp only [eraseCode] at hc hb
    obtain ⟨h1, h2⟩ := skeleton_from first k sb (fun g hg => hc g (calleesCode_bind hg))
      (fun y r' h => hb y r' (.bind h))
    exact ⟨⟨instrFrom_call (by omega), h1⟩, h2⟩
  | first, .dropSlot s k, sb, hc, hb => by
    simp only [skeleton, BindsOk, TcallsOk]
    simp only [eraseCode] at hc hb
    obtain ⟨h1, h2⟩ := skeleton_from (first + 1) k sb hc hb
    exact ⟨⟨instrFrom_marker _, h1⟩, h2⟩
  | first, .ensureUnique dst src k, sb, hc, hb => by
    simp only [skeleton, BindsOk, TcallsOk]
    simp only [eraseCode] at hc hb
    obtain ⟨h1, h2⟩ := skeleton_from first k sb (fun g hg => hc g (calleesCode_bind hg))
      (fun y r' h => hb y r' (.bind h))
    exact ⟨⟨instrFrom_call (by omega), h1⟩, h2⟩
  | first, .jp j ps captured rec b k, sb, hc, hb => by
    simp only [skeleton, BindsOk, TcallsOk]
    simp only [eraseCode] at hc hb
    obtain ⟨b1, b2⟩ := skeleton_from _ b sb
      (fun g hg => hc g (by simp [calleesCode, hg])) (fun y r' h => hb y r' (.jpBody h))
    obtain ⟨k1, k2⟩ := skeleton_from _ k sb
      (fun g hg => hc g (by simp [calleesCode, hg])) (fun y r' h => hb y r' (.jpCont h))
    exact ⟨⟨b1, k1⟩, b2, k2⟩
  | first, .case x alts d, sb, hc, hb => by
    simp only [skeleton, BindsOk, TcallsOk]
    simp only [eraseCode] at hc hb
    obtain ⟨a1, a2⟩ := skeletonAlts_from first alts sb
      (fun g hg => hc g (by simp [calleesCode, hg])) (fun a ha y r' h => hb y r' (.alt ha h))
    obtain ⟨d1, d2⟩ := skeletonOpt_from (first + actionCountAlts alts) d sb
      (fun g hg => hc g (by simp [calleesCode, hg]))
      (fun c hd y r' h => by
        cases d with
        | none => cases hd
        | some c' =>
          simp only [eraseOpt, Option.some.injEq] at hd
          subst hd
          exact hb y r' (.dflt h))
    exact ⟨⟨a1, d1⟩, a2, d2⟩
  | _, .jmp _ _, _, _, _ => by simp only [skeleton, BindsOk, TcallsOk]; exact ⟨trivial, trivial⟩
  | _, .ret _, _, _, _ => by simp only [skeleton, BindsOk, TcallsOk]; exact ⟨trivial, trivial⟩
  | _, .tcall g _, _, hc, _ => by
    simp only [skeleton, BindsOk, TcallsOk]
    exact ⟨trivial, hc g (by simp [eraseCode, calleesCode])⟩
  | _, .trap, _, _, _ => by simp only [skeleton, BindsOk, TcallsOk]; exact ⟨trivial, trivial⟩

theorem skeletonAlts_from : ∀ (first : Nat) (alts : List Own.Plain.Alt) (sb : Nat),
    (∀ g ∈ calleesAlts (eraseAlts alts), C g) →
    (∀ a ∈ eraseAlts alts, ∀ x r, HasBind a.body x r → B x r) →
    AltsOk (InstrFrom limit C B) (skeletonAlts limit first alts ctors sb) ∧
      TcallsAltsOk C (skeletonAlts limit first alts ctors sb)
  | _, [], _, _, _ => by simp only [skeletonAlts, AltsOk, TcallsAltsOk]; exact ⟨trivial, trivial⟩
  | first, .mk key b :: rest, sb, hc, hb => by
    simp only [skeletonAlts, AltsOk, TcallsAltsOk]
    simp only [eraseAlts, calleesAlts] at hc hb
    obtain ⟨b1, b2⟩ := skeleton_from first b sb
      (fun g hg => hc g (List.mem_append_left _ hg))
      (fun y r' h => hb _ List.mem_cons_self y r' h)
    obtain ⟨r1, r2⟩ := skeletonAlts_from (first + actionCount b) rest sb
      (fun g hg => hc g (List.mem_append_right _ hg))
      (fun a ha y r' h => hb a (List.mem_cons_of_mem _ ha) y r' h)
    exact ⟨⟨b1, r1⟩, b2, r2⟩

theorem skeletonOpt_from : ∀ (first : Nat) (d : Option Own.Plain.Code) (sb : Nat),
    (∀ g ∈ calleesOpt (eraseOpt d), C g) →
    (∀ c, eraseOpt d = some c → ∀ x r, HasBind c x r → B x r) →
    OptOk (InstrFrom limit C B) (skeletonOpt limit first d ctors sb) ∧
      TcallsOptOk C (skeletonOpt limit first d ctors sb)
  | _, none, _, _, _ => by simp only [skeletonOpt, OptOk, TcallsOptOk]; exact ⟨trivial, trivial⟩
  | first, some c, sb, hc, hb => by
    simp only [skeletonOpt, OptOk, TcallsOptOk]
    simp only [eraseOpt, calleesOpt] at hc hb
    exact skeleton_from first c sb hc (hb _ rfl)
end

end skeleton

/-- **The calls, tail calls and primitives of a lowered function are its erased body's**: a call
below `limit` of an emitted instruction, a tail call ending an emitted block, and a primitive
binding of an emitted instruction. -/
theorem lowerFunction_from (limit f : Nat) (fd : Fir.Fun) (body : Own.Plain.Code)
    (ctors : List Lam.CtorInfo) :
    ∀ b ∈ (lowerFunction limit f fd body ctors).blocks,
      (∀ x g as, Instr.bind x (.fir (.call g as)) ∈ b.body → g < limit →
        g ∈ calleesCode (eraseCode body)) ∧
      (∀ g as, b.term = .tcall g as → g ∈ calleesCode (eraseCode body)) ∧
      (∀ x op as, Instr.bind x (.fir (.prim op as)) ∈ b.body →
        HasBind (eraseCode body) x (.prim op as)) := by
  intro b hb
  obtain ⟨h1, h2⟩ := skeleton_from (limit := limit) (ctors := ctors)
    (C := (· ∈ calleesCode (eraseCode body))) (B := HasBind (eraseCode body))
    (fd.vars + Own.Plain.slotBound body) body fd.vars (fun _ hg => hg) (fun _ _ h => h)
  have hi := function_ok f _ h1 b hb
  refine ⟨fun x g as hm hg => (hi _ hm).1 x g as rfl hg, function_terms f _ h2 b hb,
    fun x op as hm => (hi _ hm).2 x op as rfl⟩

end IxCC.Cfg.Rc.Proof.Array.Cells
