module

public import IxCK.Kernel.Model.Inductives.Uniform.BlockRecBase
public import IxCK.Kernel.Model.Inductives.Uniform.PosTeleAcc
import IxCK.Kernel.Model.Annot.BitLevels
import IxCK.Kernel.Model.Annot.BitLemmas
import IxCK.Kernel.Model.Annot.BitShift
import IxCK.Kernel.Model.Annot.BitInst
import IxCK.Kernel.Verify.Abstract
import IxCK.Kernel.Verify.Leaves
import IxCK.Kernel.Model.Rules.IotaSoundKit
import IxCK.Kernel.Model.Inductives.StructData

@[expose] public section

namespace Ix.Kernel.Model.Uniform

open Ix.Kernel.Semantics
open Ix.Kernel.Model
open Ix.Kernel.SetModel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetTheory.Tower
open Ix.Kernel.Term Ix.Kernel.Verify SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Mode CheckMode Env Expr Key Level LevelParam BinderMeta
  ConstantInfo ConstantVal IndCaps RecRule ProjTable EnvExt EtaFamiliesClosed
  ClassGen ClassSlot ClassCtor ClassField TargetMajor openPisAtFvars)

universe w
/-! ## Section 4.4: `ClassGen` telescope structure, `cvG` bit-transfer, nested pin extraction, and `denoteMeta` readings -/

section ClassGenDenote

variable {V : Type w} [SetTheory V] {md : Mode}

/-- `Expr.instSpine` is definitionally `Expr.instSeq`. -/
theorem expr_instSpine_eq_instSeq :
    ∀ (as : List (Expr md)) (t : Nat) (e : Expr md),
      Expr.instSpine as t e = Expr.instSeq as t e
  | [], _, _ => rfl
  | a :: as, t, e => expr_instSpine_eq_instSeq as (t - 1) (e.instantiate1 a t)

/-- Exact semantic evaluation of `AnnotTerm.instRevChain`: reverses the argument list into
`consList`, because `instRevChain` consumes `xs[0]` into `bvar 0`, `xs[1]` into `bvar 1`, etc. -/
theorem interp_instRevChain :
    ∀ (xs : List AnnotTerm) (vpa : AnnotTerm) (ρ : Nat → V),
      interp V ρ (Ix.Kernel.Model.AnnotTerm.instRevChain xs vpa) =
        interp V (consList (xs.map (interp V ρ)).reverse ρ) vpa
  | [], vpa, ρ => rfl
  | x :: xs, vpa, ρ => by
    simp only [Ix.Kernel.Model.AnnotTerm.instRevChain, List.map_cons, List.reverse_cons]
    rw [interp_instRevChain xs _ ρ, interp_inst0]
    have hlen : (xs.map (interp V ρ)).reverse.length = xs.length := by simp
    have hlift : interp V (consList (xs.map (interp V ρ)).reverse ρ) (x.liftN xs.length 0) =
        interp V ρ x := by
      rw [← hlen, interp_liftN_consList]
    rw [hlift, consList_append]
    rfl

/-- `openRev d n e` stays `WScoped (d + n)` and `looseBVarsBounded 0` whenever `e` has no
fvars and `e.looseBVarsBounded n = true`. -/
private theorem openRev_wscoped_lb0 {e : Expr md} (hnf : e.hasFvar = false) :
    ∀ (d n : Nat), e.looseBVarsBounded n = true →
      Expr.WScoped (d + n) (Ix.Kernel.Verify.openRev d n e) ∧
      (Ix.Kernel.Verify.openRev d n e).looseBVarsBounded 0 = true := by
  have go : ∀ (d k m : Nat) (x : Expr md),
      Expr.WScoped d x → x.looseBVarsBounded (k + m) = true →
      Expr.WScoped (d + m) (Ix.Kernel.Verify.openRev d m x) ∧
      (Ix.Kernel.Verify.openRev d m x).looseBVarsBounded k = true := by
    intro d k m
    induction m generalizing k with
    | zero =>
      intro x hw hx
      simpa [Ix.Kernel.Verify.openRev] using ⟨hw, hx⟩
    | succ m ihm =>
      intro x hw hx
      obtain ⟨hw1, hlb1⟩ := ihm (k + 1) x hw (by rwa [show k + 1 + m = k + (m + 1) by omega])
      refine ⟨?_, ?_⟩
      · show Expr.WScoped (d + (m + 1)) ((Ix.Kernel.Verify.openRev d m x).instantiate1 (.fvar (d + m) (.sort .zero)) 0)
        have hfv : Expr.WScoped (d + (m + 1)) (Expr.fvar (md := md) (d + m) (.sort .zero)) := by
          simp only [Expr.WScoped]; exact ⟨by omega, trivial⟩
        exact Expr.WScoped.instantiate1_gen hfv 0 (hw1.mono (by omega))
      · show ((Ix.Kernel.Verify.openRev d m x).instantiate1 (.fvar (d + m) (.sort .zero)) 0).looseBVarsBounded k = true
        have hinst0 : ∀ (y : Expr md) (c j : Nat),
            y.looseBVarsBounded (c + j + 1) = true →
            (y.instantiate1 (.fvar (d + m) (.sort .zero)) c).looseBVarsBounded (c + j) = true := by
          intro y
          induction y with
          | bvar i =>
            intro c j hy
            simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hy
            simp only [Expr.instantiate1]
            split
            · rfl
            · split <;> simp only [Expr.looseBVarsBounded, decide_eq_true_eq] <;> omega
          | fvar _ _ | sort _ | const _ _ | lit _ => intro _ _ _; rfl
          | app f a ihf iha =>
            intro c j hy
            simp only [Expr.instantiate1, Expr.looseBVarsBounded, Bool.and_eq_true] at hy ⊢
            exact ⟨ihf c j hy.1, iha c j hy.2⟩
          | lam t b _ iht ihb | forallE t b _ iht ihb =>
            intro c j hy
            simp only [Expr.instantiate1, Expr.looseBVarsBounded, Bool.and_eq_true] at hy ⊢
            exact ⟨iht c j hy.1, by
              have h1 := ihb (c + 1) j (by rw [show c + 1 + j + 1 = c + j + 1 + 1 by omega]; exact hy.2)
              rwa [show c + 1 + j = c + j + 1 by omega] at h1⟩
          | letE t v b _ iht ihv ihb =>
            intro c j hy
            simp only [Expr.instantiate1, Expr.looseBVarsBounded, Bool.and_eq_true] at hy ⊢
            exact ⟨⟨iht c j hy.1.1, ihv c j hy.1.2⟩, by
              have h1 := ihb (c + 1) j (by rw [show c + 1 + j + 1 = c + j + 1 + 1 by omega]; exact hy.2)
              rwa [show c + 1 + j = c + j + 1 by omega] at h1⟩
          | proj _ _ e ihe =>
            intro c j hy
            simp only [Expr.instantiate1, Expr.looseBVarsBounded] at hy ⊢
            exact ihe c j hy
        simpa using hinst0 (Ix.Kernel.Verify.openRev d m x) 0 k (by simpa using hlb1)
  intro d n hlb
  exact go d 0 n e (Expr.WScoped.of_not_hasFvar hnf) (by simpa using hlb)

/-- Semantic evaluation of `AnnotTerm.instRevChain` on `vpa` read through `openRev` matches
the forward spine `Expr.instSpine os (rP - 1) pin` read at `consList`. -/
theorem interp_instRevChain_eq_instSpine {env : Env md} (m : EnvModel V env)
    {φ : LevelParam → Nat} {rP : Nat} {pin : Expr md} {os : List (Expr md)}
    {vpa da : AnnotTerm} {xs : List AnnotTerm} {ρ : Nat → V}
    (hnf : pin.hasFvar = false) (hlb : pin.looseBVarsBounded rP = true)
    (hosLen : os.length = rP)
    (hosShape : ∀ i, i < rP → ∃ dom, os[i]? = some (.fvar i dom))
    (hosOk : ∀ o ∈ os, Expr.WScoped rP o ∧ o.looseBVarsBounded 0 = true)
    (hvpa : denoteMeta m.acval env φ rP (Ix.Kernel.Verify.openRev 0 rP pin) = some vpa)
    (hda : denoteMeta m.acval env φ rP (Expr.instSpine os (rP - 1) pin) = some da)
    (hxsLen : xs.length = rP) :
    interp V ρ (Ix.Kernel.Model.AnnotTerm.instRevChain xs vpa) =
      interp V (consList (xs.map (interp V ρ)) ρ) da := by
  have hainst : ∀ (n : Key md) (ψ : LevelParam → Nat) (y : AnnotTerm) (k : Nat),
      (m.acval n ψ).inst y k = m.acval n ψ := fun n ψ y k =>
    AnnotTerm.inst_eq_self (m.acval n ψ)
      (Term.bvarsBelow.mono (Nat.zero_le k) (m.acval_erase n ψ ▸ m.cval_closed n ψ)) y
  let vs : List AnnotTerm := (List.range rP).map fun i => AnnotTerm.bvar (rP - 1 - i)
  have hsp : DenoteMetaSpine m.acval env φ rP os vs := by
    have go : ∀ (k : Nat) (os' : List (Expr md)) (vs' : List AnnotTerm),
        os'.length = rP - k → vs' = (List.range (rP - k)).map (fun j => AnnotTerm.bvar (rP - 1 - (k + j))) →
        (∀ j, j < os'.length → ∃ dom, os'[j]? = some (.fvar (k + j) dom)) →
        DenoteMetaSpine m.acval env φ rP os' vs' := by
      intro k os'
      induction os' generalizing k with
      | nil =>
        intro vs' hlen hvs _
        have h0 : rP - k = 0 := hlen.symm
        rw [h0] at hvs
        subst hvs; exact .nil
      | cons o rest ih =>
        intro vs' hlen hvs hsh
        have hlt : k < rP := by simp at hlen; omega
        obtain ⟨dom, hoEq⟩ := hsh 0 (by simp)
        simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at hoEq
        subst hoEq
        have hvs' : vs' = AnnotTerm.bvar (rP - 1 - k) ::
            (List.range (rP - (k + 1))).map (fun j => AnnotTerm.bvar (rP - 1 - (k + 1 + j))) := by
          rw [hvs]
          refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
          cases j with
          | zero => simp
          | succ j' =>
            simp only [List.getElem_map, List.getElem_range, List.getElem_cons_succ]
            congr 1; omega
        rw [hvs']
        refine .cons (by simp [denoteMeta]) (ih (k + 1) _ (by simp at hlen; omega) rfl fun j hj => ?_)
        obtain ⟨d', hd'⟩ := hsh (j + 1) (by simp; omega)
        simp only [List.getElem?_cons_succ] at hd'
        exact ⟨d', by rwa [show k + (j + 1) = k + 1 + j by omega] at hd'⟩
    exact go 0 os vs (by simpa using hosLen) (by simp [vs])
      (fun j hj => by simpa using hosShape j (by omega))
  have hfb : Expr.fvarsBelow rP pin := by
    have go : ∀ e : Expr md, e.hasFvar = false → Expr.fvarsBelow rP e := by
      intro e
      induction e with
      | fvar _ _ => intro h; simp [Expr.hasFvar] at h
      | app f a ihf iha =>
        intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
        exact ⟨ihf h.1, iha h.2⟩
      | lam t b _ iht ihb | forallE t b _ iht ihb =>
        intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
        exact ⟨iht h.1, ihb h.2⟩
      | letE t v b _ iht ihv ihb =>
        intro h; simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
        exact ⟨iht h.1.1, ihv h.1.2, ihb h.2⟩
      | proj _ _ e ihe => intro h; exact ihe h
      | bvar _ | sort _ | const _ _ | lit _ => intro _; trivial
    exact go pin hnf
  have hrev := Ix.Kernel.Model.Rules.denoteMeta_openRev (env := env) (φ := φ)
    m.acval_closed hainst os hosOk hfb (by simpa [hosLen] using hlb) hsp
  have hbase := Ix.Kernel.Model.Rules.denoteMeta_openRev_base (env := env) (φ := φ)
    m.acval_closed m.acval_erase m.cval_closed hnf hlb rP
  rw [← expr_instSpine_eq_instSeq, hosLen, hda, hbase, hvpa] at hrev
  simp only [Option.map_some, Option.some.injEq] at hrev
  rw [hrev, interp_instRevChain, interp_instRevChain]
  have hvsMap : vs.map (interp V (consList (xs.map (interp V ρ)) ρ)) = xs.map (interp V ρ) := by
    refine List.ext_getElem (by simp [vs, hxsLen]) fun i hi1 hi2 => ?_
    simp only [vs, List.getElem_map, List.getElem_range, interp_bvar]
    have hlt : i < (xs.map (interp V ρ)).length := by simpa using hi2
    have hlenM : (xs.map (interp V ρ)).length = rP := by simp [hxsLen]
    have h1 := consList_getElem (xs.map (interp V ρ)) ρ i hlt
    rw [hlenM] at h1
    simpa [List.getElem_map] using h1
  rw [hvsMap]
  obtain ⟨hwsOpen, hlbOpen⟩ := openRev_wscoped_lb0 hnf 0 rP hlb
  simp only [Nat.zero_add] at hwsOpen
  have hbv : Ix.Kernel.Term.Term.bvarsBelow rP vpa.erase :=
    denoteMeta_bvarsBelow m hwsOpen hlbOpen hvpa
  have hnb : NoBVar (fun b => rP ≤ b) vpa :=
    NoBVar_of_bvarsBelow hbv fun _ h => h
  refine interp_congr_noBVar vpa hnb fun b hb => ?_
  have hlt : b < (xs.map (interp V ρ)).reverse.length := by simp [hxsLen]; omega
  exact consList_get_lt (xs.map (interp V ρ)).reverse ρ (consList (xs.map (interp V ρ)) ρ) b hlt

/-- Abstract free variables `d, d + 1, ..., d + n - 1` at `k + n - 1, ..., k` respectively
(matching `closeTelescope`'s iterated `abstract1` order). -/
def abstractRange : Nat → Nat → Nat → Expr md → Expr md
  | _, 0, _, e => e
  | d, n + 1, k, e => (abstractRange (d + 1) n k e).abstract1 d (k + n)

theorem abstractRange_zero (d k : Nat) (e : Expr md) : abstractRange d 0 k e = e := rfl

theorem abstractRange_add :
    ∀ (d m n k : Nat) (e : Expr md),
      abstractRange d (m + n) k e = abstractRange d m (k + n) (abstractRange (d + m) n k e)
  | _, 0, _, _, _ => by simp [abstractRange]
  | d, m + 1, n, k, e => by
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [abstractRange]
    rw [abstractRange_add (d + 1) m n k e, show d + 1 + m = d + (m + 1) by omega,
      show k + n + m = k + (m + n) by omega]

theorem abstractRange_of_wscoped :
    ∀ {d n k : Nat} {e : Expr md},
      Expr.WScoped d e → e.looseBVarsBounded k = true → abstractRange d n k e = e := by
  have habs_eq : ∀ {d k : Nat} {e : Expr md}, Expr.WScoped d e → e.abstract1 d k = e := by
    intro d k e hw
    induction e generalizing k with
    | fvar idx ty =>
      simp only [Expr.WScoped] at hw
      simp [Expr.abstract1, Nat.ne_of_lt hw.1]
    | app f a ihf iha =>
      simp only [Expr.WScoped] at hw
      simp [Expr.abstract1, ihf hw.1, iha hw.2]
    | lam t b _ iht ihb | forallE t b _ iht ihb =>
      simp only [Expr.WScoped] at hw
      simp [Expr.abstract1, iht hw.1, ihb hw.2]
    | letE t v b _ iht ihv ihb =>
      simp only [Expr.WScoped] at hw
      simp [Expr.abstract1, iht hw.1, ihv hw.2.1, ihb hw.2.2]
    | proj _ _ e ihe =>
      simp only [Expr.WScoped] at hw
      simp [Expr.abstract1, ihe hw]
    | bvar _ | sort _ | const _ _ | lit _ => rfl
  intro d n
  induction n generalizing d with
  | zero => intro _ _ _ _; rfl
  | succ n ih =>
    intro k e hw hlb
    simp only [abstractRange]
    rw [ih (hw.mono (Nat.le_succ d)) hlb]
    exact habs_eq hw

theorem abstract1_liftLooseBVars_zero {d : Nat} :
    ∀ (m k : Nat) (e : Expr md),
      e.looseBVarsBounded k = true →
      (e.abstract1 d k).liftLooseBVars m k = e.abstract1 d (k + m) := by
  intro m k e
  induction e generalizing k with
  | bvar i =>
    intro hlb
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at hlb
    simp [Expr.abstract1, Expr.liftLooseBVars, Nat.not_le_of_gt hlb]
  | fvar idx ty =>
    intro _
    simp only [Expr.abstract1]
    split
    · simp [Expr.liftLooseBVars]
    · simp [Expr.liftLooseBVars]
  | app f a ihf iha =>
    intro hlb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp [Expr.abstract1, Expr.liftLooseBVars, ihf k hlb.1, iha k hlb.2]
  | lam t b _ iht ihb | forallE t b _ iht ihb =>
    intro hlb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Expr.abstract1, Expr.liftLooseBVars]
    rw [iht k hlb.1, ihb (k + 1) hlb.2, show k + 1 + m = k + m + 1 by omega]
  | letE t v b _ iht ihv ihb =>
    intro hlb
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    simp only [Expr.abstract1, Expr.liftLooseBVars]
    rw [iht k hlb.1.1, ihv k hlb.1.2, ihb (k + 1) hlb.2, show k + 1 + m = k + m + 1 by omega]
  | proj _ _ e ihe =>
    intro hlb
    simp [Expr.abstract1, Expr.liftLooseBVars, ihe k hlb]
  | sort _ | const _ _ | lit _ => intro _; rfl

theorem abstract1_liftLooseBVars_comm {d : Nat} :
    ∀ (m n k : Nat) (e : Expr md),
      (e.liftLooseBVars m k).abstract1 d (k + m + n) = (e.abstract1 d (k + n)).liftLooseBVars m k := by
  intro m n k e
  induction e generalizing k with
  | bvar i =>
    simp only [Expr.liftLooseBVars, Expr.abstract1]
    split <;> simp [Expr.abstract1]
  | fvar idx ty =>
    simp only [Expr.liftLooseBVars, Expr.abstract1]
    split
    · simp only [Expr.liftLooseBVars, Nat.le_add_right, ↓reduceIte]
      congr 1; omega
    · rfl
  | app f a ihf iha =>
    simp [Expr.liftLooseBVars, Expr.abstract1, ihf k, iha k]
  | lam t b _ iht ihb | forallE t b _ iht ihb =>
    simp only [Expr.liftLooseBVars, Expr.abstract1]
    rw [iht k, show k + m + n + 1 = (k + 1) + m + n by omega,
      show k + n + 1 = (k + 1) + n by omega, ihb (k + 1)]
  | letE t v b _ iht ihv ihb =>
    simp only [Expr.liftLooseBVars, Expr.abstract1]
    rw [iht k, ihv k, show k + m + n + 1 = (k + 1) + m + n by omega,
      show k + n + 1 = (k + 1) + n by omega, ihb (k + 1)]
  | proj _ _ e ihe =>
    simp [Expr.liftLooseBVars, Expr.abstract1, ihe k]
  | sort _ | const _ _ | lit _ => rfl

theorem abstractRange_liftLooseBVars :
    ∀ (d n m : Nat) (e : Expr md),
      e.looseBVarsBounded 0 = true →
      (abstractRange d n 0 e).liftLooseBVars m 0 = abstractRange d n m e := by
  intro d n
  induction n generalizing d with
  | zero =>
    intro m e hlb
    simp only [abstractRange]
    exact liftLooseBVars_eq_self_of_looseBVarsBounded m e 0 hlb
  | succ n ih =>
    intro m e hlb
    simp only [abstractRange, Nat.zero_add]
    have hcomm := abstract1_liftLooseBVars_comm (d := d) m n 0 (abstractRange (d + 1) n 0 e)
    simp only [Nat.zero_add] at hcomm
    rw [← hcomm, ih (d + 1) m e hlb]

theorem abstractRange_mkAppN (d n k : Nat) (f : Expr md) (args : List (Expr md)) :
    abstractRange d n k (Expr.mkAppN f args) =
      Expr.mkAppN (abstractRange d n k f) (args.map (abstractRange d n k)) := by
  have habs_mkAppN : ∀ (i j : Nat) (hd : Expr md) (as : List (Expr md)),
      (Expr.mkAppN hd as).abstract1 i j = Expr.mkAppN (hd.abstract1 i j) (as.map fun a => a.abstract1 i j) := by
    intro i j hd as
    induction as generalizing hd with
    | nil => rfl
    | cons a rest ih => exact ih (.app hd a)
  induction n generalizing d with
  | zero => simp [abstractRange]
  | succ n ih =>
    simp only [abstractRange]
    rw [ih (d + 1), habs_mkAppN, List.map_map]
    rfl

theorem abstractRange_const (d n k : Nat) (c : Key md) (us : List Level) :
    abstractRange d n k (.const c us) = .const c us := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => simp [abstractRange, ih, Expr.abstract1]

theorem abstractRange_fvar_in {d n k i : Nat} {ty : Expr md} (hlo : d ≤ i) (hhi : i < d + n) :
    abstractRange d n k (.fvar i ty) = .bvar (k + (d + n - 1 - i)) := by
  have habs_gt : ∀ (d0 m k0 : Nat), i < d0 → abstractRange d0 m k0 (.fvar i ty) = .fvar i ty := by
    intro d0 m
    induction m generalizing d0 with
    | zero => intro _ _; rfl
    | succ m ihm =>
      intro k0 hlt
      simp only [abstractRange]
      rw [ihm (d0 + 1) k0 (by omega)]
      simp [Expr.abstract1, Nat.ne_of_lt hlt]
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    simp only [abstractRange]
    by_cases hdi : i = d
    · subst hdi
      rw [habs_gt (i + 1) n k (Nat.lt_succ_self i)]
      simp only [Expr.abstract1, ↓reduceIte]
      congr 1; omega
    · rw [ih (by omega) (by omega)]
      simp only [Expr.abstract1]
      congr 1; omega

/-- `stripPis` through `abstract1`. -/
private theorem stripPis_abstract1 :
    ∀ {n d k : Nat} {e : Expr md} {bs : List (Expr md × BinderMeta)} {body : Expr md},
      e.stripPis n = some (bs, body) →
      (e.abstract1 d k).stripPis n =
        some ((bs.zipIdx k).map fun (p, j) => (p.1.abstract1 d j, p.2),
              body.abstract1 d (k + n))
  | 0, _, _, _, _, _, hs => by
    simp only [Ix.Kernel.Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    simp [Ix.Kernel.Expr.stripPis]
  | n + 1, d, k, .forallE ty bd mb, bs, body, hs => by
    simp only [Ix.Kernel.Expr.stripPis, Option.map_eq_some_iff] at hs
    obtain ⟨⟨bs0, body0⟩, hs0, heq⟩ := hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have ih := stripPis_abstract1 (d := d) (k := k + 1) hs0
    simp only [Expr.abstract1, Ix.Kernel.Expr.stripPis, ih, Option.map_some, List.zipIdx_cons,
      List.map_cons, Nat.add_assoc, Nat.add_comm 1 n]
  | _ + 1, _, _, .bvar _, _, _, hs | _ + 1, _, _, .fvar _ _, _, _, hs
  | _ + 1, _, _, .sort _, _, _, hs | _ + 1, _, _, .const _ _, _, _, hs
  | _ + 1, _, _, .app _ _, _, _, hs | _ + 1, _, _, .lam _ _ _, _, _, hs
  | _ + 1, _, _, .letE _ _ _ _, _, _, hs | _ + 1, _, _, .lit _, _, _, hs
  | _ + 1, _, _, .proj _ _ _, _, _, hs => by simp [Ix.Kernel.Expr.stripPis] at hs

/-- Exact `stripPis` of `closeTelescope bs d body`. -/
theorem stripPis_closeTelescope :
    ∀ (bs : List (Expr md × BinderMeta)) (d : Nat) (body : Expr md),
      (Ix.Kernel.closeTelescope bs d body).stripPis bs.length =
        some ((bs.zipIdx 0).map fun (p, j) => (abstractRange d j 0 p.1, p.2),
              abstractRange d bs.length 0 body)
  | [], d, body => by simp [Ix.Kernel.closeTelescope, Ix.Kernel.Expr.stripPis, abstractRange]
  | (dom, mb) :: bs, d, body => by
    simp only [Ix.Kernel.closeTelescope, List.length_cons]
    have ih := stripPis_closeTelescope bs (d + 1) body
    have hab := stripPis_abstract1 (d := d) (k := 0) ih
    simp only [Ix.Kernel.Expr.stripPis, hab, Option.map_some, List.zipIdx_cons, List.map_cons,
      abstractRange, Nat.zero_add, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, trivial⟩
    congr 1
    refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq]
    refine ⟨?_, trivial⟩
    rw [Nat.add_comm 1 j]; simp [abstractRange]

/-- `Expr.instSpine` cancels `abstractRange` up to `ExprEqPW`. -/
theorem exprEqPW_instSpine_abstractRange :
    ∀ {n d : Nat} {os : List (Expr md)} {e : Expr md},
      os.length = n →
      (∀ i, i < n → ∃ dom, os[i]? = some (.fvar (d + i) dom)) →
      e.looseBVarsBounded 0 = true →
      ExprEqPW (Expr.instSpine os (n - 1) (abstractRange d n 0 e)) e
  | 0, d, [], e, _, _, _ => by
    simp only [Expr.instSpine, abstractRange]; exact ExprEqPW.refl e
  | 0, _, _ :: _, _, hlen, _, _ => by simp at hlen
  | _ + 1, _, [], _, hlen, _, _ => by simp at hlen
  | n + 1, d, o :: os, e, hlen, hsh, hlb => by
    obtain ⟨dom, hoEq⟩ := hsh 0 (by simp)
    simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at hoEq
    subst hoEq
    have hsubLb : (abstractRange (d + 1) n 0 e).looseBVarsBounded n = true := by
      have go : ∀ (m d0 k : Nat) (x : Expr md), x.looseBVarsBounded k = true →
          (abstractRange d0 m k x).looseBVarsBounded (k + m) = true := by
        intro m
        induction m with
        | zero => intro _ _ _ h; simpa [abstractRange] using h
        | succ m ihm =>
          intro d0 k x hx
          simp only [abstractRange]
          have h1 := ihm (d0 + 1) k x hx
          have h2 := Ix.Kernel.looseBVarsBounded_abstract1 (d := d0) (abstractRange (d0 + 1) m k x) (k + m) h1
          simpa [Nat.add_assoc] using h2
      simpa using go n (d + 1) 0 e hlb
    have hstep : ExprEqPW (((abstractRange (d + 1) n 0 e).abstract1 d n).instantiate1 (.fvar d dom) n)
        (abstractRange (d + 1) n 0 e) :=
      exprEqPW_instantiate1_abstract1 d dom (abstractRange (d + 1) n 0 e) n hsubLb
    have hinst_cong : ∀ (as : List (Expr md)) (t : Nat) {x y : Expr md},
        ExprEqPW x y → ExprEqPW (Expr.instSpine as t x) (Expr.instSpine as t y) := by
      intro as
      induction as with
      | nil => intro _ _ _ h; exact h
      | cons a rest iha =>
        intro t x y h
        exact iha (t - 1) (ExprEqPW.instantiate1 h (ExprEqPW.refl a) t)
    have h1 := hinst_cong os (n - 1) hstep
    have h2 : ExprEqPW (Expr.instSpine os (n - 1) (abstractRange (d + 1) n 0 e)) e := by
      refine exprEqPW_instSpine_abstractRange (by simpa using hlen) (fun i hi => ?_) hlb
      obtain ⟨dom', hEq'⟩ := hsh (i + 1) (by omega)
      simp only [List.getElem?_cons_succ] at hEq'
      exact ⟨dom', by rwa [show d + (i + 1) = d + 1 + i by omega] at hEq'⟩
    cases n with
    | zero =>
      have hnil : os = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst hnil
      simpa [Expr.instSpine, abstractRange] using hstep
    | succ n' =>
      simpa [Expr.instSpine, abstractRange] using ExprEqPW.trans h1 h2

/-- Inversion of `ClassGen.major c d = some (ifs, maj)`. -/
theorem classGen_major_inv {g : ClassGen md} {c d : Nat} {ci : TargetMajor md}
    {ifs : List (Expr md)} {maj : Expr md}
    (hcl : g.cls[c]? = some ci) (hmaj : g.major c d = some (ifs, maj)) :
    ∃ tyI rest, Ix.Kernel.instPisWith ci.ds (g.formerTys.getD c default) = some tyI ∧
      openPisAtFvars ci.nIdx tyI d = some (ifs, rest) ∧
      ifs.length = ci.nIdx ∧
      maj = Expr.mkAppN (.const ci.ind ci.lvls) (ci.ds ++ ifs) := by
  unfold Ix.Kernel.ClassGen.major at hmaj
  have hciGet : g.cls.getD c default = ci := by rw [List.getD_eq_getElem?_getD, hcl]; rfl
  rw [hciGet] at hmaj
  simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hmaj
  obtain ⟨tyI, hinst, ⟨ifs', rest⟩, hop, rfl, rfl⟩ := hmaj
  exact ⟨tyI, rest, hinst, hop, openPisAtFvars_length hop, rfl⟩

/-- `Rules.Annot` preserves `stripPis n` ending in `.sort u`. -/
private theorem annot_stripPis_sort :
    ∀ {n d : Nat} {e e' : Expr md} {bs : List (Expr md × BinderMeta)} {u : Level},
      Expr.WScoped d e → e.looseBVarsBounded 0 = true →
      Ix.Kernel.Rules.Annot d e e' → e.stripPis n = some (bs, .sort u) →
      ∃ bs', e'.stripPis n = some (bs', .sort u)
  | 0, _, .sort u0, e', _, u, _, _, han, hs => by
    simp only [Ix.Kernel.Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨_, hu⟩ := hs
    obtain rfl := Expr.sort.inj hu
    cases han
    exact ⟨[], rfl⟩
  | 0, _, .bvar _, _, _, _, _, _, _, hs | 0, _, .fvar _ _, _, _, _, _, _, _, hs
  | 0, _, .const _ _, _, _, _, _, _, _, hs | 0, _, .app _ _, _, _, _, _, _, _, hs
  | 0, _, .lam _ _ _, _, _, _, _, _, _, hs | 0, _, .forallE _ _ _, _, _, _, _, _, _, hs
  | 0, _, .letE _ _ _ _, _, _, _, _, _, _, hs | 0, _, .lit _, _, _, _, _, _, _, hs
  | 0, _, .proj _ _ _, _, _, _, _, _, _, hs => by simp [Ix.Kernel.Expr.stripPis] at hs
  | n + 1, d, .forallE ty bd mb, e', bs, u, hw, hlb, han, hs => by
    simp only [Ix.Kernel.Expr.stripPis, Option.map_eq_some_iff] at hs
    obtain ⟨⟨bs0, bd0⟩, hs0, heq⟩ := hs
    obtain ⟨_, rfl⟩ := Prod.mk.inj heq
    cases han with
    | forallE hty hbd =>
      rename_i ty' bd' pw'
      simp only [Expr.WScoped] at hw
      simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
      have hwty' := Ix.Kernel.Model.annot_wscoped hty hw.1
      have hsInst := stripPis_instantiate1_exact (k := 0) (v := .fvar d ty') hs0
      simp only [Expr.instantiate1] at hsInst
      obtain ⟨bs', hbs'⟩ := annot_stripPis_sort (hwty'.instantiate1 0 hw.2)
        (Ix.Kernel.looseBVarsBounded_instantiate1 _ 0 hlb.2) hbd hsInst
      have habs := stripPis_abstract1 (d := d) (k := 0) hbs'
      simp only [Expr.abstract1] at habs
      exact ⟨_, Ix.Kernel.Semantics.stripPis_succ_forallE habs⟩
  | _ + 1, _, .bvar _, _, _, _, _, _, _, hs | _ + 1, _, .fvar _ _, _, _, _, _, _, _, hs
  | _ + 1, _, .sort _, _, _, _, _, _, _, hs | _ + 1, _, .const _ _, _, _, _, _, _, _, hs
  | _ + 1, _, .app _ _, _, _, _, _, _, _, hs | _ + 1, _, .lam _ _ _, _, _, _, _, _, _, hs
  | _ + 1, _, .letE _ _ _ _, _, _, _, _, _, _, hs | _ + 1, _, .lit _, _, _, _, _, _, _, hs
  | _ + 1, _, .proj _ _ _, _, _, _, _, _, _, hs => by simp [Ix.Kernel.Expr.stripPis] at hs

/-- `denoteMeta` on a term whose `stripPis n` succeeds yields `mkPisAV ab bodyA` of length `n`
whose binder bits match `bs.map (pwBit φ ·.2.pw)`. -/
theorem denoteMeta_stripPis {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {φ : LevelParam → Nat} :
    ∀ {n d : Nat} {e : Expr md} {bs : List (Expr md × BinderMeta)} {body : Expr md} {ea : AnnotTerm},
      e.stripPis n = some (bs, body) →
      denoteMeta acval env φ d e = some ea →
      ∃ ab bodyA, ea = mkPisAV ab bodyA ∧ ab.length = n ∧
        ∀ (i : Nat) (b : Expr md × BinderMeta) (p : Nat × Nat × AnnotTerm),
          bs[i]? = some b → ab[i]? = some p → p.2.1 = pwBit φ b.2.pw
  | 0, _, _, _, _, ea, hs, _ => by
    simp only [Ix.Kernel.Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨[], ea, rfl, rfl, fun _ _ _ h _ => nomatch h⟩
  | n + 1, d, .forallE ty bd mb, bs, body, ea, hs, hden => by
    simp only [Ix.Kernel.Expr.stripPis, Option.map_eq_some_iff] at hs
    obtain ⟨⟨bs0, body0⟩, hs0, heq⟩ := hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨ta, ba, _, hba, rfl⟩ := denoteMeta_forallE_inv hden
    have hsInst := stripPis_instantiate1_exact (k := 0) (v := .fvar d ty) hs0
    obtain ⟨ab', bodyA', rfl, hlen', hbits'⟩ := denoteMeta_stripPis hsInst hba
    refine ⟨(0, pwBit φ mb.pw, ta) :: ab', bodyA', rfl, by simp [hlen'], fun i b p hb hp => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb hp
      subst hb; subst hp; rfl
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hb hp
      have hb' : ((bs0.zipIdx 0).map fun (q, j) => (q.1.instantiate1 (.fvar d ty) j, q.2))[i']? =
          some (b.1.instantiate1 (.fvar d ty) i', b.2) := by
        rw [List.getElem?_map, List.getElem?_zipIdx, hb]; simp
      exact hbits' i' (b.1.instantiate1 (.fvar d ty) i', b.2) p hb' hp
  | _ + 1, _, .bvar _, _, _, _, hs, _ | _ + 1, _, .fvar _ _, _, _, _, hs, _
  | _ + 1, _, .sort _, _, _, _, hs, _ | _ + 1, _, .const _ _, _, _, _, hs, _
  | _ + 1, _, .app _ _, _, _, _, hs, _ | _ + 1, _, .lam _ _ _, _, _, _, hs, _
  | _ + 1, _, .letE _ _ _ _, _, _, _, hs, _ | _ + 1, _, .lit _, _, _, _, hs, _
  | _ + 1, _, .proj _ _ _, _, _, _, hs, _ => by simp [Ix.Kernel.Expr.stripPis] at hs

/-- **Type Arm 1b bit-transfer (`cvG_bits_of_annot_infer`)**:
for any checked annotation `cvTy` of `gty = classGenRecTy g c` (`Rules.Annot 0 gty cvTy` and
`Rules.Infer env .full 0 cvTy sTy`), `cvTy` reads as a `mkPisAV` telescope of length
`g.pre.length + ci.nIdx + 1` where EVERY binder bit is `0 ↔ g.elim.eval ψ = 0`. -/
theorem cvG_bits_of_annot_infer {env : Env md} {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {g : ClassGen md} {c mSlot : Nat} {ci : TargetMajor md} {gty cvTy sTy : Expr md}
    {ψ : LevelParam → Nat} {TVa : AnnotTerm}
    (hcl : g.cls[c]? = some ci)
    (hplen : g.params.length = g.nP)
    (hpre : g.prefixBinders = some g.pre)
    (hms : Ix.Kernel.ClassRead.motiveSlot ⟨g.slots, []⟩ c = some mSlot)
    (hgty : Ix.Kernel.classGenRecTy g c = some gty)
    (hgtyW : Expr.WScoped 0 gty) (hgtyLb : gty.looseBVarsBounded 0 = true)
    (han : Ix.Kernel.Rules.Annot 0 gty cvTy)
    (hinf : Ix.Kernel.Rules.Infer env .full 0 cvTy sTy)
    (hden : denoteMeta acval env ψ 0 cvTy = some TVa) :
    ∃ abA bodyA, TVa = mkPisAV abA bodyA ∧ abA.length = g.pre.length + ci.nIdx + 1 ∧
      ∀ p ∈ abA, (p.2.1 = 0 ↔ g.elim.eval ψ = 0) := by
  unfold Ix.Kernel.classGenRecTy at hgty
  cases hmaj : g.major c g.pre.length with
  | none => simp [hmaj] at hgty
  | some pairM =>
    obtain ⟨ifs, maj⟩ := pairM
    simp only [hmaj, bind, Option.bind_some, pure, Option.some.injEq] at hgty
    subst hgty
    obtain ⟨_, _, _, _, hifsLen, _⟩ := classGen_major_inv hcl hmaj
    let rP := g.pre.length
    let mI := rP + ci.nIdx
    let bsAll := g.pre ++ ifs.map g.binder ++ [(maj, g.bm)]
    have hbsAllLen : bsAll.length = mI + 1 := by simp [bsAll, mI, rP, hifsLen]; omega
    have hstripG := stripPis_closeTelescope bsAll 0
      (Expr.mkAppN (g.motVar c) (ifs ++ [.fvar (rP + ifs.length) maj]))
    rw [hbsAllLen] at hstripG
    obtain ⟨os', body', ho', hosLen', hanBody', hdoms'⟩ :=
      annot_openPisAtFvars hgtyW hgtyLb han hstripG
    obtain ⟨hmsLt, ⟨mk, hslotEq⟩, hcnt⟩ := motiveSlot_index_eq g.slots c mSlot hms
    have hrPLen : rP = g.nP + g.slots.length := prefixBinders_length hpre hplen
    have hslotLtRP : g.nP + mSlot < rP := by omega
    have hpreSlot : ∃ mty, g.motiveTy c (g.nP + mSlot) = some mty ∧
        g.pre[g.nP + mSlot]? = some (mty, g.bm) := by
      have hs := (prefixBinders_getElem? hpre hplen).2 mSlot hmsLt
      rw [hslotEq] at hs
      dsimp only at hs
      obtain ⟨mty, hmty, hpreAt⟩ := hs
      refine ⟨mty, ?_, hpreAt⟩
      rw [← hcnt]
      exact hmty
    obtain ⟨mty, hmty, hpreAt⟩ := hpreSlot
    -- `mty` strips `ci.nIdx + 1` Pis to `.sort g.elim`
    have hmtyStrip : ∃ mbs, mty.stripPis (ci.nIdx + 1) = some (mbs, .sort g.elim) := by
      unfold Ix.Kernel.ClassGen.motiveTy at hmty
      cases hmajM : g.major c (g.nP + mSlot) with
      | none => simp [hmajM] at hmty
      | some pm =>
        obtain ⟨ifsM, majM⟩ := pm
        simp only [hmajM, bind, Option.bind_some, pure, Option.some.injEq] at hmty
        subst hmty
        obtain ⟨_, _, _, _, hifsMLen, _⟩ := classGen_major_inv hcl hmajM
        have hst := stripPis_closeTelescope (ifsM.map classBinder ++ [(majM, default)])
          (g.nP + mSlot) (.sort g.elim)
        have hcloseEq : Ix.Kernel.closeTelescope (ifsM.map classBinder ++ [(majM, default)])
            (g.nP + mSlot) (.sort g.elim) =
            Ix.Kernel.closeTelescope (ifsM.map classBinder) (g.nP + mSlot)
              (.forallE majM (.sort g.elim) default) := by
          have go : ∀ (xs : List (Expr md × BinderMeta)) (k : Nat),
              Ix.Kernel.closeTelescope (xs ++ [(majM, default)]) k (.sort g.elim) =
              Ix.Kernel.closeTelescope xs k (.forallE majM (.sort g.elim) default) := by
            intro xs
            induction xs with
            | nil => intro _; rfl
            | cons x xs ih =>
              intro k
              simp only [List.cons_append, Ix.Kernel.closeTelescope]
              rw [ih (k + 1)]
          exact go (ifsM.map classBinder) (g.nP + mSlot)
        rw [hcloseEq] at hst
        have hlenM : (ifsM.map classBinder ++ [(majM, default)]).length = ci.nIdx + 1 := by
          simp [hifsMLen]
        rw [hlenM] at hst
        have hsortAbs : ∀ (d0 n0 k0 : Nat), abstractRange d0 n0 k0 (Expr.sort (md := md) g.elim) = .sort g.elim := by
          intro d0 n0
          induction n0 generalizing d0 with
          | zero => intro _; rfl
          | succ n0 ih0 => intro k0; simp [abstractRange, ih0, Expr.abstract1]
        rw [hsortAbs] at hst
        exact ⟨_, hst⟩
    -- At index `g.nP + mSlot`, `os'[g.nP + mSlot] = .fvar (g.nP + mSlot) motDom'` where `motDom'` strips `ci.nIdx + 1` Pis to `.sort g.elim`
    have hbsAt : ((bsAll.zipIdx 0).map fun (p, j) => (abstractRange 0 j 0 p.1, p.2))[g.nP + mSlot]? =
        some (abstractRange 0 (g.nP + mSlot) 0 mty, g.bm) := by
      have h1 : bsAll[g.nP + mSlot]? = some (mty, g.bm) := by
        simp only [bsAll, List.append_assoc]
        rw [List.getElem?_append_left hslotLtRP, hpreAt]
      rw [List.getElem?_map, List.getElem?_zipIdx, h1]
      simp
    have hosSlot : ∃ x, os'[g.nP + mSlot]? = some x :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨xSlot, hxSlot⟩ := hosSlot
    obtain ⟨motDom', hxSlotEq, hanMot⟩ := hdoms' (g.nP + mSlot) _ g.bm xSlot hbsAt hxSlot
    simp only [Nat.zero_add] at hxSlotEq hanMot
    -- `instSpine` preserves `stripPis ... (.sort g.elim)`
    have hstripInstSort : ∀ (as : List (Expr md)) (t : Nat) {e : Expr md}
        {bs0 : List (Expr md × BinderMeta)} {u : Level},
        e.stripPis (ci.nIdx + 1) = some (bs0, .sort u) →
        ∃ bs1, (Expr.instSpine as t e).stripPis (ci.nIdx + 1) = some (bs1, .sort u) := by
      intro as
      induction as with
      | nil => intro _ _ bs0 _ h; exact ⟨bs0, h⟩
      | cons a rest iha =>
        intro t e bs0 u h
        have h1 := stripPis_instantiate1_exact (k := t) (v := a) h
        simp only [Expr.instantiate1] at h1
        exact iha (t - 1) h1
    have hstripAbsRangeSort : ∀ (d0 n0 k0 : Nat) {e : Expr md}
        {bs0 : List (Expr md × BinderMeta)} {u : Level},
        e.stripPis (ci.nIdx + 1) = some (bs0, .sort u) →
        ∃ bs1, (abstractRange d0 n0 k0 e).stripPis (ci.nIdx + 1) = some (bs1, .sort u) := by
      intro d0 n0
      induction n0 generalizing d0 with
      | zero => intro _ _ bs0 _ h; exact ⟨bs0, h⟩
      | succ n0 ih0 =>
        intro k0 e bs0 u h
        obtain ⟨bs1, hbs1⟩ := ih0 (d0 + 1) k0 h
        have h1 := stripPis_abstract1 (d := d0) (k := k0 + n0) hbs1
        simp only [Expr.abstract1] at h1
        exact ⟨_, h1⟩
    obtain ⟨mbs0, hmbs0⟩ := hmtyStrip
    obtain ⟨mbs1, hmbs1⟩ := hstripAbsRangeSort 0 (g.nP + mSlot) 0 hmbs0
    obtain ⟨mbs2, hmbs2⟩ := hstripInstSort (os'.take (g.nP + mSlot)) (g.nP + mSlot - 1) hmbs1
    -- `Expr.WScoped` and `looseBVarsBounded 0` of `instSpine (os'.take (g.nP + mSlot)) ... (abstractRange ... mty)`
    have hstripG_wlb : ∀ {k : Nat} {e : Expr md} {bs0 : List (Expr md × BinderMeta)} {bd0 : Expr md},
        Expr.WScoped 0 e → e.looseBVarsBounded 0 = true → e.stripPis k = some (bs0, bd0) →
        ∀ (i : Nat) (b : Expr md × BinderMeta), bs0[i]? = some b →
          Expr.WScoped 0 b.1 ∧ b.1.looseBVarsBounded i = true := by
      intro k
      induction k with
      | zero => intro _ _ _ _ _ hs _ _ hb; cases hs; exact nomatch hb
      | succ k ihk =>
        intro e bs0 bd0 hw hlb hs i b hb
        cases e with
        | forallE d0 b0 m0 =>
          simp only [Ix.Kernel.Expr.stripPis, Option.map_eq_some_iff] at hs
          obtain ⟨⟨bs1, bd1⟩, hs1, heq⟩ := hs
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          simp only [Expr.WScoped] at hw
          simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
            subst hb; exact ⟨hw.1, hlb.1⟩
          | succ i' =>
            simp only [List.getElem?_cons_succ] at hb
            -- Notice `b0` has `looseBVarsBounded 1 = true` — prove generally with bound `c`!
            have go : ∀ (m c : Nat) (x : Expr md) (bsx : List (Expr md × BinderMeta)) (bdx : Expr md),
                Expr.WScoped 0 x → x.looseBVarsBounded c = true → x.stripPis m = some (bsx, bdx) →
                ∀ (j : Nat) (q : Expr md × BinderMeta), bsx[j]? = some q →
                  Expr.WScoped 0 q.1 ∧ q.1.looseBVarsBounded (c + j) = true := by
              intro m
              induction m with
              | zero => intro _ _ _ _ _ _ hx _ _ hq; cases hx; exact nomatch hq
              | succ m ihm =>
                intro c x bsx bdx hwx hlbx hx j q hq
                cases x with
                | forallE tx bx mx =>
                  simp only [Ix.Kernel.Expr.stripPis, Option.map_eq_some_iff] at hx
                  obtain ⟨⟨bs2, bd2⟩, hs2, heq2⟩ := hx
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
                  simp only [Expr.WScoped] at hwx
                  simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlbx
                  cases j with
                  | zero =>
                    simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
                    subst hq; exact ⟨hwx.1, by simpa using hlbx.1⟩
                  | succ j' =>
                    simp only [List.getElem?_cons_succ] at hq
                    have hr := ihm (c + 1) bx bs2 bd2 hwx.2 hlbx.2 hs2 j' q hq
                    exact ⟨hr.1, show q.1.looseBVarsBounded (c + (j' + 1)) = true by
                      rw [show c + (j' + 1) = c + 1 + j' by omega]; exact hr.2⟩
                | _ => simp [Ix.Kernel.Expr.stripPis] at hx
            have hr := go k 1 b0 bs1 bd1 hw.2 hlb.2 hs1 i' b hb
            exact ⟨hr.1, show b.1.looseBVarsBounded (i' + 1) = true by
              rw [show i' + 1 = 1 + i' by omega]; exact hr.2⟩
        | _ => simp [Ix.Kernel.Expr.stripPis] at hs
    obtain ⟨hwsMot0, hlbMot0⟩ := hstripG_wlb hgtyW hgtyLb hstripG (g.nP + mSlot) _ hbsAt
    have hos'W : ∀ i, i < mI + 1 → ∀ x, os'[i]? = some x →
        Expr.WScoped (i + 1) x ∧ x.looseBVarsBounded 0 = true := by
      have hcvW : Expr.WScoped 0 cvTy := Ix.Kernel.Model.annot_wscoped han hgtyW
      intro i hi x hx
      have h1 := openPisAtFvars_WScoped ho' hcvW
      obtain ⟨dom_i, hxi⟩ := openPisAtFvars_getElem? ho' hx
      simp only [Nat.zero_add] at hxi
      have hdom_ws : Expr.WScoped i dom_i := by
        have hmem := h1.1 i x hx
        rw [hxi] at hmem
        simpa [Expr.fvarTypeD] using hmem
      refine ⟨?_, by rw [hxi]; rfl⟩
      rw [hxi]; simp only [Expr.WScoped]
      exact ⟨Nat.lt_succ_self i, hdom_ws⟩
    have hinstWlb : ∀ (as : List (Expr md)) (k : Nat) (e : Expr md),
        (∀ a ∈ as, Expr.WScoped k a ∧ a.looseBVarsBounded 0 = true) →
        Expr.WScoped k e → e.looseBVarsBounded as.length = true →
        Expr.WScoped k (Expr.instSpine as (as.length - 1) e) ∧
        (Expr.instSpine as (as.length - 1) e).looseBVarsBounded 0 = true := by
      intro as
      induction as with
      | nil => intro _ _ _ hw hlb; exact ⟨hw, hlb⟩
      | cons a rest iha =>
        intro k e has hw hlb
        have ha := has a (.head _)
        have hw1 : Expr.WScoped k (e.instantiate1 a rest.length) :=
          Expr.WScoped.instantiate1_gen ha.1 rest.length hw
        have hlb1 : (e.instantiate1 a rest.length).looseBVarsBounded rest.length = true :=
          Ix.Kernel.Expr.looseBVarsBounded_instantiate1_gen
            (Ix.Kernel.Expr.looseBVarsBounded_mono (Nat.zero_le _) ha.2)
            (by simpa [Nat.add_comm] using hlb)
        cases rest with
        | nil => exact ⟨hw1, hlb1⟩
        | cons b rest' =>
          exact iha k (e.instantiate1 a (b :: rest').length)
            (fun x hx => has x (.tail _ hx)) hw1 hlb1
    have htkWlb : ∀ a ∈ os'.take (g.nP + mSlot),
        Expr.WScoped (g.nP + mSlot) a ∧ a.looseBVarsBounded 0 = true := by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
      have hj1 : j < g.nP + mSlot := by simp only [List.length_take] at hj; omega
      have hget : os'[j]? = some (os'.take (g.nP + mSlot))[j] := by
        rw [List.getElem_take, List.getElem?_eq_getElem (by omega)]
      obtain ⟨hwj, hlbj⟩ := hos'W j (by omega) _ hget
      exact ⟨hwj.mono (by omega), hlbj⟩
    have htkLen : (os'.take (g.nP + mSlot)).length = g.nP + mSlot := by
      rw [List.length_take]; omega
    obtain ⟨hwsMotInst, hlbMotInst⟩ := hinstWlb (os'.take (g.nP + mSlot)) (g.nP + mSlot)
      (abstractRange 0 (g.nP + mSlot) 0 mty) htkWlb (hwsMot0.mono (Nat.zero_le _)) (by rwa [htkLen])
    rw [htkLen] at hwsMotInst hlbMotInst
    obtain ⟨mbs', hmbs'⟩ := annot_stripPis_sort hwsMotInst hlbMotInst hanMot hmbs2
    -- Now open the body of `gty` with `os'`: head becomes `.fvar (g.nP + mSlot) motDom'`!
    have hmotVar : g.motVar c = .fvar (g.nP + mSlot) (.sort .zero) := by
      simp [Ix.Kernel.ClassGen.motVar, Ix.Kernel.ClassGen.slotVar, hms]
    have hbodyOpen : Expr.instSpine os' (mI + 1 - 1)
        (abstractRange 0 (mI + 1) 0 (Expr.mkAppN (g.motVar c) (ifs ++ [Expr.fvar (rP + ifs.length) maj]))) =
        Expr.mkAppN (.fvar (g.nP + mSlot) motDom')
          ((ifs ++ [Expr.fvar (rP + ifs.length) maj]).map fun a =>
            Expr.instSpine os' mI (abstractRange 0 (mI + 1) 0 a)) := by
      have hinstMkAppN : ∀ (as : List (Expr md)) (t : Nat) (hd : Expr md) (args : List (Expr md)),
          Expr.instSpine as t (Expr.mkAppN hd args) =
            Expr.mkAppN (Expr.instSpine as t hd) (args.map (Expr.instSpine as t)) := by
        intro as
        induction as with
        | nil => intro _ _ _; simp [Expr.instSpine]
        | cons a rest iha =>
          intro t hd args
          have h1 : (Expr.mkAppN hd args).instantiate1 a t =
              Expr.mkAppN (hd.instantiate1 a t) (args.map fun x => x.instantiate1 a t) := by
            induction args generalizing hd with
            | nil => rfl
            | cons x xs ihx => exact ihx (.app hd x)
          show Expr.instSpine rest (t - 1) ((Expr.mkAppN hd args).instantiate1 a t) = _
          rw [h1, iha (t - 1), List.map_map]
          rfl
      rw [abstractRange_mkAppN, hinstMkAppN, List.map_map]
      simp only [Nat.add_sub_cancel]
      congr 1
      rw [hmotVar, abstractRange_fvar_in (Nat.zero_le _) (by omega)]
      simp only [Nat.zero_add]
      have hinstBvar : ∀ (as : List (Expr md)) (i : Nat) (x : Expr md),
          i < as.length → as[i]? = some x →
          (∀ a ∈ as, a.looseBVarsBounded 0 = true) →
          Expr.instSpine as (as.length - 1) (.bvar (as.length - 1 - i)) = x := by
        intro as
        induction as with
        | nil => intro _ _ h; simp at h
        | cons a rest iha =>
          intro i x hi hget hlbA
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
            subst hget
            simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero]
            have hinst0 : (Expr.bvar rest.length).instantiate1 a rest.length = a := by
              simp [Expr.instantiate1]
            show Expr.instSpine rest (rest.length - 1) ((Expr.bvar rest.length).instantiate1 a rest.length) = a
            rw [hinst0]
            have hlb_a := hlbA a (.head _)
            have go : ∀ (ls : List (Expr md)) (t : Nat), Expr.instSpine ls t a = a := by
              intro ls
              induction ls with
              | nil => intro _; rfl
              | cons _ rs ihr =>
                intro t
                show Expr.instSpine rs (t - 1) (a.instantiate1 _ t) = a
                rw [instantiate1_of_looseBVarsBounded a
                  (Ix.Kernel.Expr.looseBVarsBounded_mono (Nat.zero_le t) hlb_a)]
                exact ihr (t - 1)
            exact go rest (rest.length - 1)
          | succ i' =>
            simp only [List.getElem?_cons_succ] at hget
            have hlt' : i' < rest.length := by simp at hi; omega
            have hgt : ¬ (rest.length - 1 - i' = rest.length) := by omega
            have hlt2 : ¬ (rest.length - 1 - i' > rest.length) := by omega
            show Expr.instSpine rest (rest.length - 1)
                ((Expr.bvar (rest.length + 1 - 1 - (i' + 1))).instantiate1 a (rest.length + 1 - 1)) = x
            have hsub : rest.length + 1 - 1 - (i' + 1) = rest.length - 1 - i' := by omega
            have hsub2 : rest.length + 1 - 1 = rest.length := by omega
            rw [hsub, hsub2]
            simp only [Expr.instantiate1, hgt, hlt2, ↓reduceIte]
            exact iha i' x hlt' hget (fun z hz => hlbA z (.tail _ hz))
      have hlbOs' : ∀ a ∈ os', a.looseBVarsBounded 0 = true := by
        intro a ha
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
        exact (hos'W j (by omega) _ (List.getElem?_eq_getElem hj)).2
      have h1 := hinstBvar os' (g.nP + mSlot) (.fvar (g.nP + mSlot) motDom')
        (by omega) (hxSlotEq ▸ hxSlot) hlbOs'
      simpa [hosLen'] using h1
    rw [hbodyOpen] at hanBody'
    obtain ⟨f', args', rfl, hargsLen', hanF', _⟩ := annot_mkAppN hanBody'
    cases hanF'
    have hargsLen : args'.length = ci.nIdx + 1 := by
      rw [hargsLen']; simp [hifsLen]
    -- `openPisAtFvars (mI + 1) cvTy 0 = some (os', body')` gives `cvTy.stripPis (mI + 1) = some (bsC, bodyC)`
    have hstripC : ∃ bsC bodyC, cvTy.stripPis (mI + 1) = some (bsC, bodyC) := by
      have go : ∀ (n d : Nat) (e : Expr md) (os0 : List (Expr md)) (bd0 : Expr md),
          openPisAtFvars n e d = some (os0, bd0) → ∃ bs0 body0, e.stripPis n = some (bs0, body0) := by
        intro n
        induction n with
        | zero => intro _ e _ _ _; exact ⟨[], e, rfl⟩
        | succ n ihn =>
          intro d e os0 bd0 ho0
          cases e with
          | forallE ty bd mb =>
            simp only [openPisAtFvars] at ho0
            cases ho1 : openPisAtFvars n (bd.instantiate1 (.fvar d ty)) (d + 1) with
            | none => rw [ho1] at ho0; exact nomatch ho0
            | some pq =>
              obtain ⟨bs1, bd1, hs1⟩ := ihn (d + 1) _ pq.1 pq.2 ho1
              -- `bd.instantiate1 (.fvar d ty)` strips `n` Pis ⇒ `bd` strips `n` Pis!
              have hback : ∀ (m : Nat) (x : Expr md) (v : Expr md) (k : Nat)
                  (bsx : List (Expr md × BinderMeta)) (bdx : Expr md),
                  v = .fvar d ty →
                  (x.instantiate1 v k).stripPis m = some (bsx, bdx) →
                  ∃ bs2 bd2, x.stripPis m = some (bs2, bd2) := by
                intro m
                induction m with
                | zero => intro x _ _ _ _ _ _; exact ⟨[], x, rfl⟩
                | succ m ihm =>
                  intro x v k bsx bdx hv hx
                  cases x with
                  | forallE tx bx mx =>
                    simp only [Expr.instantiate1, Ix.Kernel.Expr.stripPis, Option.map_eq_some_iff] at hx
                    obtain ⟨⟨bs3, bd3⟩, hs3, _⟩ := hx
                    obtain ⟨bs4, bd4, hs4⟩ := ihm bx v (k + 1) bs3 bd3 hv hs3
                    exact ⟨(tx, mx) :: bs4, bd4, Ix.Kernel.Semantics.stripPis_succ_forallE hs4⟩
                  | bvar j =>
                    simp only [Expr.instantiate1] at hx
                    split at hx
                    · subst hv; simp [Ix.Kernel.Expr.stripPis] at hx
                    · split at hx <;> simp [Ix.Kernel.Expr.stripPis] at hx
                  | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
                    simp [Expr.instantiate1, Ix.Kernel.Expr.stripPis] at hx
              obtain ⟨bs2, bd2, hs2⟩ := hback n bd (.fvar d ty) 0 bs1 bd1 rfl hs1
              exact ⟨(ty, mb) :: bs2, bd2, Ix.Kernel.Semantics.stripPis_succ_forallE hs2⟩
          | _ => simp [openPisAtFvars] at ho0
      exact go (mI + 1) 0 cvTy os' _ ho'
    obtain ⟨bsC, bodyC, hstripCv⟩ := hstripC
    have hbodySort : ∀ ty', Ix.Kernel.Rules.Infer env .full (0 + (mI + 1))
        (Expr.mkAppN (.fvar (g.nP + mSlot) motDom') args') ty' → ty' = .sort g.elim := by
      intro ty' hinfB
      exact infer_mkAppN_fvar_forallE_sort hinfB (by rwa [hargsLen])
    obtain ⟨_, hpwAll⟩ := infer_openPisAtFvars_pw_iff hinf ho' hstripCv hbodySort
    obtain ⟨abA, bodyA, hTVa, habLen, hbitsA⟩ := denoteMeta_stripPis hstripCv hden
    refine ⟨abA, bodyA, hTVa, by simpa [mI, rP] using habLen, fun p hp => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have hbsLen : bsC.length = mI + 1 := by
      have go : ∀ (n : Nat) (e : Expr md) (bs0 : List (Expr md × BinderMeta)) (bd0 : Expr md),
          e.stripPis n = some (bs0, bd0) → bs0.length = n := by
        intro n
        induction n with
        | zero => intro _ _ _ h; cases h; rfl
        | succ n ihn =>
          intro e bs0 bd0 h
          cases e with
          | forallE _ bd _ =>
            simp only [Ix.Kernel.Expr.stripPis, Option.map_eq_some_iff] at h
            obtain ⟨⟨bs1, bd1⟩, hs1, heq⟩ := h
            obtain ⟨rfl, _⟩ := Prod.mk.inj heq
            simp [ihn bd bs1 bd1 hs1]
          | _ => simp [Ix.Kernel.Expr.stripPis] at h
      exact go (mI + 1) cvTy bsC bodyC hstripCv
    have hi' : i < bsC.length := by omega
    have hbit := hbitsA i bsC[i] abA[i] (List.getElem?_eq_getElem hi') (List.getElem?_eq_getElem hi)
    rw [hbit]
    exact hpwAll bsC[i] (List.getElem_mem hi') ψ

/-- Extract nested rule levels and opened pins from `ExprEqPW gty cvTy`. -/
theorem exprEqPW_nested_pins {g : ClassGen md} {c : Nat} {ci : TargetMajor md}
    {gty cvTy domC bodyC : Expr md} {bmC : BinderMeta} {preC : List (Expr md × BinderMeta)}
    {D : Key md} {lvls : List Level} {pins : List (Expr md)}
    (hcl : g.cls[c]? = some ci)
    (hdsLen : ci.ds.length = ci.nPc)
    (hdsLb : ∀ d ∈ ci.ds, d.looseBVarsBounded 0 = true)
    (hgty : Ix.Kernel.classGenRecTy g c = some gty)
    (heq : ExprEqPW gty cvTy)
    (hstripC : cvTy.stripPis (g.pre.length + ci.nIdx) = some (preC, .forallE domC bodyC bmC))
    (hfnC : domC.getAppFn = .const D lvls)
    (hargsC : domC.getAppArgs =
      pins.map (Expr.liftLooseBVars ci.nIdx 0) ++
        (List.range ci.nIdx).map (fun i => Expr.bvar (ci.nIdx - 1 - i))) :
    D = ci.ind ∧ lvls.length = ci.lvls.length ∧
    (∀ φ : LevelParam → Nat, lvls.map (Level.eval φ) = ci.lvls.map (Level.eval φ)) ∧
    pins.length = ci.nPc ∧
    ∀ i, i < ci.nPc → ∀ d pin, ci.ds[i]? = some d → pins[i]? = some pin →
      pin.looseBVarsBounded g.pre.length = true →
      ∀ os : List (Expr md), os.length = g.pre.length →
        (∀ k, k < g.pre.length → ∃ t, os[k]? = some (.fvar k t)) →
        (∀ o ∈ os, o.looseBVarsBounded 0 = true) →
        ExprEqPW d (Expr.instSpine os (g.pre.length - 1) pin) := by
  unfold Ix.Kernel.classGenRecTy at hgty
  cases hmaj : g.major c g.pre.length with
  | none => simp [hmaj] at hgty
  | some pm =>
    obtain ⟨ifs, maj⟩ := pm
    simp only [hmaj, bind, Option.bind_some, pure, Option.some.injEq] at hgty
    subst hgty
    obtain ⟨_, _, _, _, hifsLen, rfl⟩ := classGen_major_inv hcl hmaj
    let rP := g.pre.length
    let mI := rP + ci.nIdx
    have hsplitClose : Ix.Kernel.closeTelescope (g.pre ++ ifs.map g.binder ++
        [(Expr.mkAppN (.const ci.ind ci.lvls) (ci.ds ++ ifs), g.bm)]) 0
        (Expr.mkAppN (g.motVar c) (ifs ++ [.fvar (rP + ifs.length) (Expr.mkAppN (.const ci.ind ci.lvls) (ci.ds ++ ifs))])) =
        Ix.Kernel.closeTelescope (g.pre ++ ifs.map g.binder) 0
          (.forallE (Expr.mkAppN (.const ci.ind ci.lvls) (ci.ds ++ ifs))
            ((Expr.mkAppN (g.motVar c) (ifs ++ [.fvar (rP + ifs.length) (Expr.mkAppN (.const ci.ind ci.lvls) (ci.ds ++ ifs))])).abstract1 (rP + ifs.length) 0)
            g.bm) := by
      have go : ∀ (xs : List (Expr md × BinderMeta)) (k : Nat) (d0 b0 : Expr md) (m0 : BinderMeta),
          Ix.Kernel.closeTelescope (xs ++ [(d0, m0)]) k b0 =
          Ix.Kernel.closeTelescope xs k (.forallE d0 (b0.abstract1 (k + xs.length) 0) m0) := by
        intro xs
        induction xs with
        | nil => intro k d0 b0 m0; simp [Ix.Kernel.closeTelescope]
        | cons x xs ih =>
          intro k d0 b0 m0
          simp only [List.cons_append, List.length_cons, Ix.Kernel.closeTelescope]
          rw [ih (k + 1) d0 b0 m0, show k + 1 + xs.length = k + (xs.length + 1) by omega]
      have h1 := go (g.pre ++ ifs.map g.binder) 0
        (Expr.mkAppN (.const ci.ind ci.lvls) (ci.ds ++ ifs))
        (Expr.mkAppN (g.motVar c) (ifs ++ [.fvar (rP + ifs.length)
          (Expr.mkAppN (.const ci.ind ci.lvls) (ci.ds ++ ifs))])) g.bm
      have hlen1 : 0 + (g.pre ++ ifs.map g.binder).length = rP + ifs.length := by simp [rP]
      rwa [hlen1] at h1
    rw [hsplitClose] at heq
    have hstripG := stripPis_closeTelescope (g.pre ++ ifs.map g.binder) 0
      (.forallE (Expr.mkAppN (.const ci.ind ci.lvls) (ci.ds ++ ifs))
        ((Expr.mkAppN (g.motVar c) (ifs ++ [.fvar (rP + ifs.length)
          (Expr.mkAppN (.const ci.ind ci.lvls) (ci.ds ++ ifs))])).abstract1 (rP + ifs.length) 0) g.bm)
    have hlenMI : (g.pre ++ ifs.map g.binder).length = mI := by simp [mI, rP, hifsLen]
    rw [hlenMI] at hstripG
    obtain ⟨bs2, body2, hstrip2, _, hbodyEq, _⟩ := ExprEqPW.stripPis heq hstripG
    rw [hstripC] at hstrip2
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hstrip2)
    have habsForall : ∀ (d0 n0 k0 : Nat) (t0 b0 : Expr md) (m0 : BinderMeta),
        abstractRange d0 n0 k0 (.forallE t0 b0 m0) =
        .forallE (abstractRange d0 n0 k0 t0) (abstractRange d0 n0 (k0 + 1) b0) m0 := by
      intro d0 n0
      induction n0 generalizing d0 with
      | zero => intro _ _ _ _; rfl
      | succ n0 ih0 =>
        intro k0 t0 b0 m0
        simp only [abstractRange]
        rw [ih0 (d0 + 1) k0 t0 b0 m0]
        simp only [Expr.abstract1, show k0 + 1 + n0 = k0 + n0 + 1 by omega]
    rw [habsForall] at hbodyEq
    have hdomEq : ExprEqPW (abstractRange 0 mI 0 (Expr.mkAppN (.const ci.ind ci.lvls) (ci.ds ++ ifs))) domC :=
      hbodyEq.1
    rw [abstractRange_mkAppN, abstractRange_const] at hdomEq
    obtain ⟨hfnEq, hargsLenEq, hargsEq⟩ := ExprEqPW.getAppFn_getAppArgs hdomEq
    rw [Ix.Kernel.Expr.getAppFn_mkAppN, hfnC] at hfnEq
    simp only [ExprEqPW, Expr.getAppFn] at hfnEq
    obtain ⟨hD, hlvlsLen, hlvlsEval⟩ := hfnEq
    rw [Ix.Kernel.Expr.getAppArgs_mkAppN, hargsC] at hargsLenEq
    simp only [Expr.getAppArgs, List.nil_append, List.length_map, List.length_append,
      List.length_range, hdsLen, hifsLen] at hargsLenEq
    have hpinsLen : pins.length = ci.nPc := by omega
    refine ⟨hD.symm, hlvlsLen.symm, fun φ => (hlvlsEval φ).symm, hpinsLen, ?_⟩
    intro i hi d pin hdi hpini hpinLb os hosLen hosSh hosLb
    let js : List (Expr md) := (List.range ci.nIdx).map fun j => .fvar (rP + j) (.sort .zero)
    have hargG : (Expr.mkAppN (.const ci.ind ci.lvls)
        ((ci.ds ++ ifs).map (abstractRange 0 mI 0))).getAppArgs[i]? =
        some (abstractRange 0 mI 0 d) := by
      rw [Ix.Kernel.Expr.getAppArgs_mkAppN]
      simp only [Expr.getAppArgs, List.nil_append, List.getElem?_map,
        List.getElem?_append_left (by omega : i < ci.ds.length), hdi, Option.map_some]
    have hargC : domC.getAppArgs[i]? = some (pin.liftLooseBVars ci.nIdx 0) := by
      rw [hargsC, List.getElem?_append_left (by simp [hpinsLen]; omega), List.getElem?_map, hpini]
      rfl
    have hpair : ExprEqPW (abstractRange 0 mI 0 d) (pin.liftLooseBVars ci.nIdx 0) :=
      hargsEq i _ _ hargG hargC
    have hinst_cong : ∀ (as : List (Expr md)) (t : Nat) {x y : Expr md},
        ExprEqPW x y → ExprEqPW (Expr.instSpine as t x) (Expr.instSpine as t y) := by
      intro as
      induction as with
      | nil => intro _ _ _ h; exact h
      | cons a rest iha =>
        intro t x y h
        exact iha (t - 1) (ExprEqPW.instantiate1 h (ExprEqPW.refl a) t)
    have hopened := hinst_cong (os ++ js) (mI - 1) hpair
    have hR : Expr.instSpine (os ++ js) (mI - 1) (pin.liftLooseBVars ci.nIdx 0) =
        Expr.instSpine os (rP - 1) pin := by
      have h1 := instSpine_append_liftLooseBVars (xs := os) (ys := js) (p := pin)
        hosLb (by simpa [hosLen] using hpinLb)
      simpa [hosLen, js, mI, rP] using h1
    have hL : ExprEqPW (Expr.instSpine (os ++ js) (mI - 1) (abstractRange 0 mI 0 d)) d := by
      refine exprEqPW_instSpine_abstractRange (d := 0) (by simp [hosLen, js, mI, rP]) (fun k hk => ?_)
        (hdsLb d (List.mem_of_getElem? hdi))
      by_cases hkr : k < rP
      · rw [List.getElem?_append_left (by omega)]
        obtain ⟨t, ht⟩ := hosSh k hkr
        exact ⟨t, by simpa using ht⟩
      · rw [List.getElem?_append_right (by omega), hosLen]
        have hkr' : k - g.pre.length < ci.nIdx := by simp only [mI, rP] at hk; omega
        simp only [js, List.getElem?_map, List.getElem?_range hkr', Option.map_some]
        exact ⟨.sort .zero, by congr 2; simp only [rP] at hkr ⊢; omega⟩
    rw [hR] at hopened
    exact ExprEqPW.trans (ExprEqPW.symm hL) hopened

/-- Extract nested rule levels and opened pins from `WrapRel env.find? gty cvTy`
(Type Arm 2). -/
theorem wrapRel_nested_pins {env : Env md} {g : ClassGen md} {c : Nat} {ci : TargetMajor md}
    {cvC : ConstantVal md} {capsC : IndCaps md}
    {gty cvTy domC bodyC : Expr md} {bmC : BinderMeta} {preC : List (Expr md × BinderMeta)}
    {D : Key md} {lvls : List Level} {pins : List (Expr md)}
    (hcl : g.cls[c]? = some ci)
    (hfind : env.find? ci.ind = some (.indInfo cvC capsC))
    (hdsLen : ci.ds.length = ci.nPc)
    (hdsLb : ∀ d ∈ ci.ds, d.looseBVarsBounded 0 = true)
    (hgty : Ix.Kernel.classGenRecTy g c = some gty)
    (hwrap : Ix.Kernel.Semantics.WrapRel env.find? gty cvTy)
    (hlf : Ix.Kernel.Semantics.letFree cvTy = true)
    (hstripC : cvTy.stripPis (g.pre.length + ci.nIdx) = some (preC, .forallE domC bodyC bmC))
    (hfnC : domC.getAppFn = .const D lvls)
    (hargsC : domC.getAppArgs =
      pins.map (Expr.liftLooseBVars ci.nIdx 0) ++
        (List.range ci.nIdx).map (fun i => Expr.bvar (ci.nIdx - 1 - i))) :
    D = ci.ind ∧ lvls.length = ci.lvls.length ∧
    (∀ φ : LevelParam → Nat, lvls.map (Level.eval φ) = ci.lvls.map (Level.eval φ)) ∧
    pins.length = ci.nPc ∧
    ∀ i, i < ci.nPc → ∀ d pin, ci.ds[i]? = some d → pins[i]? = some pin →
      pin.looseBVarsBounded g.pre.length = true →
      ∀ os : List (Expr md), os.length = g.pre.length →
        (∀ k, k < g.pre.length → ∃ t, os[k]? = some (.fvar k t)) →
        (∀ o ∈ os, o.looseBVarsBounded 0 = true) →
        ∃ d', ExprEqPW d' d ∧
          Ix.Kernel.Semantics.WrapT env.find? d' (Expr.instSpine os (g.pre.length - 1) pin) := by
  have hwt := hwrap.toWrapT hlf
  unfold Ix.Kernel.classGenRecTy at hgty
  cases hmaj : g.major c g.pre.length with
  | none => simp [hmaj] at hgty
  | some pm =>
    obtain ⟨ifs, maj⟩ := pm
    simp only [hmaj, bind, Option.bind_some, pure, Option.some.injEq] at hgty
    subst hgty
    obtain ⟨_, _, _, _, hifsLen, rfl⟩ := classGen_major_inv hcl hmaj
    let rP := g.pre.length
    let mI := rP + ci.nIdx
    have hsplitClose : Ix.Kernel.closeTelescope (g.pre ++ ifs.map g.binder ++
        [(Expr.mkAppN (.const ci.ind ci.lvls) (ci.ds ++ ifs), g.bm)]) 0
        (Expr.mkAppN (g.motVar c) (ifs ++ [.fvar (rP + ifs.length) (Expr.mkAppN (.const ci.ind ci.lvls) (ci.ds ++ ifs))])) =
        Ix.Kernel.closeTelescope (g.pre ++ ifs.map g.binder) 0
          (.forallE (Expr.mkAppN (.const ci.ind ci.lvls) (ci.ds ++ ifs))
            ((Expr.mkAppN (g.motVar c) (ifs ++ [.fvar (rP + ifs.length) (Expr.mkAppN (.const ci.ind ci.lvls) (ci.ds ++ ifs))])).abstract1 (rP + ifs.length) 0)
            g.bm) := by
      have go : ∀ (xs : List (Expr md × BinderMeta)) (k : Nat) (d0 b0 : Expr md) (m0 : BinderMeta),
          Ix.Kernel.closeTelescope (xs ++ [(d0, m0)]) k b0 =
          Ix.Kernel.closeTelescope xs k (.forallE d0 (b0.abstract1 (k + xs.length) 0) m0) := by
        intro xs
        induction xs with
        | nil => intro k d0 b0 m0; simp [Ix.Kernel.closeTelescope]
        | cons x xs ih =>
          intro k d0 b0 m0
          simp only [List.cons_append, List.length_cons, Ix.Kernel.closeTelescope]
          rw [ih (k + 1) d0 b0 m0, show k + 1 + xs.length = k + (xs.length + 1) by omega]
      have h1 := go (g.pre ++ ifs.map g.binder) 0
        (Expr.mkAppN (.const ci.ind ci.lvls) (ci.ds ++ ifs))
        (Expr.mkAppN (g.motVar c) (ifs ++ [.fvar (rP + ifs.length)
          (Expr.mkAppN (.const ci.ind ci.lvls) (ci.ds ++ ifs))])) g.bm
      have hlen1 : 0 + (g.pre ++ ifs.map g.binder).length = rP + ifs.length := by simp [rP]
      rwa [hlen1] at h1
    rw [hsplitClose] at hwt
    have hstripG := stripPis_closeTelescope (g.pre ++ ifs.map g.binder) 0
      (.forallE (Expr.mkAppN (.const ci.ind ci.lvls) (ci.ds ++ ifs))
        ((Expr.mkAppN (g.motVar c) (ifs ++ [.fvar (rP + ifs.length)
          (Expr.mkAppN (.const ci.ind ci.lvls) (ci.ds ++ ifs))])).abstract1 (rP + ifs.length) 0) g.bm)
    have hlenMI : (g.pre ++ ifs.map g.binder).length = mI := by simp [mI, rP, hifsLen]
    rw [hlenMI] at hstripG
    obtain ⟨bs2, body2, hstrip2, hbodyW⟩ := Ix.Kernel.Semantics.WrapT.stripPis mI hwt hstripG
    rw [hstripC] at hstrip2
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hstrip2)
    have habsForall : ∀ (d0 n0 k0 : Nat) (t0 b0 : Expr md) (m0 : BinderMeta),
        abstractRange d0 n0 k0 (.forallE t0 b0 m0) =
        .forallE (abstractRange d0 n0 k0 t0) (abstractRange d0 n0 (k0 + 1) b0) m0 := by
      intro d0 n0
      induction n0 generalizing d0 with
      | zero => intro _ _ _ _; rfl
      | succ n0 ih0 =>
        intro k0 t0 b0 m0
        simp only [abstractRange]
        rw [ih0 (d0 + 1) k0 t0 b0 m0]
        simp only [Expr.abstract1, show k0 + 1 + n0 = k0 + n0 + 1 by omega]
    rw [habsForall] at hbodyW
    cases hbodyW with
    | @forallE _ mid _ _ _ _ _ _ hcons hdomW _ =>
      rw [abstractRange_mkAppN, abstractRange_const] at hcons
      have hfnG : (Expr.mkAppN (.const ci.ind ci.lvls)
          ((ci.ds ++ ifs).map (abstractRange 0 mI 0))).getAppFn = .const ci.ind ci.lvls := by
        rw [Ix.Kernel.Expr.getAppFn_mkAppN]; rfl
      have hmidEq : mid = Expr.mkAppN (.const ci.ind ci.lvls)
          ((ci.ds ++ ifs).map (abstractRange 0 mI 0)) :=
        consumeStar_ind_eq hfind hfnG hcons
      subst hmidEq
      obtain ⟨hfnW, hargsLenW, hargsW⟩ := WrapT.getAppFn_getAppArgs hdomW
      rw [hfnG, hfnC] at hfnW
      cases hfnW with
      | const hf2 =>
        have hlvlsLen : ci.lvls.length = lvls.length := by
          have go : ∀ {as bs : List Level},
              Ix.Kernel.Semantics.Forall₂ (fun u v => ∀ ψ, u.eval ψ = v.eval ψ) as bs →
              as.length = bs.length := by
            intro as bs h
            induction h with
            | nil => rfl
            | cons _ _ ih => simp [ih]
          exact go hf2
        have hlvlsEval : ∀ φ : LevelParam → Nat, lvls.map (Level.eval φ) = ci.lvls.map (Level.eval φ) := by
          intro φ
          have go : ∀ {as bs : List Level},
              Ix.Kernel.Semantics.Forall₂ (fun u v => ∀ ψ, u.eval ψ = v.eval ψ) as bs →
              bs.map (Level.eval φ) = as.map (Level.eval φ) := by
            intro as bs h
            induction h with
            | nil => rfl
            | cons h1 _ ih => simp [h1 φ, ih]
          exact go hf2
        rw [Ix.Kernel.Expr.getAppArgs_mkAppN, hargsC] at hargsLenW
        simp only [Expr.getAppArgs, List.nil_append, List.length_map, List.length_append,
          List.length_range, hdsLen, hifsLen] at hargsLenW
        have hpinsLen : pins.length = ci.nPc := by omega
        refine ⟨rfl, hlvlsLen.symm, hlvlsEval, hpinsLen, ?_⟩
        intro i hi d pin hdi hpini hpinLb os hosLen hosSh hosLb
        let js : List (Expr md) := (List.range ci.nIdx).map fun j => .fvar (rP + j) (.sort .zero)
        have hargG : (Expr.mkAppN (.const ci.ind ci.lvls)
            ((ci.ds ++ ifs).map (abstractRange 0 mI 0))).getAppArgs[i]? =
            some (abstractRange 0 mI 0 d) := by
          rw [Ix.Kernel.Expr.getAppArgs_mkAppN]
          simp only [Expr.getAppArgs, List.nil_append, List.getElem?_map,
            List.getElem?_append_left (by omega : i < ci.ds.length), hdi, Option.map_some]
        have hargC : domC.getAppArgs[i]? = some (pin.liftLooseBVars ci.nIdx 0) := by
          rw [hargsC, List.getElem?_append_left (by simp [hpinsLen]; omega), List.getElem?_map, hpini]
          rfl
        have hpair : Ix.Kernel.Semantics.WrapT env.find? (abstractRange 0 mI 0 d)
            (pin.liftLooseBVars ci.nIdx 0) :=
          hargsW i _ _ hargG hargC
        have hinstW : ∀ (as : List (Expr md)) (t : Nat) {x y : Expr md},
            (∀ a ∈ as, ∃ k ta, a = .fvar k ta) →
            Ix.Kernel.Semantics.WrapT env.find? x y →
            Ix.Kernel.Semantics.WrapT env.find? (Expr.instSpine as t x) (Expr.instSpine as t y) := by
          intro as
          induction as with
          | nil => intro _ _ _ _ h; exact h
          | cons a rest iha =>
            intro t x y has h
            obtain ⟨k, ta, rfl⟩ := has a (.head _)
            exact iha (t - 1) (fun z hz => has z (.tail _ hz))
              (Ix.Kernel.Semantics.WrapT.instantiate1 (.fvar k ta ta) h t)
        have hosAllFv : ∀ a ∈ os ++ js, ∃ k ta, a = .fvar k ta := by
          intro a ha
          rcases List.mem_append.mp ha with h1 | h2
          · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h1
            obtain ⟨t, ht⟩ := hosSh k (by omega)
            rw [List.getElem?_eq_getElem hk, Option.some.injEq] at ht
            exact ⟨k, t, ht⟩
          · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2
            exact ⟨rP + j, .sort .zero, rfl⟩
        have hopened := hinstW (os ++ js) (mI - 1) hosAllFv hpair
        have hR : Expr.instSpine (os ++ js) (mI - 1) (pin.liftLooseBVars ci.nIdx 0) =
            Expr.instSpine os (rP - 1) pin := by
          have h1 := instSpine_append_liftLooseBVars (xs := os) (ys := js) (p := pin)
            hosLb (by simpa [hosLen] using hpinLb)
          simpa [hosLen, js, mI, rP] using h1
        have hL : ExprEqPW (Expr.instSpine (os ++ js) (mI - 1) (abstractRange 0 mI 0 d)) d := by
          refine exprEqPW_instSpine_abstractRange (d := 0) (by simp [hosLen, js, mI, rP]) (fun k hk => ?_)
            (hdsLb d (List.mem_of_getElem? hdi))
          by_cases hkr : k < rP
          · rw [List.getElem?_append_left (by omega)]
            obtain ⟨t, ht⟩ := hosSh k hkr
            exact ⟨t, by simpa using ht⟩
          · rw [List.getElem?_append_right (by omega), hosLen]
            have hkr' : k - g.pre.length < ci.nIdx := by simp only [mI, rP] at hk; omega
            simp only [js, List.getElem?_map, List.getElem?_range hkr', Option.map_some]
            exact ⟨.sort .zero, by congr 2; simp only [rP] at hkr ⊢; omega⟩
        rw [hR] at hopened
        exact ⟨_, hL, hopened⟩

/-! ### Section 4.4B: Exact `denoteMeta` readings for `ClassGen` terms -/

omit [SetTheory V] in
theorem denoteMeta_weaken_add_acval {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {φ : LevelParam → Nat}
    (hacl : ∀ (n : Key md) (ψ : LevelParam → Nat) (j : Nat), (acval n ψ).liftN 1 j = acval n ψ) :
    ∀ (k : Nat) {d₀ : Nat} {e : Expr md}, Expr.WScoped d₀ e →
      denoteMeta acval env φ (d₀ + k) e =
        (denoteMeta acval env φ d₀ e).map (AnnotTerm.liftN k · 0)
  | 0, _, _, _ => by
    cases denoteMeta acval env φ _ _ with
    | none => rfl
    | some a => simp only [Option.map_some, Option.some.injEq]; exact (AnnotTerm.liftN_zero a 0).symm
  | k + 1, d₀, e, hws => by
    have hws' : Expr.WScoped (d₀ + k) e := hws.mono (by omega)
    rw [show d₀ + (k + 1) = (d₀ + k) + 1 by omega,
      denoteMeta_weaken_top hacl hws',
      denoteMeta_weaken_add_acval hacl k hws]
    cases denoteMeta acval env φ d₀ e with
    | none => rfl
    | some a =>
      simp only [Option.map_some, Option.some.injEq]
      rw [AnnotTerm.liftN_liftN a 1 k 0, Nat.add_comm]

omit [SetTheory V] in
/-- `targetPiDomsWith fvs e = some ws` reads each `ws[i]` at depth `d + i` to the `i`-th
binder domain of `denoteMeta ... d e`. -/
theorem denoteMeta_targetPiDomsWith {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {φ : LevelParam → Nat} :
    ∀ {fvs : List (Expr md)} {e : Expr md} {ws : List (Expr md)} {d : Nat}
      {ab : List (Nat × Nat × AnnotTerm)} {body : AnnotTerm},
      Ix.Kernel.targetPiDomsWith fvs e = some ws →
      (∀ (i : Nat) (fv : Expr md), fvs[i]? = some fv → ∃ dom, fv = .fvar (d + i) dom) →
      e.looseBVarsBounded 0 = true →
      ab.length = fvs.length →
      denoteMeta acval env φ d e = some (mkPisAV ab body) →
      ws.length = fvs.length ∧
      ∀ (i : Nat) (w : Expr md) (p : Nat × Nat × AnnotTerm),
        ws[i]? = some w → ab[i]? = some p →
        w.looseBVarsBounded 0 = true ∧ denoteMeta acval env φ (d + i) w = some p.2.2
  | [], _, ws, _, [], _, htp, _, _, _, _ => by
    simp only [Ix.Kernel.targetPiDomsWith, Option.some.injEq] at htp
    subst htp
    exact ⟨rfl, fun _ _ _ h _ => nomatch h⟩
  | [], _, _, _, _ :: _, _, _, _, _, hlen, _ => by simp at hlen
  | _ :: _, _, _, _, [], _, _, _, _, hlen, _ => by simp at hlen
  | fv :: fvs, .forallE dom bd mb, ws, d, (u, v, A) :: ab, body, htp, hsh, hlb, hlen, hden => by
    simp only [Ix.Kernel.targetPiDomsWith, Functor.map, Option.map_eq_some_iff] at htp
    obtain ⟨ws', htp', rfl⟩ := htp
    obtain ⟨dom0, hfv0⟩ := hsh 0 fv rfl
    simp only [Nat.add_zero] at hfv0
    subst hfv0
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hlb
    obtain ⟨da, ba, hda, hba, hpiEq⟩ := denoteMeta_forallE_inv hden
    simp only [mkPisAV, AnnotTerm.pi.injEq] at hpiEq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hpiEq
    have hba' : denoteMeta acval env φ (d + 1) (bd.instantiate1 (.fvar d dom0)) = some (mkPisAV ab body) := by
      have heq : ExprEqPW (bd.instantiate1 (.fvar d dom0)) (bd.instantiate1 (.fvar d dom)) :=
        ExprEqPW.instantiate1 (ExprEqPW.refl bd) (by simp [ExprEqPW]) 0
      rw [denoteMeta_of_exprEqPW heq]
      exact hba
    have hlb' : (bd.instantiate1 (.fvar d dom0)).looseBVarsBounded 0 = true :=
      Ix.Kernel.looseBVarsBounded_instantiate1 bd 0 hlb.2
    obtain ⟨hlen', hdoms'⟩ := denoteMeta_targetPiDomsWith htp'
      (fun i fv' hfv' => by
        obtain ⟨d', hd'⟩ := hsh (i + 1) fv' (by simpa using hfv')
        exact ⟨d', by rwa [show d + (i + 1) = d + 1 + i by omega] at hd'⟩)
      hlb' (by simpa using hlen) hba'
    refine ⟨by simp [hlen'], fun i w p hw hp => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hw hp
      subst hw; subst hp
      exact ⟨hlb.1, by simpa using hda⟩
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hw hp
      have hr := hdoms' i' w p hw hp
      rwa [show d + 1 + i' = d + (i' + 1) by omega] at hr
  | _ :: _, .bvar _, _, _, _ :: _, _, htp, _, _, _, _
  | _ :: _, .fvar _ _, _, _, _ :: _, _, htp, _, _, _, _
  | _ :: _, .sort _, _, _, _ :: _, _, htp, _, _, _, _
  | _ :: _, .const _ _, _, _, _ :: _, _, htp, _, _, _, _
  | _ :: _, .app _ _, _, _, _ :: _, _, htp, _, _, _, _
  | _ :: _, .lam _ _ _, _, _, _ :: _, _, htp, _, _, _, _
  | _ :: _, .letE _ _ _ _, _, _, _ :: _, _, htp, _, _, _, _
  | _ :: _, .lit _, _, _, _ :: _, _, htp, _, _, _, _
  | _ :: _, .proj _ _ _, _, _, _ :: _, _, htp, _, _, _, _ => nomatch htp

omit [SetTheory V] in
/-- Exact `denoteMeta` reading of `ClassGen.major c d = some (ifs, maj)`. -/
theorem denoteMeta_classGen_major {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {φ : LevelParam → Nat}
    (hacl : ∀ (n : Key md) (ψ : LevelParam → Nat) (j : Nat), (acval n ψ).liftN 1 j = acval n ψ)
    {g : ClassGen md} {c d : Nat} {ci : TargetMajor md}
    {cvC : ConstantVal md} {capsC : IndCaps md}
    {ifs : List (Expr md)} {maj tyI : Expr md} {tyIA : AnnotTerm} {dsA : List AnnotTerm}
    (hcl : g.cls[c]? = some ci)
    (hfind : env.find? ci.ind = some (.indInfo cvC capsC))
    (hlvlLen : ci.lvls.length = cvC.levelParams.length)
    (hmaj : g.major c d = some (ifs, maj))
    (hinst : Ix.Kernel.instPisWith ci.ds (g.formerTys.getD c default) = some tyI)
    (htyILb : tyI.looseBVarsBounded 0 = true)
    (htyIDen : denoteMeta acval env φ d tyI = some tyIA)
    (hdsW : ∀ a ∈ ci.ds, Expr.WScoped d a ∧ a.looseBVarsBounded 0 = true)
    (hdsSp : DenoteMetaSpine acval env φ d ci.ds dsA) :
    ∃ (idxBs : List (Nat × Nat × AnnotTerm)) (restA : AnnotTerm),
      idxBs.length = ci.nIdx ∧
      tyIA = mkPisAV idxBs restA ∧
      ifs.length = ci.nIdx ∧
      maj.looseBVarsBounded 0 = true ∧
      (∀ (i : Nat) (fv : Expr md) (p : Nat × Nat × AnnotTerm),
        ifs[i]? = some fv → idxBs[i]? = some p →
        p.1 = 0 ∧ fv.fvarTypeD.looseBVarsBounded 0 = true ∧
        denoteMeta acval env φ (d + i) fv.fvarTypeD = some p.2.2) ∧
      denoteMeta acval env φ (d + ci.nIdx) maj =
        some (AnnotTerm.mkAppN
          (acval ci.ind (Level.substFn φ cvC.levelParams ci.lvls))
          (dsA.map (·.liftN ci.nIdx 0) ++
            (List.range ci.nIdx).map fun i => AnnotTerm.bvar (ci.nIdx - 1 - i))) := by
  obtain ⟨tyI', rest, hinst', hop, hifsLen, rfl⟩ := classGen_major_inv hcl hmaj
  have htyEq : tyI' = tyI := Option.some.inj (hinst'.symm.trans hinst)
  subst htyEq
  obtain ⟨idxBs, restA, hidxLen, htyIA, _, hidxDoms⟩ := openPisAtFvars_denoteMeta hop htyIDen
  obtain ⟨hifsLb, _⟩ := openPisAtFvars_looseBVarsBounded hop htyILb
  have hdsLen : ci.ds.length = dsA.length := denoteMetaSpine_length_eq hdsSp
  have hmajLb : (Expr.mkAppN (.const ci.ind ci.lvls) (ci.ds ++ ifs)).looseBVarsBounded 0 = true := by
    have go : ∀ (fn : Expr md) (args : List (Expr md)),
        fn.looseBVarsBounded 0 = true → (∀ a ∈ args, a.looseBVarsBounded 0 = true) →
        (Expr.mkAppN fn args).looseBVarsBounded 0 = true := by
      intro fn args
      induction args generalizing fn with
      | nil => intro h _; exact h
      | cons a rest ih =>
        intro hfn hargs
        exact ih (.app fn a) (by simp [Expr.looseBVarsBounded, hfn, hargs a (.head _)])
          (fun x hx => hargs x (.tail _ hx))
    refine go (.const ci.ind ci.lvls) (ci.ds ++ ifs) rfl fun a ha => ?_
    rcases List.mem_append.mp ha with h1 | h2
    · exact (hdsW a h1).2
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h2
      obtain ⟨dom, hfv⟩ := openPisAtFvars_getElem? hop (List.getElem?_eq_getElem hi)
      rw [hfv]; rfl
  refine ⟨idxBs, restA, hidxLen, htyIA, hifsLen, hmajLb, ?_, ?_⟩
  · intro i fv p hfv hp
    obtain ⟨h0, hd⟩ := hidxDoms i fv p hfv hp
    exact ⟨h0, hifsLb fv (List.mem_of_getElem? hfv), hd⟩
  · refine denoteMeta_mkAppN (by simp [hdsLen, hifsLen]) ?_ fun i a aa ha haa => ?_
    · simp only [denoteMeta, hfind, ConstantInfo.toConstantVal, hlvlLen, ↓reduceIte]
    · by_cases hi : i < ci.ds.length
      · rw [List.getElem?_append_left hi] at ha
        rw [List.getElem?_append_left (by rw [List.length_map, ← hdsLen]; exact hi), List.getElem?_map] at haa
        cases hda : dsA[i]? with
        | none => simp [hda] at haa
        | some da =>
          simp only [hda, Option.map_some, Option.some.injEq] at haa
          subst haa
          obtain ⟨da', hda', hden0⟩ := denoteMetaSpine_getElem? hdsSp i a ha
          have hdaEq : da' = da := Option.some.inj (hda'.symm.trans hda)
          subst hdaEq
          rw [denoteMeta_weaken_add_acval hacl ci.nIdx (hdsW a (List.mem_of_getElem? ha)).1, hden0]
          rfl
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at ha
        rw [List.getElem?_append_right (by rw [List.length_map, ← hdsLen]; exact Nat.le_of_not_lt hi)] at haa
        simp only [List.length_map, ← hdsLen] at haa
        have hlt : i - ci.ds.length < ci.nIdx := by
          have := (List.getElem?_eq_some_iff.mp ha).1; omega
        obtain ⟨dom, hfv⟩ := openPisAtFvars_getElem? hop ha
        rw [List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.some.injEq] at haa
        subst haa; rw [hfv]
        simp only [denoteMeta, Option.some.injEq]
        congr 1; omega

omit [SetTheory V] in
/-- Exact `denoteMeta` reading of `ClassGen.motiveTy c d = some mty`. -/
theorem denoteMeta_classGen_motiveTy {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {φ : LevelParam → Nat}
    (hacl : ∀ (n : Key md) (ψ : LevelParam → Nat) (j : Nat), (acval n ψ).liftN 1 j = acval n ψ)
    {g : ClassGen md} {c d : Nat} {ci : TargetMajor md}
    {cvC : ConstantVal md} {capsC : IndCaps md}
    {mty tyI : Expr md} {tyIA : AnnotTerm} {dsA : List AnnotTerm}
    (hcl : g.cls[c]? = some ci)
    (hfind : env.find? ci.ind = some (.indInfo cvC capsC))
    (hlvlLen : ci.lvls.length = cvC.levelParams.length)
    (hmty : g.motiveTy c d = some mty)
    (hinst : Ix.Kernel.instPisWith ci.ds (g.formerTys.getD c default) = some tyI)
    (htyILb : tyI.looseBVarsBounded 0 = true)
    (htyIDen : denoteMeta acval env φ d tyI = some tyIA)
    (hdsW : ∀ a ∈ ci.ds, Expr.WScoped d a ∧ a.looseBVarsBounded 0 = true)
    (hdsSp : DenoteMetaSpine acval env φ d ci.ds dsA) :
    ∃ (idxBs : List (Nat × Nat × AnnotTerm)) (restA : AnnotTerm),
      idxBs.length = ci.nIdx ∧
      tyIA = mkPisAV idxBs restA ∧
      mty.looseBVarsBounded 0 = true ∧
      denoteMeta acval env φ d mty =
        some (mkPisAV (idxBs.map (fun p => (0, 1, p.2.2)) ++
          [(0, 1, AnnotTerm.mkAppN
            (acval ci.ind (Level.substFn φ cvC.levelParams ci.lvls))
            (dsA.map (·.liftN ci.nIdx 0) ++
              (List.range ci.nIdx).map fun i => AnnotTerm.bvar (ci.nIdx - 1 - i)))])
          (.sort (g.elim.eval φ))) := by
  unfold Ix.Kernel.ClassGen.motiveTy at hmty
  cases hmaj : g.major c d with
  | none => simp [hmaj] at hmty
  | some pm =>
    obtain ⟨ifs, maj⟩ := pm
    simp only [hmaj, bind, Option.bind_some, pure, Option.some.injEq] at hmty
    subst hmty
    obtain ⟨idxBs, restA, hidxLen, htyIA, hifsLen, hmajLb, hidxDoms, hmajDen⟩ :=
      denoteMeta_classGen_major hacl hcl hfind hlvlLen hmaj hinst htyILb htyIDen hdsW hdsSp
    let majA := AnnotTerm.mkAppN
      (acval ci.ind (Level.substFn φ cvC.levelParams ci.lvls))
      (dsA.map (·.liftN ci.nIdx 0) ++
        (List.range ci.nIdx).map fun i => AnnotTerm.bvar (ci.nIdx - 1 - i))
    have hcloseEq : Ix.Kernel.closeTelescope (ifs.map classBinder) d (.forallE maj (.sort g.elim) default) =
        Ix.Kernel.closeTelescope (ifs.map classBinder ++ [(maj, default)]) d (.sort g.elim) := by
      have go : ∀ (xs : List (Expr md × BinderMeta)) (k : Nat),
          Ix.Kernel.closeTelescope xs k (.forallE maj (.sort g.elim) default) =
          Ix.Kernel.closeTelescope (xs ++ [(maj, default)]) k (.sort g.elim) := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro k; simp only [List.cons_append, Ix.Kernel.closeTelescope]; rw [ih (k + 1)]
      exact go (ifs.map classBinder) d
    have hmtyLb : (Ix.Kernel.closeTelescope (ifs.map classBinder) d
        (.forallE maj (.sort g.elim) default)).looseBVarsBounded 0 = true := by
      have go : ∀ (xs : List (Expr md × BinderMeta)) (k : Nat) (bd : Expr md),
          (∀ x ∈ xs, x.1.looseBVarsBounded 0 = true) → bd.looseBVarsBounded 0 = true →
          (Ix.Kernel.closeTelescope xs k bd).looseBVarsBounded 0 = true := by
        intro xs
        induction xs with
        | nil => intro _ _ _ h; exact h
        | cons x xs ih =>
          intro k bd hxs hbd
          simp only [Ix.Kernel.closeTelescope, Expr.looseBVarsBounded, Bool.and_eq_true]
          exact ⟨hxs x (.head _), Ix.Kernel.looseBVarsBounded_abstract1 _ 0
            (ih (k + 1) bd (fun y hy => hxs y (.tail _ hy)) hbd)⟩
      refine go (ifs.map classBinder) d (.forallE maj (.sort g.elim) default) (fun x hx => ?_)
        (by simp [Expr.looseBVarsBounded, hmajLb])
      obtain ⟨fv, hfv, rfl⟩ := List.mem_map.mp hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hfv
      have hp : ∃ p, idxBs[i]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨p, hp⟩ := hp
      exact (hidxDoms i ifs[i] p (List.getElem?_eq_getElem hi) hp).2.1
    refine ⟨idxBs, restA, hidxLen, htyIA, hmtyLb, ?_⟩
    rw [hcloseEq]
    refine denoteMeta_closeTelescope (ifs.map classBinder ++ [(maj, default)]) d (.sort g.elim)
      (idxBs.map (fun p => (0, 1, p.2.2)) ++ [(0, 1, majA)]) (.sort (g.elim.eval φ))
      (by simp [hifsLen, hidxLen]) ?_ rfl (by simp [denoteMeta])
    intro i b p hb hp
    by_cases hi : i < ci.nIdx
    · rw [List.getElem?_append_left (by simp [hifsLen]; omega), List.getElem?_map] at hb
      rw [List.getElem?_append_left (by simp [hidxLen]; omega), List.getElem?_map] at hp
      cases hfv : ifs[i]? with
      | none => simp [hfv] at hb
      | some fv =>
        cases hq : idxBs[i]? with
        | none => simp [hq] at hp
        | some q =>
          simp only [hfv, Option.map_some, Option.some.injEq] at hb
          simp only [hq, Option.map_some, Option.some.injEq] at hp
          subst hb; subst hp
          obtain ⟨_, hlbF, hdenF⟩ := hidxDoms i fv q hfv hq
          have hpw1 : pwBit φ (classBinder fv).2.pw = 1 := by
            show pwBit φ Ix.Kernel.PropWhen.never = 1
            simp [pwBit]
          exact ⟨rfl, hpw1.symm, hlbF, hdenF⟩
    · rw [List.getElem?_append_right (by simp [hifsLen]; omega)] at hb
      rw [List.getElem?_append_right (by simp [hidxLen]; omega)] at hp
      simp only [List.length_map, hifsLen, hidxLen] at hb hp
      cases hd : i - ci.nIdx with
      | zero =>
        rw [hd] at hb hp
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hb hp
        subst hb; subst hp
        have hieq : i = ci.nIdx := by omega
        subst hieq
        have hpw1 : pwBit φ (maj, (default : BinderMeta)).2.pw = 1 := by
          show pwBit φ Ix.Kernel.PropWhen.never = 1
          simp [pwBit]
        exact ⟨rfl, hpw1.symm, hmajLb, hmajDen⟩
      | succ _ => rw [hd] at hb; simp at hb

omit [SetTheory V] in
/-- Exact `denoteMeta` reading of `classGenRecTy g c = some gty`. -/
theorem denoteMeta_classGenRecTy {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {φ : LevelParam → Nat}
    (hacl : ∀ (n : Key md) (ψ : LevelParam → Nat) (j : Nat), (acval n ψ).liftN 1 j = acval n ψ)
    {g : ClassGen md} {c mSlot : Nat} {ci : TargetMajor md}
    {cvC : ConstantVal md} {capsC : IndCaps md}
    {gty tyI : Expr md} {tyIA : AnnotTerm} {dsA : List AnnotTerm}
    {preBs : List (Nat × Nat × AnnotTerm)}
    (hcl : g.cls[c]? = some ci)
    (hfind : env.find? ci.ind = some (.indInfo cvC capsC))
    (hlvlLen : ci.lvls.length = cvC.levelParams.length)
    (hms : Ix.Kernel.ClassRead.motiveSlot ⟨g.slots, []⟩ c = some mSlot)
    (hgty : Ix.Kernel.classGenRecTy g c = some gty)
    (hpreLen : g.pre.length = preBs.length)
    (hpreOk : ∀ (i : Nat) (b : Expr md × BinderMeta) (p : Nat × Nat × AnnotTerm),
      g.pre[i]? = some b → preBs[i]? = some p →
      p.1 = 0 ∧ p.2.1 = pwBit φ b.2.pw ∧ b.1.looseBVarsBounded 0 = true ∧
      denoteMeta acval env φ i b.1 = some p.2.2)
    (hinst : Ix.Kernel.instPisWith ci.ds (g.formerTys.getD c default) = some tyI)
    (htyILb : tyI.looseBVarsBounded 0 = true)
    (htyIDen : denoteMeta acval env φ g.pre.length tyI = some tyIA)
    (hdsW : ∀ a ∈ ci.ds, Expr.WScoped g.pre.length a ∧ a.looseBVarsBounded 0 = true)
    (hdsSp : DenoteMetaSpine acval env φ g.pre.length ci.ds dsA) :
    let bit := pwBit φ (Ix.Kernel.Level.zeronessOf g.elim)
    ∃ (idxBs : List (Nat × Nat × AnnotTerm)) (restA : AnnotTerm),
      idxBs.length = ci.nIdx ∧
      tyIA = mkPisAV idxBs restA ∧
      denoteMeta acval env φ 0 gty =
        some (mkPisAV (preBs ++ idxBs.map (fun p => (0, bit, p.2.2)) ++
          [(0, bit, AnnotTerm.mkAppN
            (acval ci.ind (Level.substFn φ cvC.levelParams ci.lvls))
            (dsA.map (·.liftN ci.nIdx 0) ++
              (List.range ci.nIdx).map fun i => AnnotTerm.bvar (ci.nIdx - 1 - i)))])
          (AnnotTerm.mkAppN
            (.bvar (g.pre.length + ci.nIdx - (g.nP + mSlot)))
            ((List.range ci.nIdx).map (fun i => AnnotTerm.bvar (ci.nIdx - i)) ++ [.bvar 0]))) := by
  intro bit
  unfold Ix.Kernel.classGenRecTy at hgty
  cases hmaj : g.major c g.pre.length with
  | none => simp [hmaj] at hgty
  | some pm =>
    obtain ⟨ifs, maj⟩ := pm
    simp only [hmaj, bind, Option.bind_some, pure, Option.some.injEq] at hgty
    subst hgty
    obtain ⟨idxBs, restA, hidxLen, htyIA, hifsLen, hmajLb, hidxDoms, hmajDen⟩ :=
      denoteMeta_classGen_major hacl hcl hfind hlvlLen hmaj hinst htyILb htyIDen hdsW hdsSp
    obtain ⟨_, _, _, hop, _, _⟩ := classGen_major_inv hcl hmaj
    let majA := AnnotTerm.mkAppN
      (acval ci.ind (Level.substFn φ cvC.levelParams ci.lvls))
      (dsA.map (·.liftN ci.nIdx 0) ++
        (List.range ci.nIdx).map fun i => AnnotTerm.bvar (ci.nIdx - 1 - i))
    let rP := g.pre.length
    let bodyE := Expr.mkAppN (g.motVar c) (ifs ++ [.fvar (rP + ifs.length) maj])
    let bodyA := AnnotTerm.mkAppN (.bvar (rP + ci.nIdx - (g.nP + mSlot)))
      ((List.range ci.nIdx).map (fun i => AnnotTerm.bvar (ci.nIdx - i)) ++ [.bvar 0])
    have hbodyLb : bodyE.looseBVarsBounded 0 = true := by
      have go : ∀ (fn : Expr md) (args : List (Expr md)),
          fn.looseBVarsBounded 0 = true → (∀ a ∈ args, a.looseBVarsBounded 0 = true) →
          (Expr.mkAppN fn args).looseBVarsBounded 0 = true := by
        intro fn args
        induction args generalizing fn with
        | nil => intro h _; exact h
        | cons a rest ih =>
          intro hfn hargs
          exact ih (.app fn a) (by simp [Expr.looseBVarsBounded, hfn, hargs a (.head _)])
            (fun x hx => hargs x (.tail _ hx))
      refine go (g.motVar c) (ifs ++ [.fvar (rP + ifs.length) maj]) rfl fun a ha => ?_
      rcases List.mem_append.mp ha with h1 | h2
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h1
        obtain ⟨dom, hfv⟩ := openPisAtFvars_getElem? hop (List.getElem?_eq_getElem hi)
        rw [hfv]; rfl
      · simp only [List.mem_singleton] at h2; subst h2; rfl
    have hbodyDen : denoteMeta acval env φ (0 + (g.pre ++ ifs.map g.binder ++ [(maj, g.bm)]).length) bodyE =
        some bodyA := by
      have hdep : 0 + (g.pre ++ ifs.map g.binder ++ [(maj, g.bm)]).length = rP + ci.nIdx + 1 := by
        simp [rP, hifsLen]; omega
      rw [hdep]
      refine denoteMeta_mkAppN (by simp [hifsLen]) ?_ fun i a aa ha haa => ?_
      · simp only [Ix.Kernel.ClassGen.motVar, Ix.Kernel.ClassGen.slotVar, hms, Option.getD_some,
          denoteMeta, Option.some.injEq]
        congr 1
      · by_cases hi : i < ci.nIdx
        · rw [List.getElem?_append_left (by omega)] at ha
          rw [List.getElem?_append_left (by simp; omega), List.getElem?_map,
            List.getElem?_range hi, Option.map_some, Option.some.injEq] at haa
          subst haa
          obtain ⟨dom, hfv⟩ := openPisAtFvars_getElem? hop ha
          rw [hfv]
          simp only [denoteMeta, Option.some.injEq]
          congr 1; omega
        · rw [List.getElem?_append_right (by omega), hifsLen] at ha
          rw [List.getElem?_append_right (by simp; omega), List.length_map, List.length_range] at haa
          cases hd : i - ci.nIdx with
          | zero =>
            rw [hd] at ha haa
            simp only [List.getElem?_cons_zero, Option.some.injEq] at ha haa
            subst ha; subst haa
            simp only [denoteMeta, Option.some.injEq]
            congr 1; omega
          | succ _ => rw [hd] at ha; simp at ha
    refine ⟨idxBs, restA, hidxLen, htyIA, ?_⟩
    refine denoteMeta_closeTelescope (g.pre ++ ifs.map g.binder ++ [(maj, g.bm)]) 0 bodyE
      (preBs ++ idxBs.map (fun p => (0, bit, p.2.2)) ++ [(0, bit, majA)]) bodyA
      (by simp [hpreLen, hifsLen, hidxLen]) ?_ hbodyLb hbodyDen
    intro i b p hb hp
    by_cases h1 : i < g.pre.length
    · rw [List.append_assoc, List.getElem?_append_left h1] at hb
      rw [List.append_assoc, List.getElem?_append_left (by omega)] at hp
      obtain ⟨h0, hpw, hlb, hd⟩ := hpreOk i b p hb hp
      exact ⟨h0, hpw, hlb, by simpa using hd⟩
    · rw [List.append_assoc, List.getElem?_append_right (Nat.le_of_not_lt h1)] at hb
      rw [List.append_assoc, List.getElem?_append_right (by omega), ← hpreLen] at hp
      by_cases h2 : i - g.pre.length < ci.nIdx
      · rw [List.getElem?_append_left (by simp [hifsLen]; exact h2), List.getElem?_map] at hb
        rw [List.getElem?_append_left (by simp [hidxLen]; exact h2), List.getElem?_map] at hp
        cases hfv : ifs[i - g.pre.length]? with
        | none => simp [hfv] at hb
        | some fv =>
          cases hq : idxBs[i - g.pre.length]? with
          | none => simp [hq] at hp
          | some q =>
            simp only [hfv, Option.map_some, Option.some.injEq] at hb
            simp only [hq, Option.map_some, Option.some.injEq] at hp
            subst hb; subst hp
            obtain ⟨_, hlbF, hdenF⟩ := hidxDoms (i - g.pre.length) fv q hfv hq
            have hdep : 0 + i = g.pre.length + (i - g.pre.length) := by omega
            exact ⟨rfl, rfl, hlbF, by rwa [hdep]⟩
      · rw [List.getElem?_append_right (by simp [hifsLen]; exact Nat.le_of_not_lt h2)] at hb
        rw [List.getElem?_append_right (by simp [hidxLen]; exact Nat.le_of_not_lt h2)] at hp
        simp only [List.length_map, hifsLen, hidxLen] at hb hp
        cases hd : i - g.pre.length - ci.nIdx with
        | zero =>
          rw [hd] at hb hp
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hb hp
          subst hb; subst hp
          have hdep : 0 + i = g.pre.length + ci.nIdx := by omega
          exact ⟨rfl, rfl, hmajLb, by rwa [hdep]⟩
        | succ _ => rw [hd] at hb; simp at hb

/-- Interpreting the body of `classGenRecTy` at `consList (preVals ++ idxVals ++ [majVal]) ρ`
evaluates to `appList (preVals.getD (g.nP + mSlot) pt) (idxVals ++ [majVal])`. -/
theorem interp_classGenRecTy_body {rP nIdx mIdx : Nat} {preVals idxVals : List V}
    {majVal : V} {ρ : Nat → V}
    (hpre : preVals.length = rP) (hidx : idxVals.length = nIdx) (hm : mIdx < rP) :
    interp V (consList (preVals ++ idxVals ++ [majVal]) ρ)
      (AnnotTerm.mkAppN (.bvar (rP + nIdx - mIdx))
        ((List.range nIdx).map (fun i => AnnotTerm.bvar (nIdx - i)) ++ [.bvar 0])) =
    appList (preVals.getD mIdx pt) (idxVals ++ [majVal]) := by
  let all := preVals ++ idxVals ++ [majVal]
  have hallLen : all.length = rP + nIdx + 1 := by simp [all, hpre, hidx]; omega
  rw [interp_mkAppN, ← List.foldl_map (f := interp V (consList all ρ)) (g := SetTheory.app), interp_bvar]
  have hhd : consList all ρ (rP + nIdx - mIdx) = preVals.getD mIdx pt := by
    have h1 := consList_getElem all ρ mIdx (by omega)
    have hsub : all.length - 1 - mIdx = rP + nIdx - mIdx := by omega
    rw [hsub] at h1
    rw [h1]
    simp only [all, List.append_assoc, List.getElem_append_left (by omega : mIdx < preVals.length),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : mIdx < preVals.length),
      Option.getD_some]
  rw [hhd]
  show List.foldl SetTheory.app (preVals.getD mIdx pt) _ = List.foldl SetTheory.app (preVals.getD mIdx pt) _
  congr 1
  refine List.ext_getElem (by simp [hidx]) fun i hi1 hi2 => ?_
  by_cases hi : i < nIdx
  · rw [List.getElem_map, List.getElem_append_left (by simp; exact hi),
      List.getElem_map, List.getElem_range, interp_bvar,
      List.getElem_append_left (by omega)]
    have h1 := consList_getElem all ρ (rP + i) (by omega)
    have hsub : all.length - 1 - (rP + i) = nIdx - i := by omega
    rw [hsub] at h1
    rw [h1]
    dsimp only [all]
    rw [List.getElem_append_left (by simp [hpre, hidx]; omega),
      List.getElem_append_right (by omega : preVals.length ≤ rP + i)]
    congr 1; omega
  · have hieq : i = nIdx := by simp at hi1; omega
    rw [List.getElem_map, List.getElem_append_right (by simp; omega),
      List.getElem_append_right (by omega)]
    simp only [List.length_map, List.length_range, hieq, Nat.sub_self, List.getElem_cons_zero, interp_bvar, hidx]
    have h1 := consList_getElem all ρ (rP + nIdx) (by omega)
    have hsub : all.length - 1 - (rP + nIdx) = 0 := by omega
    rw [hsub] at h1
    rw [h1]
    dsimp only [all]
    rw [List.getElem_append_right (by simp [hpre, hidx])]
    simp [hpre, hidx]

omit [SetTheory V] in
/-- Exact `denoteMeta` reading of `ClassGen.ihParts t tele w e = some (xs, idx)`. -/
theorem denoteMeta_classGen_ihParts {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {φ : LevelParam → Nat}
    {g : ClassGen md} {t tele e : Nat} {w : Expr md} {xs idx : List (Expr md)} {wa : AnnotTerm}
    (hih : g.ihParts t tele w e = some (xs, idx))
    (hwLb : w.looseBVarsBounded 0 = true)
    (hwDen : denoteMeta acval env φ e w = some wa) :
    ∃ (xBs : List (Nat × Nat × AnnotTerm)) (hdA : AnnotTerm) (argAs : List AnnotTerm),
      xBs.length = tele ∧
      xs.length = tele ∧
      wa = mkPisAV xBs (AnnotTerm.mkAppN hdA argAs) ∧
      (∀ (i : Nat) (fv : Expr md), xs[i]? = some fv → ∃ dom, fv = .fvar (e + i) dom) ∧
      (∀ (i : Nat) (fv : Expr md) (p : Nat × Nat × AnnotTerm),
        xs[i]? = some fv → xBs[i]? = some p →
        p.1 = 0 ∧ fv.fvarTypeD.looseBVarsBounded 0 = true ∧
        denoteMeta acval env φ (e + i) fv.fvarTypeD = some p.2.2) ∧
      idx.length = (argAs.drop (g.cls.getD t default).nPc).length ∧
      ∀ (k : Nat) (a : Expr md) (aa : AnnotTerm),
        idx[k]? = some a → (argAs.drop (g.cls.getD t default).nPc)[k]? = some aa →
        a.looseBVarsBounded 0 = true ∧ denoteMeta acval env φ (e + tele) a = some aa := by
  unfold Ix.Kernel.ClassGen.ihParts at hih
  simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hih
  obtain ⟨⟨xs', leaf⟩, hop, rfl, rfl⟩ := hih
  obtain ⟨xBs, leafA, hxLen, rfl, hleafDen, hxDoms⟩ := openPisAtFvars_denoteMeta hop hwDen
  obtain ⟨hxsLb, hleafLb⟩ := openPisAtFvars_looseBVarsBounded hop hwLb
  have hmkApp := Ix.Kernel.Expr.mkAppN_getApp leaf
  have hleafLb' : (Expr.mkAppN leaf.getAppFn leaf.getAppArgs).looseBVarsBounded 0 = true := by
    rwa [hmkApp]
  have hargsLb : ∀ a ∈ leaf.getAppArgs, a.looseBVarsBounded 0 = true := by
    have go : ∀ (fn : Expr md) (args : List (Expr md)),
        (Expr.mkAppN fn args).looseBVarsBounded 0 = true → ∀ a ∈ args, a.looseBVarsBounded 0 = true := by
      intro fn args
      induction args generalizing fn with
      | nil => intro _ _ h; exact nomatch h
      | cons a rest ih =>
        intro h x hx
        have hall := ih (.app fn a) h
        rcases List.mem_cons.mp hx with rfl | hx'
        · clear hall ih
          have hgo : ∀ (rs : List (Expr md)) (f0 : Expr md),
              (Expr.mkAppN f0 rs).looseBVarsBounded 0 = true → f0.looseBVarsBounded 0 = true := by
            intro rs
            induction rs with
            | nil => intro f0 h0; exact h0
            | cons b bs ihb =>
              intro f0 h0
              have hb := ihb (.app f0 b) h0
              simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
              exact hb.1
          have hfn := hgo rest (.app fn x) h
          simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hfn
          exact hfn.2
        · exact hall x hx'
    exact go leaf.getAppFn leaf.getAppArgs hleafLb'
  have hleafDen' : denoteMeta acval env φ (e + tele) (Expr.mkAppN leaf.getAppFn leaf.getAppArgs) = some leafA := by
    rwa [hmkApp]
  obtain ⟨hdA, argAs, _, hargsSp, rfl⟩ := denoteMeta_mkAppN_inv hleafDen'
  have hargsLenEq : leaf.getAppArgs.length = argAs.length := denoteMetaSpine_length_eq hargsSp
  refine ⟨xBs, hdA, argAs, hxLen, openPisAtFvars_length hop, rfl,
    fun i fv hfv => openPisAtFvars_getElem? hop hfv,
    fun i fv p hfv hp => ⟨(hxDoms i fv p hfv hp).1, hxsLb fv (List.mem_of_getElem? hfv),
      (hxDoms i fv p hfv hp).2⟩,
    by simp [hargsLenEq], fun k a aa ha haa => ?_⟩
  rw [List.getElem?_drop] at ha haa
  obtain ⟨aa', haa', hden⟩ := denoteMetaSpine_getElem? hargsSp ((g.cls.getD t default).nPc + k) a ha
  have hEq : aa' = aa := Option.some.inj (haa'.symm.trans haa)
  subst hEq
  exact ⟨hargsLb a (List.mem_of_getElem? ha), hden⟩

omit [SetTheory V] in
/-- `targetPiDomsWith` preserves `WScoped`. -/
private theorem targetPiDomsWith_WScoped :
    ∀ {fvs : List (Expr md)} {e : Expr md} {ws : List (Expr md)} {d : Nat},
      Ix.Kernel.targetPiDomsWith fvs e = some ws →
      (∀ (i : Nat) (fv : Expr md), fvs[i]? = some fv → Expr.WScoped (d + i + 1) fv) →
      Expr.WScoped d e →
      ∀ (i : Nat) (w : Expr md), ws[i]? = some w → Expr.WScoped (d + i) w
  | [], _, ws, _, htp, _, _, _, _, hw => by
    simp only [Ix.Kernel.targetPiDomsWith, Option.some.injEq] at htp
    subst htp; exact nomatch hw
  | fv :: fvs, .forallE dom bd _, ws, d, htp, hfvW, heW, i, w, hw => by
    simp only [Ix.Kernel.targetPiDomsWith, Functor.map, Option.map_eq_some_iff] at htp
    obtain ⟨ws', htp', rfl⟩ := htp
    simp only [Expr.WScoped] at heW
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hw
      subst hw; simpa using heW.1
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hw
      have hfv0 : Expr.WScoped (d + 1) fv := hfvW 0 fv rfl
      have hbdW : Expr.WScoped (d + 1) (bd.instantiate1 fv) :=
        Expr.WScoped.instantiate1_gen hfv0 0 (heW.2.mono (Nat.le_succ d))
      have hr := targetPiDomsWith_WScoped htp'
        (fun j x hx => by
          have h := hfvW (j + 1) x (by simpa using hx)
          rwa [show d + (j + 1) + 1 = (d + 1) + j + 1 by omega] at h)
        hbdW i' w hw
      rwa [show d + 1 + i' = d + (i' + 1) by omega] at hr
  | _ :: _, .bvar _, _, _, htp, _, _, _, _, _ | _ :: _, .fvar _ _, _, _, htp, _, _, _, _, _
  | _ :: _, .sort _, _, _, htp, _, _, _, _, _ | _ :: _, .const _ _, _, _, htp, _, _, _, _, _
  | _ :: _, .app _ _, _, _, htp, _, _, _, _, _ | _ :: _, .lam _ _ _, _, _, htp, _, _, _, _, _
  | _ :: _, .letE _ _ _ _, _, _, htp, _, _, _, _, _ | _ :: _, .lit _, _, _, htp, _, _, _, _, _
  | _ :: _, .proj _ _ _, _, _, htp, _, _, _, _, _ => nomatch htp

omit [SetTheory V] in
private theorem mkAppN_args_lb0_wscoped {d : Nat} :
    ∀ {fn : Expr md} {args : List (Expr md)},
      (Expr.mkAppN fn args).looseBVarsBounded 0 = true →
      Expr.WScoped d (Expr.mkAppN fn args) →
      ∀ a ∈ args, Expr.WScoped d a ∧ a.looseBVarsBounded 0 = true := by
  intro fn args
  induction args generalizing fn with
  | nil => intro _ _ _ h; exact nomatch h
  | cons a rest ih =>
    intro hlb hws x hx
    have hrest := ih (fn := .app fn a) hlb hws
    rcases List.mem_cons.mp hx with rfl | hx'
    · clear hrest ih
      have hgo : ∀ (rs : List (Expr md)) (f0 : Expr md),
          (Expr.mkAppN f0 rs).looseBVarsBounded 0 = true → Expr.WScoped d (Expr.mkAppN f0 rs) →
          f0.looseBVarsBounded 0 = true ∧ Expr.WScoped d f0 := by
        intro rs
        induction rs with
        | nil => intro f0 h1 h2; exact ⟨h1, h2⟩
        | cons b bs ihb =>
          intro f0 h1 h2
          obtain ⟨h1', h2'⟩ := ihb (.app f0 b) h1 h2
          simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h1'
          simp only [Expr.WScoped] at h2'
          exact ⟨h1'.1, h2'.1⟩
      have happ := hgo rest (.app fn x) hlb hws
      simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at happ
      simp only [Expr.WScoped] at happ
      exact ⟨happ.2.2, happ.1.2⟩
    · exact hrest x hx'

omit [SetTheory V] in
theorem mkAppN_lb0_of_parts :
    ∀ {fn : Expr md} {args : List (Expr md)},
      fn.looseBVarsBounded 0 = true →
      (∀ a ∈ args, a.looseBVarsBounded 0 = true) →
      (Expr.mkAppN fn args).looseBVarsBounded 0 = true := by
  intro fn args
  induction args generalizing fn with
  | nil => intro h _; exact h
  | cons a rest ih =>
    intro hfn hargs
    exact ih (fn := .app fn a) (by simp [Expr.looseBVarsBounded, hfn, hargs a (.head _)])
      (fun x hx => hargs x (.tail _ hx))

omit [SetTheory V] in
private theorem closeTelescope_lb0 :
    ∀ (bs : List (Expr md × BinderMeta)) (k : Nat) (bd : Expr md),
      (∀ x ∈ bs, x.1.looseBVarsBounded 0 = true) →
      bd.looseBVarsBounded 0 = true →
      (Ix.Kernel.closeTelescope bs k bd).looseBVarsBounded 0 = true := by
  intro bs
  induction bs with
  | nil => intro _ _ _ h; exact h
  | cons b bs ih =>
    intro k bd hbs hbd
    simp only [Ix.Kernel.closeTelescope, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨hbs b (.head _), Ix.Kernel.looseBVarsBounded_abstract1 _ 0
      (ih (k + 1) bd (fun y hy => hbs y (.tail _ hy)) hbd)⟩

omit [SetTheory V] in
private theorem closeLams_lb0 :
    ∀ (bs : List (Expr md × BinderMeta)) (k : Nat) (bd : Expr md),
      (∀ x ∈ bs, x.1.looseBVarsBounded 0 = true) →
      bd.looseBVarsBounded 0 = true →
      (Ix.Kernel.closeLams bs k bd).looseBVarsBounded 0 = true := by
  intro bs
  induction bs with
  | nil => intro _ _ _ h; exact h
  | cons b bs ih =>
    intro k bd hbs hbd
    simp only [Ix.Kernel.closeLams, Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨hbs b (.head _), Ix.Kernel.looseBVarsBounded_abstract1 _ 0
      (ih (k + 1) bd (fun y hy => hbs y (.tail _ hy)) hbd)⟩

omit [SetTheory V] in
/-- Exact `denoteMeta` reading of `ClassGen.minorTy c x d = some minTy`. -/
theorem denoteMeta_classGen_minorTy {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {φ : LevelParam → Nat}
    (hacl : ∀ (n : Key md) (ψ : LevelParam → Nat) (j : Nat), (acval n ψ).liftN 1 j = acval n ψ)
    {g : ClassGen md} {c d : Nat} {ci : TargetMajor md} {x : ClassCtor md}
    {cvC : ConstantVal md} {cnP cnF : Nat}
    {minTy : Expr md} {tyDA tyNA : AnnotTerm} {dsA : List AnnotTerm}
    {fBs nBs : List (Nat × Nat × AnnotTerm)} {resA nBodyA : AnnotTerm}
    (hcl : g.cls[c]? = some ci)
    (hfindX : env.find? x.cv.name = some (.ctorInfo cvC cnP cnF))
    (hlvlLen : ci.lvls.length = cvC.levelParams.length)
    (hmin : g.minorTy c x d = some minTy)
    (htyDW : Expr.WScoped d x.tyD) (htyDLb : x.tyD.looseBVarsBounded 0 = true)
    (htyDDen : denoteMeta acval env φ d x.tyD = some tyDA)
    (htyDA : tyDA = mkPisAV fBs resA) (hfBsLen : fBs.length = x.nF)
    (htyNW : Expr.WScoped d x.tyN) (htyNLb : x.tyN.looseBVarsBounded 0 = true)
    (htyNDen : denoteMeta acval env φ d x.tyN = some tyNA)
    (htyNA : tyNA = mkPisAV nBs nBodyA) (hnBsLen : nBs.length = x.nF)
    (hdsW : ∀ a ∈ ci.ds, Expr.WScoped d a ∧ a.looseBVarsBounded 0 = true)
    (hdsSp : DenoteMetaSpine acval env φ d ci.ds dsA)
    (hmot : ∀ t, t < g.cls.length → ∃ ms, Ix.Kernel.ClassRead.motiveSlot ⟨g.slots, []⟩ t = some ms ∧ g.nP + ms < d)
    (hcLt : c < g.cls.length)
    (hrecT : ∀ i t tele, x.kinds.getD i .ordinary = .recursive t tele → t < g.cls.length) :
    let bit := pwBit φ (Ix.Kernel.Level.zeronessOf g.elim)
    let recs := (List.range x.nF).filterMap fun i =>
      match x.kinds.getD i .ordinary with
      | .recursive t tele => some (i, t, tele)
      | .ordinary => none
    ∃ (ihBs : List (Nat × Nat × AnnotTerm)) (resHdA : AnnotTerm) (resArgAs : List AnnotTerm)
      (mSlotC : Nat),
      Ix.Kernel.ClassRead.motiveSlot ⟨g.slots, []⟩ c = some mSlotC ∧
      resA = AnnotTerm.mkAppN resHdA resArgAs ∧
      ihBs.length = recs.length ∧
      minTy.looseBVarsBounded 0 = true ∧
      (∀ (l : Nat) (rec : Nat × Nat × Nat) (ihB : Nat × Nat × AnnotTerm),
        recs[l]? = some rec → ihBs[l]? = some ihB →
        ∃ (xBs : List (Nat × Nat × AnnotTerm)) (hdA : AnnotTerm) (argAs : List AnnotTerm)
          (nB : Nat × Nat × AnnotTerm) (mSlotT : Nat),
          Ix.Kernel.ClassRead.motiveSlot ⟨g.slots, []⟩ rec.2.1 = some mSlotT ∧
          nBs[rec.1]? = some nB ∧
          xBs.length = rec.2.2 ∧
          nB.2.2.liftN (x.nF - rec.1 + l) 0 = mkPisAV xBs (AnnotTerm.mkAppN hdA argAs) ∧
          ihB = (0, bit, mkPisAV (xBs.map fun p => (0, bit, p.2.2))
            (AnnotTerm.mkAppN (.bvar (d + x.nF + l + rec.2.2 - 1 - (g.nP + mSlotT)))
              (argAs.drop (g.cls.getD rec.2.1 default).nPc ++
                [AnnotTerm.mkAppN (.bvar (x.nF - 1 - rec.1 + l + rec.2.2))
                  ((List.range rec.2.2).map fun k => AnnotTerm.bvar (rec.2.2 - 1 - k))])))) ∧
      denoteMeta acval env φ d minTy =
        some (mkPisAV (fBs.map (fun p => (0, bit, p.2.2)) ++ ihBs)
          (AnnotTerm.mkAppN (.bvar (d + x.nF + recs.length - 1 - (g.nP + mSlotC)))
            ((resArgAs.drop ci.nPc).map (·.liftN recs.length 0) ++
              [AnnotTerm.mkAppN
                (acval x.cv.name (Level.substFn φ cvC.levelParams ci.lvls))
                (dsA.map (·.liftN (x.nF + recs.length) 0) ++
                  (List.range x.nF).map fun i => AnnotTerm.bvar (x.nF + recs.length - 1 - i))]))) := by
  intro bit recs
  unfold Ix.Kernel.ClassGen.minorTy at hmin
  have hciGet : g.cls.getD c default = ci := by rw [List.getD_eq_getElem?_getD, hcl]; rfl
  rw [hciGet] at hmin
  simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at hmin
  obtain ⟨⟨fvs, res⟩, hopF, ws, hws, ihs, hihs, rfl⟩ := hmin
  dsimp only at hws hihs ⊢
  have hfvsLen : fvs.length = x.nF := openPisAtFvars_length hopF
  obtain ⟨fBs', resA', hfBs'Len, htyDA', hresDen, hfDoms⟩ := openPisAtFvars_denoteMeta hopF htyDDen
  obtain ⟨hfvsLb, hresLb⟩ := openPisAtFvars_looseBVarsBounded hopF htyDLb
  obtain ⟨hfvsW, hresW⟩ := openPisAtFvars_WScoped hopF htyDW
  have hfBsEq : fBs = fBs' ∧ resA = resA' := by
    have h1 : mkPisAV fBs resA = mkPisAV fBs' resA' := htyDA.symm.trans htyDA'
    have go : ∀ (as bs : List (Nat × Nat × AnnotTerm)) (ra rb : AnnotTerm),
        as.length = bs.length → mkPisAV as ra = mkPisAV bs rb → as = bs ∧ ra = rb := by
      intro as
      induction as with
      | nil =>
        intro bs ra rb hlen h
        cases bs with | nil => exact ⟨rfl, h⟩ | cons _ _ => simp at hlen
      | cons p₁ as iha =>
        obtain ⟨u₁, v₁, A₁⟩ := p₁
        intro bs ra rb hlen h
        cases bs with
        | nil => simp at hlen
        | cons p₂ bs =>
          obtain ⟨u₂, v₂, A₂⟩ := p₂
          simp only [mkPisAV, AnnotTerm.pi.injEq] at h
          obtain ⟨rfl, rfl, rfl, hrest⟩ := h
          obtain ⟨rfl, rfl⟩ := iha bs ra rb (by simpa using hlen) hrest
          exact ⟨rfl, rfl⟩
    exact go fBs fBs' resA resA' (hfBsLen.trans hfBs'Len.symm) h1
  obtain ⟨rfl, rfl⟩ := hfBsEq
  obtain ⟨hwsLen, hwsDen⟩ := denoteMeta_targetPiDomsWith hws
    (fun i fv hfv => openPisAtFvars_getElem? hopF hfv) htyNLb (by rw [hnBsLen, hfvsLen]) (htyNA ▸ htyNDen)
  have hwsW : ∀ (i : Nat) (w : Expr md), ws[i]? = some w → Expr.WScoped (d + i) w := by
    refine targetPiDomsWith_WScoped hws (fun i fv hfv => ?_) htyNW
    obtain ⟨dom, hfvEq⟩ := openPisAtFvars_getElem? hopF hfv
    have hdomW := hfvsW i fv hfv
    rw [hfvEq] at hdomW ⊢
    simp only [Expr.WScoped]
    exact ⟨Nat.lt_succ_self _, hdomW⟩
  -- `res` as `mkAppN`
  have hmkRes := Ix.Kernel.Expr.mkAppN_getApp res
  have hresDen' : denoteMeta acval env φ (d + x.nF) (Expr.mkAppN res.getAppFn res.getAppArgs) = some resA := by
    rwa [hmkRes]
  obtain ⟨resHdA, resArgAs, _, hresSp, rfl⟩ := denoteMeta_mkAppN_inv hresDen'
  have hresArgsLen : res.getAppArgs.length = resArgAs.length := denoteMetaSpine_length_eq hresSp
  have hresArgsWL : ∀ a ∈ res.getAppArgs, Expr.WScoped (d + x.nF) a ∧ a.looseBVarsBounded 0 = true :=
    mkAppN_args_lb0_wscoped (hmkRes.symm ▸ hresLb) (hmkRes.symm ▸ hresW)
  -- Per-IH reading
  have hihsLen : ihs.length = recs.length :=
    (mapM_length_of_eq_some hihs).trans (List.length_range)
  have hrecsMem : ∀ (l : Nat) (rec : Nat × Nat × Nat), recs[l]? = some rec →
      rec.1 < x.nF ∧ x.kinds.getD rec.1 .ordinary = .recursive rec.2.1 rec.2.2 := by
    intro l rec hrec
    have hm := List.mem_of_getElem? hrec
    obtain ⟨i, hi, hfilt⟩ := List.mem_filterMap.mp hm
    have hiLt : i < x.nF := List.mem_range.mp hi
    cases hk : x.kinds.getD i .ordinary with
    | ordinary => rw [hk] at hfilt; cases hfilt
    | recursive t tele =>
      rw [hk] at hfilt
      cases hfilt
      exact ⟨hiLt, hk⟩
  have hihOne : ∀ (l : Nat) (rec : Nat × Nat × Nat) (ihE : Expr md × BinderMeta),
      recs[l]? = some rec → ihs[l]? = some ihE →
      ∃ (xBs : List (Nat × Nat × AnnotTerm)) (hdA : AnnotTerm) (argAs : List AnnotTerm)
        (nB : Nat × Nat × AnnotTerm) (mSlotT : Nat),
        Ix.Kernel.ClassRead.motiveSlot ⟨g.slots, []⟩ rec.2.1 = some mSlotT ∧
        nBs[rec.1]? = some nB ∧
        xBs.length = rec.2.2 ∧
        nB.2.2.liftN (x.nF - rec.1 + l) 0 = mkPisAV xBs (AnnotTerm.mkAppN hdA argAs) ∧
        ihE.2 = g.bm ∧
        ihE.1.looseBVarsBounded 0 = true ∧
        denoteMeta acval env φ (d + x.nF + l) ihE.1 =
          some (mkPisAV (xBs.map fun p => (0, bit, p.2.2))
            (AnnotTerm.mkAppN (.bvar (d + x.nF + l + rec.2.2 - 1 - (g.nP + mSlotT)))
              (argAs.drop (g.cls.getD rec.2.1 default).nPc ++
                [AnnotTerm.mkAppN (.bvar (x.nF - 1 - rec.1 + l + rec.2.2))
                  ((List.range rec.2.2).map fun k => AnnotTerm.bvar (rec.2.2 - 1 - k))]))) := by
    intro l rec ihE hrec hihE
    obtain ⟨ri, rt, rtele⟩ := rec
    dsimp only at *
    have hlLt : l < recs.length := (List.getElem?_eq_some_iff.mp hrec).1
    obtain ⟨riLt, hkind⟩ := hrecsMem l (ri, rt, rtele) hrec
    have htLt : rt < g.cls.length := hrecT ri rt rtele hkind
    obtain ⟨mSlotT, hmsT, hmsTLt⟩ := hmot rt htLt
    have hrange : (List.range recs.length)[l]? = some l := List.getElem?_range hlLt
    obtain ⟨ihE', hihE', hstep⟩ := mapM_getElem?_of_eq_some hihs hrange
    have hEq : ihE' = ihE := Option.some.inj (hihE'.symm.trans hihE)
    subst hEq
    have hrecD : recs.getD l default = (ri, rt, rtele) := by rw [List.getD_eq_getElem?_getD, hrec]; rfl
    have hfmEq : ∀ f : Nat → Option (Nat × Nat × Nat),
        (∀ i, f i = match x.kinds.getD i .ordinary with
          | .recursive t tele => some (i, t, tele)
          | .ordinary => none) →
        (List.range x.nF).filterMap f = recs := fun f hf => by
      dsimp only [recs]; congr 1; funext i; exact hf i
    rw [hfmEq _ (fun i => by cases x.kinds.getD i .ordinary <;> rfl), hrecD] at hstep
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hstep
    obtain ⟨⟨xs, idx⟩, hihP, rfl⟩ := hstep
    have hwSome : ∃ w, ws[ri]? = some w := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨w, hw⟩ := hwSome
    have hnBSome : ∃ nB, nBs[ri]? = some nB := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨nB, hnB⟩ := hnBSome
    obtain ⟨hwLb, hwDen0⟩ := hwsDen ri w nB hw hnB
    have hwW0 : Expr.WScoped (d + ri) w := hwsW ri w hw
    have hwD : ws.getD ri default = w := by rw [List.getD_eq_getElem?_getD, hw]; rfl
    rw [hwD] at hihP
    have hwDenL : denoteMeta acval env φ (d + x.nF + l) w =
        some (nB.2.2.liftN (x.nF - ri + l) 0) := by
      have h1 := denoteMeta_weaken_add_acval (env := env) (φ := φ) hacl (x.nF - ri + l) hwW0
      rw [show d + ri + (x.nF - ri + l) = d + x.nF + l by omega, hwDen0] at h1
      exact h1
    obtain ⟨xBs, hdA, argAs, hxBsLen, hxsLen, hwaEq, hxsSh, hxsDoms, hidxLen, hidxDen⟩ :=
      denoteMeta_classGen_ihParts hihP hwLb hwDenL
    have hfvSome : ∃ fv, fvs[ri]? = some fv := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨fv, hfv⟩ := hfvSome
    obtain ⟨fDom, hfvEq⟩ := openPisAtFvars_getElem? hopF hfv
    have hfvD : fvs.getD ri default = fv := by rw [List.getD_eq_getElem?_getD, hfv]; rfl
    let e := d + x.nF + l
    let bodyE := Expr.mkAppN (g.motVar rt) (idx ++ [Expr.mkAppN (fvs.getD ri default) xs])
    let bodyA := AnnotTerm.mkAppN (.bvar (e + rtele - 1 - (g.nP + mSlotT)))
      (argAs.drop (g.cls.getD rt default).nPc ++
        [AnnotTerm.mkAppN (.bvar (x.nF - 1 - ri + l + rtele))
          ((List.range rtele).map fun k => AnnotTerm.bvar (rtele - 1 - k))])
    have hxsLb0 : ∀ a ∈ xs, a.looseBVarsBounded 0 = true := by
      intro a ha
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨dom, hEq⟩ := hxsSh k xs[k] (List.getElem?_eq_getElem hk)
      rw [hEq]; rfl
    have hidxLb0 : ∀ a ∈ idx, a.looseBVarsBounded 0 = true := by
      intro a ha
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
      have haa : ∃ aa, (argAs.drop (g.cls.getD rt default).nPc)[k]? = some aa :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨aa, haa⟩ := haa
      exact (hidxDen k idx[k] aa (List.getElem?_eq_getElem hk) haa).1
    have hbodyLb : bodyE.looseBVarsBounded 0 = true := by
      refine mkAppN_lb0_of_parts rfl fun a ha => ?_
      rcases List.mem_append.mp ha with h1 | h2
      · exact hidxLb0 a h1
      · simp only [List.mem_singleton] at h2; subst h2
        refine mkAppN_lb0_of_parts ?_ hxsLb0
        rw [hfvD, hfvEq]; rfl
    have hcloseLb : (Ix.Kernel.closeTelescope (xs.map g.binder) e bodyE).looseBVarsBounded 0 = true := by
      refine closeTelescope_lb0 (xs.map g.binder) e bodyE (fun b hb => ?_) hbodyLb
      obtain ⟨fv', hfv', rfl⟩ := List.mem_map.mp hb
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hfv'
      have hp : ∃ p, xBs[k]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨p, hp⟩ := hp
      exact (hxsDoms k xs[k] p (List.getElem?_eq_getElem hk) hp).2.1
    have hbodyDen : denoteMeta acval env φ (e + (xs.map g.binder).length) bodyE = some bodyA := by
      rw [List.length_map, hxsLen]
      refine denoteMeta_mkAppN (by simp only [List.length_append, List.length_singleton, hidxLen]) ?_ fun k a aa ha haa => ?_
      · simp only [Ix.Kernel.ClassGen.motVar, Ix.Kernel.ClassGen.slotVar, hmsT, Option.getD_some,
          denoteMeta]
      · by_cases hk : k < idx.length
        · rw [List.getElem?_append_left hk] at ha
          rw [List.getElem?_append_left (by omega)] at haa
          exact (hidxDen k a aa ha haa).2
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hk)] at ha
          rw [List.getElem?_append_right (by omega), ← hidxLen] at haa
          cases hd : k - idx.length with
          | zero =>
            rw [hd] at ha haa
            simp only [List.getElem?_cons_zero, Option.some.injEq] at ha haa
            subst ha; subst haa
            refine denoteMeta_mkAppN (by simp [hxsLen]) ?_ fun j b bb hb hbb => ?_
            · rw [hfvD, hfvEq]
              simp only [denoteMeta, Option.some.injEq]
              congr 1; simp only [e]; omega
            · have hjLt : j < rtele := by
                have := (List.getElem?_eq_some_iff.mp hb).1; omega
              obtain ⟨dom, hEq⟩ := hxsSh j b hb
              rw [List.getElem?_map, List.getElem?_range hjLt, Option.map_some, Option.some.injEq] at hbb
              subst hbb; rw [hEq]
              simp only [denoteMeta, Option.some.injEq]
              congr 1; omega
          | succ _ => rw [hd] at ha; simp at ha
    have hcloseDen : denoteMeta acval env φ e (Ix.Kernel.closeTelescope (xs.map g.binder) e bodyE) =
        some (mkPisAV (xBs.map fun p => (0, bit, p.2.2)) bodyA) := by
      refine denoteMeta_closeTelescope (xs.map g.binder) e bodyE
        (xBs.map fun p => (0, bit, p.2.2)) bodyA (by simp [hxsLen, hxBsLen]) ?_ hbodyLb hbodyDen
      intro k b p hb hp
      rw [List.getElem?_map] at hb hp
      cases hfv' : xs[k]? with
      | none => simp [hfv'] at hb
      | some fv' =>
        cases hq : xBs[k]? with
        | none => simp [hq] at hp
        | some q =>
          simp only [hfv', Option.map_some, Option.some.injEq] at hb
          simp only [hq, Option.map_some, Option.some.injEq] at hp
          subst hb; subst hp
          obtain ⟨_, hlb', hden'⟩ := hxsDoms k fv' q hfv' hq
          exact ⟨rfl, rfl, hlb', hden'⟩
    exact ⟨xBs, hdA, argAs, nB, mSlotT, hmsT, hnB, hxBsLen, hwaEq, rfl, hcloseLb, hcloseDen⟩
  -- Build `ihBs` from `ihs` via `denoteMeta`
  have hihBsEx : ∃ ihBs : List (Nat × Nat × AnnotTerm),
      ihBs.length = recs.length ∧
      (∀ (l : Nat) (ihE : Expr md × BinderMeta) (ihB : Nat × Nat × AnnotTerm),
        ihs[l]? = some ihE → ihBs[l]? = some ihB →
        ihB.1 = 0 ∧ ihB.2.1 = pwBit φ ihE.2.pw ∧ ihE.1.looseBVarsBounded 0 = true ∧
        denoteMeta acval env φ (d + x.nF + l) ihE.1 = some ihB.2.2) ∧
      (∀ (l : Nat) (rec : Nat × Nat × Nat) (ihB : Nat × Nat × AnnotTerm),
        recs[l]? = some rec → ihBs[l]? = some ihB →
        ∃ (xBs : List (Nat × Nat × AnnotTerm)) (hdA : AnnotTerm) (argAs : List AnnotTerm)
          (nB : Nat × Nat × AnnotTerm) (mSlotT : Nat),
          Ix.Kernel.ClassRead.motiveSlot ⟨g.slots, []⟩ rec.2.1 = some mSlotT ∧
          nBs[rec.1]? = some nB ∧
          xBs.length = rec.2.2 ∧
          nB.2.2.liftN (x.nF - rec.1 + l) 0 = mkPisAV xBs (AnnotTerm.mkAppN hdA argAs) ∧
          ihB = (0, bit, mkPisAV (xBs.map fun p => (0, bit, p.2.2))
            (AnnotTerm.mkAppN (.bvar (d + x.nF + l + rec.2.2 - 1 - (g.nP + mSlotT)))
              (argAs.drop (g.cls.getD rec.2.1 default).nPc ++
                [AnnotTerm.mkAppN (.bvar (x.nF - 1 - rec.1 + l + rec.2.2))
                  ((List.range rec.2.2).map fun k => AnnotTerm.bvar (rec.2.2 - 1 - k))])))) := by
    let ihBs := (List.range recs.length).map fun l =>
      (0, bit, (denoteMeta acval env φ (d + x.nF + l) (ihs.getD l default).1).getD default)
    refine ⟨ihBs, by simp [ihBs], ?_, ?_⟩
    · intro l ihE ihB hihE hihB
      have hlLt : l < recs.length := by have := (List.getElem?_eq_some_iff.mp hihE).1; omega
      have hrec : ∃ rec, recs[l]? = some rec := ⟨_, List.getElem?_eq_getElem hlLt⟩
      obtain ⟨rec, hrec⟩ := hrec
      obtain ⟨xBs, hdA, argAs, nB, mSlotT, _, _, _, _, hbm, hlb, hden⟩ := hihOne l rec ihE hrec hihE
      simp only [ihBs, List.getElem?_map, List.getElem?_range hlLt, Option.map_some, Option.some.injEq] at hihB
      have hget : ihs.getD l default = ihE := by rw [List.getD_eq_getElem?_getD, hihE]; rfl
      rw [hget, hden, Option.getD_some] at hihB
      subst hihB
      exact ⟨rfl, by rw [hbm]; rfl, hlb, hden⟩
    · intro l rec ihB hrec hihB
      have hlLt : l < recs.length := (List.getElem?_eq_some_iff.mp hrec).1
      have hihE : ∃ ihE, ihs[l]? = some ihE := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨ihE, hihE⟩ := hihE
      obtain ⟨xBs, hdA, argAs, nB, mSlotT, hmsT, hnB, hxBsLen, hwaEq, _, _, hden⟩ :=
        hihOne l rec ihE hrec hihE
      simp only [ihBs, List.getElem?_map, List.getElem?_range hlLt, Option.map_some, Option.some.injEq] at hihB
      have hget : ihs.getD l default = ihE := by rw [List.getD_eq_getElem?_getD, hihE]; rfl
      rw [hget, hden, Option.getD_some] at hihB
      subst hihB
      exact ⟨xBs, hdA, argAs, nB, mSlotT, hmsT, hnB, hxBsLen, hwaEq, rfl⟩
  obtain ⟨ihBs, hihBsLen, hihBsOk, hihBsSpec⟩ := hihBsEx
  obtain ⟨mSlotC, hmsC, hmsCLt⟩ := hmot c hcLt
  let conclE := Expr.mkAppN (g.motVar c)
    (res.getAppArgs.drop ci.nPc ++ [Expr.mkAppN (.const x.cv.name ci.lvls) (ci.ds ++ fvs)])
  let conclA := AnnotTerm.mkAppN (.bvar (d + x.nF + recs.length - 1 - (g.nP + mSlotC)))
    ((resArgAs.drop ci.nPc).map (·.liftN recs.length 0) ++
      [AnnotTerm.mkAppN (acval x.cv.name (Level.substFn φ cvC.levelParams ci.lvls))
        (dsA.map (·.liftN (x.nF + recs.length) 0) ++
          (List.range x.nF).map fun i => AnnotTerm.bvar (x.nF + recs.length - 1 - i))])
  have hconclLb : conclE.looseBVarsBounded 0 = true := by
    refine mkAppN_lb0_of_parts rfl fun a ha => ?_
    rcases List.mem_append.mp ha with h1 | h2
    · exact (hresArgsWL a (List.mem_of_mem_drop h1)).2
    · simp only [List.mem_singleton] at h2; subst h2
      refine mkAppN_lb0_of_parts rfl fun b hb => ?_
      rcases List.mem_append.mp hb with hb1 | hb2
      · exact (hdsW b hb1).2
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb2
        obtain ⟨dom, hfvEq⟩ := openPisAtFvars_getElem? hopF (List.getElem?_eq_getElem hi)
        rw [hfvEq]; rfl
  have hminLb : (Ix.Kernel.closeTelescope (fvs.map g.binder ++ ihs) d conclE).looseBVarsBounded 0 = true := by
    refine closeTelescope_lb0 (fvs.map g.binder ++ ihs) d conclE (fun b hb => ?_) hconclLb
    rcases List.mem_append.mp hb with hb1 | hb2
    · obtain ⟨fv, hfv, rfl⟩ := List.mem_map.mp hb1
      exact hfvsLb fv hfv
    · obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hb2
      have hihB : ∃ ihB, ihBs[l]? = some ihB := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨ihB, hihB⟩ := hihB
      exact (hihBsOk l ihs[l] ihB (List.getElem?_eq_getElem hl) hihB).2.2.1
  have hdsLen : ci.ds.length = dsA.length := denoteMetaSpine_length_eq hdsSp
  have hconclDen : denoteMeta acval env φ (d + (fvs.map g.binder ++ ihs).length) conclE = some conclA := by
    have hdep : d + (fvs.map g.binder ++ ihs).length = d + x.nF + recs.length := by
      simp [hfvsLen, hihsLen]; omega
    rw [hdep]
    refine denoteMeta_mkAppN (by simp [hresArgsLen]) ?_ fun k a aa ha haa => ?_
    · simp only [Ix.Kernel.ClassGen.motVar, Ix.Kernel.ClassGen.slotVar, hmsC, Option.getD_some,
        denoteMeta]
    · by_cases hk : k < (res.getAppArgs.drop ci.nPc).length
      · rw [List.getElem?_append_left hk, List.getElem?_drop] at ha
        rw [List.getElem?_append_left (by simp only [List.length_map, List.length_drop]; simp only [List.length_drop] at hk; omega),
          List.getElem?_map, List.getElem?_drop] at haa
        cases hra : resArgAs[ci.nPc + k]? with
        | none => simp [hra] at haa
        | some ra =>
          simp only [hra, Option.map_some, Option.some.injEq] at haa
          subst haa
          obtain ⟨ra', hra', hden0⟩ := denoteMetaSpine_getElem? hresSp (ci.nPc + k) a ha
          have hraEq : ra' = ra := Option.some.inj (hra'.symm.trans hra)
          subst hraEq
          have hw0 := (hresArgsWL a (List.mem_of_getElem? ha)).1
          rw [denoteMeta_weaken_add_acval hacl recs.length hw0, hden0]
          rfl
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hk)] at ha
        rw [List.getElem?_append_right (by simp only [List.length_map, List.length_drop]; simp only [List.length_drop] at hk; omega),
          List.length_map, List.length_drop, ← hresArgsLen, ← List.length_drop] at haa
        cases hd : k - (res.getAppArgs.drop ci.nPc).length with
        | zero =>
          rw [hd] at ha haa
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha haa
          subst ha; subst haa
          refine denoteMeta_mkAppN (by simp [hdsLen, hfvsLen]) ?_ fun j b bb hb hbb => ?_
          · simp only [denoteMeta, hfindX, ConstantInfo.toConstantVal, hlvlLen, ↓reduceIte]
          · by_cases hj : j < ci.ds.length
            · rw [List.getElem?_append_left hj] at hb
              rw [List.getElem?_append_left (by rw [List.length_map, ← hdsLen]; exact hj), List.getElem?_map] at hbb
              cases hda : dsA[j]? with
              | none => simp [hda] at hbb
              | some da =>
                simp only [hda, Option.map_some, Option.some.injEq] at hbb
                subst hbb
                obtain ⟨da', hda', hden0⟩ := denoteMetaSpine_getElem? hdsSp j b hb
                have hdaEq : da' = da := Option.some.inj (hda'.symm.trans hda)
                subst hdaEq
                have hw0 := (hdsW b (List.mem_of_getElem? hb)).1
                rw [show d + x.nF + recs.length = d + (x.nF + recs.length) by omega,
                  denoteMeta_weaken_add_acval hacl (x.nF + recs.length) hw0, hden0]
                rfl
            · rw [List.getElem?_append_right (Nat.le_of_not_lt hj)] at hb
              rw [List.getElem?_append_right (by rw [List.length_map, ← hdsLen]; exact Nat.le_of_not_lt hj),
                List.length_map, ← hdsLen] at hbb
              have hlt : j - ci.ds.length < x.nF := by
                have := (List.getElem?_eq_some_iff.mp hb).1; omega
              obtain ⟨dom, hfvEq⟩ := openPisAtFvars_getElem? hopF hb
              rw [List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.some.injEq] at hbb
              subst hbb; rw [hfvEq]
              simp only [denoteMeta, Option.some.injEq]
              congr 1; omega
        | succ _ => rw [hd] at ha; simp at ha
  refine ⟨ihBs, resHdA, resArgAs, mSlotC, hmsC, rfl, hihBsLen, hminLb, hihBsSpec, ?_⟩
  refine denoteMeta_closeTelescope (fvs.map g.binder ++ ihs) d conclE
    (fBs.map (fun p => (0, bit, p.2.2)) ++ ihBs) conclA
    (by simp [hfvsLen, hihsLen, hfBsLen, hihBsLen]) ?_ hconclLb hconclDen
  intro i b p hb hp
  by_cases hi : i < x.nF
  · rw [List.getElem?_append_left (by simp [hfvsLen]; exact hi), List.getElem?_map] at hb
    rw [List.getElem?_append_left (by simp [hfBsLen]; exact hi), List.getElem?_map] at hp
    cases hfv : fvs[i]? with
    | none => simp [hfv] at hb
    | some fv =>
      cases hq : fBs[i]? with
      | none => simp [hq] at hp
      | some q =>
        simp only [hfv, Option.map_some, Option.some.injEq] at hb
        simp only [hq, Option.map_some, Option.some.injEq] at hp
        subst hb; subst hp
        exact ⟨rfl, rfl, hfvsLb fv (List.mem_of_getElem? hfv), (hfDoms i fv q hfv hq).2⟩
  · rw [List.getElem?_append_right (by simp [hfvsLen]; exact Nat.le_of_not_lt hi)] at hb
    rw [List.getElem?_append_right (by simp [hfBsLen]; exact Nat.le_of_not_lt hi)] at hp
    simp only [List.length_map, hfvsLen, hfBsLen] at hb hp
    obtain ⟨h0, hpw, hlb, hden⟩ := hihBsOk (i - x.nF) b p hb hp
    have hdep : d + i = d + x.nF + (i - x.nF) := by omega
    exact ⟨h0, hpw, hlb, by rwa [hdep]⟩

omit [SetTheory V] in
/-- Exact `denoteMeta` reading of `classGenRule g recOf rlvls c x = some gen` in `envBare`. -/
theorem denoteMeta_classGenRule {acR : Key md → (LevelParam → Nat) → AnnotTerm}
    {envBare : Env md} {φ : LevelParam → Nat}
    (hacl : ∀ (n : Key md) (ψ : LevelParam → Nat) (j : Nat), (acR n ψ).liftN 1 j = acR n ψ)
    {g : ClassGen md} {recOf : Nat → Option (Key md)} {rlvls : List Level}
    {c minSlot : Nat} {x : ClassCtor md} {gen : Expr md}
    {tyDA tyNA : AnnotTerm} {fBs nBs : List (Nat × Nat × AnnotTerm)}
    {resA nBodyA : AnnotTerm} {preBs : List (Nat × Nat × AnnotTerm)}
    {recsSpec : List (UniformRecSpec md)} {ihsSlot : List (Nat × Nat)}
    (hparamFv : ∀ p, p < g.nP → ∃ dom, g.params[p]? = some (.fvar p dom))
    (hpreLen : g.pre.length = preBs.length)
    (hpreOk : ∀ (i : Nat) (b : Expr md × BinderMeta) (p : Nat × Nat × AnnotTerm),
      g.pre[i]? = some b → preBs[i]? = some p →
      p.2.1 = pwBit φ b.2.pw ∧ b.1.looseBVarsBounded 0 = true ∧
      denoteMeta acR envBare φ i b.1 = some p.2.2)
    (hminFind : ((List.range g.slots.length).zip g.slots).find? (fun p =>
      match p.2 with | .minor c' C _ => c' == c && C == x.cv.name | _ => false) =
      some (minSlot, ClassSlot.minor c x.cv.name ihsSlot))
    (hgen : Ix.Kernel.classGenRule g recOf rlvls c x = some gen)
    (htyDW : Expr.WScoped g.pre.length x.tyD) (htyDLb : x.tyD.looseBVarsBounded 0 = true)
    (htyDDen : denoteMeta acR envBare φ g.pre.length x.tyD = some tyDA)
    (htyDA : tyDA = mkPisAV fBs resA) (hfBsLen : fBs.length = x.nF)
    (htyNW : Expr.WScoped g.pre.length x.tyN) (htyNLb : x.tyN.looseBVarsBounded 0 = true)
    (htyNDen : denoteMeta acR envBare φ g.pre.length x.tyN = some tyNA)
    (htyNA : tyNA = mkPisAV nBs nBodyA) (hnBsLen : nBs.length = x.nF)
    (hrecFind : ∀ t rName, recOf t = some rName →
      ∃ rSpec, recsSpec[t]? = some rSpec ∧ rSpec.cv.name = rName ∧
        envBare.find? rName = some (.recInfo rSpec.cv rSpec.majorIdx rSpec.numRecParams []) ∧
        rlvls.length = rSpec.cv.levelParams.length) :
    let bit := pwBit φ (Ix.Kernel.Level.zeronessOf g.elim)
    let rP := g.pre.length
    let recs := (List.range x.nF).filterMap fun i =>
      match x.kinds.getD i .ordinary with
      | .recursive t tele => some (i, t, tele)
      | .ordinary => none
    ∃ (ihLams : List AnnotTerm),
      ihLams.length = recs.length ∧
      (∀ (l : Nat) (rec : Nat × Nat × Nat) (ihL : AnnotTerm),
        recs[l]? = some rec → ihLams[l]? = some ihL →
        ∃ (xBs : List (Nat × Nat × AnnotTerm)) (hdA : AnnotTerm) (argAs : List AnnotTerm)
          (nB : Nat × Nat × AnnotTerm) (rSpec : UniformRecSpec md),
          recOf rec.2.1 = some rSpec.cv.name ∧
          recsSpec[rec.2.1]? = some rSpec ∧
          nBs[rec.1]? = some nB ∧
          xBs.length = rec.2.2 ∧
          nB.2.2.liftN (x.nF - rec.1) 0 = mkPisAV xBs (AnnotTerm.mkAppN hdA argAs) ∧
          ihL = mkLamsAV (xBs.map fun p => (bit, p.2.2))
            (AnnotTerm.mkAppN
              (acR rSpec.cv.name (Level.substFn φ rSpec.cv.levelParams rlvls))
              ((List.range rP).map (fun i => AnnotTerm.bvar (rP + x.nF + rec.2.2 - 1 - i)) ++
                argAs.drop (g.cls.getD rec.2.1 default).nPc ++
                [AnnotTerm.mkAppN (.bvar (x.nF - 1 - rec.1 + rec.2.2))
                  ((List.range rec.2.2).map fun k => AnnotTerm.bvar (rec.2.2 - 1 - k))]))) ∧
      denoteMeta acR envBare φ 0 gen =
        some (mkLamsAV (preBs.map (fun p => (p.2.1, p.2.2)) ++ fBs.map (fun p => (bit, p.2.2)))
          (AnnotTerm.mkAppN (.bvar (rP + x.nF - 1 - (g.nP + minSlot)))
            ((List.range x.nF).map (fun i => AnnotTerm.bvar (x.nF - 1 - i)) ++ ihLams))) := by
  intro bit rP recs
  unfold Ix.Kernel.classGenRule at hgen
  dsimp only at hgen
  simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at hgen
  obtain ⟨⟨minSlot', sl'⟩, hfind', ⟨fvs, res⟩, hopF, ws, hws, ihs, hihs, rfl⟩ := hgen
  have hslotEq : minSlot' = minSlot := by
    have hpred : (fun p : Nat × ClassSlot md =>
        match p.2 with | .minor c' C _ => c' == c && C == x.cv.name | _ => false) =
        (fun x_1 : Nat × ClassSlot md =>
        match x_1.2 with | .minor c' C _ => c' == c && C == x.cv.name | _ => false) := by
      funext ⟨_, sl⟩; cases sl <;> rfl
    have h1 := (congrArg (fun f => ((List.range g.slots.length).zip g.slots).find? f) hpred).symm.trans hfind'
    have h2 := h1.symm.trans hminFind
    cases h2; rfl
  dsimp only at hws hihs ⊢
  have hfvsLen : fvs.length = x.nF := openPisAtFvars_length hopF
  obtain ⟨fBs', resA', hfBs'Len, htyDA', _, hfDoms⟩ := openPisAtFvars_denoteMeta hopF htyDDen
  obtain ⟨hfvsLb, _⟩ := openPisAtFvars_looseBVarsBounded hopF htyDLb
  obtain ⟨hfvsW, _⟩ := openPisAtFvars_WScoped hopF htyDW
  have hfBsEq : fBs' = fBs := by
    have h1 : mkPisAV fBs' resA' = mkPisAV fBs resA := htyDA'.symm.trans htyDA
    have go : ∀ (as bs : List (Nat × Nat × AnnotTerm)) (ra rb : AnnotTerm),
        as.length = bs.length → mkPisAV as ra = mkPisAV bs rb → as = bs := by
      intro as
      induction as with
      | nil => intro bs _ _ hlen _; cases bs with | nil => rfl | cons _ _ => simp at hlen
      | cons p₁ as iha =>
        obtain ⟨u₁, v₁, A₁⟩ := p₁
        intro bs ra rb hlen h
        cases bs with
        | nil => simp at hlen
        | cons p₂ bs =>
          obtain ⟨u₂, v₂, A₂⟩ := p₂
          simp only [mkPisAV, AnnotTerm.pi.injEq] at h
          obtain ⟨rfl, rfl, rfl, hrest⟩ := h
          exact congrArg ((u₁, v₁, A₁) :: ·) (iha bs ra rb (by simpa using hlen) hrest)
    exact go fBs' fBs resA' resA (hfBs'Len.trans hfBsLen.symm) h1
  rw [hfBsEq] at hfDoms
  obtain ⟨hwsLen, hwsDen⟩ := denoteMeta_targetPiDomsWith hws
    (fun i fv hfv => openPisAtFvars_getElem? hopF hfv) htyNLb (by rw [hnBsLen, hfvsLen]) (htyNA ▸ htyNDen)
  have hwsW : ∀ (i : Nat) (w : Expr md), ws[i]? = some w → Expr.WScoped (rP + i) w := by
    refine targetPiDomsWith_WScoped hws (fun i fv hfv => ?_) htyNW
    obtain ⟨dom, hfvEq⟩ := openPisAtFvars_getElem? hopF hfv
    have hdomW := hfvsW i fv hfv
    rw [hfvEq] at hdomW ⊢
    simp only [Expr.WScoped]
    exact ⟨Nat.lt_succ_self _, hdomW⟩
  -- Relate `filterMapM` on `List.range x.nF` to `recs`!
  let pvars := (List.range rP).map fun i =>
    if i < g.nP then g.params.getD i default else g.slotVar (i - g.nP)
  have hpvarsSh : ∀ (i : Nat) (pv : Expr md), pvars[i]? = some pv → ∃ dom, pv = .fvar i dom := by
    intro i pv hpv
    have hilt : i < rP := by have := (List.getElem?_eq_some_iff.mp hpv).1; simpa [pvars] using this
    simp only [pvars, List.getElem?_map, List.getElem?_range hilt, Option.map_some, Option.some.injEq] at hpv
    subst hpv
    by_cases h1 : i < g.nP
    · simp only [h1, ↓reduceIte]
      obtain ⟨dom, hdom⟩ := hparamFv i h1
      rw [List.getD_eq_getElem?_getD, hdom]
      exact ⟨dom, rfl⟩
    · simp only [h1, ↓reduceIte, Ix.Kernel.ClassGen.slotVar]
      exact ⟨.sort .zero, by congr 1; omega⟩
  have hfm : ∀ (is : List Nat) (ys : List (Expr md)),
      (∀ i ∈ is, i < x.nF) →
      is.filterMapM (fun i =>
        match x.kinds.getD i .ordinary with
        | .ordinary => some none
        | .recursive t tele => do
          let f := fvs.getD i default
          let (xs, idx) ← g.ihParts t tele (ws.getD i default) (rP + x.nF)
          let r ← recOf t
          pure (some (Ix.Kernel.closeLams (xs.map g.binder) (rP + x.nF)
            (Expr.mkAppN (.const r rlvls) (pvars ++ idx ++ [Expr.mkAppN f xs]))))) = some ys →
      let rs := is.filterMap fun i =>
        match x.kinds.getD i .ordinary with
        | .recursive t tele => some (i, t, tele)
        | .ordinary => none
      ys.length = rs.length ∧
      ∀ (l : Nat) (rec : Nat × Nat × Nat) (ihE : Expr md),
        rs[l]? = some rec → ys[l]? = some ihE →
        ∃ (xBs : List (Nat × Nat × AnnotTerm)) (hdA : AnnotTerm) (argAs : List AnnotTerm)
          (nB : Nat × Nat × AnnotTerm) (rSpec : UniformRecSpec md),
          recOf rec.2.1 = some rSpec.cv.name ∧
          recsSpec[rec.2.1]? = some rSpec ∧
          nBs[rec.1]? = some nB ∧
          xBs.length = rec.2.2 ∧
          nB.2.2.liftN (x.nF - rec.1) 0 = mkPisAV xBs (AnnotTerm.mkAppN hdA argAs) ∧
          ihE.looseBVarsBounded 0 = true ∧
          denoteMeta acR envBare φ (rP + x.nF) ihE =
            some (mkLamsAV (xBs.map fun p => (bit, p.2.2))
              (AnnotTerm.mkAppN
                (acR rSpec.cv.name (Level.substFn φ rSpec.cv.levelParams rlvls))
                ((List.range rP).map (fun i => AnnotTerm.bvar (rP + x.nF + rec.2.2 - 1 - i)) ++
                  argAs.drop (g.cls.getD rec.2.1 default).nPc ++
                  [AnnotTerm.mkAppN (.bvar (x.nF - 1 - rec.1 + rec.2.2))
                    ((List.range rec.2.2).map fun k => AnnotTerm.bvar (rec.2.2 - 1 - k))]))) := by
    intro is
    induction is with
    | nil =>
      intro ys _ h
      simp only [List.filterMapM, List.filterMapM.loop, pure, Option.some.injEq] at h
      subst h
      exact ⟨rfl, fun _ _ _ hr _ => nomatch hr⟩
    | cons i is ih =>
      intro ys his h
      have hiLt : i < x.nF := his i (.head _)
      have his' : ∀ j ∈ is, j < x.nF := fun j hj => his j (.tail _ hj)
      -- Unfold one step of `filterMapM` via helper `filterMapM_cons`!
      have hfmCons : ∀ {α β : Type _} (f : α → Option (Option β)) (a : α) (as : List α) (out : List β),
          (a :: as).filterMapM f = some out →
          ∃ opt rest, f a = some opt ∧ as.filterMapM f = some rest ∧
            out = match opt with | none => rest | some b => b :: rest := by
        intro α β f a as out h0
        have hloop : ∀ (ls : List α) (acc : List β) (res : List β),
            List.filterMapM.loop f ls acc = some res ↔
            ∃ tail, List.filterMapM.loop f ls [] = some tail ∧ res = acc.reverse ++ tail := by
          intro ls
          induction ls with
          | nil =>
            intro acc res
            simp only [List.filterMapM.loop, pure, Option.some.injEq]
            constructor
            · intro h1; exact ⟨[], rfl, by simpa using h1.symm⟩
            · rintro ⟨tail, ht, rfl⟩; cases ht; simp
          | cons x xs ihx =>
            intro acc res
            simp only [List.filterMapM.loop, Bind.bind]
            cases hfx : f x with
            | none => simp
            | some ox =>
              simp only [Option.bind_some]
              cases ox with
              | none => exact ihx acc res
              | some b =>
                rw [ihx (b :: acc) res]
                constructor
                · rintro ⟨tail, ht, rfl⟩
                  refine ⟨b :: tail, (ihx [b] (b :: tail)).mpr ⟨tail, ht, by simp⟩, by simp [List.append_assoc]⟩
                · rintro ⟨tail', ht', rfl⟩
                  obtain ⟨tail, ht, rfl⟩ := (ihx [b] tail').mp ht'
                  exact ⟨tail, ht, by simp [List.append_assoc]⟩
        simp only [List.filterMapM, List.filterMapM.loop, Bind.bind] at h0
        cases hfa : f a with
        | none => rw [hfa] at h0; simp at h0
        | some opt =>
          rw [hfa] at h0
          simp only [Option.bind_some] at h0
          cases opt with
          | none => exact ⟨none, out, rfl, h0, rfl⟩
          | some b =>
            obtain ⟨tail, ht, rfl⟩ := (hloop as [b] out).mp h0
            exact ⟨some b, tail, rfl, ht, by simp⟩
      obtain ⟨opt, rest, hfa, hrest, rfl⟩ := hfmCons _ i is ys h
      obtain ⟨hrestLen, hrestOk⟩ := ih rest his' hrest
      cases hk : x.kinds.getD i .ordinary with
      | ordinary =>
        simp only [hk, Option.some.injEq] at hfa
        subst hfa
        show rest.length = (List.filterMap _ (i :: is)).length ∧ _
        rw [List.filterMap_cons, hk]
        exact ⟨hrestLen, hrestOk⟩
      | recursive t tele =>
        simp only [hk, Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at hfa
        obtain ⟨⟨xs, idx⟩, hihP, rName, hrName, rfl⟩ := hfa
        obtain ⟨rSpec, hrSpecAt, rfl, hfindR, hrlvlLen⟩ := hrecFind t rName hrName
        have hwSome : ∃ w, ws[i]? = some w := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨w, hw⟩ := hwSome
        have hnBSome : ∃ nB, nBs[i]? = some nB := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨nB, hnB⟩ := hnBSome
        obtain ⟨hwLb, hwDen0⟩ := hwsDen i w nB hw hnB
        have hwW0 : Expr.WScoped (rP + i) w := hwsW i w hw
        have hwD : ws.getD i default = w := by rw [List.getD_eq_getElem?_getD, hw]; rfl
        rw [hwD] at hihP
        have hwDenF : denoteMeta acR envBare φ (rP + x.nF) w = some (nB.2.2.liftN (x.nF - i) 0) := by
          have h1 := denoteMeta_weaken_add_acval (env := envBare) (φ := φ) hacl (x.nF - i) hwW0
          rw [show rP + i + (x.nF - i) = rP + x.nF by omega, hwDen0] at h1
          exact h1
        obtain ⟨xBs, hdA, argAs, hxBsLen, hxsLen, hwaEq, hxsSh, hxsDoms, hidxLen, hidxDen⟩ :=
          denoteMeta_classGen_ihParts hihP hwLb hwDenF
        have hfvSome : ∃ fv, fvs[i]? = some fv := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨fv, hfv⟩ := hfvSome
        obtain ⟨fDom, hfvEq⟩ := openPisAtFvars_getElem? hopF hfv
        have hfvD : fvs.getD i default = fv := by rw [List.getD_eq_getElem?_getD, hfv]; rfl
        let bodyE := Expr.mkAppN (.const rSpec.cv.name rlvls) (pvars ++ idx ++ [Expr.mkAppN (fvs.getD i default) xs])
        let bodyA := AnnotTerm.mkAppN
          (acR rSpec.cv.name (Level.substFn φ rSpec.cv.levelParams rlvls))
          ((List.range rP).map (fun k => AnnotTerm.bvar (rP + x.nF + tele - 1 - k)) ++
            argAs.drop (g.cls.getD t default).nPc ++
            [AnnotTerm.mkAppN (.bvar (x.nF - 1 - i + tele))
              ((List.range tele).map fun k => AnnotTerm.bvar (tele - 1 - k))])
        have hbodyLb : bodyE.looseBVarsBounded 0 = true := by
          refine mkAppN_lb0_of_parts rfl fun a ha => ?_
          rcases List.mem_append.mp ha with h1 | h2
          · rcases List.mem_append.mp h1 with h11 | h12
            · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h11
              obtain ⟨dom, hEq⟩ := hpvarsSh k pvars[k] (List.getElem?_eq_getElem hk)
              rw [hEq]; rfl
            · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h12
              have haa : ∃ aa, (argAs.drop (g.cls.getD t default).nPc)[k]? = some aa :=
                ⟨_, List.getElem?_eq_getElem (by omega)⟩
              obtain ⟨aa, haa⟩ := haa
              exact (hidxDen k idx[k] aa (List.getElem?_eq_getElem hk) haa).1
          · simp only [List.mem_singleton] at h2; subst h2
            refine mkAppN_lb0_of_parts (by rw [hfvD, hfvEq]; rfl) fun b hb => ?_
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
            obtain ⟨dom, hEq⟩ := hxsSh k xs[k] (List.getElem?_eq_getElem hk)
            rw [hEq]; rfl
        have hlamLb : (Ix.Kernel.closeLams (xs.map g.binder) (rP + x.nF) bodyE).looseBVarsBounded 0 = true := by
          refine closeLams_lb0 (xs.map g.binder) (rP + x.nF) bodyE (fun b hb => ?_) hbodyLb
          obtain ⟨fv', hfv', rfl⟩ := List.mem_map.mp hb
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hfv'
          have hp : ∃ p, xBs[k]? = some p := ⟨_, List.getElem?_eq_getElem (by omega)⟩
          obtain ⟨p, hp⟩ := hp
          exact (hxsDoms k xs[k] p (List.getElem?_eq_getElem hk) hp).2.1
        have hbodyDen : denoteMeta acR envBare φ (rP + x.nF + (xs.map g.binder).length) bodyE = some bodyA := by
          rw [List.length_map, hxsLen]
          refine denoteMeta_mkAppN (by simp only [List.length_append, List.length_singleton, pvars, List.length_map, List.length_range, hidxLen]) ?_ fun k a aa ha haa => ?_
          · simp only [denoteMeta, hfindR, ConstantInfo.toConstantVal, hrlvlLen, ↓reduceIte]
          · by_cases hk1 : k < rP
            · rw [List.append_assoc, List.getElem?_append_left (by simp [pvars]; exact hk1)] at ha
              rw [List.append_assoc, List.getElem?_append_left (by simp; exact hk1),
                List.getElem?_map, List.getElem?_range hk1, Option.map_some, Option.some.injEq] at haa
              subst haa
              obtain ⟨dom, hEq⟩ := hpvarsSh k a ha
              rw [hEq]; simp [denoteMeta]
            · rw [List.append_assoc, List.getElem?_append_right (by simp [pvars]; exact Nat.le_of_not_lt hk1)] at ha
              rw [List.append_assoc, List.getElem?_append_right (by simp; exact Nat.le_of_not_lt hk1)] at haa
              simp only [pvars, List.length_map, List.length_range] at ha haa
              let k' := k - rP
              by_cases hk2 : k' < idx.length
              · rw [List.getElem?_append_left hk2] at ha
                rw [List.getElem?_append_left (by omega)] at haa
                exact (hidxDen k' a aa ha haa).2
              · rw [List.getElem?_append_right (Nat.le_of_not_lt hk2)] at ha
                rw [List.getElem?_append_right (by omega), ← hidxLen] at haa
                cases hd : k' - idx.length with
                | zero =>
                  rw [hd] at ha haa
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at ha haa
                  subst ha; subst haa
                  refine denoteMeta_mkAppN (by simp [hxsLen]) ?_ fun j b bb hb hbb => ?_
                  · rw [hfvD, hfvEq]
                    simp only [denoteMeta, Option.some.injEq]
                    congr 1; omega
                  · have hjLt : j < tele := by
                      have := (List.getElem?_eq_some_iff.mp hb).1; omega
                    obtain ⟨dom, hEq⟩ := hxsSh j b hb
                    rw [List.getElem?_map, List.getElem?_range hjLt, Option.map_some, Option.some.injEq] at hbb
                    subst hbb; rw [hEq]
                    simp only [denoteMeta, Option.some.injEq]
                    congr 1; omega
                | succ _ => rw [hd] at ha; simp at ha
        have hlamDen : denoteMeta acR envBare φ (rP + x.nF)
            (Ix.Kernel.closeLams (xs.map g.binder) (rP + x.nF) bodyE) =
            some (mkLamsAV (xBs.map fun p => (bit, p.2.2)) bodyA) := by
          refine denoteMeta_closeLams (xs.map g.binder) (rP + x.nF) bodyE
            (xBs.map fun p => (bit, p.2.2)) bodyA (by simp [hxsLen, hxBsLen]) ?_ hbodyLb hbodyDen
          intro k b p hb hp
          rw [List.getElem?_map] at hb hp
          cases hfv' : xs[k]? with
          | none => simp [hfv'] at hb
          | some fv' =>
            cases hq : xBs[k]? with
            | none => simp [hq] at hp
            | some q =>
              simp only [hfv', Option.map_some, Option.some.injEq] at hb
              simp only [hq, Option.map_some, Option.some.injEq] at hp
              subst hb; subst hp
              obtain ⟨_, hlb', hden'⟩ := hxsDoms k fv' q hfv' hq
              exact ⟨rfl, hlb', hden'⟩
        simp only [List.filterMap_cons, hk]
        refine ⟨by simp [hrestLen], fun l rec ihE hrec hihE => ?_⟩
        cases l with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hrec hihE
          subst hrec; subst hihE
          exact ⟨xBs, hdA, argAs, nB, rSpec, hrName, hrSpecAt, hnB, hxBsLen, hwaEq, hlamLb, hlamDen⟩
        | succ l' =>
          simp only [List.getElem?_cons_succ] at hrec hihE
          exact hrestOk l' rec ihE hrec hihE
  obtain ⟨hihsLen', hihsOk'⟩ := hfm (List.range x.nF) ihs (fun _ hi => List.mem_range.mp hi) hihs
  have hihsLen : ihs.length = recs.length := hihsLen'
  have hihsOk : ∀ (l : Nat) (rec : Nat × Nat × Nat) (ihE : Expr md),
      recs[l]? = some rec → ihs[l]? = some ihE →
      ∃ (xBs : List (Nat × Nat × AnnotTerm)) (hdA : AnnotTerm) (argAs : List AnnotTerm)
        (nB : Nat × Nat × AnnotTerm) (rSpec : UniformRecSpec md),
        recOf rec.2.1 = some rSpec.cv.name ∧
        recsSpec[rec.2.1]? = some rSpec ∧
        nBs[rec.1]? = some nB ∧
        xBs.length = rec.2.2 ∧
        nB.2.2.liftN (x.nF - rec.1) 0 = mkPisAV xBs (AnnotTerm.mkAppN hdA argAs) ∧
        ihE.looseBVarsBounded 0 = true ∧
        denoteMeta acR envBare φ (rP + x.nF) ihE =
          some (mkLamsAV (xBs.map fun p => (bit, p.2.2))
            (AnnotTerm.mkAppN
              (acR rSpec.cv.name (Level.substFn φ rSpec.cv.levelParams rlvls))
              ((List.range rP).map (fun i => AnnotTerm.bvar (rP + x.nF + rec.2.2 - 1 - i)) ++
                argAs.drop (g.cls.getD rec.2.1 default).nPc ++
                [AnnotTerm.mkAppN (.bvar (x.nF - 1 - rec.1 + rec.2.2))
                  ((List.range rec.2.2).map fun k => AnnotTerm.bvar (rec.2.2 - 1 - k))]))) := hihsOk'
  let ihLams := (List.range recs.length).map fun l =>
    (denoteMeta acR envBare φ (rP + x.nF) (ihs.getD l default)).getD default
  have hihLamsOk : ∀ (l : Nat) (ihE : Expr md) (ihL : AnnotTerm),
      ihs[l]? = some ihE → ihLams[l]? = some ihL →
      ihE.looseBVarsBounded 0 = true ∧ denoteMeta acR envBare φ (rP + x.nF) ihE = some ihL := by
    intro l ihE ihL hihE hihL
    have hlLt : l < recs.length := by have := (List.getElem?_eq_some_iff.mp hihE).1; omega
    have hrec : ∃ rec, recs[l]? = some rec := ⟨_, List.getElem?_eq_getElem hlLt⟩
    obtain ⟨rec, hrec⟩ := hrec
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hlb, hden⟩ := hihsOk l rec ihE hrec hihE
    simp only [ihLams, List.getElem?_map, List.getElem?_range hlLt, Option.map_some, Option.some.injEq] at hihL
    have hget : ihs.getD l default = ihE := by rw [List.getD_eq_getElem?_getD, hihE]; rfl
    rw [hget, hden, Option.getD_some] at hihL
    subst hihL
    exact ⟨hlb, hden⟩
  let bodyE := Expr.mkAppN (g.slotVar minSlot) (fvs ++ ihs)
  let bodyA := AnnotTerm.mkAppN (.bvar (rP + x.nF - 1 - (g.nP + minSlot)))
    ((List.range x.nF).map (fun i => AnnotTerm.bvar (x.nF - 1 - i)) ++ ihLams)
  have hbodyLb : bodyE.looseBVarsBounded 0 = true := by
    refine mkAppN_lb0_of_parts rfl fun a ha => ?_
    rcases List.mem_append.mp ha with h1 | h2
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h1
      obtain ⟨dom, hEq⟩ := openPisAtFvars_getElem? hopF (List.getElem?_eq_getElem hi)
      rw [hEq]; rfl
    · obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp h2
      have hihL : ∃ ihL, ihLams[l]? = some ihL := ⟨_, List.getElem?_eq_getElem (by simp [ihLams]; omega)⟩
      obtain ⟨ihL, hihL⟩ := hihL
      exact (hihLamsOk l ihs[l] ihL (List.getElem?_eq_getElem hl) hihL).1
  have hbodyDen : denoteMeta acR envBare φ (0 + (g.pre ++ fvs.map g.binder).length) bodyE = some bodyA := by
    have hdep : 0 + (g.pre ++ fvs.map g.binder).length = rP + x.nF := by simp [rP, hfvsLen]
    rw [hdep]
    refine denoteMeta_mkAppN (by simp [ihLams, hfvsLen, hihsLen]) ?_ fun i a aa ha haa => ?_
    · simp only [Ix.Kernel.ClassGen.slotVar, denoteMeta]
    · by_cases hi : i < x.nF
      · rw [List.getElem?_append_left (by omega)] at ha
        rw [List.getElem?_append_left (by simp; exact hi), List.getElem?_map,
          List.getElem?_range hi, Option.map_some, Option.some.injEq] at haa
        subst haa
        obtain ⟨dom, hEq⟩ := openPisAtFvars_getElem? hopF ha
        rw [hEq]; simp only [denoteMeta, Option.some.injEq]
        congr 1; omega
      · rw [List.getElem?_append_right (by omega), hfvsLen] at ha
        rw [List.getElem?_append_right (by simp; exact Nat.le_of_not_lt hi),
          List.length_map, List.length_range] at haa
        exact (hihLamsOk (i - x.nF) a aa ha haa).2
  refine ⟨ihLams, by simp [ihLams], ?_, ?_⟩
  · intro l rec ihL hrec hihL
    have hlLt : l < recs.length := (List.getElem?_eq_some_iff.mp hrec).1
    have hihE : ∃ ihE, ihs[l]? = some ihE := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨ihE, hihE⟩ := hihE
    obtain ⟨xBs, hdA, argAs, nB, rSpec, hrName, hrSpec, hnB, hxBsLen, hwaEq, _, hden⟩ :=
      hihsOk l rec ihE hrec hihE
    simp only [ihLams, List.getElem?_map, List.getElem?_range hlLt, Option.map_some, Option.some.injEq] at hihL
    have hget : ihs.getD l default = ihE := by rw [List.getD_eq_getElem?_getD, hihE]; rfl
    rw [hget, hden, Option.getD_some] at hihL
    subst hihL
    exact ⟨xBs, hdA, argAs, nB, rSpec, hrName, hrSpec, hnB, hxBsLen, hwaEq, rfl⟩
  · rw [hslotEq]
    refine denoteMeta_closeLams (g.pre ++ fvs.map g.binder) 0 bodyE
      (preBs.map (fun p => (p.2.1, p.2.2)) ++ fBs.map (fun p => (bit, p.2.2))) bodyA
      (by simp [hpreLen, hfvsLen, hfBsLen]) ?_ hbodyLb hbodyDen
    intro i b p hb hp
    by_cases hi : i < rP
    · rw [List.getElem?_append_left hi] at hb
      rw [List.getElem?_append_left (by simp [← hpreLen]; exact hi), List.getElem?_map] at hp
      cases hq : preBs[i]? with
      | none => simp [hq] at hp
      | some q =>
        simp only [hq, Option.map_some, Option.some.injEq] at hp
        subst hp
        obtain ⟨hpw, hlb, hd⟩ := hpreOk i b q hb hq
        exact ⟨hpw, hlb, by simpa using hd⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hi), List.getElem?_map] at hb
      rw [List.getElem?_append_right (by simp [← hpreLen]; exact Nat.le_of_not_lt hi),
        List.length_map, ← hpreLen, List.getElem?_map] at hp
      cases hfv : fvs[i - g.pre.length]? with
      | none => simp [hfv] at hb
      | some fv =>
        cases hq : fBs[i - g.pre.length]? with
        | none => simp [hq] at hp
        | some q =>
          simp only [hfv, Option.map_some, Option.some.injEq] at hb
          simp only [hq, Option.map_some, Option.some.injEq] at hp
          subst hb; subst hp
          have hdep : 0 + i = rP + (i - g.pre.length) := by omega
          exact ⟨rfl, hfvsLb fv (List.mem_of_getElem? hfv),
            by rw [hdep]; exact (hfDoms (i - g.pre.length) fv q hfv hq).2⟩

end ClassGenDenote


/-! ## Section 5.1B-3: Three-band `Shift3Rel`, recursive-field `minorTy`/`classGenRule` readings,
and semantic transfer helpers (`RecFieldSem`, `PrefixAndRecTyData`) -/

section Shift3AndRecFieldHelpers

variable {V : Type w} [SetTheory V] {md : Mode}

omit [SetTheory V] in
private theorem liftN_eq_self_of_liftN1 {e : AnnotTerm} (h1 : ∀ j, e.liftN 1 j = e) :
    ∀ n j, e.liftN n j = e
  | 0, j => AnnotTerm.liftN_zero e j
  | n + 1, j => by
    rw [show n + 1 = 1 + n by omega, ← AnnotTerm.liftN_liftN, liftN_eq_self_of_liftN1 h1 n j, h1 j]

omit [SetTheory V] in
private theorem projAV_liftN_any : ∀ (k Δ c : Nat) (a : AnnotTerm),
    (projAV k a).liftN Δ c = projAV k (a.liftN Δ c)
  | 0, _, _, _ => rfl
  | k + 1, Δ, c, a => by
    simp only [projAV]
    rw [projAV_liftN_any k Δ c (.snd a), AnnotTerm.liftN_snd]

omit [SetTheory V] in
/-- Three-band fvar-renaming relation linking `e₁` (opened at `nP + i + q`) to `e₂`
(opened at `e + q`):
* Band 0 (`j < nP`): unchanged `j ↦ j`;
* Band 1 (`nP + r`, `r < i`): shifted to `d + r`;
* Band 2 (`nP + i + p`, `p < q`): shifted to `e + p`. -/
inductive Shift3Rel (nP d i e q : Nat) : Expr md → Expr md → Prop where
  | bvar (k : Nat) : Shift3Rel nP d i e q (.bvar k) (.bvar k)
  | sort (u : Level) : Shift3Rel nP d i e q (.sort u) (.sort u)
  | const (n : Key md) (us : List Level) : Shift3Rel nP d i e q (.const n us) (.const n us)
  | lit (l : Literal) : Shift3Rel nP d i e q (.lit l) (.lit l)
  | fvar0 {j : Nat} {t₁ t₂ : Expr md} :
      j < nP → Shift3Rel nP d i e q (.fvar j t₁) (.fvar j t₂)
  | fvar1 {r : Nat} {t₁ t₂ : Expr md} :
      r < i → Shift3Rel nP d i e q (.fvar (nP + r) t₁) (.fvar (d + r) t₂)
  | fvar2 {p : Nat} {t₁ t₂ : Expr md} :
      p < q → Shift3Rel nP d i e q (.fvar (nP + i + p) t₁) (.fvar (e + p) t₂)
  | app {f₁ f₂ a₁ a₂ : Expr md} :
      Shift3Rel nP d i e q f₁ f₂ → Shift3Rel nP d i e q a₁ a₂ →
      Shift3Rel nP d i e q (.app f₁ a₁) (.app f₂ a₂)
  | lam {t₁ t₂ b₁ b₂ : Expr md} {m : BinderMeta} :
      Shift3Rel nP d i e q t₁ t₂ → Shift3Rel nP d i e q b₁ b₂ →
      Shift3Rel nP d i e q (.lam t₁ b₁ m) (.lam t₂ b₂ m)
  | forallE {t₁ t₂ b₁ b₂ : Expr md} {m : BinderMeta} :
      Shift3Rel nP d i e q t₁ t₂ → Shift3Rel nP d i e q b₁ b₂ →
      Shift3Rel nP d i e q (.forallE t₁ b₁ m) (.forallE t₂ b₂ m)
  | letE {t₁ t₂ v₁ v₂ b₁ b₂ : Expr md} {m : LetMeta} :
      Shift3Rel nP d i e q t₁ t₂ → Shift3Rel nP d i e q v₁ v₂ →
      Shift3Rel nP d i e q b₁ b₂ →
      Shift3Rel nP d i e q (.letE t₁ v₁ b₁ m) (.letE t₂ v₂ b₂ m)
  | proj {s : Key md} {idx : Nat} {a₁ a₂ : Expr md} :
      Shift3Rel nP d i e q a₁ a₂ →
      Shift3Rel nP d i e q (.proj s idx a₁) (.proj s idx a₂)

omit [SetTheory V] in
theorem Shift3Rel.mono_q {nP d i e q q' : Nat} (hq : q ≤ q') :
    ∀ {e₁ e₂ : Expr md}, Shift3Rel nP d i e q e₁ e₂ → Shift3Rel nP d i e q' e₁ e₂
  | _, _, .bvar k => .bvar k
  | _, _, .sort u => .sort u
  | _, _, .const n us => .const n us
  | _, _, .lit l => .lit l
  | _, _, .fvar0 hj => .fvar0 hj
  | _, _, .fvar1 hr => .fvar1 hr
  | _, _, .fvar2 hp => .fvar2 (Nat.lt_of_lt_of_le hp hq)
  | _, _, .app hf ha => .app (hf.mono_q hq) (ha.mono_q hq)
  | _, _, .lam ht hb => .lam (ht.mono_q hq) (hb.mono_q hq)
  | _, _, .forallE ht hb => .forallE (ht.mono_q hq) (hb.mono_q hq)
  | _, _, .letE ht hv hb => .letE (ht.mono_q hq) (hv.mono_q hq) (hb.mono_q hq)
  | _, _, .proj ha => .proj (ha.mono_q hq)

omit [SetTheory V] in
theorem Shift3Rel.refl_of_fvarsBelow {nP d i e q : Nat} :
    ∀ {x : Expr md}, x.fvarsBelow nP → Shift3Rel nP d i e q x x
  | .bvar k, _ => .bvar k
  | .sort u, _ => .sort u
  | .const n us, _ => .const n us
  | .lit l, _ => .lit l
  | .fvar _ _, h => .fvar0 h
  | .app _ _, h => .app (refl_of_fvarsBelow h.1) (refl_of_fvarsBelow h.2)
  | .lam _ _ _, h => .lam (refl_of_fvarsBelow h.1) (refl_of_fvarsBelow h.2)
  | .forallE _ _ _, h => .forallE (refl_of_fvarsBelow h.1) (refl_of_fvarsBelow h.2)
  | .letE _ _ _ _, h =>
    .letE (refl_of_fvarsBelow h.1) (refl_of_fvarsBelow h.2.1) (refl_of_fvarsBelow h.2.2)
  | .proj _ _ _, h => .proj (refl_of_fvarsBelow h)

omit [SetTheory V] in
theorem Shift3Rel.instantiate1 {nP d i e q : Nat} {v₁ v₂ : Expr md}
    (hv : Shift3Rel nP d i e q v₁ v₂) :
    ∀ {b₁ b₂ : Expr md} (k : Nat),
      Shift3Rel nP d i e q b₁ b₂ →
      Shift3Rel nP d i e q (b₁.instantiate1 v₁ k) (b₂.instantiate1 v₂ k)
  | _, _, k, .bvar j => by
    simp only [Expr.instantiate1]
    split
    · exact hv
    · split
      · exact .bvar (j - 1)
      · exact .bvar j
  | _, _, _, .sort u => .sort u
  | _, _, _, .const n us => .const n us
  | _, _, _, .lit l => .lit l
  | _, _, _, .fvar0 hj => .fvar0 hj
  | _, _, _, .fvar1 hr => .fvar1 hr
  | _, _, _, .fvar2 hp => .fvar2 hp
  | _, _, k, .app hf ha => .app (hv.instantiate1 k hf) (hv.instantiate1 k ha)
  | _, _, k, .lam ht hb => .lam (hv.instantiate1 k ht) (hv.instantiate1 (k + 1) hb)
  | _, _, k, .forallE ht hb => .forallE (hv.instantiate1 k ht) (hv.instantiate1 (k + 1) hb)
  | _, _, k, .letE ht hv0 hb =>
    .letE (hv.instantiate1 k ht) (hv.instantiate1 k hv0) (hv.instantiate1 (k + 1) hb)
  | _, _, k, .proj ha => .proj (hv.instantiate1 k ha)

omit [SetTheory V] in
theorem Shift3Rel.looseBVarsBounded {nP d i e q : Nat} :
    ∀ {e₁ e₂ : Expr md}, Shift3Rel nP d i e q e₁ e₂ →
      ∀ k, e₁.looseBVarsBounded k = e₂.looseBVarsBounded k
  | _, _, .bvar _, _ => rfl
  | _, _, .sort _, _ => rfl
  | _, _, .const _ _, _ => rfl
  | _, _, .lit _, _ => rfl
  | _, _, .fvar0 _, _ => rfl
  | _, _, .fvar1 _, _ => rfl
  | _, _, .fvar2 _, _ => rfl
  | _, _, .app hf ha, k => by
    simp only [Expr.looseBVarsBounded, hf.looseBVarsBounded k, ha.looseBVarsBounded k]
  | _, _, .lam ht hb, k => by
    simp only [Expr.looseBVarsBounded, ht.looseBVarsBounded k, hb.looseBVarsBounded (k + 1)]
  | _, _, .forallE ht hb, k => by
    simp only [Expr.looseBVarsBounded, ht.looseBVarsBounded k, hb.looseBVarsBounded (k + 1)]
  | _, _, .letE ht hv hb, k => by
    simp only [Expr.looseBVarsBounded, ht.looseBVarsBounded k, hv.looseBVarsBounded k,
      hb.looseBVarsBounded (k + 1)]
  | _, _, .proj ha, k => ha.looseBVarsBounded k

omit [SetTheory V] in
theorem Shift3Rel.getAppArgs {nP d i e q : Nat} :
    ∀ {e₁ e₂ : Expr md}, Shift3Rel nP d i e q e₁ e₂ →
      e₁.getAppArgs.length = e₂.getAppArgs.length ∧
      ∀ (k : Nat) a₁ a₂, e₁.getAppArgs[k]? = some a₁ → e₂.getAppArgs[k]? = some a₂ →
        Shift3Rel nP d i e q a₁ a₂
  | _, _, .app (f₁ := f₁) (f₂ := f₂) (a₁ := a₁) (a₂ := a₂) hf ha => by
    obtain ⟨hlen, hargs⟩ := Shift3Rel.getAppArgs hf
    simp only [Expr.getAppArgs, List.length_append, List.length_singleton, hlen, true_and]
    intro k x₁ x₂ hx₁ hx₂
    by_cases hk : k < f₁.getAppArgs.length
    · rw [List.getElem?_append_left hk] at hx₁
      rw [List.getElem?_append_left (by omega)] at hx₂
      exact hargs k x₁ x₂ hx₁ hx₂
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hk)] at hx₁
      rw [List.getElem?_append_right (by omega), ← hlen] at hx₂
      cases hd : k - f₁.getAppArgs.length with
      | zero =>
        rw [hd] at hx₁ hx₂
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hx₁ hx₂
        subst hx₁; subst hx₂; exact ha
      | succ _ => rw [hd] at hx₁; simp at hx₁
  | _, _, .bvar _ | _, _, .sort _ | _, _, .const _ _ | _, _, .lit _
  | _, _, .fvar0 _ | _, _, .fvar1 _ | _, _, .fvar2 _
  | _, _, .lam _ _ | _, _, .forallE _ _ | _, _, .letE _ _ _ | _, _, .proj _ =>
    ⟨rfl, fun _ _ _ h _ => nomatch h⟩

omit [SetTheory V] in
theorem targetPiDomsWith_shift3Rel {nP d i e : Nat} :
    ∀ {fvs₁ fvs₂ ws₁ ws₂ : List (Expr md)} {e₁ e₂ : Expr md}
      {bs₁ bs₂ : List (Expr md × BinderMeta)} {res₁ res₂ : Expr md} {k : Nat},
      fvs₁.length = fvs₂.length →
      (∀ r, r < k → ∀ fv₁ fv₂, fvs₁[r]? = some fv₁ → fvs₂[r]? = some fv₂ →
        Shift3Rel nP d i e 0 fv₁ fv₂) →
      Ix.Kernel.targetPiDomsWith fvs₁ e₁ = some ws₁ →
      Ix.Kernel.targetPiDomsWith fvs₂ e₂ = some ws₂ →
      e₁.stripPis fvs₁.length = some (bs₁, res₁) →
      e₂.stripPis fvs₂.length = some (bs₂, res₂) →
      k < fvs₁.length →
      (∀ b₁ b₂, bs₁[k]? = some b₁ → bs₂[k]? = some b₂ → Shift3Rel nP d i e 0 b₁.1 b₂.1) →
      ∀ w₁ w₂, ws₁[k]? = some w₁ → ws₂[k]? = some w₂ → Shift3Rel nP d i e 0 w₁ w₂
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hk, _, _, _, _, _ => by simp at hk
  | _ :: _, [], _, _, _, _, _, _, _, _, _, hlen, _, _, _, _, _, _, _, _, _, _, _ => by simp at hlen
  | fv₁ :: fvs₁, fv₂ :: fvs₂, ws₁, ws₂, e₁, e₂, bs₁, bs₂, res₁, res₂, k,
    hlen, hfvs, htp₁, htp₂, hs₁, hs₂, hk, hb, w₁, w₂, hw₁, hw₂ => by
    cases e₁ with
    | forallE dom₁ bd₁ mb₁ =>
      cases e₂ with
      | forallE dom₂ bd₂ mb₂ =>
        simp only [Ix.Kernel.targetPiDomsWith, Functor.map, Option.map_eq_some_iff] at htp₁ htp₂
        obtain ⟨ws₁', htp₁', rfl⟩ := htp₁
        obtain ⟨ws₂', htp₂', rfl⟩ := htp₂
        simp only [List.length_cons, Ix.Kernel.Expr.stripPis, Option.map_eq_some_iff] at hs₁ hs₂
        obtain ⟨⟨bs₁', res₁'⟩, hs₁', heq₁⟩ := hs₁
        obtain ⟨⟨bs₂', res₂'⟩, hs₂', heq₂⟩ := hs₂
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq₂
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hw₁ hw₂
          subst hw₁; subst hw₂
          exact hb (dom₁, mb₁) (dom₂, mb₂) rfl rfl
        | succ k' =>
          simp only [List.getElem?_cons_succ] at hw₁ hw₂
          have hfv0 : Shift3Rel nP d i e 0 fv₁ fv₂ := hfvs 0 (Nat.succ_pos _) fv₁ fv₂ rfl rfl
          have hs₁I := stripPis_instantiate1_exact (k := 0) (v := fv₁) hs₁'
          have hs₂I := stripPis_instantiate1_exact (k := 0) (v := fv₂) hs₂'
          refine targetPiDomsWith_shift3Rel (by simpa using hlen)
            (fun r hr x₁ x₂ hx₁ hx₂ => hfvs (r + 1) (Nat.succ_lt_succ hr) x₁ x₂ hx₁ hx₂)
            htp₁' htp₂' hs₁I hs₂I (by simpa using hk) (fun b₁ b₂ hb₁ hb₂ => ?_) w₁ w₂ hw₁ hw₂
          rw [List.getElem?_map, List.getElem?_zipIdx] at hb₁ hb₂
          cases h1 : bs₁'[k']? with
          | none => simp [h1] at hb₁
          | some p₁ =>
            cases h2 : bs₂'[k']? with
            | none => simp [h2] at hb₂
            | some p₂ =>
              simp only [h1, h2, Option.map_some, Option.some.injEq] at hb₁ hb₂
              subst hb₁; subst hb₂
              exact hfv0.instantiate1 (0 + k') (hb p₁ p₂ h1 h2)
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        exact nomatch htp₂
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
      exact nomatch htp₁

omit [SetTheory V] in
theorem openPisAtFvars_shift3Rel {nP d i e : Nat} :
    ∀ {m q : Nat} {w₁ w₂ : Expr md} {xs₁ xs₂ : List (Expr md)} {leaf₁ leaf₂ : Expr md},
      Shift3Rel nP d i e q w₁ w₂ →
      openPisAtFvars m w₁ (nP + i + q) = some (xs₁, leaf₁) →
      openPisAtFvars m w₂ (e + q) = some (xs₂, leaf₂) →
      (∀ p fv₁ fv₂, xs₁[p]? = some fv₁ → xs₂[p]? = some fv₂ →
        Shift3Rel nP d i e (q + p) fv₁.fvarTypeD fv₂.fvarTypeD) ∧
      Shift3Rel nP d i e (q + m) leaf₁ leaf₂
  | 0, q, w₁, w₂, xs₁, xs₂, leaf₁, leaf₂, hrel, hop₁, hop₂ => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop₁ hop₂
    obtain ⟨rfl, rfl⟩ := hop₁
    obtain ⟨rfl, rfl⟩ := hop₂
    exact ⟨(fun _ _ _ h _ => nomatch h), by simpa using hrel⟩
  | m + 1, q, w₁, w₂, xs₁, xs₂, leaf₁, leaf₂, hrel, hop₁, hop₂ => by
    cases hrel with
    | @forallE t₁ t₂ b₁ b₂ _ hdom hbd =>
      unfold openPisAtFvars at hop₁ hop₂
      cases h1 : openPisAtFvars m (b₁.instantiate1 (.fvar (nP + i + q) t₁)) (nP + i + q + 1) with
      | none => simp [h1] at hop₁
      | some p₁ =>
        cases h2 : openPisAtFvars m (b₂.instantiate1 (.fvar (e + q) t₂)) (e + q + 1) with
        | none => simp [h2] at hop₂
        | some p₂ =>
          simp only [h1, Option.some.injEq, Prod.mk.injEq] at hop₁
          simp only [h2, Option.some.injEq, Prod.mk.injEq] at hop₂
          obtain ⟨rfl, rfl⟩ := hop₁
          obtain ⟨rfl, rfl⟩ := hop₂
          have hfv : Shift3Rel nP d i e (q + 1) (.fvar (nP + i + q) t₁) (.fvar (e + q) t₂) :=
            .fvar2 (Nat.lt_succ_self q)
          have hinst : Shift3Rel nP d i e (q + 1)
              (b₁.instantiate1 (.fvar (nP + i + q) t₁)) (b₂.instantiate1 (.fvar (e + q) t₂)) :=
            hfv.instantiate1 0 (hbd.mono_q (Nat.le_succ q))
          have h1' : openPisAtFvars m (b₁.instantiate1 (.fvar (nP + i + q) t₁)) (nP + i + (q + 1)) = some p₁ := by
            rwa [show nP + i + (q + 1) = nP + i + q + 1 by omega]
          have h2' : openPisAtFvars m (b₂.instantiate1 (.fvar (e + q) t₂)) (e + (q + 1)) = some p₂ := by
            rwa [show e + (q + 1) = e + q + 1 by omega]
          obtain ⟨hxs, hleaf⟩ := openPisAtFvars_shift3Rel hinst h1' h2'
          refine ⟨fun p fv₁ fv₂ hfv₁ hfv₂ => ?_, by rwa [show q + (m + 1) = q + 1 + m by omega]⟩
          cases p with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hfv₁ hfv₂
            subst hfv₁; subst hfv₂
            simpa [Expr.fvarTypeD] using hdom
          | succ p' =>
            simp only [List.getElem?_cons_succ] at hfv₁ hfv₂
            have hr := hxs p' fv₁ fv₂ hfv₁ hfv₂
            rwa [show q + (p' + 1) = q + 1 + p' by omega]
    | bvar _ | sort _ | const _ _ | lit _ | fvar0 _ | fvar1 _ | fvar2 _
    | app _ _ | lam _ _ | letE _ _ _ | proj _ =>
      simp [openPisAtFvars] at hop₁

omit [SetTheory V] in
/-- Exact `denoteMeta` transport across `Shift3Rel`: a reading at depth `nP + i + q`
shifts cleanly to depth `e + q` by `(a.liftN (d - nP) (i + q)).liftN (e - (d + i)) q`. -/
theorem denoteMeta_shift3Rel {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {φ : LevelParam → Nat}
    (hacl : ∀ (n : Key md) (ψ : LevelParam → Nat) (j : Nat), (acval n ψ).liftN 1 j = acval n ψ)
    {nP d i e : Nat} (hd : nP ≤ d) (he : d + i ≤ e)
    {q : Nat} (e₁ : Expr md) {e₂ : Expr md} {a : AnnotTerm}
    (hrel : Shift3Rel nP d i e q e₁ e₂)
    (hden : denoteMeta acval env φ (nP + i + q) e₁ = some a) :
    denoteMeta acval env φ (e + q) e₂ =
      some ((a.liftN (d - nP) (i + q)).liftN (e - (d + i)) q) :=
  match hrel with
  | .bvar _ => by simp [denoteMeta] at hden
  | .sort _ => by
    simp only [denoteMeta, Option.some.injEq] at hden ⊢
    subst hden; rfl
  | .const n us => by
    simp only [denoteMeta] at hden ⊢
    cases hfind : env.find? n with
    | none => simp [hfind] at hden
    | some ci =>
      simp only [hfind] at hden ⊢
      split at hden
      · rename_i hlen
        simp only [hlen, ↓reduceIte, Option.some.injEq] at hden ⊢
        subst hden
        rw [liftN_eq_self_of_liftN1 (hacl _ _), liftN_eq_self_of_liftN1 (hacl _ _)]
      · exact nomatch hden
  | .lit l => by
    have hconst : ∀ dep : Nat, denoteMeta acval env φ dep (.lit l) = denoteMeta acval env φ 0 (.lit l) := by
      intro dep; cases l <;> simp [denoteMeta]
    have hden0 : denoteMeta acval env φ 0 (.lit l) = some a := by
      rwa [hconst (nP + i + q)] at hden
    have ha1 : ∀ j, a.liftN 1 j = a := by
      intro j
      have hsh := denoteMeta_shiftFrom (env := env) (φ := φ) hacl (p := 0) (.lit l) j (Nat.zero_le j)
        (by simp [Expr.WScoped])
      have hlit : (Expr.lit (md := md) l).shiftFrom 0 = .lit l := rfl
      rw [hlit, hconst (j + 1), hconst j, hden0, Nat.sub_zero, Option.map_some, Option.some.injEq] at hsh
      exact hsh.symm
    rw [hconst (e + q), hden0, liftN_eq_self_of_liftN1 ha1, liftN_eq_self_of_liftN1 ha1]
  | @Shift3Rel.fvar0 _ _ _ _ _ _ j _ _ hj => by
    simp only [denoteMeta, Option.some.injEq] at hden ⊢
    subst hden
    simp only [AnnotTerm.liftN_bvar]
    have h1 : ¬ (nP + i + q - 1 - j < i + q) := by omega
    have h2 : ¬ (nP + i + q - 1 - j + (d - nP) < q) := by omega
    simp only [h1, h2, ↓reduceIte]
    congr 1; omega
  | @Shift3Rel.fvar1 _ _ _ _ _ _ r _ _ hr => by
    simp only [denoteMeta, Option.some.injEq] at hden ⊢
    subst hden
    simp only [AnnotTerm.liftN_bvar]
    have h1 : nP + i + q - 1 - (nP + r) < i + q := by omega
    have h2 : ¬ (nP + i + q - 1 - (nP + r) < q) := by omega
    simp only [h1, h2, ↓reduceIte]
    congr 1; omega
  | @Shift3Rel.fvar2 _ _ _ _ _ _ p _ _ hp => by
    simp only [denoteMeta, Option.some.injEq] at hden ⊢
    subst hden
    simp only [AnnotTerm.liftN_bvar]
    have h1 : nP + i + q - 1 - (nP + i + p) < i + q := by omega
    have h2 : nP + i + q - 1 - (nP + i + p) < q := by omega
    simp only [h1, h2, ↓reduceIte]
    congr 1; omega
  | @Shift3Rel.app _ _ _ _ _ _ f₁ f₂ a₁ a₂ hf ha => by
    obtain ⟨fa, aa, hfa, haa, rfl⟩ := denoteMeta_app_inv hden
    have ihf := denoteMeta_shift3Rel hacl hd he f₁ hf hfa
    have iha := denoteMeta_shift3Rel hacl hd he a₁ ha haa
    simp only [denoteMeta, ihf, iha, AnnotTerm.liftN_app]; rfl
  | @Shift3Rel.lam _ _ _ _ _ _ t₁ t₂ b₁ b₂ mb ht hb => by
    obtain ⟨ta, ba, hta, hba, rfl⟩ := denoteMeta_lam_inv hden
    have iht := denoteMeta_shift3Rel hacl hd he t₁ ht hta
    have hfv : Shift3Rel nP d i e (q + 1) (.fvar (nP + i + q) t₁) (.fvar (e + q) t₂) :=
      .fvar2 (Nat.lt_succ_self q)
    have hinst := hfv.instantiate1 0 (hb.mono_q (Nat.le_succ q))
    have hba' : denoteMeta acval env φ (nP + i + (q + 1)) (b₁.instantiate1 (.fvar (nP + i + q) t₁)) = some ba := by
      rwa [show nP + i + (q + 1) = nP + i + q + 1 by omega]
    have ihb := denoteMeta_shift3Rel hacl hd he (b₁.instantiate1 (.fvar (nP + i + q) t₁)) hinst hba'
    simp only [denoteMeta, iht, AnnotTerm.liftN_lam, Nat.add_assoc, ihb, Bind.bind, Option.bind_some]
  | @Shift3Rel.forallE _ _ _ _ _ _ t₁ t₂ b₁ b₂ mb ht hb => by
    obtain ⟨ta, ba, hta, hba, rfl⟩ := denoteMeta_forallE_inv hden
    have iht := denoteMeta_shift3Rel hacl hd he t₁ ht hta
    have hfv : Shift3Rel nP d i e (q + 1) (.fvar (nP + i + q) t₁) (.fvar (e + q) t₂) :=
      .fvar2 (Nat.lt_succ_self q)
    have hinst := hfv.instantiate1 0 (hb.mono_q (Nat.le_succ q))
    have hba' : denoteMeta acval env φ (nP + i + (q + 1)) (b₁.instantiate1 (.fvar (nP + i + q) t₁)) = some ba := by
      rwa [show nP + i + (q + 1) = nP + i + q + 1 by omega]
    have ihb := denoteMeta_shift3Rel hacl hd he (b₁.instantiate1 (.fvar (nP + i + q) t₁)) hinst hba'
    simp only [denoteMeta, iht, AnnotTerm.liftN_pi, Nat.add_assoc, ihb, Bind.bind, Option.bind_some]
  | .letE _ _ _ => by simp [denoteMeta] at hden
  | @Shift3Rel.proj _ _ _ _ _ _ sn idx s₁ s₂ hs => by
    obtain ⟨sa, hsa, hcase⟩ := denoteMeta_proj_inv hden
    have ihs := denoteMeta_shift3Rel hacl hd he s₁ hs hsa
    rcases hcase with ⟨entry, hfp, hproj⟩ | ⟨hfp, hproj⟩
    · simp only [projNodeAV?] at hproj
      split at hproj
      · rename_i hle
        simp only [Option.some.injEq] at hproj; subst hproj
        simp only [denoteMeta, ihs, hfp, projNodeAV?, hle, ↓reduceIte, projAV_liftN_any]; rfl
      · rename_i hgt
        split at hproj
        · rename_i hsome
          simp only [Option.some.injEq] at hproj; subst hproj
          simp only [denoteMeta, ihs, hfp, projNodeAV?, hgt, hsome, ↓reduceIte,
            AnnotTerm.liftN_chain, Bind.bind, Option.bind_some, Option.some.injEq]
          congr 1; funext n
          rw [liftN_eq_self_of_liftN1 (hacl _ _), liftN_eq_self_of_liftN1 (hacl _ _)]
        · exact nomatch hproj
    · rcases idx with _ | _ | _
      · simp only [AnnotTerm.projPair?, Option.some.injEq] at hproj; subst hproj
        simp only [denoteMeta, ihs, hfp, AnnotTerm.projPair?, AnnotTerm.liftN_fst]; rfl
      · simp only [AnnotTerm.projPair?, Option.some.injEq] at hproj; subst hproj
        simp only [denoteMeta, ihs, hfp, AnnotTerm.projPair?, AnnotTerm.liftN_snd]; rfl
      · simp [AnnotTerm.projPair?] at hproj
termination_by e₁.sizeB
decreasing_by all_goals (simp [Expr.sizeB, Ix.Kernel.Expr.sizeB_instantiate1 (.fvar _ _) rfl]; try omega)

omit [SetTheory V] in
/-- Exact `denoteMeta` reading of `ClassGen.minorTy c x d = some minTy` using ONLY per-recursive-field
`(xBs0, idxAs0)` readings at `g.nP + i` via `Shift3Rel` (never requiring `denoteMeta` on `.ordinary`
fields, `x.tyN`'s tail, or `leaf.getAppArgs.take ct.nPc`, and only requiring `motiveSlot < d` for `c`
and the recursive field targets `t` of `x`). -/
theorem denoteMeta_classGen_minorTy_rec {acval : Key md → (LevelParam → Nat) → AnnotTerm}
    {env : Env md} {φ : LevelParam → Nat}
    (hacl : ∀ (n : Key md) (ψ : LevelParam → Nat) (j : Nat), (acval n ψ).liftN 1 j = acval n ψ)
    {g : ClassGen md} {c d : Nat} {ci : TargetMajor md} {x : ClassCtor md}
    {cvC : ConstantVal md} {cnP cnF : Nat}
    {minTy : Expr md} {dsA0 : List AnnotTerm}
    {fBs0 : List (Nat × Nat × AnnotTerm)} {resHd0 : AnnotTerm} {resArgAs0 : List AnnotTerm}
    {dfvs0 ws0 : List (Expr md)} {dres0 : Expr md}
    {bsN : List (Expr md × BinderMeta)} {resN : Expr md}
    (hcl : g.cls[c]? = some ci)
    (hfindX : env.find? x.cv.name = some (.ctorInfo cvC cnP cnF))
    (hlvlLen : ci.lvls.length = cvC.levelParams.length)
    (hmin : g.minorTy c x d = some minTy)
    (hdGe : g.nP ≤ d)
    (htyDW : Expr.WScoped g.nP x.tyD) (htyDLb : x.tyD.looseBVarsBounded 0 = true)
    (htyDDen0 : denoteMeta acval env φ g.nP x.tyD = some (mkPisAV fBs0 (AnnotTerm.mkAppN resHd0 resArgAs0)))
    (hfBs0Len : fBs0.length = x.nF)
    (hopD0 : openPisAtFvars x.nF x.tyD g.nP = some (dfvs0, dres0))
    (hResArgsSp0 : DenoteMetaSpine acval env φ (g.nP + x.nF) dres0.getAppArgs resArgAs0)
    (hws0 : Ix.Kernel.targetPiDomsWith dfvs0 x.tyN = some ws0)
    (hstripN : x.tyN.stripPis x.nF = some (bsN, resN))
    (hrecFb : ∀ (i t tl : Nat), x.kinds[i]? = some (.recursive t tl) → (bsN.getD i default).1.fvarsBelow g.nP)
    (hkindsLen : x.kinds.length = x.nF)
    (hdsW : ∀ a ∈ ci.ds, Expr.WScoped g.nP a ∧ a.looseBVarsBounded 0 = true)
    (hdsSp0 : DenoteMetaSpine acval env φ g.nP ci.ds dsA0)
    {mSlotC : Nat}
    (hmotC : Ix.Kernel.ClassRead.motiveSlot ⟨g.slots, []⟩ c = some mSlotC)
    (_hmotCLt : g.nP + mSlotC < d)
    (hrecOk : ∀ (i t tl : Nat), i < x.nF → x.kinds[i]? = some (.recursive t tl) →
      ∃ (mSlotT : Nat) (xs0 : List (Expr md)) (leaf0 : Expr md)
        (xBs0 : List (Nat × Nat × AnnotTerm)) (idxAs0 : List AnnotTerm),
        Ix.Kernel.ClassRead.motiveSlot ⟨g.slots, []⟩ t = some mSlotT ∧
        g.nP + mSlotT < d ∧
        openPisAtFvars tl (ws0.getD i default) (g.nP + i) = some (xs0, leaf0) ∧
        xBs0.length = tl ∧
        idxAs0.length = (leaf0.getAppArgs.drop (g.cls.getD t default).nPc).length ∧
        (∀ q fv p, xs0[q]? = some fv → xBs0[q]? = some p →
          fv.fvarTypeD.looseBVarsBounded 0 = true ∧
          denoteMeta acval env φ (g.nP + i + q) fv.fvarTypeD = some p.2.2) ∧
        (∀ (q : Nat) a aa, (leaf0.getAppArgs.drop (g.cls.getD t default).nPc)[q]? = some a →
          idxAs0[q]? = some aa →
          a.looseBVarsBounded 0 = true ∧
          denoteMeta acval env φ (g.nP + i + tl) a = some aa)) :
    let bit := pwBit φ (Ix.Kernel.Level.zeronessOf g.elim)
    let Δ := d - g.nP
    let recs := (List.range x.nF).filterMap fun i =>
      match x.kinds.getD i .ordinary with
      | .recursive t tele => some (i, t, tele)
      | .ordinary => none
    let fBs := fBs0.zipIdx.map fun p => (p.1.1, p.1.2.1, p.1.2.2.liftN Δ p.2)
    let resArgAs := resArgAs0.map (·.liftN Δ x.nF)
    let dsA := dsA0.map (·.liftN Δ 0)
    ∃ (ihBs : List (Nat × Nat × AnnotTerm)),
      ihBs.length = recs.length ∧
      minTy.looseBVarsBounded 0 = true ∧
      (∀ (l : Nat) (rec : Nat × Nat × Nat) (ihB : Nat × Nat × AnnotTerm),
        recs[l]? = some rec → ihBs[l]? = some ihB →
        ∀ (mSlotT : Nat) (xs0 : List (Expr md)) (leaf0 : Expr md)
          (xBs0 : List (Nat × Nat × AnnotTerm)) (idxAs0 : List AnnotTerm),
          Ix.Kernel.ClassRead.motiveSlot ⟨g.slots, []⟩ rec.2.1 = some mSlotT →
          openPisAtFvars rec.2.2 (ws0.getD rec.1 default) (g.nP + rec.1) = some (xs0, leaf0) →
          xBs0.length = rec.2.2 →
          idxAs0.length = (leaf0.getAppArgs.drop (g.cls.getD rec.2.1 default).nPc).length →
          (∀ q fv p, xs0[q]? = some fv → xBs0[q]? = some p →
            denoteMeta acval env φ (g.nP + rec.1 + q) fv.fvarTypeD = some p.2.2) →
          (∀ (q : Nat) a aa, (leaf0.getAppArgs.drop (g.cls.getD rec.2.1 default).nPc)[q]? = some a →
            idxAs0[q]? = some aa →
            denoteMeta acval env φ (g.nP + rec.1 + rec.2.2) a = some aa) →
          ihB = (0, bit, mkPisAV
            (xBs0.zipIdx.map fun p =>
              (0, bit, (p.1.2.2.liftN Δ (rec.1 + p.2)).liftN (x.nF - rec.1 + l) p.2))
            (AnnotTerm.mkAppN (.bvar (d + x.nF + l + rec.2.2 - 1 - (g.nP + mSlotT)))
              (idxAs0.map (fun a => (a.liftN Δ (rec.1 + rec.2.2)).liftN (x.nF - rec.1 + l) rec.2.2) ++
                [AnnotTerm.mkAppN (.bvar (x.nF - 1 - rec.1 + l + rec.2.2))
                  ((List.range rec.2.2).map fun k => AnnotTerm.bvar (rec.2.2 - 1 - k))])))) ∧
      denoteMeta acval env φ d minTy =
        some (mkPisAV (fBs.map (fun p => (0, bit, p.2.2)) ++ ihBs)
          (AnnotTerm.mkAppN (.bvar (d + x.nF + recs.length - 1 - (g.nP + mSlotC)))
            ((resArgAs.drop ci.nPc).map (·.liftN recs.length 0) ++
              [AnnotTerm.mkAppN
                (acval x.cv.name (Level.substFn φ cvC.levelParams ci.lvls))
                (dsA.map (·.liftN (x.nF + recs.length) 0) ++
                  (List.range x.nF).map fun i => AnnotTerm.bvar (x.nF + recs.length - 1 - i))]))) := by
  intro bit Δ recs fBs resArgAs dsA
  -- Lift `x.tyD` and `ci.ds` readings from `g.nP` to `d = g.nP + Δ`
  have hliftPis : ∀ (ab : List (Nat × Nat × AnnotTerm)) (bd : AnnotTerm) (δ c : Nat),
      (mkPisAV ab bd).liftN δ c =
        mkPisAV ((ab.zipIdx c).map fun p => (p.1.1, p.1.2.1, p.1.2.2.liftN δ p.2))
          (bd.liftN δ (c + ab.length)) := by
    intro ab
    induction ab with
    | nil => intro bd δ c; simp [mkPisAV]
    | cons a ab ih =>
      intro bd δ c
      simp only [mkPisAV, AnnotTerm.liftN_pi, List.zipIdx_cons, List.map_cons, List.length_cons]
      rw [ih bd δ (c + 1), show c + 1 + ab.length = c + (ab.length + 1) by omega]
  have hliftApp : ∀ (hd : AnnotTerm) (args : List AnnotTerm) (δ c : Nat),
      (AnnotTerm.mkAppN hd args).liftN δ c =
        AnnotTerm.mkAppN (hd.liftN δ c) (args.map (·.liftN δ c)) := by
    intro hd args
    induction args generalizing hd with
    | nil => intro δ c; rfl
    | cons a args ih =>
      intro δ c
      simp only [AnnotTerm.mkAppN, List.map_cons]
      rw [ih (.app hd a) δ c, AnnotTerm.liftN_app]
  have htyDDen : denoteMeta acval env φ d x.tyD =
      some (mkPisAV fBs (AnnotTerm.mkAppN (resHd0.liftN Δ x.nF) resArgAs)) := by
    have h1 := denoteMeta_weaken_add_acval (env := env) (φ := φ) hacl Δ htyDW
    rw [show g.nP + Δ = d by omega, htyDDen0, Option.map_some, hliftPis, hliftApp,
      Nat.zero_add, hfBs0Len] at h1
    exact h1
  have hdsSp : DenoteMetaSpine acval env φ d ci.ds dsA := by
    have hgo : ∀ {xs : List (Expr md)} {ys : List AnnotTerm},
        DenoteMetaSpine acval env φ g.nP xs ys →
        (∀ a ∈ xs, Expr.WScoped g.nP a) →
        DenoteMetaSpine acval env φ d xs (ys.map (·.liftN Δ 0)) := by
      intro xs ys hsp
      induction hsp with
      | nil => intro _; exact .nil
      | @cons a aa as aas ha _ ih =>
        intro hws
        refine .cons ?_ (ih fun b hb => hws b (.tail _ hb))
        have h1 := denoteMeta_weaken_add_acval (env := env) (φ := φ) hacl Δ (hws a (.head _))
        rw [show g.nP + Δ = d by omega, ha, Option.map_some] at h1
        exact h1
    exact hgo hdsSp0 (fun a ha => (hdsW a ha).1)
  -- Unpack `g.minorTy c x d = some minTy`
  unfold Ix.Kernel.ClassGen.minorTy at hmin
  have hciGet : g.cls.getD c default = ci := by rw [List.getD_eq_getElem?_getD, hcl]; rfl
  rw [hciGet] at hmin
  simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at hmin
  obtain ⟨⟨fvs, res⟩, hopF, ws, hws, ihs, hihs, rfl⟩ := hmin
  dsimp only at hws hihs ⊢
  have hfvs0Len : dfvs0.length = x.nF := openPisAtFvars_length hopD0
  have hfvsLen : fvs.length = x.nF := openPisAtFvars_length hopF
  have hfBsLen : fBs.length = x.nF := by simp [fBs, hfBs0Len]
  obtain ⟨fBs', resA', hfBs'Len, hmkEq, hresDen, hfDoms⟩ := openPisAtFvars_denoteMeta hopF htyDDen
  have hEqPair := mkPisAV_inj (by rw [hfBsLen, hfBs'Len]) hmkEq
  have hfBsEq : fBs' = fBs := hEqPair.1.symm
  have hresEq : resA' = AnnotTerm.mkAppN (resHd0.liftN Δ x.nF) resArgAs := hEqPair.2.symm
  subst hfBsEq; subst hresEq
  obtain ⟨hfvsLb, hresLb⟩ := openPisAtFvars_looseBVarsBounded hopF htyDLb
  have htyDWd : Expr.WScoped d x.tyD := htyDW.mono hdGe
  have hresW : Expr.WScoped (d + x.nF) res := (openPisAtFvars_WScoped hopF htyDWd).2
  have hresArgsWL : ∀ a ∈ res.getAppArgs, Expr.WScoped (d + x.nF) a ∧ a.looseBVarsBounded 0 = true :=
    mkAppN_args_lb0_wscoped (by rwa [Ix.Kernel.Expr.mkAppN_getApp]) (by rwa [Ix.Kernel.Expr.mkAppN_getApp])
  -- Shift `dres0.getAppArgs` → `res.getAppArgs` via `Shift3Rel g.nP d 0 d x.nF`
  have hDresRel : Shift3Rel g.nP d 0 d x.nF dres0 res := by
    have h0 : Shift3Rel g.nP d 0 d 0 x.tyD x.tyD :=
      Shift3Rel.refl_of_fvarsBelow htyDW.fvarsBelow
    have hr := (openPisAtFvars_shift3Rel h0
      (by simpa using hopD0) (by simpa using hopF)).2
    simpa using hr
  obtain ⟨hResArgsLen0, hResArgsRel⟩ := hDresRel.getAppArgs
  have hResArgsLen : res.getAppArgs.length = resArgAs.length := by
    rw [← hResArgsLen0, denoteMetaSpine_length_eq hResArgsSp0]; simp [resArgAs]
  have hResSp : DenoteMetaSpine acval env φ (d + x.nF) res.getAppArgs resArgAs := by
    have hgo : ∀ (k : Nat), k ≤ res.getAppArgs.length →
        DenoteMetaSpine acval env φ (d + x.nF)
          (res.getAppArgs.drop (res.getAppArgs.length - k))
          (resArgAs.drop (res.getAppArgs.length - k)) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [Nat.sub_zero, List.drop_of_length_le (Nat.le_refl _),
            List.drop_of_length_le (by omega)]
        exact .nil
      | succ k ih =>
        intro hle
        let p := res.getAppArgs.length - (k + 1)
        have hpLt : p < res.getAppArgs.length := by omega
        have hp0Lt : p < dres0.getAppArgs.length := by omega
        have hpaLt : p < resArgAs0.length := by
          rw [← denoteMetaSpine_length_eq hResArgsSp0]; exact hp0Lt
        have hdrop1 : res.getAppArgs.drop p = res.getAppArgs[p] :: res.getAppArgs.drop (p + 1) :=
          List.drop_eq_getElem_cons hpLt
        have hdrop2 : resArgAs.drop p = resArgAs[p]'(by omega) :: resArgAs.drop (p + 1) :=
          List.drop_eq_getElem_cons (by omega)
        rw [hdrop1, hdrop2]
        refine .cons ?_ ?_
        · obtain ⟨aa0, haa0, hden0⟩ := denoteMetaSpine_getElem? hResArgsSp0 p
            dres0.getAppArgs[p] (List.getElem?_eq_getElem hp0Lt)
          have haaEq : aa0 = resArgAs0[p] := by
            rw [List.getElem?_eq_getElem hpaLt, Option.some.injEq] at haa0; exact haa0.symm
          subst haaEq
          have hrelP := hResArgsRel p _ _ (List.getElem?_eq_getElem hp0Lt) (List.getElem?_eq_getElem hpLt)
          have hsh := denoteMeta_shift3Rel hacl hdGe (Nat.le_refl _) dres0.getAppArgs[p] hrelP
            (by simpa using hden0)
          rw [Nat.sub_self, AnnotTerm.liftN_zero, Nat.zero_add] at hsh
          simpa [resArgAs] using hsh
        · have hsub : p + 1 = res.getAppArgs.length - k := by omega
          rw [hsub]; exact ih (by omega)
    simpa using hgo res.getAppArgs.length (Nat.le_refl _)
  -- Helper: each `(i, t, tl) ∈ recs` gives `i < x.nF` and `x.kinds[i]? = some (.recursive t tl)`
  have hrecsMem : ∀ (l : Nat) (rec : Nat × Nat × Nat), recs[l]? = some rec →
      rec.1 < x.nF ∧ x.kinds[rec.1]? = some (.recursive rec.2.1 rec.2.2) := by
    intro l rec hrec
    have hm := List.mem_of_getElem? hrec
    simp only [recs, List.mem_filterMap, List.mem_range] at hm
    obtain ⟨ri, hri, hmatch⟩ := hm
    have hget : x.kinds.getD ri .ordinary = x.kinds[ri]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : ri < x.kinds.length)]
    rw [hget] at hmatch
    cases hk : x.kinds[ri]'(by omega) with
    | ordinary => rw [hk] at hmatch; exact nomatch hmatch
    | recursive t tl =>
      rw [hk, Option.some.injEq] at hmatch
      subst hmatch
      exact ⟨hri, by rw [List.getElem?_eq_getElem (by omega), hk]⟩
  -- Unpack `ihs` via `List.mapM`
  have hihsLen : ihs.length = recs.length := by
    have go : ∀ (ls : List Nat) (out : List (Expr md × BinderMeta))
        (fn : Nat → Option (Expr md × BinderMeta)),
        ls.mapM fn = some out → out.length = ls.length := by
      intro ls; induction ls with
      | nil => intro out _ h; simp [pure, Pure.pure] at h; subst h; rfl
      | cons a rest ih =>
        intro out fn h
        simp only [List.mapM_cons, Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨y, _, ys, hys, rfl⟩ := h
        simp [ih ys fn hys]
    have h1 := go (List.range recs.length) ihs _ hihs
    simpa using h1
  have hihsGet : ∀ (l : Nat) (ihE : Expr md × BinderMeta),
      ihs[l]? = some ihE → l < recs.length →
      let rc := recs.getD l default
      let e := d + x.nF + l
      ∃ xs idx, g.ihParts rc.2.1 rc.2.2 (ws.getD rc.1 default) e = some (xs, idx) ∧
        ihE = (Ix.Kernel.closeTelescope (xs.map g.binder) e
          (Expr.mkAppN (g.motVar rc.2.1) (idx ++ [Expr.mkAppN (fvs.getD rc.1 default) xs])), g.bm) := by
    have go : ∀ (ls : List Nat) (out : List (Expr md × BinderMeta))
        (fn : Nat → Option (Expr md × BinderMeta)),
        ls.mapM fn = some out → ∀ (l : Nat) y, out[l]? = some y → ∀ a, ls[l]? = some a → fn a = some y := by
      intro ls; induction ls with
      | nil => intro _ _ _ _ _ _ _ ha; simp at ha
      | cons a rest ih =>
        intro out fn h l y hy a0 ha0
        simp only [List.mapM_cons, Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨y0, hy0, ys, hys, rfl⟩ := h
        cases l with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hy ha0
          subst hy; subst ha0; exact hy0
        | succ l' =>
          simp only [List.getElem?_cons_succ] at hy ha0
          exact ih ys fn hys l' y hy a0 ha0
    intro l ihE hihE hl
    have hfn := go (List.range recs.length) ihs _ hihs l ihE hihE l (List.getElem?_range hl)
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hfn
    obtain ⟨⟨xs, idx⟩, hihp, rfl⟩ := hfn
    exact ⟨xs, idx, hihp, rfl⟩
  -- For each `l < recs.length` with `recs[l]? = some (ri, t, tl)`, analyze `ihs[l]` using `Shift3Rel`!
  have hihOne : ∀ (l : Nat) (rec : Nat × Nat × Nat) (ihE : Expr md × BinderMeta),
      recs[l]? = some rec → ihs[l]? = some ihE →
      ∃ (mSlotT : Nat) (xs0 : List (Expr md)) (leaf0 : Expr md)
        (xBs0 : List (Nat × Nat × AnnotTerm)) (idxAs0 : List AnnotTerm),
        Ix.Kernel.ClassRead.motiveSlot ⟨g.slots, []⟩ rec.2.1 = some mSlotT ∧
        openPisAtFvars rec.2.2 (ws0.getD rec.1 default) (g.nP + rec.1) = some (xs0, leaf0) ∧
        xBs0.length = rec.2.2 ∧
        idxAs0.length = (leaf0.getAppArgs.drop (g.cls.getD rec.2.1 default).nPc).length ∧
        ihE.2 = g.bm ∧
        ihE.1.looseBVarsBounded 0 = true ∧
        denoteMeta acval env φ (d + x.nF + l) ihE.1 =
          some (mkPisAV
            (xBs0.zipIdx.map fun p =>
              (0, bit, (p.1.2.2.liftN Δ (rec.1 + p.2)).liftN (x.nF - rec.1 + l) p.2))
            (AnnotTerm.mkAppN (.bvar (d + x.nF + l + rec.2.2 - 1 - (g.nP + mSlotT)))
              (idxAs0.map (fun a => (a.liftN Δ (rec.1 + rec.2.2)).liftN (x.nF - rec.1 + l) rec.2.2) ++
                [AnnotTerm.mkAppN (.bvar (x.nF - 1 - rec.1 + l + rec.2.2))
                  ((List.range rec.2.2).map fun k => AnnotTerm.bvar (rec.2.2 - 1 - k))]))) ∧
        -- Uniqueness: ANY `(mSlotT', xs0', leaf0', xBs0', idxAs0')` matching `rec` produces the exact same term!
        ∀ (mSlotT' : Nat) (xs0' : List (Expr md)) (leaf0' : Expr md)
          (xBs0' : List (Nat × Nat × AnnotTerm)) (idxAs0' : List AnnotTerm),
          Ix.Kernel.ClassRead.motiveSlot ⟨g.slots, []⟩ rec.2.1 = some mSlotT' →
          openPisAtFvars rec.2.2 (ws0.getD rec.1 default) (g.nP + rec.1) = some (xs0', leaf0') →
          xBs0'.length = rec.2.2 →
          idxAs0'.length = (leaf0'.getAppArgs.drop (g.cls.getD rec.2.1 default).nPc).length →
          (∀ q fv p, xs0'[q]? = some fv → xBs0'[q]? = some p →
            denoteMeta acval env φ (g.nP + rec.1 + q) fv.fvarTypeD = some p.2.2) →
          (∀ (q : Nat) a aa, (leaf0'.getAppArgs.drop (g.cls.getD rec.2.1 default).nPc)[q]? = some a →
            idxAs0'[q]? = some aa →
            denoteMeta acval env φ (g.nP + rec.1 + rec.2.2) a = some aa) →
          denoteMeta acval env φ (d + x.nF + l) ihE.1 =
            some (mkPisAV
              (xBs0'.zipIdx.map fun p =>
                (0, bit, (p.1.2.2.liftN Δ (rec.1 + p.2)).liftN (x.nF - rec.1 + l) p.2))
              (AnnotTerm.mkAppN (.bvar (d + x.nF + l + rec.2.2 - 1 - (g.nP + mSlotT')))
                (idxAs0'.map (fun a => (a.liftN Δ (rec.1 + rec.2.2)).liftN (x.nF - rec.1 + l) rec.2.2) ++
                  [AnnotTerm.mkAppN (.bvar (x.nF - 1 - rec.1 + l + rec.2.2))
                    ((List.range rec.2.2).map fun k => AnnotTerm.bvar (rec.2.2 - 1 - k))]))) := by
    intro l ⟨ri, t, tl⟩ ihE hrec hihE
    have hlLt : l < recs.length := (List.getElem?_eq_some_iff.mp hrec).1
    obtain ⟨hriLt, hkindI⟩ := hrecsMem l (ri, t, tl) hrec
    obtain ⟨mSlotT, xs0, leaf0, xBs0, idxAs0, hmsT, hmsTLt, hop0, hxBs0Len, hidxAs0Len, hxBs0Den, hidxAs0Den⟩ :=
      hrecOk ri t tl hriLt hkindI
    have hrecGet : recs.getD l default = (ri, t, tl) := by rw [List.getD_eq_getElem?_getD, hrec]; rfl
    obtain ⟨xs, idx, hihp, rfl⟩ := hihsGet l ihE hihE hlLt
    rw [hrecGet] at hihp ⊢
    unfold Ix.Kernel.ClassGen.ihParts at hihp
    simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hihp
    obtain ⟨⟨xs', leaf⟩, hopW, hxsEq, rfl⟩ := hihp
    dsimp only at hxsEq; rw [hxsEq] at hopW
    let e := d + x.nF + l
    have htpLen : ∀ {as : List (Expr md)} {e0 : Expr md} {out : List (Expr md)},
        Ix.Kernel.targetPiDomsWith as e0 = some out → out.length = as.length := by
      intro as; induction as with
      | nil => intro _ out h; simp only [Ix.Kernel.targetPiDomsWith, Option.some.injEq] at h; subst h; rfl
      | cons a rest ih =>
        intro e0 out h; cases e0 with
        | forallE _ bd _ =>
          simp only [Ix.Kernel.targetPiDomsWith, Functor.map, Option.map_eq_some_iff] at h
          obtain ⟨out', h', rfl⟩ := h; simp [ih h']
        | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
          exact nomatch h
    have hws0Len : ws0.length = x.nF := by have := htpLen hws0; omega
    have hwsLen : ws.length = x.nF := by have := htpLen hws; omega
    have hwRel : Shift3Rel g.nP d ri e 0 (ws0.getD ri default) (ws.getD ri default) := by
      have hget0 : ws0[ri]? = some (ws0.getD ri default) := by
        rw [List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      have hget1 : ws[ri]? = some (ws.getD ri default) := by
        rw [List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      refine targetPiDomsWith_shift3Rel (by omega) (fun r hr fv₁ fv₂ hfv₁ hfv₂ => ?_)
        hws0 hws (by rw [hfvs0Len]; exact hstripN) (by rw [hfvsLen]; exact hstripN)
        (by omega) (fun b₁ b₂ hb₁ hb₂ => ?_) _ _ hget0 hget1
      · obtain ⟨dom₁, rfl⟩ := openPisAtFvars_getElem? hopD0 hfv₁
        obtain ⟨dom₂, rfl⟩ := openPisAtFvars_getElem? hopF hfv₂
        exact .fvar1 hr
      · have hbeq : b₁ = b₂ := Option.some.inj (hb₁.symm.trans hb₂)
        subst hbeq
        have hgetB : bsN.getD ri default = b₁ := by rw [List.getD_eq_getElem?_getD, hb₁]; rfl
        rw [← hgetB]
        exact Shift3Rel.refl_of_fvarsBelow (hrecFb ri t tl hkindI)
    obtain ⟨hxsRel, hleafRel⟩ := openPisAtFvars_shift3Rel hwRel (by simpa using hop0) (by simpa using hopW)
    obtain ⟨hLeafArgsLenEq, hLeafArgsRel⟩ := hleafRel.getAppArgs
    have hxsLen : xs.length = tl := openPisAtFvars_length hopW
    have hxs0Len : xs0.length = tl := openPisAtFvars_length hop0
    let xBsSh : List (Nat × Nat × AnnotTerm) :=
      xBs0.zipIdx.map fun p => (0, bit, (p.1.2.2.liftN Δ (ri + p.2)).liftN (x.nF - ri + l) p.2)
    let idxAsSh : List AnnotTerm :=
      idxAs0.map fun a => (a.liftN Δ (ri + tl)).liftN (x.nF - ri + l) tl
    have hxsShOk : ∀ q fv p, xs[q]? = some fv → xBsSh[q]? = some p →
        p.1 = 0 ∧ p.2.1 = bit ∧ fv.fvarTypeD.looseBVarsBounded 0 = true ∧
        denoteMeta acval env φ (e + q) fv.fvarTypeD = some p.2.2 := by
      intro q fv p hfv hp
      have hqLt : q < tl := by have := (List.getElem?_eq_some_iff.mp hfv).1; omega
      have hfv0 : xs0[q]? = some (xs0[q]'(by omega)) := List.getElem?_eq_getElem (by omega)
      have hp0 : xBs0[q]? = some (xBs0[q]'(by omega)) := List.getElem?_eq_getElem (by omega)
      simp only [xBsSh, List.getElem?_map, List.getElem?_zipIdx, hp0, Option.map_some,
  Option.some.injEq, Nat.zero_add] at hp
      subst hp
      obtain ⟨hlb0, hden0⟩ := hxBs0Den q _ _ hfv0 hp0
      have hrelQ : Shift3Rel g.nP d ri e q (xs0[q]'(by omega)).fvarTypeD fv.fvarTypeD := by
        simpa using hxsRel q _ _ hfv0 hfv
      have hsh := denoteMeta_shift3Rel hacl hdGe (by omega : d + ri ≤ e) _ hrelQ hden0
      rw [show e - (d + ri) = x.nF - ri + l by omega] at hsh
      exact ⟨rfl, rfl, (hrelQ.looseBVarsBounded 0).symm.trans hlb0, hsh⟩
    have hidxLen : (leaf.getAppArgs.drop (g.cls.getD t default).nPc).length = idxAsSh.length := by
      simp [idxAsSh, hidxAs0Len, hLeafArgsLenEq]
    have hidxShOk : ∀ (q : Nat) a aa,
        (leaf.getAppArgs.drop (g.cls.getD t default).nPc)[q]? = some a → idxAsSh[q]? = some aa →
        a.looseBVarsBounded 0 = true ∧ denoteMeta acval env φ (e + tl) a = some aa := by
      intro q a aa ha haa
      have hqLt : q < idxAs0.length := by
        have := (List.getElem?_eq_some_iff.mp haa).1; simp [idxAsSh] at this; exact this
      have ha0 : (leaf0.getAppArgs.drop (g.cls.getD t default).nPc)[q]? =
          some ((leaf0.getAppArgs.drop (g.cls.getD t default).nPc)[q]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      have haa0 : idxAs0[q]? = some (idxAs0[q]'(by omega)) := List.getElem?_eq_getElem hqLt
      simp only [idxAsSh, List.getElem?_map, haa0, Option.map_some, Option.some.injEq] at haa
      subst haa
      obtain ⟨hlb0, hden0⟩ := hidxAs0Den q _ _ ha0 haa0
      rw [List.getElem?_drop] at ha ha0
      have hrelQ : Shift3Rel g.nP d ri e tl
          ((leaf0.getAppArgs.drop (g.cls.getD t default).nPc)[q]'(by omega)) a := by
        simpa using hLeafArgsRel ((g.cls.getD t default).nPc + q) _ _ ha0 ha
      have hsh := denoteMeta_shift3Rel hacl hdGe (by omega : d + ri ≤ e) _ hrelQ hden0
      rw [show e - (d + ri) = x.nF - ri + l by omega] at hsh
      exact ⟨(hrelQ.looseBVarsBounded 0).symm.trans hlb0, hsh⟩
    -- Prove `looseBVarsBounded 0` and `denoteMeta` of the IH body and `closeTelescope`
    have hfvI : ∃ dom, fvs.getD ri default = .fvar (d + ri) dom := by
      have hgetF : fvs[ri]? = some (fvs.getD ri default) := by
        rw [List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      exact openPisAtFvars_getElem? hopF hgetF
    obtain ⟨fvDom, hfvEq⟩ := hfvI
    let bodyE := Expr.mkAppN (g.motVar t)
      (leaf.getAppArgs.drop (g.cls.getD t default).nPc ++ [Expr.mkAppN (fvs.getD ri default) xs])
    let bodyA := AnnotTerm.mkAppN (.bvar (e + tl - 1 - (g.nP + mSlotT)))
      (idxAsSh ++ [AnnotTerm.mkAppN (.bvar (x.nF - 1 - ri + l + tl))
        ((List.range tl).map fun k => AnnotTerm.bvar (tl - 1 - k))])
    have hbodyLb : bodyE.looseBVarsBounded 0 = true := by
      refine mkAppN_lb0_of_parts rfl fun a ha => ?_
      rcases List.mem_append.mp ha with h1 | h2
      · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp h1
        have haa : ∃ aa, idxAsSh[q]? = some aa := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨aa, haa⟩ := haa
        exact (hidxShOk q _ aa (List.getElem?_eq_getElem hq) haa).1
      · simp only [List.mem_singleton] at h2; subst h2
        refine mkAppN_lb0_of_parts (by rw [hfvEq]; rfl) fun b hb => ?_
        obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hb
        obtain ⟨dom, hEq⟩ := openPisAtFvars_getElem? hopW (List.getElem?_eq_getElem hq)
        rw [hEq]; rfl
    have hcloseLb : (Ix.Kernel.closeTelescope (xs.map g.binder) e bodyE).looseBVarsBounded 0 = true := by
      refine closeTelescope_lb0 (xs.map g.binder) e bodyE (fun b hb => ?_) hbodyLb
      obtain ⟨fv', hfv', rfl⟩ := List.mem_map.mp hb
      obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hfv'
      have hp : ∃ p, xBsSh[q]? = some p := ⟨_, List.getElem?_eq_getElem (by simp [xBsSh, hxBs0Len]; omega)⟩
      obtain ⟨p, hp⟩ := hp
      exact (hxsShOk q _ p (List.getElem?_eq_getElem hq) hp).2.2.1
    have hbodyDen : denoteMeta acval env φ (e + (xs.map g.binder).length) bodyE = some bodyA := by
      rw [List.length_map, hxsLen]
      refine denoteMeta_mkAppN (by simp only [List.length_append, List.length_singleton, hidxLen]) ?_ fun k a aa ha haa => ?_
      · simp only [Ix.Kernel.ClassGen.motVar, Ix.Kernel.ClassGen.slotVar, hmsT, Option.getD_some,
          denoteMeta]
      · by_cases hk : k < (leaf.getAppArgs.drop (g.cls.getD t default).nPc).length
        · rw [List.getElem?_append_left hk] at ha
          rw [List.getElem?_append_left (by omega)] at haa
          exact (hidxShOk k a aa ha haa).2
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hk)] at ha
          rw [List.getElem?_append_right (by omega), ← hidxLen] at haa
          cases hd : k - (leaf.getAppArgs.drop (g.cls.getD t default).nPc).length with
          | zero =>
            rw [hd] at ha haa
            simp only [List.getElem?_cons_zero, Option.some.injEq] at ha haa
            subst ha; subst haa
            refine denoteMeta_mkAppN (by simp [hxsLen]) ?_ fun j b bb hb hbb => ?_
            · rw [hfvEq]; simp only [denoteMeta, Option.some.injEq]; congr 1; omega
            · have hjLt : j < tl := by have := (List.getElem?_eq_some_iff.mp hb).1; omega
              obtain ⟨dom, hEq⟩ := openPisAtFvars_getElem? hopW hb
              rw [List.getElem?_map, List.getElem?_range hjLt, Option.map_some, Option.some.injEq] at hbb
              subst hbb; rw [hEq]; simp only [denoteMeta, Option.some.injEq]; congr 1; omega
          | succ _ => rw [hd] at ha; simp at ha
    have hcloseDen : denoteMeta acval env φ e (Ix.Kernel.closeTelescope (xs.map g.binder) e bodyE) =
        some (mkPisAV xBsSh bodyA) := by
      refine denoteMeta_closeTelescope (xs.map g.binder) e bodyE xBsSh bodyA
        (by simp [hxsLen, xBsSh, hxBs0Len]) ?_ hbodyLb hbodyDen
      intro k b p hb hp
      rw [List.getElem?_map] at hb
      cases hfv' : xs[k]? with
      | none => simp [hfv'] at hb
      | some fv' =>
        simp only [hfv', Option.map_some, Option.some.injEq] at hb; subst hb
        obtain ⟨h0, hpw, hlb', hden'⟩ := hxsShOk k fv' p hfv' hp
        exact ⟨h0, hpw, hlb', hden'⟩
    refine ⟨mSlotT, xs0, leaf0, xBs0, idxAs0, hmsT, hop0, hxBs0Len, hidxAs0Len, rfl, hcloseLb, hcloseDen, ?_⟩
    intro mSlotT' xs0' leaf0' xBs0' idxAs0' hmsT' hop0' hxBs0'Len hidxAs0'Len hxBs0'Den hidxAs0'Den
    rw [hmsT] at hmsT'; cases hmsT'
    rw [hop0] at hop0'; cases hop0'
    have hxEq : xBs0'.zipIdx.map (fun p => (0, bit, (p.1.2.2.liftN Δ (ri + p.2)).liftN (x.nF - ri + l) p.2)) =
        xBsSh := by
      refine List.ext_getElem (by simp [xBsSh, hxBs0Len, hxBs0'Len]) fun q hq1 hq2 => ?_
      have hqLt : q < tl := by simp [hxBs0'Len] at hq1; exact hq1
      simp only [xBsSh, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
      have h1 := (hxBs0Den q _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))).2
      have h2 := hxBs0'Den q _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by rw [hxBs0'Len]; exact hqLt))
      have hEq := Option.some.inj (h2.symm.trans h1)
      rw [hEq]
    have hiEq : idxAs0'.map (fun a => (a.liftN Δ (ri + tl)).liftN (x.nF - ri + l) tl) = idxAsSh := by
      refine List.ext_getElem (by simp [idxAsSh, hidxAs0Len, hidxAs0'Len]) fun q hq1 hq2 => ?_
      have hqLt : q < (leaf0.getAppArgs.drop (g.cls.getD t default).nPc).length := by
        simp only [List.length_map, hidxAs0'Len] at hq1; exact hq1
      simp only [idxAsSh, List.getElem_map]
      have h1 := (hidxAs0Den q _ _ (List.getElem?_eq_getElem hqLt) (List.getElem?_eq_getElem (by rw [hidxAs0Len]; exact hqLt))).2
      have h2 := hidxAs0'Den q _ _ (List.getElem?_eq_getElem hqLt) (List.getElem?_eq_getElem (by rw [hidxAs0'Len]; exact hqLt))
      have hEq := Option.some.inj (h2.symm.trans h1)
      rw [hEq]
    rw [hxEq, hiEq]; exact hcloseDen
  -- Build `ihBs`
  let ihBs := (List.range recs.length).map fun l =>
    (0, bit, (denoteMeta acval env φ (d + x.nF + l) (ihs.getD l default).1).getD default)
  have hihBsLen : ihBs.length = recs.length := by simp [ihBs]
  have hihBsOk : ∀ (l : Nat) (ihE : Expr md × BinderMeta) (ihB : Nat × Nat × AnnotTerm),
      ihs[l]? = some ihE → ihBs[l]? = some ihB →
      ihB.1 = 0 ∧ ihB.2.1 = pwBit φ ihE.2.pw ∧ ihE.1.looseBVarsBounded 0 = true ∧
      denoteMeta acval env φ (d + x.nF + l) ihE.1 = some ihB.2.2 := by
    intro l ihE ihB hihE hihB
    have hlLt : l < recs.length := by have := (List.getElem?_eq_some_iff.mp hihE).1; omega
    obtain ⟨_, _, _, _, _, _, _, _, _, hbm, hlb, hden, _⟩ :=
      hihOne l (recs[l]'hlLt) ihE (List.getElem?_eq_getElem hlLt) hihE
    simp only [ihBs, List.getElem?_map, List.getElem?_range hlLt, Option.map_some, Option.some.injEq] at hihB
    have hget : ihs.getD l default = ihE := by rw [List.getD_eq_getElem?_getD, hihE]; rfl
    rw [hget, hden, Option.getD_some] at hihB; subst hihB
    exact ⟨rfl, by rw [hbm]; rfl, hlb, hden⟩
  have hihBsSpec : ∀ (l : Nat) (rec : Nat × Nat × Nat) (ihB : Nat × Nat × AnnotTerm),
      recs[l]? = some rec → ihBs[l]? = some ihB →
      ∀ (mSlotT : Nat) (xs0 : List (Expr md)) (leaf0 : Expr md)
        (xBs0 : List (Nat × Nat × AnnotTerm)) (idxAs0 : List AnnotTerm),
        Ix.Kernel.ClassRead.motiveSlot ⟨g.slots, []⟩ rec.2.1 = some mSlotT →
        openPisAtFvars rec.2.2 (ws0.getD rec.1 default) (g.nP + rec.1) = some (xs0, leaf0) →
        xBs0.length = rec.2.2 →
        idxAs0.length = (leaf0.getAppArgs.drop (g.cls.getD rec.2.1 default).nPc).length →
        (∀ (q : Nat) fv p, xs0[q]? = some fv → xBs0[q]? = some p →
          denoteMeta acval env φ (g.nP + rec.1 + q) fv.fvarTypeD = some p.2.2) →
        (∀ (q : Nat) a aa, (leaf0.getAppArgs.drop (g.cls.getD rec.2.1 default).nPc)[q]? = some a →
          idxAs0[q]? = some aa →
          denoteMeta acval env φ (g.nP + rec.1 + rec.2.2) a = some aa) →
        ihB = (0, bit, mkPisAV
          (xBs0.zipIdx.map fun p =>
            (0, bit, (p.1.2.2.liftN Δ (rec.1 + p.2)).liftN (x.nF - rec.1 + l) p.2))
          (AnnotTerm.mkAppN (.bvar (d + x.nF + l + rec.2.2 - 1 - (g.nP + mSlotT)))
            (idxAs0.map (fun a => (a.liftN Δ (rec.1 + rec.2.2)).liftN (x.nF - rec.1 + l) rec.2.2) ++
              [AnnotTerm.mkAppN (.bvar (x.nF - 1 - rec.1 + l + rec.2.2))
                ((List.range rec.2.2).map fun k => AnnotTerm.bvar (rec.2.2 - 1 - k))]))) := by
    intro l rec ihB hrec hihB mSlotT' xs0' leaf0' xBs0' idxAs0' hmsT' hop0' hxLen' hiLen' hxDen' hiDen'
    have hlLt : l < recs.length := (List.getElem?_eq_some_iff.mp hrec).1
    have hihE : ihs[l]? = some (ihs[l]'(by omega)) := List.getElem?_eq_getElem (by omega)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, huniq⟩ := hihOne l rec _ hrec hihE
    have hden' := huniq mSlotT' xs0' leaf0' xBs0' idxAs0' hmsT' hop0' hxLen' hiLen' hxDen' hiDen'
    simp only [ihBs, List.getElem?_map, List.getElem?_range hlLt, Option.map_some, Option.some.injEq] at hihB
    have hget : ihs.getD l default = ihs[l]'(by omega) := by rw [List.getD_eq_getElem?_getD, hihE]; rfl
    rw [hget, hden', Option.getD_some] at hihB; exact hihB.symm
  -- Conclusion reading (identical to `denoteMeta_classGen_minorTy`)
  let conclE := Expr.mkAppN (g.motVar c)
    (res.getAppArgs.drop ci.nPc ++ [Expr.mkAppN (.const x.cv.name ci.lvls) (ci.ds ++ fvs)])
  let conclA := AnnotTerm.mkAppN (.bvar (d + x.nF + recs.length - 1 - (g.nP + mSlotC)))
    ((resArgAs.drop ci.nPc).map (·.liftN recs.length 0) ++
      [AnnotTerm.mkAppN (acval x.cv.name (Level.substFn φ cvC.levelParams ci.lvls))
        (dsA.map (·.liftN (x.nF + recs.length) 0) ++
          (List.range x.nF).map fun i => AnnotTerm.bvar (x.nF + recs.length - 1 - i))])
  have hconclLb : conclE.looseBVarsBounded 0 = true := by
    refine mkAppN_lb0_of_parts rfl fun a ha => ?_
    rcases List.mem_append.mp ha with h1 | h2
    · exact (hresArgsWL a (List.mem_of_mem_drop h1)).2
    · simp only [List.mem_singleton] at h2; subst h2
      refine mkAppN_lb0_of_parts rfl fun b hb => ?_
      rcases List.mem_append.mp hb with hb1 | hb2
      · exact (hdsW b hb1).2
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb2
        obtain ⟨dom, hfvEq⟩ := openPisAtFvars_getElem? hopF (List.getElem?_eq_getElem hi)
        rw [hfvEq]; rfl
  have hminLb : (Ix.Kernel.closeTelescope (fvs.map g.binder ++ ihs) d conclE).looseBVarsBounded 0 = true := by
    refine closeTelescope_lb0 (fvs.map g.binder ++ ihs) d conclE (fun b hb => ?_) hconclLb
    rcases List.mem_append.mp hb with hb1 | hb2
    · obtain ⟨fv, hfv, rfl⟩ := List.mem_map.mp hb1
      exact hfvsLb fv hfv
    · obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hb2
      exact (hihBsOk l _ _ (List.getElem?_eq_getElem hl) (List.getElem?_eq_getElem (by omega))).2.2.1
  have hdsLen : ci.ds.length = dsA.length := denoteMetaSpine_length_eq hdsSp
  have hconclDen : denoteMeta acval env φ (d + (fvs.map g.binder ++ ihs).length) conclE = some conclA := by
    have hdep : d + (fvs.map g.binder ++ ihs).length = d + x.nF + recs.length := by
      simp [hfvsLen, hihsLen]; omega
    rw [hdep]
    refine denoteMeta_mkAppN (by simp [hResArgsLen]) ?_ fun k a aa ha haa => ?_
    · simp only [Ix.Kernel.ClassGen.motVar, Ix.Kernel.ClassGen.slotVar, hmotC, Option.getD_some,
        denoteMeta]
    · by_cases hk : k < (res.getAppArgs.drop ci.nPc).length
      · rw [List.getElem?_append_left hk, List.getElem?_drop] at ha
        rw [List.getElem?_append_left (by simp only [List.length_map, List.length_drop]; simp only [List.length_drop] at hk; omega),
          List.getElem?_map, List.getElem?_drop] at haa
        cases hra : resArgAs[ci.nPc + k]? with
        | none => simp [hra] at haa
        | some ra =>
          simp only [hra, Option.map_some, Option.some.injEq] at haa; subst haa
          obtain ⟨ra', hra', hden0⟩ := denoteMetaSpine_getElem? hResSp (ci.nPc + k) a ha
          have hraEq : ra' = ra := Option.some.inj (hra'.symm.trans hra); subst hraEq
          have hw0 := (hresArgsWL a (List.mem_of_getElem? ha)).1
          rw [denoteMeta_weaken_add_acval hacl recs.length hw0, hden0]; rfl
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hk)] at ha
        rw [List.getElem?_append_right (by simp only [List.length_map, List.length_drop]; simp only [List.length_drop] at hk; omega),
          List.length_map, List.length_drop, ← hResArgsLen, ← List.length_drop] at haa
        cases hd : k - (res.getAppArgs.drop ci.nPc).length with
        | zero =>
          rw [hd] at ha haa
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha haa
          subst ha; subst haa
          refine denoteMeta_mkAppN (by simp [hdsLen, hfvsLen]) ?_ fun j b bb hb hbb => ?_
          · simp only [denoteMeta, hfindX, ConstantInfo.toConstantVal, hlvlLen, ↓reduceIte]
          · by_cases hj : j < ci.ds.length
            · rw [List.getElem?_append_left hj] at hb
              rw [List.getElem?_append_left (by rw [List.length_map, ← hdsLen]; exact hj), List.getElem?_map] at hbb
              cases hda : dsA[j]? with
              | none => simp [hda] at hbb
              | some da =>
                simp only [hda, Option.map_some, Option.some.injEq] at hbb; subst hbb
                obtain ⟨da', hda', hden0⟩ := denoteMetaSpine_getElem? hdsSp j b hb
                have hdaEq : da' = da := Option.some.inj (hda'.symm.trans hda); subst hdaEq
                have hw0 := ((hdsW b (List.mem_of_getElem? hb)).1).mono hdGe
                rw [show d + x.nF + recs.length = d + (x.nF + recs.length) by omega,
                  denoteMeta_weaken_add_acval hacl (x.nF + recs.length) hw0, hden0]; rfl
            · rw [List.getElem?_append_right (Nat.le_of_not_lt hj)] at hb
              rw [List.getElem?_append_right (by rw [List.length_map, ← hdsLen]; exact Nat.le_of_not_lt hj),
                List.length_map, ← hdsLen] at hbb
              have hlt : j - ci.ds.length < x.nF := by
                have := (List.getElem?_eq_some_iff.mp hb).1; omega
              obtain ⟨dom, hfvEq⟩ := openPisAtFvars_getElem? hopF hb
              rw [List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.some.injEq] at hbb
              subst hbb; rw [hfvEq]; simp only [denoteMeta, Option.some.injEq]; congr 1; omega
        | succ _ => rw [hd] at ha; simp at ha
  refine ⟨ihBs, hihBsLen, hminLb, hihBsSpec, ?_⟩
  refine denoteMeta_closeTelescope (fvs.map g.binder ++ ihs) d conclE
    (fBs.map (fun p => (0, bit, p.2.2)) ++ ihBs) conclA
    (by simp [hfvsLen, hihsLen, hfBsLen, hihBsLen]) ?_ hconclLb hconclDen
  intro i b p hb hp
  by_cases hi : i < x.nF
  · rw [List.getElem?_append_left (by simp [hfvsLen]; exact hi), List.getElem?_map] at hb
    rw [List.getElem?_append_left (by simp [hfBsLen]; exact hi), List.getElem?_map] at hp
    cases hfv : fvs[i]? with
    | none => simp [hfv] at hb
    | some fv =>
      cases hq : fBs[i]? with
      | none => simp [hq] at hp
      | some q =>
        simp only [hfv, Option.map_some, Option.some.injEq] at hb
        simp only [hq, Option.map_some, Option.some.injEq] at hp
        subst hb; subst hp
        exact ⟨rfl, rfl, hfvsLb fv (List.mem_of_getElem? hfv), (hfDoms i fv q hfv hq).2⟩
  · rw [List.getElem?_append_right (by simp [hfvsLen]; exact Nat.le_of_not_lt hi)] at hb
    rw [List.getElem?_append_right (by simp [hfBsLen]; exact Nat.le_of_not_lt hi)] at hp
    simp only [List.length_map, hfvsLen, hfBsLen] at hb hp
    obtain ⟨h0, hpw, hlb, hden⟩ := hihBsOk (i - x.nF) b p hb hp
    have hdep : d + i = d + x.nF + (i - x.nF) := by omega
    exact ⟨h0, hpw, hlb, by rwa [hdep]⟩

omit [SetTheory V] in
/-- Exact `denoteMeta` reading of `classGenRule g recOf rlvls c x = some gen` in `envBare`
using ONLY per-recursive-field `(xBs0, idxAs0)` readings at `g.nP + i` via `Shift3Rel`. -/
theorem denoteMeta_classGenRule_rec {acR : Key md → (LevelParam → Nat) → AnnotTerm}
    {envBare : Env md} {φ : LevelParam → Nat}
    (hacl : ∀ (n : Key md) (ψ : LevelParam → Nat) (j : Nat), (acR n ψ).liftN 1 j = acR n ψ)
    {g : ClassGen md} {recOf : Nat → Option (Key md)} {rlvls : List Level}
    {c minSlot : Nat} {x : ClassCtor md} {gen : Expr md}
    {fBs0 : List (Nat × Nat × AnnotTerm)} {resA0 : AnnotTerm}
    {dfvs0 ws0 : List (Expr md)} {dres0 : Expr md}
    {bsN : List (Expr md × BinderMeta)} {resN : Expr md}
    {preBs : List (Nat × Nat × AnnotTerm)}
    {recsSpec : List (UniformRecSpec md)} {ihsSlot : List (Nat × Nat)}
    (hparamFv : ∀ p, p < g.nP → ∃ dom, g.params[p]? = some (.fvar p dom))
    (hpreGe : g.nP ≤ g.pre.length)
    (hpreLen : g.pre.length = preBs.length)
    (hpreOk : ∀ (i : Nat) (b : Expr md × BinderMeta) (p : Nat × Nat × AnnotTerm),
      g.pre[i]? = some b → preBs[i]? = some p →
      p.2.1 = pwBit φ b.2.pw ∧ b.1.looseBVarsBounded 0 = true ∧
      denoteMeta acR envBare φ i b.1 = some p.2.2)
    (hminFind : ((List.range g.slots.length).zip g.slots).find? (fun p =>
      match p.2 with | .minor c' C _ => c' == c && C == x.cv.name | _ => false) =
      some (minSlot, ClassSlot.minor c x.cv.name ihsSlot))
    (hgen : Ix.Kernel.classGenRule g recOf rlvls c x = some gen)
    (htyDW : Expr.WScoped g.nP x.tyD) (htyDLb : x.tyD.looseBVarsBounded 0 = true)
    (htyDDen0 : denoteMeta acR envBare φ g.nP x.tyD = some (mkPisAV fBs0 resA0))
    (hfBs0Len : fBs0.length = x.nF)
    (hopD0 : openPisAtFvars x.nF x.tyD g.nP = some (dfvs0, dres0))
    (hws0 : Ix.Kernel.targetPiDomsWith dfvs0 x.tyN = some ws0)
    (hstripN : x.tyN.stripPis x.nF = some (bsN, resN))
    (hrecFb : ∀ (i t tl : Nat), x.kinds[i]? = some (.recursive t tl) → (bsN.getD i default).1.fvarsBelow g.nP)
    (hkindsLen : x.kinds.length = x.nF)
    (hrecFind : ∀ t rName, recOf t = some rName →
      ∃ rSpec, recsSpec[t]? = some rSpec ∧ rSpec.cv.name = rName ∧
        envBare.find? rName = some (.recInfo rSpec.cv rSpec.majorIdx rSpec.numRecParams []) ∧
        rlvls.length = rSpec.cv.levelParams.length)
    (hrecOk : ∀ (i t tl : Nat), i < x.nF → x.kinds[i]? = some (.recursive t tl) →
      ∃ (xs0 : List (Expr md)) (leaf0 : Expr md)
        (xBs0 : List (Nat × Nat × AnnotTerm)) (idxAs0 : List AnnotTerm),
        openPisAtFvars tl (ws0.getD i default) (g.nP + i) = some (xs0, leaf0) ∧
        xBs0.length = tl ∧
        idxAs0.length = (leaf0.getAppArgs.drop (g.cls.getD t default).nPc).length ∧
        (∀ q fv p, xs0[q]? = some fv → xBs0[q]? = some p →
          fv.fvarTypeD.looseBVarsBounded 0 = true ∧
          denoteMeta acR envBare φ (g.nP + i + q) fv.fvarTypeD = some p.2.2) ∧
        (∀ (q : Nat) a aa, (leaf0.getAppArgs.drop (g.cls.getD t default).nPc)[q]? = some a →
          idxAs0[q]? = some aa →
          a.looseBVarsBounded 0 = true ∧
          denoteMeta acR envBare φ (g.nP + i + tl) a = some aa)) :
    let bit := pwBit φ (Ix.Kernel.Level.zeronessOf g.elim)
    let rP := g.pre.length
    let Δ := rP - g.nP
    let recs := (List.range x.nF).filterMap fun i =>
      match x.kinds.getD i .ordinary with
      | .recursive t tele => some (i, t, tele)
      | .ordinary => none
    let fBs := fBs0.zipIdx.map fun p => (p.1.1, p.1.2.1, p.1.2.2.liftN Δ p.2)
    ∃ (ihLams : List AnnotTerm),
      ihLams.length = recs.length ∧
      (∀ (l : Nat) (rec : Nat × Nat × Nat) (ihL : AnnotTerm),
        recs[l]? = some rec → ihLams[l]? = some ihL →
        ∀ (xs0 : List (Expr md)) (leaf0 : Expr md)
          (xBs0 : List (Nat × Nat × AnnotTerm)) (idxAs0 : List AnnotTerm),
          openPisAtFvars rec.2.2 (ws0.getD rec.1 default) (g.nP + rec.1) = some (xs0, leaf0) →
          xBs0.length = rec.2.2 →
          idxAs0.length = (leaf0.getAppArgs.drop (g.cls.getD rec.2.1 default).nPc).length →
          (∀ q fv p, xs0[q]? = some fv → xBs0[q]? = some p →
            denoteMeta acR envBare φ (g.nP + rec.1 + q) fv.fvarTypeD = some p.2.2) →
          (∀ (q : Nat) a aa, (leaf0.getAppArgs.drop (g.cls.getD rec.2.1 default).nPc)[q]? = some a →
            idxAs0[q]? = some aa →
            denoteMeta acR envBare φ (g.nP + rec.1 + rec.2.2) a = some aa) →
          ∃ rSpec : UniformRecSpec md,
            recOf rec.2.1 = some rSpec.cv.name ∧
            recsSpec[rec.2.1]? = some rSpec ∧
            ihL = mkLamsAV
              (xBs0.zipIdx.map fun p =>
                (bit, (p.1.2.2.liftN Δ (rec.1 + p.2)).liftN (x.nF - rec.1) p.2))
              (AnnotTerm.mkAppN
                (acR rSpec.cv.name (Level.substFn φ rSpec.cv.levelParams rlvls))
                ((List.range rP).map (fun i => AnnotTerm.bvar (rP + x.nF + rec.2.2 - 1 - i)) ++
                  idxAs0.map (fun a => (a.liftN Δ (rec.1 + rec.2.2)).liftN (x.nF - rec.1) rec.2.2) ++
                  [AnnotTerm.mkAppN (.bvar (x.nF - 1 - rec.1 + rec.2.2))
                    ((List.range rec.2.2).map fun k => AnnotTerm.bvar (rec.2.2 - 1 - k))]))) ∧
      denoteMeta acR envBare φ 0 gen =
        some (mkLamsAV (preBs.map (fun p => (p.2.1, p.2.2)) ++ fBs.map (fun p => (bit, p.2.2)))
          (AnnotTerm.mkAppN (.bvar (rP + x.nF - 1 - (g.nP + minSlot)))
            ((List.range x.nF).map (fun i => AnnotTerm.bvar (x.nF - 1 - i)) ++ ihLams))) := by
  intro bit rP Δ recs fBs
  have hliftPis : ∀ (ab : List (Nat × Nat × AnnotTerm)) (bd : AnnotTerm) (δ c : Nat),
      (mkPisAV ab bd).liftN δ c =
        mkPisAV ((ab.zipIdx c).map fun p => (p.1.1, p.1.2.1, p.1.2.2.liftN δ p.2))
          (bd.liftN δ (c + ab.length)) := by
    intro ab
    induction ab with
    | nil => intro bd δ c; simp [mkPisAV]
    | cons a ab ih =>
      intro bd δ c
      simp only [mkPisAV, AnnotTerm.liftN_pi, List.zipIdx_cons, List.map_cons, List.length_cons]
      rw [ih bd δ (c + 1), show c + 1 + ab.length = c + (ab.length + 1) by omega]
  have htyDDen : denoteMeta acR envBare φ rP x.tyD = some (mkPisAV fBs (resA0.liftN Δ x.nF)) := by
    have h1 := denoteMeta_weaken_add_acval (env := envBare) (φ := φ) hacl Δ htyDW
    rw [show g.nP + Δ = rP by omega, htyDDen0, Option.map_some, hliftPis, Nat.zero_add, hfBs0Len] at h1
    exact h1
  unfold Ix.Kernel.classGenRule at hgen
  dsimp only at hgen
  simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at hgen
  obtain ⟨⟨minSlot', sl'⟩, hfind', ⟨fvs, res⟩, hopF, ws, hws, ihs, hihs, rfl⟩ := hgen
  dsimp only at hws hihs ⊢
  have hslotEq : minSlot' = minSlot := by
    have hpred : (fun p : Nat × ClassSlot md =>
        match p.2 with | .minor c' C _ => c' == c && C == x.cv.name | _ => false) =
        (fun x_1 : Nat × ClassSlot md =>
        match x_1.2 with | .minor c' C _ => c' == c && C == x.cv.name | _ => false) := by
      funext ⟨_, sl⟩; cases sl <;> rfl
    have h1 := (congrArg (fun f => ((List.range g.slots.length).zip g.slots).find? f) hpred).symm.trans hfind'
    have h2 := h1.symm.trans hminFind
    cases h2; rfl
  rw [hslotEq] at *
  have hfvs0Len : dfvs0.length = x.nF := openPisAtFvars_length hopD0
  have hfvsLen : fvs.length = x.nF := openPisAtFvars_length hopF
  have hfBsLen : fBs.length = x.nF := by simp [fBs, hfBs0Len]
  obtain ⟨fBs', resA', hfBs'Len, hmkEq, _, hfDoms⟩ := openPisAtFvars_denoteMeta hopF htyDDen
  have hfBsEq : fBs' = fBs := (mkPisAV_inj (by rw [hfBsLen, hfBs'Len]) hmkEq).1.symm
  subst hfBsEq
  obtain ⟨hfvsLb, _⟩ := openPisAtFvars_looseBVarsBounded hopF htyDLb
  have htpLen : ∀ {as : List (Expr md)} {e0 : Expr md} {out : List (Expr md)},
      Ix.Kernel.targetPiDomsWith as e0 = some out → out.length = as.length := by
    intro as; induction as with
    | nil => intro _ out h; simp only [Ix.Kernel.targetPiDomsWith, Option.some.injEq] at h; subst h; rfl
    | cons a rest ih =>
      intro e0 out h; cases e0 with
      | forallE _ bd _ =>
        simp only [Ix.Kernel.targetPiDomsWith, Functor.map, Option.map_eq_some_iff] at h
        obtain ⟨out', h', rfl⟩ := h; simp [ih h']
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        exact nomatch h
  have hws0Len : ws0.length = x.nF := by have := htpLen hws0; omega
  have hwsLen : ws.length = x.nF := by have := htpLen hws; omega
  let pvars := (List.range rP).map fun i =>
    if i < g.nP then g.params.getD i default else g.slotVar (i - g.nP)
  have hpvarsSh : ∀ k a, pvars[k]? = some a → ∃ dom, a = Expr.fvar k dom := by
    intro k a ha
    have hkLt : k < rP := by have := (List.getElem?_eq_some_iff.mp ha).1; simp [pvars] at this; exact this
    simp only [pvars, List.getElem?_map, List.getElem?_range hkLt, Option.map_some, Option.some.injEq] at ha
    subst ha
    by_cases hkn : k < g.nP
    · simp only [hkn, ↓reduceIte]
      obtain ⟨dom, hdom⟩ := hparamFv k hkn
      exact ⟨dom, by rw [List.getD_eq_getElem?_getD, hdom]; rfl⟩
    · simp only [hkn, ↓reduceIte]
      exact ⟨.sort .zero, by unfold Ix.Kernel.ClassGen.slotVar; congr 1; omega⟩
  -- Walk `List.filterMapM` on `List.range x.nF`
  let fnIh : Nat → Option (Option (Expr md)) := fun i =>
    match x.kinds.getD i .ordinary with
    | .ordinary => some none
    | .recursive t tele => do
      let f := fvs.getD i default
      let (xs, idx) ← g.ihParts t tele (ws.getD i default) (rP + x.nF)
      let r ← recOf t
      pure (some (Ix.Kernel.closeLams (xs.map g.binder) (rP + x.nF)
        (Expr.mkAppN (.const r rlvls) (pvars ++ idx ++ [Expr.mkAppN f xs]))))
  let fnRec : Nat → Option (Nat × Nat × Nat) := fun i =>
    match x.kinds.getD i .ordinary with
    | .recursive t tele => some (i, t, tele)
    | .ordinary => none
  have hfm : ∀ (ls : List Nat) (out : List (Expr md)),
      (∀ i ∈ ls, i < x.nF) → ls.filterMapM fnIh = some out →
      out.length = (ls.filterMap fnRec).length ∧
      ∀ (l : Nat) (rec : Nat × Nat × Nat) (ihE : Expr md),
        (ls.filterMap fnRec)[l]? = some rec → out[l]? = some ihE →
        ihE.looseBVarsBounded 0 = true ∧
        ∃ (xs0 : List (Expr md)) (leaf0 : Expr md)
          (xBs0 : List (Nat × Nat × AnnotTerm)) (idxAs0 : List AnnotTerm) (rSpec : UniformRecSpec md),
          recOf rec.2.1 = some rSpec.cv.name ∧
          recsSpec[rec.2.1]? = some rSpec ∧
          openPisAtFvars rec.2.2 (ws0.getD rec.1 default) (g.nP + rec.1) = some (xs0, leaf0) ∧
          xBs0.length = rec.2.2 ∧
          idxAs0.length = (leaf0.getAppArgs.drop (g.cls.getD rec.2.1 default).nPc).length ∧
          denoteMeta acR envBare φ (rP + x.nF) ihE =
            some (mkLamsAV
              (xBs0.zipIdx.map fun p =>
                (bit, (p.1.2.2.liftN Δ (rec.1 + p.2)).liftN (x.nF - rec.1) p.2))
              (AnnotTerm.mkAppN
                (acR rSpec.cv.name (Level.substFn φ rSpec.cv.levelParams rlvls))
                ((List.range rP).map (fun i => AnnotTerm.bvar (rP + x.nF + rec.2.2 - 1 - i)) ++
                  idxAs0.map (fun a => (a.liftN Δ (rec.1 + rec.2.2)).liftN (x.nF - rec.1) rec.2.2) ++
                  [AnnotTerm.mkAppN (.bvar (x.nF - 1 - rec.1 + rec.2.2))
                    ((List.range rec.2.2).map fun k => AnnotTerm.bvar (rec.2.2 - 1 - k))]))) ∧
          ∀ (xs0' : List (Expr md)) (leaf0' : Expr md)
            (xBs0' : List (Nat × Nat × AnnotTerm)) (idxAs0' : List AnnotTerm),
            openPisAtFvars rec.2.2 (ws0.getD rec.1 default) (g.nP + rec.1) = some (xs0', leaf0') →
            xBs0'.length = rec.2.2 →
            idxAs0'.length = (leaf0'.getAppArgs.drop (g.cls.getD rec.2.1 default).nPc).length →
            (∀ q fv p, xs0'[q]? = some fv → xBs0'[q]? = some p →
              denoteMeta acR envBare φ (g.nP + rec.1 + q) fv.fvarTypeD = some p.2.2) →
            (∀ (q : Nat) a aa, (leaf0'.getAppArgs.drop (g.cls.getD rec.2.1 default).nPc)[q]? = some a →
              idxAs0'[q]? = some aa →
              denoteMeta acR envBare φ (g.nP + rec.1 + rec.2.2) a = some aa) →
            denoteMeta acR envBare φ (rP + x.nF) ihE =
              some (mkLamsAV
                (xBs0'.zipIdx.map fun p =>
                  (bit, (p.1.2.2.liftN Δ (rec.1 + p.2)).liftN (x.nF - rec.1) p.2))
                (AnnotTerm.mkAppN
                  (acR rSpec.cv.name (Level.substFn φ rSpec.cv.levelParams rlvls))
                  ((List.range rP).map (fun i => AnnotTerm.bvar (rP + x.nF + rec.2.2 - 1 - i)) ++
                    idxAs0'.map (fun a => (a.liftN Δ (rec.1 + rec.2.2)).liftN (x.nF - rec.1) rec.2.2) ++
                    [AnnotTerm.mkAppN (.bvar (x.nF - 1 - rec.1 + rec.2.2))
                      ((List.range rec.2.2).map fun k => AnnotTerm.bvar (rec.2.2 - 1 - k))]))) := by
    intro ls
    induction ls with
    | nil =>
      intro out _ h
      simp only [List.filterMapM, List.filterMapM.loop, pure, Option.some.injEq] at h
      subst h
      exact ⟨rfl, fun _ _ _ h1 => by simp at h1⟩
    | cons i rest ih =>
      intro out hlt h
      have hiLt : i < x.nF := hlt i (.head _)
      have hfmCons : ∀ {α β : Type _} (f : α → Option (Option β)) (a : α) (as : List α) (out : List β),
          (a :: as).filterMapM f = some out →
          ∃ opt rest, f a = some opt ∧ as.filterMapM f = some rest ∧
            out = match opt with | none => rest | some b => b :: rest := by
        intro α β f a as out h0
        have hloop : ∀ (ls : List α) (acc : List β) (res : List β),
            List.filterMapM.loop f ls acc = some res ↔
            ∃ tail, List.filterMapM.loop f ls [] = some tail ∧ res = acc.reverse ++ tail := by
          intro ls
          induction ls with
          | nil =>
            intro acc res
            simp only [List.filterMapM.loop, pure, Option.some.injEq]
            constructor
            · intro h1; exact ⟨[], rfl, by simpa using h1.symm⟩
            · rintro ⟨tail, ht, rfl⟩; cases ht; simp
          | cons y ys ihy =>
            intro acc res
            simp only [List.filterMapM.loop, Bind.bind]
            cases hfy : f y with
            | none => simp
            | some oy =>
              simp only [Option.bind_some]
              cases oy with
              | none => exact ihy acc res
              | some b =>
                rw [ihy (b :: acc) res]
                constructor
                · rintro ⟨tail, ht, rfl⟩
                  refine ⟨b :: tail, (ihy [b] (b :: tail)).mpr ⟨tail, ht, by simp⟩, by simp [List.append_assoc]⟩
                · rintro ⟨tail', ht', rfl⟩
                  obtain ⟨tail, ht, rfl⟩ := (ihy [b] tail').mp ht'
                  exact ⟨tail, ht, by simp [List.append_assoc]⟩
        simp only [List.filterMapM, List.filterMapM.loop, Bind.bind] at h0
        cases hfa : f a with
        | none => rw [hfa] at h0; simp at h0
        | some opt =>
          rw [hfa] at h0
          simp only [Option.bind_some] at h0
          cases opt with
          | none => exact ⟨none, out, rfl, h0, rfl⟩
          | some b =>
            obtain ⟨tail, ht, rfl⟩ := (hloop as [b] out).mp h0
            exact ⟨some b, tail, rfl, ht, rfl⟩
      obtain ⟨mb, restOut, hmb, hrest, rfl⟩ := hfmCons fnIh i rest out h
      obtain ⟨hrestLen, hrestOk⟩ := ih restOut (fun j hj => hlt j (.tail _ hj)) hrest
      have hkindGet : x.kinds.getD i .ordinary = x.kinds[i]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < x.kinds.length)]
      cases hk : x.kinds.getD i .ordinary with
      | ordinary =>
        simp only [fnIh, hk, Option.some.injEq] at hmb; subst hmb
        simp only [List.filterMap_cons, fnRec, hk]
        exact ⟨hrestLen, hrestOk⟩
      | recursive t tl =>
        have hkindI : x.kinds[i]? = some (.recursive t tl) := by
          rw [List.getElem?_eq_getElem (by omega), ← hkindGet, hk]
        simp only [fnIh, hk, Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at hmb
        obtain ⟨⟨xs, idx⟩, hihp, rName, hrName, rfl⟩ := hmb
        obtain ⟨rSpec, hrSpecAt, rfl, hfindR, hrlvlLen⟩ := hrecFind t rName hrName
        obtain ⟨xs0, leaf0, xBs0, idxAs0, hop0, hxBs0Len, hidxAs0Len, hxBs0Den, hidxAs0Den⟩ :=
          hrecOk i t tl hiLt hkindI
        unfold Ix.Kernel.ClassGen.ihParts at hihp
        simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hihp
        obtain ⟨⟨xs', leaf⟩, hopW, hxsEq, rfl⟩ := hihp
        dsimp only at hxsEq; rw [hxsEq] at hopW
        let e := rP + x.nF
        have hwRel : Shift3Rel g.nP rP i e 0 (ws0.getD i default) (ws.getD i default) := by
          have hget0 : ws0[i]? = some (ws0.getD i default) := by
            rw [List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
          have hget1 : ws[i]? = some (ws.getD i default) := by
            rw [List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
          refine targetPiDomsWith_shift3Rel (by omega) (fun r hr fv₁ fv₂ hfv₁ hfv₂ => ?_)
            hws0 hws (by rw [hfvs0Len]; exact hstripN) (by rw [hfvsLen]; exact hstripN)
            (by omega) (fun b₁ b₂ hb₁ hb₂ => ?_) _ _ hget0 hget1
          · obtain ⟨dom₁, rfl⟩ := openPisAtFvars_getElem? hopD0 hfv₁
            obtain ⟨dom₂, rfl⟩ := openPisAtFvars_getElem? hopF hfv₂
            exact .fvar1 hr
          · have hbeq : b₁ = b₂ := Option.some.inj (hb₁.symm.trans hb₂); subst hbeq
            have hgetB : bsN.getD i default = b₁ := by rw [List.getD_eq_getElem?_getD, hb₁]; rfl
            rw [← hgetB]; exact Shift3Rel.refl_of_fvarsBelow (hrecFb i t tl hkindI)
        obtain ⟨hxsRel, hleafRel⟩ := openPisAtFvars_shift3Rel hwRel (by simpa using hop0) (by simpa using hopW)
        obtain ⟨hLeafArgsLenEq, hLeafArgsRel⟩ := hleafRel.getAppArgs
        have hxsLen : xs.length = tl := openPisAtFvars_length hopW
        have hxs0Len : xs0.length = tl := openPisAtFvars_length hop0
        let xBsSh : List (Nat × AnnotTerm) :=
          xBs0.zipIdx.map fun p => (bit, (p.1.2.2.liftN Δ (i + p.2)).liftN (x.nF - i) p.2)
        let idxAsSh : List AnnotTerm :=
          idxAs0.map fun a => (a.liftN Δ (i + tl)).liftN (x.nF - i) tl
        have hxsShOk : ∀ q fv p, xs[q]? = some fv → xBsSh[q]? = some p →
            p.1 = bit ∧ fv.fvarTypeD.looseBVarsBounded 0 = true ∧
            denoteMeta acR envBare φ (e + q) fv.fvarTypeD = some p.2 := by
          intro q fv p hfv hp
          have hqLt : q < tl := by have := (List.getElem?_eq_some_iff.mp hfv).1; omega
          have hfv0 : xs0[q]? = some (xs0[q]'(by omega)) := List.getElem?_eq_getElem (by omega)
          have hp0 : xBs0[q]? = some (xBs0[q]'(by omega)) := List.getElem?_eq_getElem (by omega)
          simp only [xBsSh, List.getElem?_map, List.getElem?_zipIdx, hp0, Option.map_some,
  Option.some.injEq, Nat.zero_add] at hp
          subst hp
          obtain ⟨hlb0, hden0⟩ := hxBs0Den q _ _ hfv0 hp0
          have hrelQ : Shift3Rel g.nP rP i e q (xs0[q]'(by omega)).fvarTypeD fv.fvarTypeD := by
            simpa using hxsRel q _ _ hfv0 hfv
          have hsh := denoteMeta_shift3Rel hacl hpreGe (by omega : rP + i ≤ e) _ hrelQ hden0
          rw [show e - (rP + i) = x.nF - i by omega] at hsh
          exact ⟨rfl, (hrelQ.looseBVarsBounded 0).symm.trans hlb0, hsh⟩
        have hidxLen : (leaf.getAppArgs.drop (g.cls.getD t default).nPc).length = idxAsSh.length := by
          simp [idxAsSh, hidxAs0Len, hLeafArgsLenEq]
        have hidxShOk : ∀ (q : Nat) a aa,
            (leaf.getAppArgs.drop (g.cls.getD t default).nPc)[q]? = some a → idxAsSh[q]? = some aa →
            a.looseBVarsBounded 0 = true ∧ denoteMeta acR envBare φ (e + tl) a = some aa := by
          intro q a aa ha haa
          have hqLt : q < idxAs0.length := by
            have := (List.getElem?_eq_some_iff.mp haa).1; simp [idxAsSh] at this; exact this
          have ha0 : (leaf0.getAppArgs.drop (g.cls.getD t default).nPc)[q]? =
              some ((leaf0.getAppArgs.drop (g.cls.getD t default).nPc)[q]'(by omega)) :=
            List.getElem?_eq_getElem (by omega)
          have haa0 : idxAs0[q]? = some (idxAs0[q]'(by omega)) := List.getElem?_eq_getElem hqLt
          simp only [idxAsSh, List.getElem?_map, haa0, Option.map_some, Option.some.injEq] at haa
          subst haa
          obtain ⟨hlb0, hden0⟩ := hidxAs0Den q _ _ ha0 haa0
          rw [List.getElem?_drop] at ha ha0
          have hrelQ : Shift3Rel g.nP rP i e tl
              ((leaf0.getAppArgs.drop (g.cls.getD t default).nPc)[q]'(by omega)) a := by
            simpa using hLeafArgsRel ((g.cls.getD t default).nPc + q) _ _ ha0 ha
          have hsh := denoteMeta_shift3Rel hacl hpreGe (by omega : rP + i ≤ e) _ hrelQ hden0
          rw [show e - (rP + i) = x.nF - i by omega] at hsh
          exact ⟨(hrelQ.looseBVarsBounded 0).symm.trans hlb0, hsh⟩
        have hfvI : ∃ dom, fvs.getD i default = .fvar (rP + i) dom := by
          have hgetF : fvs[i]? = some (fvs.getD i default) := by
            rw [List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
          exact openPisAtFvars_getElem? hopF hgetF
        obtain ⟨fvDom, hfvEq⟩ := hfvI
        let bodyE := Expr.mkAppN (.const rSpec.cv.name rlvls)
          (pvars ++ leaf.getAppArgs.drop (g.cls.getD t default).nPc ++ [Expr.mkAppN (fvs.getD i default) xs])
        let bodyA := AnnotTerm.mkAppN
          (acR rSpec.cv.name (Level.substFn φ rSpec.cv.levelParams rlvls))
          ((List.range rP).map (fun k => AnnotTerm.bvar (rP + x.nF + tl - 1 - k)) ++
            idxAsSh ++
            [AnnotTerm.mkAppN (.bvar (x.nF - 1 - i + tl))
              ((List.range tl).map fun k => AnnotTerm.bvar (tl - 1 - k))])
        have hbodyLb : bodyE.looseBVarsBounded 0 = true := by
          refine mkAppN_lb0_of_parts rfl fun a ha => ?_
          rcases List.mem_append.mp ha with h1 | h2
          · rcases List.mem_append.mp h1 with h11 | h12
            · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h11
              obtain ⟨dom, hEq⟩ := hpvarsSh k pvars[k] (List.getElem?_eq_getElem hk)
              rw [hEq]; rfl
            · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h12
              exact (hidxShOk k _ _ (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem (by omega))).1
          · simp only [List.mem_singleton] at h2; subst h2
            refine mkAppN_lb0_of_parts (by rw [hfvEq]; rfl) fun b hb => ?_
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
            obtain ⟨dom, hEq⟩ := openPisAtFvars_getElem? hopW (List.getElem?_eq_getElem hk)
            rw [hEq]; rfl
        have hlamLb : (Ix.Kernel.closeLams (xs.map g.binder) e bodyE).looseBVarsBounded 0 = true := by
          refine closeLams_lb0 (xs.map g.binder) e bodyE (fun b hb => ?_) hbodyLb
          obtain ⟨fv', hfv', rfl⟩ := List.mem_map.mp hb
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hfv'
          exact (hxsShOk k _ _ (List.getElem?_eq_getElem hk)
            (List.getElem?_eq_getElem (by simp [xBsSh, hxBs0Len]; omega))).2.1
        have hbodyDen : denoteMeta acR envBare φ (e + (xs.map g.binder).length) bodyE = some bodyA := by
          rw [List.length_map, hxsLen]
          refine denoteMeta_mkAppN (by simp only [List.length_append, List.length_singleton, pvars, List.length_map, List.length_range, hidxLen]) ?_ fun k a aa ha haa => ?_
          · simp only [denoteMeta, hfindR, ConstantInfo.toConstantVal, hrlvlLen, ↓reduceIte]
          · by_cases hk1 : k < rP
            · rw [List.append_assoc, List.getElem?_append_left (by simp [pvars]; exact hk1)] at ha
              rw [List.append_assoc, List.getElem?_append_left (by simp; exact hk1),
                List.getElem?_map, List.getElem?_range hk1, Option.map_some, Option.some.injEq] at haa
              subst haa
              obtain ⟨dom, hEq⟩ := hpvarsSh k a ha
              rw [hEq]; simp [denoteMeta, e]
            · rw [List.append_assoc, List.getElem?_append_right (by simp [pvars]; exact Nat.le_of_not_lt hk1)] at ha
              rw [List.append_assoc, List.getElem?_append_right (by simp; exact Nat.le_of_not_lt hk1)] at haa
              simp only [pvars, List.length_map, List.length_range] at ha haa
              let k' := k - rP
              by_cases hk2 : k' < (leaf.getAppArgs.drop (g.cls.getD t default).nPc).length
              · rw [List.getElem?_append_left hk2] at ha
                rw [List.getElem?_append_left (by omega)] at haa
                exact (hidxShOk k' a aa ha haa).2
              · rw [List.getElem?_append_right (Nat.le_of_not_lt hk2)] at ha
                rw [List.getElem?_append_right (by omega), ← hidxLen] at haa
                cases hd : k' - (leaf.getAppArgs.drop (g.cls.getD t default).nPc).length with
                | zero =>
                  rw [hd] at ha haa
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at ha haa
                  subst ha; subst haa
                  refine denoteMeta_mkAppN (by simp [hxsLen]) ?_ fun j b bb hb hbb => ?_
                  · rw [hfvEq]; simp only [denoteMeta, Option.some.injEq, e]; congr 1; omega
                  · have hjLt : j < tl := by have := (List.getElem?_eq_some_iff.mp hb).1; omega
                    obtain ⟨dom, hEq⟩ := openPisAtFvars_getElem? hopW hb
                    rw [List.getElem?_map, List.getElem?_range hjLt, Option.map_some, Option.some.injEq] at hbb
                    subst hbb; rw [hEq]; simp only [denoteMeta, Option.some.injEq, e]; congr 1; omega
                | succ _ => rw [hd] at ha; simp at ha
        have hlamDen : denoteMeta acR envBare φ e (Ix.Kernel.closeLams (xs.map g.binder) e bodyE) =
            some (mkLamsAV xBsSh bodyA) := by
          refine denoteMeta_closeLams (xs.map g.binder) e bodyE xBsSh bodyA
            (by simp [hxsLen, xBsSh, hxBs0Len]) ?_ hbodyLb hbodyDen
          intro k b p hb hp
          rw [List.getElem?_map] at hb
          cases hfv' : xs[k]? with
          | none => simp [hfv'] at hb
          | some fv' =>
            simp only [hfv', Option.map_some, Option.some.injEq] at hb; subst hb
            obtain ⟨hpw, hlb', hden'⟩ := hxsShOk k fv' p hfv' hp
            exact ⟨hpw, hlb', hden'⟩
        simp only [List.filterMap_cons, fnRec, hk]
        refine ⟨by simp only [List.length_cons, hrestLen, fnRec], fun l rec ihE hrec hihE => ?_⟩
        cases l with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hrec hihE
          subst hrec; subst hihE
          refine ⟨hlamLb, xs0, leaf0, xBs0, idxAs0, rSpec, hrName, hrSpecAt, hop0, hxBs0Len, hidxAs0Len,
            hlamDen, fun xs0' leaf0' xBs0' idxAs0' hop0' hxLen' hiLen' hxDen' hiDen' => ?_⟩
          rw [hop0] at hop0'; cases hop0'
          have hxEq : xBs0'.zipIdx.map (fun p => (bit, (p.1.2.2.liftN Δ (i + p.2)).liftN (x.nF - i) p.2)) = xBsSh := by
            refine List.ext_getElem (by simp [xBsSh, hxBs0Len, hxLen']) fun q hq1 hq2 => ?_
            have hqLt : q < tl := by simp [hxLen'] at hq1; exact hq1
            simp only [xBsSh, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
            have h1 := (hxBs0Den q _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))).2
            have h2 := hxDen' q _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by rw [hxLen']; exact hqLt))
            rw [Option.some.inj (h2.symm.trans h1)]
          have hiEq : idxAs0'.map (fun a => (a.liftN Δ (i + tl)).liftN (x.nF - i) tl) = idxAsSh := by
            refine List.ext_getElem (by simp [idxAsSh, hidxAs0Len, hiLen']) fun q hq1 hq2 => ?_
            have hqLt : q < (leaf0.getAppArgs.drop (g.cls.getD t default).nPc).length := by
              simp only [List.length_map, hiLen'] at hq1; exact hq1
            simp only [idxAsSh, List.getElem_map]
            have h1 := (hidxAs0Den q _ _ (List.getElem?_eq_getElem hqLt) (List.getElem?_eq_getElem (by rw [hidxAs0Len]; exact hqLt))).2
            have h2 := hiDen' q _ _ (List.getElem?_eq_getElem hqLt) (List.getElem?_eq_getElem (by rw [hiLen']; exact hqLt))
            rw [Option.some.inj (h2.symm.trans h1)]
          rw [hxEq, hiEq]; exact hlamDen
        | succ l' =>
          simp only [List.getElem?_cons_succ] at hrec hihE
          exact hrestOk l' rec ihE hrec hihE
  obtain ⟨hihsLen0, hihsOk⟩ := hfm (List.range x.nF) ihs (fun _ hi => List.mem_range.mp hi) hihs
  have hihsLen : ihs.length = recs.length := hihsLen0
  let ihLams := (List.range recs.length).map fun l =>
    (denoteMeta acR envBare φ (rP + x.nF) (ihs.getD l default)).getD default
  have hihLamsLen : ihLams.length = recs.length := by simp [ihLams]
  have hihLamsOk : ∀ (l : Nat) (ihE : Expr md) (ihL : AnnotTerm),
      ihs[l]? = some ihE → ihLams[l]? = some ihL →
      ihE.looseBVarsBounded 0 = true ∧ denoteMeta acR envBare φ (rP + x.nF) ihE = some ihL := by
    intro l ihE ihL hihE hihL
    have hlLt : l < recs.length := by have := (List.getElem?_eq_some_iff.mp hihE).1; omega
    obtain ⟨hlb, _, _, _, _, _, _, _, _, _, _, hden, _⟩ :=
      hihsOk l (recs[l]'hlLt) ihE (List.getElem?_eq_getElem hlLt) hihE
    simp only [ihLams, List.getElem?_map, List.getElem?_range hlLt, Option.map_some, Option.some.injEq] at hihL
    have hget : ihs.getD l default = ihE := by rw [List.getD_eq_getElem?_getD, hihE]; rfl
    rw [hget, hden, Option.getD_some] at hihL; subst hihL
    exact ⟨hlb, hden⟩
  let bodyE := Expr.mkAppN (g.slotVar minSlot) (fvs ++ ihs)
  let bodyA := AnnotTerm.mkAppN (.bvar (rP + x.nF - 1 - (g.nP + minSlot)))
    ((List.range x.nF).map (fun i => AnnotTerm.bvar (x.nF - 1 - i)) ++ ihLams)
  have hbodyLb : bodyE.looseBVarsBounded 0 = true := by
    refine mkAppN_lb0_of_parts rfl fun a ha => ?_
    rcases List.mem_append.mp ha with h1 | h2
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h1
      obtain ⟨dom, hEq⟩ := openPisAtFvars_getElem? hopF (List.getElem?_eq_getElem hk)
      rw [hEq]; rfl
    · obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp h2
      exact (hihLamsOk l _ _ (List.getElem?_eq_getElem hl) (List.getElem?_eq_getElem (by omega))).1
  have hbodyDen : denoteMeta acR envBare φ (0 + (g.pre ++ fvs.map g.binder).length) bodyE = some bodyA := by
    have hdep : 0 + (g.pre ++ fvs.map g.binder).length = rP + x.nF := by simp [rP, hfvsLen]
    rw [hdep]
    refine denoteMeta_mkAppN (by simp [hfvsLen, hihsLen, hihLamsLen]) ?_ fun k a aa ha haa => ?_
    · simp only [Ix.Kernel.ClassGen.slotVar, denoteMeta]
    · by_cases hk : k < x.nF
      · rw [List.getElem?_append_left (by omega)] at ha
        rw [List.getElem?_append_left (by simp; exact hk),
          List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.some.injEq] at haa
        subst haa
        obtain ⟨dom, hEq⟩ := openPisAtFvars_getElem? hopF ha
        rw [hEq]; simp only [denoteMeta, Option.some.injEq]; congr 1; omega
      · rw [List.getElem?_append_right (by omega), hfvsLen] at ha
        rw [List.getElem?_append_right (by simp; exact Nat.le_of_not_lt hk),
          List.length_map, List.length_range] at haa
        exact (hihLamsOk (k - x.nF) a aa ha haa).2
  refine ⟨ihLams, hihLamsLen, fun l rec ihL hrec hihL xs0' leaf0' xBs0' idxAs0' hop0' hxLen' hiLen' hxDen' hiDen' => ?_, ?_⟩
  · have hlLt : l < recs.length := (List.getElem?_eq_some_iff.mp hrec).1
    have hihE : ihs[l]? = some (ihs[l]'(by omega)) := List.getElem?_eq_getElem (by omega)
    obtain ⟨_, _, _, _, _, rSpec, hrName, hrSpecAt, _, _, _, _, huniq⟩ := hihsOk l rec _ hrec hihE
    have hden' := huniq xs0' leaf0' xBs0' idxAs0' hop0' hxLen' hiLen' hxDen' hiDen'
    simp only [ihLams, List.getElem?_map, List.getElem?_range hlLt, Option.map_some, Option.some.injEq] at hihL
    have hget : ihs.getD l default = ihs[l]'(by omega) := by rw [List.getD_eq_getElem?_getD, hihE]; rfl
    rw [hget, hden', Option.getD_some] at hihL
    exact ⟨rSpec, hrName, hrSpecAt, hihL.symm⟩
  · refine denoteMeta_closeLams (g.pre ++ fvs.map g.binder) 0 bodyE
      (preBs.map (fun p => (p.2.1, p.2.2)) ++ fBs.map (fun p => (bit, p.2.2))) bodyA
      (by simp [hpreLen, hfvsLen, hfBsLen]) ?_ hbodyLb hbodyDen
    intro i b p hb hp
    by_cases hi : i < rP
    · rw [List.getElem?_append_left hi] at hb
      rw [List.getElem?_append_left (by simp [← hpreLen]; exact hi), List.getElem?_map] at hp
      cases hq : preBs[i]? with
      | none => simp [hq] at hp
      | some q =>
        simp only [hq, Option.map_some, Option.some.injEq] at hp; subst hp
        simpa using hpreOk i b q hb hq
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hi), List.getElem?_map] at hb
      rw [List.getElem?_append_right (by simp [← hpreLen]; exact Nat.le_of_not_lt hi),
        List.length_map, ← hpreLen, List.getElem?_map] at hp
      cases hfv : fvs[i - g.pre.length]? with
      | none => simp [hfv] at hb
      | some fv =>
        cases hq : fBs[i - g.pre.length]? with
        | none => simp [hq] at hp
        | some q =>
          simp only [hfv, Option.map_some, Option.some.injEq] at hb
          simp only [hq, Option.map_some, Option.some.injEq] at hp
          subst hb; subst hp
          have hdep : 0 + i = g.pre.length + (i - g.pre.length) := by omega
          exact ⟨rfl, hfvsLb fv (List.mem_of_getElem? hfv), by rw [hdep]; exact (hfDoms (i - g.pre.length) fv q hfv hq).2⟩

/-- Membership elimination for `mkPisAV` under `appList` (unified for both `v = 0` and `v ≠ 0`). -/
theorem appList_mem_mkPisAV :
    ∀ {bs : List (Nat × Nat × AnnotTerm)} {body : AnnotTerm} {ρ : Nat → V} {f : V} {as : List V},
      WellDenotedV V ρ (mkPisAV bs body) →
      f ∈ˢ interp V ρ (mkPisAV bs body) →
      SpineFit ρ (bs.map (·.2.2)) as →
      appList f as ∈ˢ interp V (consList as ρ) body
  | [], _, _, _, [], _, hf, _ => hf
  | [], _, _, _, _ :: _, _, _, hsp => hsp.elim
  | _ :: _, _, _, _, [], _, _, hsp => hsp.elim
  | (u, v, A) :: bs, body, ρ, f, a :: as, hwd, hf, ⟨ha, hrest⟩ => by
    have hwdB : WellDenotedV V (cons a ρ) (mkPisAV bs body) :=
      ⟨(WellDenoted_pi V ρ u v A (mkPisAV bs body) ▸ hwd.1).2 a ha,
       (AnnotValid_pi V ρ u v A (mkPisAV bs body) ▸ hwd.2).2.1 a ha⟩
    have hB0 : v = 0 → ∀ x, x ∈ˢ interp V ρ A → interp V (cons x ρ) (mkPisAV bs body) ∈ˢ (univZero : V) :=
      (AnnotValid_pi V ρ u v A (mkPisAV bs body) ▸ hwd.2).2.2
    have hf1 : app f a ∈ˢ interp V (cons a ρ) (mkPisAV bs body) :=
      app_mem_piR (by simpa [mkPisAV, interp_pi] using hf) ha hB0
    exact appList_mem_mkPisAV (bs := bs) (ρ := cons a ρ) hwdB hf1 hrest

/-- Swapping argument terms with equal `interp` and `WellDenotedV` preserves `WellDenotedV`
and `interp` of `AnnotTerm.mkAppN`. -/
theorem wellDenotedV_mkAppN_congr {ρ : Nat → V} :
    ∀ {hd₁ hd₂ : AnnotTerm} {as₁ as₂ : List AnnotTerm},
      as₁.length = as₂.length →
      WellDenotedV V ρ (AnnotTerm.mkAppN hd₁ as₁) →
      WellDenotedV V ρ hd₂ →
      interp V ρ hd₂ = interp V ρ hd₁ →
      (∀ (i : Nat) a₁ a₂, as₁[i]? = some a₁ → as₂[i]? = some a₂ →
        WellDenotedV V ρ a₂ ∧ interp V ρ a₂ = interp V ρ a₁) →
      WellDenotedV V ρ (AnnotTerm.mkAppN hd₂ as₂) ∧
      interp V ρ (AnnotTerm.mkAppN hd₂ as₂) = interp V ρ (AnnotTerm.mkAppN hd₁ as₁)
  | hd₁, hd₂, [], [], _, _, hhd2, hhdEq, _ => ⟨hhd2, hhdEq⟩
  | _, _, [], _ :: _, hlen, _, _, _, _ => by simp at hlen
  | _, _, _ :: _, [], hlen, _, _, _, _ => by simp at hlen
  | hd₁, hd₂, a₁ :: as₁, a₂ :: as₂, hlen, hwd1, hhd2, hhdEq, hargs => by
    have hwdApp1 : WellDenotedV V ρ (.app hd₁ a₁) := by
      have go : ∀ (xs : List AnnotTerm) (f : AnnotTerm),
          WellDenotedV V ρ (AnnotTerm.mkAppN f xs) → WellDenotedV V ρ f := by
        intro xs; induction xs with
        | nil => intro f h; exact h
        | cons x xs ih =>
          intro f h
          have h1 := ih (.app f x) h
          exact ⟨(WellDenoted_app V ρ f x ▸ h1.1).1, (AnnotValid_app V ρ f x ▸ h1.2).1⟩
      exact go as₁ (.app hd₁ a₁) hwd1
    obtain ⟨ha2Wd, ha2Eq⟩ := hargs 0 a₁ a₂ rfl rfl
    have hwdApp2 : WellDenotedV V ρ (.app hd₂ a₂) := by
      obtain ⟨_, _, v, A, B, hfM, haM, hB0⟩ := WellDenoted_app V ρ hd₁ a₁ ▸ hwdApp1.1
      refine ⟨WellDenoted_app V ρ hd₂ a₂ ▸ ⟨hhd2.1, ha2Wd.1, v, A, B,
        hhdEq.symm ▸ hfM, ha2Eq.symm ▸ haM, hB0⟩,
        AnnotValid_app V ρ hd₂ a₂ ▸ ⟨hhd2.2, ha2Wd.2⟩⟩
    exact wellDenotedV_mkAppN_congr (hd₁ := .app hd₁ a₁) (hd₂ := .app hd₂ a₂) (as₁ := as₁) (as₂ := as₂)
      (by simpa using hlen) hwd1 hwdApp2
      (by simp only [interp_app, hhdEq, ha2Eq])
      fun i x₁ x₂ hx₁ hx₂ => hargs (i + 1) x₁ x₂ hx₁ hx₂

/-- Swapping domain and body terms with equal `interp` and `WellDenotedV` (keeping the same `(u, v)` bits)
preserves `WellDenotedV` and `interp` of `mkPisAV`. -/
theorem wellDenotedV_mkPisAV_congr :
    ∀ {ab₁ ab₂ : List (Nat × Nat × AnnotTerm)} {bd₁ bd₂ : AnnotTerm} {ρ : Nat → V},
      ab₁.length = ab₂.length →
      WellDenotedV V ρ (mkPisAV ab₁ bd₁) →
      (∀ i p₁ p₂, ab₁[i]? = some p₁ → ab₂[i]? = some p₂ →
        p₂.1 = p₁.1 ∧ p₂.2.1 = p₁.2.1 ∧
        ∀ vs, SpineFit ρ ((ab₁.take i).map (·.2.2)) vs →
          WellDenotedV V (consList vs ρ) p₂.2.2 ∧
          interp V (consList vs ρ) p₂.2.2 = interp V (consList vs ρ) p₁.2.2) →
      (∀ vs, SpineFit ρ (ab₁.map (·.2.2)) vs →
        WellDenotedV V (consList vs ρ) bd₂ ∧
        interp V (consList vs ρ) bd₂ = interp V (consList vs ρ) bd₁) →
      WellDenotedV V ρ (mkPisAV ab₂ bd₂) ∧
      interp V ρ (mkPisAV ab₂ bd₂) = interp V ρ (mkPisAV ab₁ bd₁)
  | [], [], bd₁, bd₂, ρ, _, _, _, hbd => by
    simpa [mkPisAV, consList] using hbd [] trivial
  | [], _ :: _, _, _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _, _, _ => by simp at hlen
  | (u₁, v₁, A₁) :: ab₁, (u₂, v₂, A₂) :: ab₂, bd₁, bd₂, ρ, hlen, hwd1, hab, hbd => by
    obtain ⟨hu, hv, hA0⟩ := hab 0 (u₁, v₁, A₁) (u₂, v₂, A₂) rfl rfl
    dsimp only at hu hv hA0; subst hu; subst hv
    obtain ⟨hA2Wd, hA2Eq⟩ := hA0 [] trivial
    simp only [consList] at hA2Wd hA2Eq
    have hwd1W := WellDenoted_pi V ρ u₂ v₂ A₁ (mkPisAV ab₁ bd₁) ▸ hwd1.1
    have hwd1V := AnnotValid_pi V ρ u₂ v₂ A₁ (mkPisAV ab₁ bd₁) ▸ hwd1.2
    have hstep : ∀ x, x ∈ˢ interp V ρ A₁ →
        WellDenotedV V (cons x ρ) (mkPisAV ab₂ bd₂) ∧
        interp V (cons x ρ) (mkPisAV ab₂ bd₂) = interp V (cons x ρ) (mkPisAV ab₁ bd₁) := by
      intro x hx
      refine wellDenotedV_mkPisAV_congr (by simpa using hlen) ⟨hwd1W.2 x hx, hwd1V.2.1 x hx⟩
        (fun i p₁ p₂ hp₁ hp₂ => ?_) (fun vs hvs => ?_)
      · obtain ⟨hu', hv', hall⟩ := hab (i + 1) p₁ p₂ hp₁ hp₂
        exact ⟨hu', hv', fun vs hvs => by
          have h1 := hall (x :: vs) ⟨hx, by simpa using hvs⟩
          simpa [consList] using h1⟩
      · have h1 := hbd (x :: vs) ⟨hx, hvs⟩
        simpa [consList] using h1
    refine ⟨⟨WellDenoted_pi V ρ u₂ v₂ A₂ (mkPisAV ab₂ bd₂) ▸
        ⟨hA2Wd.1, fun x hx => (hstep x (hA2Eq ▸ hx)).1.1⟩,
      AnnotValid_pi V ρ u₂ v₂ A₂ (mkPisAV ab₂ bd₂) ▸
        ⟨hA2Wd.2, fun x hx => (hstep x (hA2Eq ▸ hx)).1.2,
         fun hv0 x hx => by
           rw [(hstep x (hA2Eq ▸ hx)).2]
           exact hwd1V.2.2 hv0 x (hA2Eq ▸ hx)⟩⟩, ?_⟩
    simp only [mkPisAV, interp_pi, hA2Eq]
    exact piR_congr fun x hx => (hstep x hx).2


end Shift3AndRecFieldHelpers

end Ix.Kernel.Model.Uniform
