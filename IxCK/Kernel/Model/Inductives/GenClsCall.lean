module

public import IxCK.Kernel.Model.Inductives.GenClsFrame
import IxCK.Kernel.Model.Inductives.GenClsMinor
import IxCK.Kernel.Model.Inductives.GenClsSem
import IxCK.Kernel.Model.Inductives.GenRecPreRun
import IxCK.Kernel.Model.Inductives.GenRecRules
import IxCK.Kernel.Model.Inductives.ClassGenRead
import IxCK.Kernel.Model.Inductives.ClassRecKit
import IxCK.Kernel.Model.Inductives.BlockRecPreRun
import IxCK.Kernel.Model.Inductives.TargetCallKit
import IxCK.Kernel.Model.Inductives.BlockRecIdxConv
import IxCK.Kernel.Model.Annot.BitShift
import IxCK.Kernel.Model.Annot.BitInst
import IxCK.Kernel.Model.Annot.BitRename
import IxCK.Kernel.Verify.Inductives.GenDepth
import IxCK.Kernel.Verify.Inductives.ClassGenScope
import IxCK.Kernel.Verify.Shift
import IxCK.Kernel.Semantics.Tower.TowerKit

public section

/-!
# The generated calls are typed

`GenPreSem.callTy`: an inductive hypothesis's call — its index arguments
and applied field, at a spine fitting its telescope — fits the callee
recursor's index and major domains.  The stored type infers the `ih`
binder `Π a⃗, motive_t e⃗ (f a⃗)`, so the motive application is graded
(`genIhFrame`), and a graded application of a value of a Π-tower fits
the tower (`spineFit_of_wellDenoted_mkAppN_pi`).  The tower is the
motive's type, `Π ı⃗ (t : I D⃗ ı⃗), Sort`, read at the motive's slot; the
callee's index and major domains are the same telescope opened at the
rule prefix — the slot's opening shifted (`openPisAtFvars_shiftIter`),
read lifted past the prefix's later slots (`denoteMeta_shiftIter`).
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

/-! ## Opening deeper: the iterated shift -/

section Shift

/-- `m` shifts from `d`: the variables at and above `d` move up by `m`. -/
@[expose] def shiftIter (d : Nat) : Nat → (Expr md) → (Expr md)
  | 0, e => e
  | m + 1, e => Expr.shiftFrom (d + m) (shiftIter d m e)

theorem shiftIter_eq_self {d : Nat} {e : (Expr md)} (h : Expr.fvarsBelow d e) :
    ∀ m, shiftIter d m e = e
  | 0 => rfl
  | m + 1 => by
    show Expr.shiftFrom (d + m) (shiftIter d m e) = e
    rw [shiftIter_eq_self h m, Expr.shiftFrom_eq_self (Expr.fvarsBelow_mono (by omega) h)]

theorem shiftIter_mkAppN {d : Nat} (f : (Expr md)) (as : List (Expr md)) :
    ∀ m, shiftIter d m (Expr.mkAppN f as) = Expr.mkAppN (shiftIter d m f) (as.map (shiftIter d m))
  | 0 => by simp [shiftIter]
  | m + 1 => by
    show Expr.shiftFrom (d + m) (shiftIter d m (Expr.mkAppN f as)) = _
    rw [shiftIter_mkAppN f as m, Expr.shiftFrom_mkAppN, List.map_map]
    rfl

/-- **An opening at `d`, moved `m` deeper**, is the opening shifted `m`
times, when the telescope is below `d`. -/
theorem openPisAtFvars_shiftIter {n d : Nat} {e : (Expr md)} {fvs : List (Expr md)} {o : (Expr md)}
    (he : Expr.fvarsBelow d e) (h : Ix.Kernel.openPisAtFvars n e d = some (fvs, o)) :
    ∀ m, Ix.Kernel.openPisAtFvars n e (d + m) = some (fvs.map (shiftIter d m), shiftIter d m o)
  | 0 => by simpa [shiftIter] using h
  | m + 1 => by
    have ih := openPisAtFvars_shiftIter he h m
    have := Ix.Kernel.openPisAtFvars_shiftFrom (p := d + m) n (Nat.le_refl _) ih
    rw [Expr.shiftFrom_eq_self (Expr.fvarsBelow_mono (by omega) he), List.map_map] at this
    rw [show d + (m + 1) = d + m + 1 by omega]
    exact this

theorem wscoped_shiftIter {d k : Nat} {e : (Expr md)} (he : Expr.WScoped (d + k) e) :
    ∀ m, Expr.WScoped (d + m + k) (shiftIter d m e)
  | 0 => by simpa [shiftIter] using he
  | m + 1 => by
    have ih := wscoped_shiftIter he m
    show Expr.WScoped (d + (m + 1) + k) (Expr.shiftFrom (d + m) (shiftIter d m e))
    have hb := Expr.wscopedB_shiftFrom (p := d + m) (shiftIter d m e) (d := d + m + k) (by omega)
    rw [Expr.WScoped.to_wscopedB ih] at hb
    rw [show d + (m + 1) + k = d + m + k + 1 by omega]
    exact Expr.WScoped.of_wscopedB hb

/-- **The reading of an `m`-times shifted term** at `m` more binders is
the reading lifted by `m` at the term's own local depth `k`. -/
theorem denoteMeta_shiftIter {acval : Key md → (LevelParam → Nat) → AnnotTerm} {env : (Env md)}
    {φ : LevelParam → Nat}
    (hacl : ∀ (n : Key md) (ψ : LevelParam → Nat) (k : Nat), (acval n ψ).liftN 1 k = acval n ψ)
    {d k : Nat} {e : (Expr md)} (he : Expr.WScoped (d + k) e) :
    ∀ m, denoteMeta acval env φ (d + m + k) (shiftIter d m e)
      = (denoteMeta acval env φ (d + k) e).map (AnnotTerm.liftN m · k)
  | 0 => by
    cases h : denoteMeta acval env φ (d + k) e <;> simp [shiftIter, h, AnnotTerm.liftN_zero]
  | m + 1 => by
    have ih := denoteMeta_shiftIter (env := env) (φ := φ) hacl he m
    have hw := wscoped_shiftIter he m
    show denoteMeta acval env φ (d + (m + 1) + k) (Expr.shiftFrom (d + m) (shiftIter d m e)) = _
    rw [show d + (m + 1) + k = d + m + k + 1 by omega,
      denoteMeta_shiftFrom hacl _ _ (by omega) hw, ih,
      show d + m + k - (d + m) = k by omega]
    cases denoteMeta acval env φ (d + k) e with
    | none => rfl
    | some a =>
      simp only [Option.map_some]
      rw [AnnotTerm.liftN_liftN, Nat.add_comm 1 m]

end Shift

/-! ## The motive's type is the callee's index and major telescope -/

section Motive

variable {F : Nat} {env₁ envC : (Env md)} {pp : (BlockParts md)} {nestedBit : Bool} {pos : (NestState md)}
  {cvTas : List (ConstantVal md)} {block : List (ConstantInfo md)}
  {ctorsAs : List (List ((ConstantVal md) × Nat))}
  {out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))}

theorem list_getElem_eq_getD {α : Type} {l : List α} {k : Nat} (h : k < l.length) (d : α) :
    l[k] = l.getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem shiftIter_fvar {d : Nat} (k : Nat) (ty : (Expr md)) :
    ∀ m, shiftIter d m (.fvar (d + k) ty) = .fvar (d + m + k) (shiftIter d m ty)
  | 0 => by simp [shiftIter]
  | m + 1 => by
    show Expr.shiftFrom (d + m) (shiftIter d m (.fvar (d + k) ty)) = _
    rw [shiftIter_fvar k ty m]
    simp only [Expr.shiftFrom, show d + m + k ≥ d + m by omega, if_true]
    rw [show d + m + k + 1 = d + (m + 1) + k by omega]
    rfl

set_option maxHeartbeats 16000000 in
/-- **The motive of class `t`, read in any recursor's prefix, is the
Π-tower of the callee's index and major domains** — those domains
opened at the rule prefix are the tower's opened at the motive's slot,
lifted past the prefix's later slots; every binder numeral is `1`. -/
theorem genMotRds_ops {O : RulesOps md}
    (R : GenRecRun O.ops (mkFEnv env₁) env₁ (mkFEnv envC) pp.toBlockShape nestedBit pos cvTas
      block ctorsAs out) (hg : ClassGenScoped R.g) {memR : Nat → Prop}
    (h : Ix.Kernel.RecStageG O.ops envC pp cvTas ctorsAs (tgtRs out) memR) (mpC : EnvModelM V μ envC)
    (ψ : LevelParam → Nat) {c T t st : Nat} (hc : c < (tgtRs out).length) (hT : T < (tgtRs out).length)
    (hct : genClsOf R.rd T = t)
    (hst : Ix.Kernel.ClassRead.motiveSlot ⟨R.g.slots, []⟩ t = some st) :
    ∃ (pds : List (Nat × Nat × AnnotTerm)) (R0 : AnnotTerm),
      (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c).getD
          (R.g.nP + st) default = mkPisAV pds R0 ∧ R0 = .sort (Level.eval ψ R.g.elim) ∧
      (∀ p ∈ pds, p.2.1 ≠ 0) ∧
      ((blockRecRdsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ T).map (·.2.2)).drop
          R.g.pre.length
        = liftDomsK (R.g.pre.length - (R.g.nP + st)) 0 (pds.map (·.2.2)) := by
  have hrc : (tgtRs out)[c]? = some ((tgtRs out)[c]'hc) := List.getElem?_eq_getElem hc
  have hpl : R.g.pre.length = R.g.nP + R.g.slots.length :=
    (Ix.Kernel.ClassGen.prefixBinders_scoped hg hg.pre).1
  have hsl : st < R.g.slots.length := Ix.Kernel.ClassRead.motiveSlot_lt hst
  generalize hdD : R.g.nP + st = d
  have hdP : d < R.g.pre.length := by omega
  -- the motive's prefix entry
  obtain ⟨hcount, key, hkey⟩ := motiveSlot_count hst
  obtain ⟨Tm, hTm, hpreT⟩ := Ix.Kernel.ClassGen.prefixBinders_motive hg hkey
  rw [hcount, hdD] at hTm
  rw [hdD] at hpreT
  unfold ClassGen.motiveTy at hTm
  obtain ⟨⟨ifsD, majD⟩, hmajD, hTm⟩ := Option.bind_eq_some_iff.mp hTm
  simp only [Option.pure_def, Option.some.injEq] at hTm
  obtain ⟨hifsD, hmajS⟩ := Ix.Kernel.ClassGen.major_scoped hg (by omega) hmajD
  obtain ⟨ty, body, hty, hopD, hmajE⟩ := Ix.Kernel.ClassGen.major_inv hmajD
  -- the caller's stored type: its entry at the motive's slot, read
  obtain ⟨clsc, tyc, ifsc, bodyc, -, -, -, -, -, hRPc, -, -, -, -, fvs0, o0, hop0, hE⟩ :=
    genRun_binders_ops R hg h mpC ψ hc
  obtain ⟨fvs1, concl1, hop1, -, -, hlenRds1, -, hdomsR1, -, -⟩ :=
    recStage_tyPis_ops (V := V) mpC h hrc ψ
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hop1.symm.trans hop0))
  have hle := blockRecHrPle (p := pp) h hc
  have hlenF : fvs1.length = pp.toBlockShape.majorIdxAt c + 1 :=
    Ix.Kernel.Verify.openPisAtFvars_length _ hop1
  obtain ⟨y, hy⟩ : ∃ y, fvs1[d]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hyE := hE d y Tm hy (by
    rw [List.append_assoc, List.getElem?_append_left hdP, hpreT]; rfl)
  obtain ⟨pd, hpd, -, hrd⟩ := hdomsR1 d y hy
  have hPdget : (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c).getD d
      default = pd.2.2 := by
    rw [blockRulePdomsAV, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take,
      if_pos (by omega), hpd]; rfl
  rw [← hTm] at hyE
  have hcl : ∀ p ∈ ifsD.map Ix.Kernel.classBinder, p.1.looseBVarsBounded 0 = true := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    obtain ⟨tz, hxe, htz⟩ := hifsD k _ (List.getElem?_eq_getElem hk)
    rw [hxe]; exact htz.2
  have hbb : (Expr.forallE majD (.sort R.g.elim) default).looseBVarsBounded 0 = true := by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
    exact ⟨hmajS.2, trivial⟩
  obtain ⟨bs, b, hPE, hbl, hbs, hb⟩ := denoteMeta_closeTelescope_read _ d _ _ hcl hbb hyE hrd
  rw [denoteMeta_forallE] at hb
  obtain ⟨A, hA, hb⟩ := Option.bind_eq_some_iff.mp hb
  obtain ⟨B, hBr, hb⟩ := Option.bind_eq_some_iff.mp hb
  obtain rfl := (Option.some.inj hb).symm
  simp only [Expr.instantiate1] at hBr
  rw [denoteMeta_sort] at hBr
  obtain rfl := (Option.some.inj hBr).symm
  -- the callee's index and major domains
  obtain ⟨cls, tyT, ifsR, bodyR, hgcT, hMT, htyT, hopT, hiflT, hRPT, -, hlenRdsT, hidxR, hmajR,
    -, -, -, -⟩ := genRun_binders_ops R hg h mpC ψ hT
  obtain rfl : cls = t := hgcT.symm.trans hct
  rw [hMT] at htyT hopT hiflT hlenRdsT hmajR
  obtain rfl : tyT = ty := Option.some.inj (htyT.symm.trans hty)
  have htl : cls < R.g.cls.length := by
    have := genRun_cls_lt R hT
    rw [hgcT] at this
    exact this
  have hScB : Ix.Kernel.ScB d tyT :=
    Ix.Kernel.ScB.of_instPisWith hty ((hg.former cls htl).mono (Nat.zero_le _))
      (fun e he => (hg.ds cls e he).mono (by omega))
  have hshD := openPisAtFvars_shiftIter hScB.1.fvarsBelow hopD (R.g.pre.length - d)
  rw [hRPT] at hopT
  rw [show d + (R.g.pre.length - d) = R.g.pre.length by omega, hopT] at hshD
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hshD)
  have hifsDl : ifsD.length = (R.g.cls.getD cls default).nIdx :=
    Ix.Kernel.Verify.openPisAtFvars_length _ hopD
  have hbl' : bs.length = ifsD.length := by rw [hbl, List.length_map]
  refine ⟨bs ++ [(0, pwBit ψ (default : BinderMeta).pw, A)], _, ?_, rfl, ?_, ?_⟩
  · rw [hPdget, hPE, mkPisAV_append]; rfl
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      obtain ⟨z, hz⟩ : ∃ z, ifsD[k]? = some z := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨a, ha, -⟩ := hbs k (Ix.Kernel.classBinder z) (by rw [List.getElem?_map, hz]; rfl)
      rw [List.getElem?_eq_getElem hk] at ha
      rw [Option.some.inj ha]
      have hdef : (Ix.Kernel.classBinder z).2.pw = .never := rfl
      simp [hdef, pwBit]
    · simp only [List.mem_singleton] at hp
      subst hp
      have hdef : (default : BinderMeta).pw = .never := rfl
      simp [hdef, pwBit]
  · generalize hm : R.g.pre.length - d = m at hidxR hmajR ⊢
    have hrP : R.g.pre.length = d + m := by omega
    refine List.ext_getElem (by
      rw [List.length_drop, hlenRdsT, hRPT, liftDomsK_length, List.length_map, List.length_append,
        hbl', hifsDl]; simp only [List.length_singleton]; omega) fun k h1 h2 => ?_
    have hk : k < ifsD.length + 1 := by
      rw [List.length_drop, hlenRdsT, hRPT, ← hifsDl] at h1; omega
    rw [List.getElem_drop]
    rw [list_getElem_eq_getD _ default, list_getElem_eq_getD h2 default,
      liftDomsK_getD _ _ _ _ (by simp [hbl']; omega), Nat.zero_add]
    rcases Nat.lt_or_ge k ifsD.length with hkI | hkI
    · -- an index domain
      obtain ⟨z, hz⟩ : ∃ z, ifsD[k]? = some z := ⟨_, List.getElem?_eq_getElem hkI⟩
      obtain ⟨tz, hzE, hzS⟩ := hifsD k z hz
      obtain ⟨a, ha, hra⟩ := hbs k (Ix.Kernel.classBinder z) (by rw [List.getElem?_map, hz]; rfl)
      have hRk := hidxR k (shiftIter d m z) (by rw [List.getElem?_map, hz]; rfl)
      rw [hzE, shiftIter_fvar k tz m, hRPT] at hRk
      simp only [Expr.fvarTypeD] at hRk
      rw [hrP, denoteMeta_shiftIter mpC.base2.acval_closed hzS.1 m] at hRk
      simp only [Ix.Kernel.classBinder, hzE, Expr.fvarTypeD] at hra
      rw [hra] at hRk
      simp only [Option.map_some, Option.some.injEq] at hRk
      rw [hrP, ← hRk, List.getD_eq_getElem?_getD, List.map_append, List.getElem?_append_left
        (by simp [hbl']; exact hkI), List.getElem?_map, ha]
      rfl
    · -- the major domain
      obtain rfl : k = ifsD.length := by omega
      have hmajS' : Expr.WScoped (d + ifsD.length) majD := hmajS.1
      have hsh := denoteMeta_shiftIter (env := envC) (φ := ψ) mpC.base2.acval_closed hmajS' m
      rw [List.length_map] at hA
      rw [hA, hmajE, shiftIter_mkAppN, List.map_append,
        List.map_congr_left (l := (R.g.cls.getD cls default).ds) (g := id) (fun e he =>
          shiftIter_eq_self (Expr.fvarsBelow_mono (by omega) (hg.ds cls e he).1.fvarsBelow) m),
        shiftIter_eq_self (e := Expr.const _ _) trivial m, List.map_id] at hsh
      rw [hRPT, ← hifsDl, hrP] at hmajR
      rw [hmajR] at hsh
      simp only [Option.map_some, Option.some.injEq] at hsh
      rw [hrP, hsh, List.map_append, list_getD_append_right (by simp [hbl'])]
      simp [hbl']

set_option maxHeartbeats 16000000 in
/-- **The motive of class `t`, read in any recursor's prefix, is the
Π-tower of the callee's index and major domains** — those domains
opened at the rule prefix are the tower's opened at the motive's slot,
lifted past the prefix's later slots; every binder numeral is `1`. -/
theorem genMotRds (hμ : μ.verifiedChecks = true)
    (R : GenRecRun (Ix.Kernel.fueledOps μ F) (mkFEnv env₁) env₁ (mkFEnv envC) pp.toBlockShape nestedBit pos cvTas
      block ctorsAs out) (hg : ClassGenScoped R.g) {memR : Nat → Prop}
    (h : Ix.Kernel.RecStageG (Ix.Kernel.fueledOps μ F) envC pp cvTas ctorsAs (tgtRs out) memR) (mpC : EnvModelM V μ envC)
    (ψ : LevelParam → Nat) {c T t st : Nat} (hc : c < (tgtRs out).length) (hT : T < (tgtRs out).length)
    (hct : genClsOf R.rd T = t)
    (hst : Ix.Kernel.ClassRead.motiveSlot ⟨R.g.slots, []⟩ t = some st) :
    ∃ (pds : List (Nat × Nat × AnnotTerm)) (R0 : AnnotTerm),
      (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c).getD
          (R.g.nP + st) default = mkPisAV pds R0 ∧ R0 = .sort (Level.eval ψ R.g.elim) ∧
      (∀ p ∈ pds, p.2.1 ≠ 0) ∧
      ((blockRecRdsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ T).map (·.2.2)).drop
          R.g.pre.length
        = liftDomsK (R.g.pre.length - (R.g.nP + st)) 0 (pds.map (·.2.2)) := by
  obtain rfl := Ix.Kernel.CheckMode.eq_verified hμ
  exact genMotRds_ops (O := runOps F) R hg h mpC ψ hc hT hct hst

end Motive

/-! ## The calls, typed -/

section Call

variable {F : Nat} {env₁ envC : (Env md)} {pp : (BlockParts md)} {nestedBit : Bool} {pos : (NestState md)}
  {cvTas : List (ConstantVal md)} {block : List (ConstantInfo md)}
  {ctorsAs : List (List ((ConstantVal md) × Nat))}
  {out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))}

/-- A spine's `k`-th value lies in its domain at the spine's first `k`. -/
theorem spineFit_mem_getD :
    ∀ {Ds : List AnnotTerm} {ρ : Nat → V} {xs : List V}, SpineFit ρ Ds xs →
      ∀ k, k < Ds.length → xs.getD k pt ∈ˢ interp V (consList (xs.take k) ρ) (Ds.getD k default)
  | [], _, _, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, _, [], h, _, _ => h.elim
  | D :: Ds, ρ, x :: xs, h, 0, _ => by simpa using h.1
  | D :: Ds, ρ, x :: xs, h, k + 1, hk => by
    have := spineFit_mem_getD h.2 k (by simpa using hk)
    simpa [consList_cons] using this

set_option maxHeartbeats 4000000 in
/-- **All recursors share their prefix's reading**: each stored type's
prefix openers are erasure-equal to the one generated prefix. -/
theorem genPdoms_read_ops {O : RulesOps md}
    (R : GenRecRun O.ops (mkFEnv env₁) env₁ (mkFEnv envC) pp.toBlockShape nestedBit pos cvTas
      block ctorsAs out) (hg : ClassGenScoped R.g) {memR : Nat → Prop}
    (h : Ix.Kernel.RecStageG O.ops envC pp cvTas ctorsAs (tgtRs out) memR) (mpC : EnvModelM V μ envC)
    (ψ : LevelParam → Nat) {c : Nat} (hc : c < (tgtRs out).length) :
    (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c).length
        = R.g.pre.length ∧
      ∀ (i : Nat) (b : (Expr md) × BinderMeta), R.g.pre[i]? = some b →
        denoteMeta mpC.base2.acval envC ψ i b.1
          = some ((blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c).getD i
              default) := by
  have hrc : (tgtRs out)[c]? = some ((tgtRs out)[c]'hc) := List.getElem?_eq_getElem hc
  obtain ⟨clsc, tyc, ifsc, bodyc, -, -, -, -, -, hRPc, -, -, -, -, fvs0, o0, hop0, hE⟩ :=
    genRun_binders_ops R hg h mpC ψ hc
  obtain ⟨fvs1, concl1, hop1, -, -, -, -, hdomsR1, -, -⟩ :=
    recStage_tyPis_ops (V := V) mpC h hrc ψ
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hop1.symm.trans hop0))
  have hle := blockRecHrPle (p := pp) h hc
  have hlenF : fvs1.length = pp.toBlockShape.majorIdxAt c + 1 :=
    Ix.Kernel.Verify.openPisAtFvars_length _ hop1
  refine ⟨by rw [blockRulePdomsAV_length_ops mpC h hrc ψ, hRPc], fun i b hb => ?_⟩
  have hi : i < R.g.pre.length := (List.getElem?_eq_some_iff.mp hb).1
  obtain ⟨y, hy⟩ : ∃ y, fvs1[i]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hyE := hE i y b.1 hy (by rw [List.append_assoc, List.getElem?_append_left hi, hb]; rfl)
  obtain ⟨pd, hpd, -, hrd⟩ := hdomsR1 i y hy
  rw [← denoteMeta_erasedEq hyE, hrd, blockRulePdomsAV, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_take, if_pos (by omega), hpd]
  rfl

theorem genPdoms_read (hμ : μ.verifiedChecks = true)
    (R : GenRecRun (Ix.Kernel.fueledOps μ F) (mkFEnv env₁) env₁ (mkFEnv envC) pp.toBlockShape nestedBit pos cvTas
      block ctorsAs out) (hg : ClassGenScoped R.g) {memR : Nat → Prop}
    (h : Ix.Kernel.RecStageG (Ix.Kernel.fueledOps μ F) envC pp cvTas ctorsAs (tgtRs out) memR) (mpC : EnvModelM V μ envC)
    (ψ : LevelParam → Nat) {c : Nat} (hc : c < (tgtRs out).length) :
    (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c).length
        = R.g.pre.length ∧
      ∀ (i : Nat) (b : (Expr md) × BinderMeta), R.g.pre[i]? = some b →
        denoteMeta mpC.base2.acval envC ψ i b.1
          = some ((blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c).getD i
              default) := by
  obtain rfl := Ix.Kernel.CheckMode.eq_verified hμ
  exact genPdoms_read_ops (O := runOps F) R hg h mpC ψ hc

theorem genPdoms_eq_ops {O : RulesOps md}
    (R : GenRecRun O.ops (mkFEnv env₁) env₁ (mkFEnv envC) pp.toBlockShape nestedBit pos cvTas
      block ctorsAs out) (hg : ClassGenScoped R.g) {memR : Nat → Prop}
    (h : Ix.Kernel.RecStageG O.ops envC pp cvTas ctorsAs (tgtRs out) memR) (mpC : EnvModelM V μ envC)
    (ψ : LevelParam → Nat) {c T : Nat} (hc : c < (tgtRs out).length) (hT : T < (tgtRs out).length) :
    blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ T
      = blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c := by
  obtain ⟨hlc, hrc⟩ := genPdoms_read_ops R hg h mpC ψ hc
  obtain ⟨hlT, hrT⟩ := genPdoms_read_ops R hg h mpC ψ hT
  refine List.ext_getElem (by rw [hlc, hlT]) fun i h1 h2 => ?_
  obtain ⟨b, hb⟩ : ∃ b, R.g.pre[i]? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have := (hrT i b hb).symm.trans (hrc i b hb)
  rw [list_getElem_eq_getD h1 default, list_getElem_eq_getD h2 default]
  exact Option.some.inj this

theorem genPdoms_eq (hμ : μ.verifiedChecks = true)
    (R : GenRecRun (Ix.Kernel.fueledOps μ F) (mkFEnv env₁) env₁ (mkFEnv envC) pp.toBlockShape nestedBit pos cvTas
      block ctorsAs out) (hg : ClassGenScoped R.g) {memR : Nat → Prop}
    (h : Ix.Kernel.RecStageG (Ix.Kernel.fueledOps μ F) envC pp cvTas ctorsAs (tgtRs out) memR) (mpC : EnvModelM V μ envC)
    (ψ : LevelParam → Nat) {c T : Nat} (hc : c < (tgtRs out).length) (hT : T < (tgtRs out).length) :
    blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ T
      = blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c := by
  obtain rfl := Ix.Kernel.CheckMode.eq_verified hμ
  exact genPdoms_eq_ops (O := runOps F) R hg h mpC ψ hc hT

set_option maxHeartbeats 16000000 in
/-- **A generated call's motive application fits the motive's type**: the
call's index arguments and applied field, at a spine fitting its
telescope, fit the motive's Π-tower (the motive application is graded,
`genIhFrame`), which is the callee's index and major telescope
(`genMotRds`). -/
theorem genIhMot_ops {O : RulesOps md}
    (R : GenRecRun O.ops (mkFEnv env₁) env₁ (mkFEnv envC) pp.toBlockShape nestedBit pos cvTas
      block ctorsAs out) (hg : ClassGenScoped R.g) {memR : Nat → Prop}
    (h : Ix.Kernel.RecStageG O.ops envC pp cvTas ctorsAs (tgtRs out) memR) (mpC : EnvModelM V μ envC)
    (hfind : ∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
      (tgtRs out)[j]? = some r → ∀ (i : Nat) (cA : (ConstantVal md) × Nat), r.2.2.2[i]? = some cA →
        envC.find? cA.1.name = some (.ctorInfo cA.1 (Ix.Kernel.tgtMajorsOf out j).nPc cA.2))
    (bit : Nat) (ψ : LevelParam → Nat) (ρ : Nat → V) :
    ∀ c, c < (tgtRs out).length → ∀ j, j < blockRecNCt (tgtRs out) c →
    ∀ xs fs : List V,
    xs.length = (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c).length →
    SpineFit ρ (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
      ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j) (xs ++ fs) →
    ∀ q ∈ genIhdAV mpC.base2.acval envC R.g R.rd bit ψ c j,
    ∀ bs, SpineFit (consList (xs ++ fs) ρ) (q.2.1.map (·.2)) bs →
      ∃ (t st : Nat) (pds : List (Nat × Nat × AnnotTerm)),
        q.1 < (tgtRs out).length ∧ genClsOf R.rd q.1 = t ∧
        Ix.Kernel.ClassRead.motiveSlot ⟨R.g.slots, []⟩ t = some st ∧
        R.g.nP + st < R.g.pre.length ∧ xs.length = R.g.pre.length ∧
        pp.toBlockShape.rulePrefixAt q.1 = R.g.pre.length ∧
        (∀ p ∈ pds, p.2.1 ≠ 0) ∧
        (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c).getD
          (R.g.nP + st) default = mkPisAV pds (.sort (Level.eval ψ R.g.elim)) ∧
        ((blockRecRdsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ q.1).map
            (·.2.2)).drop R.g.pre.length
          = liftDomsK (R.g.pre.length - (R.g.nP + st)) 0 (pds.map (·.2.2)) ∧
        SpineFit (consList (xs.take (R.g.nP + st)) ρ) (pds.map (·.2.2))
          ((q.2.2.1 ++ [q.2.2.2]).map (interp V (consList bs (consList (xs ++ fs) ρ)))) := by
  intro c hc j hj xs fs hxl hsp q hq bs hbs
  obtain ⟨l, hl⟩ := List.getElem?_of_mem hq
  obtain ⟨t, st, fr, hq1, hst, hstl, hcnt, hcls, G2, -, hMot⟩ :=
    genIhFrame_ops R hg h mpC hfind ψ hc hj hl
  have hK := genRun_cal R mpC.base2.acval envC bit ψ c hc j hj q hq
  obtain ⟨hlc, -⟩ := genPdoms_read_ops R hg h mpC ψ hc
  obtain ⟨clsT, tyT, ifsT, bodyT, hgcT, hMT, -, -, -, hRPT, -, hlenRdsT, -, -, -, -, -, -⟩ :=
    genRun_binders_ops R hg h mpC ψ hK
  have hxlP : xs.length = R.g.pre.length := hxl.trans hlc
  obtain ⟨hspP, hspF⟩ := spineFit_append_at hxl hsp
  have hfl : fs.length = (genCtorAt R.g R.rd c j).nF := by
    rw [hspF.length_eq]
    obtain ⟨cls, s, x, res, ws, ihs, fvs1, o1, xs', rest, hgc, hgx, hms, hxmem, hMaj, hrP, hmp,
      hopR, -⟩ := genMinorOpen_ops R hg h mpC hfind ψ hc hj
    rw [tgtFdomsAV, readOpenedDoms_length_eq, Ix.Kernel.Verify.openPisAtFvars_length _ hopR, hgx]
  have hbl : bs.length = q.2.1.length := by rw [hbs.length_eq, List.length_map]
  have hmp : R.g.nP + st < xs.length := by omega
  have hmem := spineFit_mem_getD hspP (R.g.nP + st) (by omega)
  obtain ⟨pds, R0, hPdE, hR0, hbits, hdrop⟩ := genMotRds_ops R hg h mpC ψ hc hK hcls hst
  rw [hPdE] at hmem
  have hW := hMot ρ (xs ++ fs ++ bs) (SpineFit.append hsp hbs)
  have hhead : interp V (consList (xs ++ fs ++ bs) ρ)
      (.bvar (R.g.pre.length + (genCtorAt R.g R.rd c j).nF + q.2.1.length - 1 - (R.g.nP + st)))
      = xs.getD (R.g.nP + st) pt := by
    rw [interp_bvar, List.append_assoc]
    have := consList_prefix_getD (bs := fs ++ bs) (ρ := ρ) hmp
    rw [show (fs ++ bs).length + xs.length - 1 - (R.g.nP + st)
      = R.g.pre.length + (genCtorAt R.g R.rd c j).nF + q.2.1.length - 1 - (R.g.nP + st) by
        rw [List.length_append, hfl, hbl, hxlP]; omega] at this
    exact this
  have hpdsl : pds.length = (q.2.2.1 ++ [q.2.2.2]).length := by
    have := congrArg List.length hdrop
    rw [List.length_drop, hlenRdsT, hRPT, liftDomsK_length, List.length_map, hMT] at this
    rw [List.length_append, hcnt, ← hcls, hgcT, List.length_singleton]; omega
  have hfit := spineFit_of_wellDenoted_mkAppN_pi (R := R0) hbits hW.1
    (by rw [hhead]; exact hmem) hpdsl.symm
  have e1 : consList (xs ++ fs ++ bs) ρ = consList bs (consList (xs ++ fs) ρ) :=
    consList_append _ _ _
  rw [e1] at hfit
  subst hR0
  exact ⟨t, st, pds, hK, hcls, hst, hstl, hxlP, hRPT, hbits, hPdE, hdrop, hfit⟩

theorem genIhMot (hμ : μ.verifiedChecks = true)
    (R : GenRecRun (Ix.Kernel.fueledOps μ F) (mkFEnv env₁) env₁ (mkFEnv envC) pp.toBlockShape nestedBit pos cvTas
      block ctorsAs out) (hg : ClassGenScoped R.g) {memR : Nat → Prop}
    (h : Ix.Kernel.RecStageG (Ix.Kernel.fueledOps μ F) envC pp cvTas ctorsAs (tgtRs out) memR) (mpC : EnvModelM V μ envC)
    (hfind : ∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
      (tgtRs out)[j]? = some r → ∀ (i : Nat) (cA : (ConstantVal md) × Nat), r.2.2.2[i]? = some cA →
        envC.find? cA.1.name = some (.ctorInfo cA.1 (Ix.Kernel.tgtMajorsOf out j).nPc cA.2))
    (bit : Nat) (ψ : LevelParam → Nat) (ρ : Nat → V) :
    ∀ c, c < (tgtRs out).length → ∀ j, j < blockRecNCt (tgtRs out) c →
    ∀ xs fs : List V,
    xs.length = (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c).length →
    SpineFit ρ (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
      ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j) (xs ++ fs) →
    ∀ q ∈ genIhdAV mpC.base2.acval envC R.g R.rd bit ψ c j,
    ∀ bs, SpineFit (consList (xs ++ fs) ρ) (q.2.1.map (·.2)) bs →
      ∃ (t st : Nat) (pds : List (Nat × Nat × AnnotTerm)),
        q.1 < (tgtRs out).length ∧ genClsOf R.rd q.1 = t ∧
        Ix.Kernel.ClassRead.motiveSlot ⟨R.g.slots, []⟩ t = some st ∧
        R.g.nP + st < R.g.pre.length ∧ xs.length = R.g.pre.length ∧
        pp.toBlockShape.rulePrefixAt q.1 = R.g.pre.length ∧
        (∀ p ∈ pds, p.2.1 ≠ 0) ∧
        (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c).getD
          (R.g.nP + st) default = mkPisAV pds (.sort (Level.eval ψ R.g.elim)) ∧
        ((blockRecRdsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ q.1).map
            (·.2.2)).drop R.g.pre.length
          = liftDomsK (R.g.pre.length - (R.g.nP + st)) 0 (pds.map (·.2.2)) ∧
        SpineFit (consList (xs.take (R.g.nP + st)) ρ) (pds.map (·.2.2))
          ((q.2.2.1 ++ [q.2.2.2]).map (interp V (consList bs (consList (xs ++ fs) ρ)))) := by
  obtain rfl := Ix.Kernel.CheckMode.eq_verified hμ
  exact genIhMot_ops (O := runOps F) R hg h mpC hfind bit ψ ρ

set_option maxHeartbeats 16000000 in
/-- **`GenPreSem.callTy`**: every generated call fits its callee's binder
data — the prefix is shared, and the index arguments and applied field
fit the callee's index and major domains, because they fit the motive's
type (`genIhMot`). -/
theorem genCallTy_ops {O : RulesOps md}
    (R : GenRecRun O.ops (mkFEnv env₁) env₁ (mkFEnv envC) pp.toBlockShape nestedBit pos cvTas
      block ctorsAs out) (hg : ClassGenScoped R.g) {memR : Nat → Prop}
    (h : Ix.Kernel.RecStageG O.ops envC pp cvTas ctorsAs (tgtRs out) memR) (mpC : EnvModelM V μ envC)
    (hfind : ∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
      (tgtRs out)[j]? = some r → ∀ (i : Nat) (cA : (ConstantVal md) × Nat), r.2.2.2[i]? = some cA →
        envC.find? cA.1.name = some (.ctorInfo cA.1 (Ix.Kernel.tgtMajorsOf out j).nPc cA.2))
    (bit : Nat) (ψ : LevelParam → Nat) (ρ : Nat → V) :
    ∀ c, c < (tgtRs out).length → ∀ j, j < blockRecNCt (tgtRs out) c →
    ∀ xs fs : List V,
    xs.length = (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c).length →
    SpineFit ρ (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
      ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j) (xs ++ fs) →
    ∀ q ∈ genIhdAV mpC.base2.acval envC R.g R.rd bit ψ c j,
    ∀ bs, SpineFit (consList (xs ++ fs) ρ) (q.2.1.map (·.2)) bs →
      q.1 < (tgtRs out).length ∧ xs.length = pp.toBlockShape.rulePrefixAt q.1 ∧
      SpineFit ρ ((blockRecRdsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ q.1).map
          (·.2.2))
        (xs ++ (q.2.2.1.map (interp V (consList bs (consList (xs ++ fs) ρ)))
          ++ [interp V (consList bs (consList (xs ++ fs) ρ)) q.2.2.2])) := by
  intro c hc j hj xs fs hxl hsp q hq bs hbs
  obtain ⟨t, st, pds, hK, -, -, hstl, hxlP, hRPT, -, -, hdrop, hfit⟩ :=
    genIhMot_ops R hg h mpC hfind bit ψ ρ c hc j hj xs fs hxl hsp q hq bs hbs
  refine ⟨hK, by rw [hxlP, hRPT], ?_⟩
  obtain ⟨hspP, -⟩ := spineFit_append_at hxl hsp
  have hsplit : consList (xs.drop (R.g.nP + st)) (consList (xs.take (R.g.nP + st)) ρ)
      = consList xs ρ := by rw [← consList_append, List.take_append_drop]
  have hdl : (xs.drop (R.g.nP + st)).length = R.g.pre.length - (R.g.nP + st) := by
    rw [List.length_drop, hxlP]
  have hfit' := (spineFit_liftDomsK_insert (us := xs.drop (R.g.nP + st))
    (ρ := consList (xs.take (R.g.nP + st)) ρ) (pds.map (·.2.2)) [] _).mpr (by simpa using hfit)
  simp only [consList_nil, List.length_nil, hsplit, hdl] at hfit'
  rw [← hdrop] at hfit'
  have hpre : SpineFit ρ (((blockRecRdsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ
      q.1).map (·.2.2)).take R.g.pre.length) xs := by
    have := hspP
    rw [← genPdoms_eq_ops R hg h mpC ψ hc hK, blockRulePdomsAV, hRPT, List.map_take] at this
    exact this
  have := SpineFit.append hpre hfit'
  rw [List.take_append_drop] at this
  simpa [List.map_append] using this

theorem genCallTy (hμ : μ.verifiedChecks = true)
    (R : GenRecRun (Ix.Kernel.fueledOps μ F) (mkFEnv env₁) env₁ (mkFEnv envC) pp.toBlockShape nestedBit pos cvTas
      block ctorsAs out) (hg : ClassGenScoped R.g) {memR : Nat → Prop}
    (h : Ix.Kernel.RecStageG (Ix.Kernel.fueledOps μ F) envC pp cvTas ctorsAs (tgtRs out) memR) (mpC : EnvModelM V μ envC)
    (hfind : ∀ (j : Nat) (r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)),
      (tgtRs out)[j]? = some r → ∀ (i : Nat) (cA : (ConstantVal md) × Nat), r.2.2.2[i]? = some cA →
        envC.find? cA.1.name = some (.ctorInfo cA.1 (Ix.Kernel.tgtMajorsOf out j).nPc cA.2))
    (bit : Nat) (ψ : LevelParam → Nat) (ρ : Nat → V) :
    ∀ c, c < (tgtRs out).length → ∀ j, j < blockRecNCt (tgtRs out) c →
    ∀ xs fs : List V,
    xs.length = (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c).length →
    SpineFit ρ (blockRulePdomsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ c
      ++ tgtFdomsAV pp.toBlockShape out mpC.base2.acval envC ψ c j) (xs ++ fs) →
    ∀ q ∈ genIhdAV mpC.base2.acval envC R.g R.rd bit ψ c j,
    ∀ bs, SpineFit (consList (xs ++ fs) ρ) (q.2.1.map (·.2)) bs →
      q.1 < (tgtRs out).length ∧ xs.length = pp.toBlockShape.rulePrefixAt q.1 ∧
      SpineFit ρ ((blockRecRdsAV mpC.base2.acval envC pp.toBlockShape (tgtRs out) ψ q.1).map
          (·.2.2))
        (xs ++ (q.2.2.1.map (interp V (consList bs (consList (xs ++ fs) ρ)))
          ++ [interp V (consList bs (consList (xs ++ fs) ρ)) q.2.2.2])) := by
  obtain rfl := Ix.Kernel.CheckMode.eq_verified hμ
  exact genCallTy_ops (O := runOps F) R hg h mpC hfind bit ψ ρ

end Call

end Ix.Kernel.Model
