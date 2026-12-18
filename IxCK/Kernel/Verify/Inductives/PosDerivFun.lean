module

public import IxCK.Kernel.Verify.Inductives.PosDeriv
public import IxCK.Kernel.Model.JudgeRules

public section

/-!
# The positivity derivation over `Judgements`: functionality and the record

* `posD_fun`: the derivation's outputs are functions of its inputs when
  the judgement package's `whnf` is functional (`WhnfFun`), as it is at the
  kernel's run (`runJ`). The rules tier's `whnf` is not functional
  (`Tests.Ix.Kernel.RulesTierRed.not_whnfFun_rulesJ`), so nothing at the
  rules tier relies on `posD_fun`.
* The record carried in the derivation: `PosD … R` asks every walked
  frame constructor's normal form to satisfy `R` (the run's table), so a
  consumer reads a constructor's entry off the derivation it already holds
  (`posD_frame_entry`), and never compares two derivations.
* `PosD.map`: a derivation moves along maps of the three judgements it
  reads and of the record; a run-level derivation becomes a rules-level
  one with its record intact (`posD_to_rulesJ`).
-/

namespace Ix.Kernel

open Ix.Kernel
open Ix.Kernel.Semantics (Judgements)

variable {md : Mode}

/-- A judgement package whose `whnf` relates each input to at most one reduct. -/
@[expose] def WhnfFun (J : Judgements md) : Prop :=
  ∀ {env : Env md} {d : Nat} {e w w' : Expr md}, J.whnf env d e w → J.whnf env d e w' → w = w'

/-! ## Functionality, given a functional `whnf` -/

section Fun

variable {J : Judgements md} {env : Env md} {ctx : NestCtx md} {R : NestCtorNf md → Prop}

/-- The inputs of a judgment determine its outputs. -/
@[expose] def PosJ.Fun (J : Judgements md) (env : Env md) (ctx : NestCtx md)
    (R : NestCtorNf md → Prop) : PosJ md → Prop
  | .field prog dep kb e k nf => ∀ k' nf' ts',
      PosD J env ctx R (.field prog dep kb e k' nf') ts' → k = k' ∧ nf = nf'
  | .tele prog base nF j cur ks nds res => ∀ ks' nds' res' ts',
      PosD J env ctx R (.tele prog base nF j cur ks' nds' res') ts' →
        ks = ks' ∧ nds = nds' ∧ res = res'
  | _ => True

theorem posD_fun (hfun : WhnfFun J) :
    ∀ {j : PosJ md} {ts : List (PosTree md)}, PosD J env ctx R j ts → PosJ.Fun J env ctx R j := by
  intro j ts h
  induction h with
  | @const prog dep kb e w hw hocc =>
    intro k' nf' ts' h'
    cases h' with
    | const hw' _ => cases hfun hw hw'; exact ⟨rfl, rfl⟩
    | pi hw' hocc' => cases hfun hw hw'; rw [hocc] at hocc'; exact nomatch hocc'
    | hole hw' hocc' => cases hfun hw hw'; rw [hocc] at hocc'; exact nomatch hocc'
    | frameHole hw' hocc' => cases hfun hw hw'; rw [hocc] at hocc'; exact nomatch hocc'
    | contNew hw' hocc' => cases hfun hw hw'; rw [hocc] at hocc'; exact nomatch hocc'
    | contHit hw' hocc' => cases hfun hw hw'; rw [hocc] at hocc'; exact nomatch hocc'
  | @pi prog dep kb e a b bm k nb ts hw hocc ha hb ih =>
    intro k' nf' ts' h'
    cases h' with
    | const hw' hocc' => cases hfun hw hw'; rw [hocc] at hocc'; exact nomatch hocc'
    | pi hw' _ _ hb' =>
      cases hfun hw hw'
      obtain ⟨rfl, rfl⟩ := ih _ _ _ hb'
      exact ⟨rfl, rfl⟩
    | hole hw' _ hfn => cases hfun hw hw'; simp [Expr.getAppFn] at hfn
    | frameHole hw' _ hfn => cases hfun hw hw'; simp [Expr.getAppFn] at hfn
    | contNew hw' _ hfn => cases hfun hw hw'; simp [Expr.getAppFn] at hfn
    | contHit hw' _ hfn => cases hfun hw hw'; simp [Expr.getAppFn] at hfn
  | @hole prog dep kb e w i ty hw hocc hfn hlo hhi =>
    intro k' nf' ts' h'
    cases h' with
    | const hw' hocc' => cases hfun hw hw'; rw [hocc] at hocc'; exact nomatch hocc'
    | pi hw' => cases hfun hw hw'; simp [Expr.getAppFn] at hfn
    | hole hw' _ hfn' => cases hfun hw hw'; rw [hfn] at hfn'; cases hfn'; exact ⟨rfl, rfl⟩
    | frameHole hw' _ hfn' hlo' => cases hfun hw hw'; rw [hfn] at hfn'; cases hfn'; omega
    | contNew hw' _ hfn' => cases hfun hw hw'; rw [hfn] at hfn'; exact nomatch hfn'
    | contHit hw' _ hfn' => cases hfun hw hw'; rw [hfn] at hfn'; exact nomatch hfn'
  | @frameHole prog dep kb e w i ty h hw hocc hfn hlo hhi =>
    intro k' nf' ts' h'
    cases h' with
    | const hw' hocc' => cases hfun hw hw'; rw [hocc] at hocc'; exact nomatch hocc'
    | pi hw' => cases hfun hw hw'; simp [Expr.getAppFn] at hfn
    | hole hw' _ hfn' _ hhi' => cases hfun hw hw'; rw [hfn] at hfn'; cases hfn'; omega
    | frameHole hw' => cases hfun hw hw'; exact ⟨rfl, rfl⟩
    | contNew hw' _ hfn' => cases hfun hw hw'; rw [hfn] at hfn'; exact nomatch hfn'
    | contHit hw' _ hfn' => cases hfun hw hw'; rw [hfn] at hfn'; exact nomatch hfn'
  | @contNew prog dep kb e w n us L nPc nI cty grp ts hw hocc hfn =>
    intro k' nf' ts' h'
    cases h' with
    | const hw' hocc' => cases hfun hw hw'; rw [hocc] at hocc'; exact nomatch hocc'
    | pi hw' => cases hfun hw hw'; simp [Expr.getAppFn] at hfn
    | hole hw' _ hfn' => cases hfun hw hw'; rw [hfn] at hfn'; exact nomatch hfn'
    | frameHole hw' _ hfn' => cases hfun hw hw'; rw [hfn] at hfn'; exact nomatch hfn'
    | contNew hw' => cases hfun hw hw'; exact ⟨rfl, rfl⟩
    | contHit hw' => cases hfun hw hw'; exact ⟨rfl, rfl⟩
  | @contHit prog dep kb e w n us L nPc nI cty grp ts hw hocc hfn =>
    intro k' nf' ts' h'
    cases h' with
    | const hw' hocc' => cases hfun hw hw'; rw [hocc] at hocc'; exact nomatch hocc'
    | pi hw' => cases hfun hw hw'; simp [Expr.getAppFn] at hfn
    | hole hw' _ hfn' => cases hfun hw hw'; rw [hfn] at hfn'; exact nomatch hfn'
    | frameHole hw' _ hfn' => cases hfun hw hw'; rw [hfn] at hfn'; exact nomatch hfn'
    | contNew hw' => cases hfun hw hw'; exact ⟨rfl, rfl⟩
    | contHit hw' => cases hfun hw hw'; exact ⟨rfl, rfl⟩
  | frame => trivial
  | ctorsNil => trivial
  | ctorsCons => trivial
  | teleNil =>
    intro ks' nds' res' ts' h'
    cases h'
    exact ⟨rfl, rfl, rfl⟩
  | @teleCons prog base nF j a b bm k nd ks nds res ts ts' ha hb iha ihb =>
    intro ks' nds' res' ts'' h'
    cases h' with
    | teleCons ha' hb' =>
      obtain ⟨rfl, rfl⟩ := iha _ _ _ ha'
      obtain ⟨rfl, rfl, rfl⟩ := ihb _ _ _ _ hb'
      exact ⟨rfl, rfl, rfl⟩
  | seed => trivial

end Fun

/-! ## Moving a derivation between judgement packages -/

/-- A derivation moves along maps of `whnf`, `infer`, `sort` and of the record. -/
theorem PosD.map {J₁ J₂ : Judgements md} {env : Env md} {ctx : NestCtx md}
    {R₁ R₂ : NestCtorNf md → Prop}
    (hw : ∀ {d e w}, J₁.whnf env d e w → J₂.whnf env d e w)
    (hi : ∀ {d e t}, J₁.infer env d e t → J₂.infer env d e t)
    (hs : ∀ {d t u}, J₁.sort env d t u → J₂.sort env d t u)
    (hR : ∀ x, R₁ x → R₂ x) :
    ∀ {j : PosJ md} {ts : List (PosTree md)}, PosD J₁ env ctx R₁ j ts → PosD J₂ env ctx R₂ j ts := by
  intro j ts h
  induction h with
  | const hw' hocc => exact .const (hw hw') hocc
  | pi hw' hocc ha _ ih => exact .pi (hw hw') hocc ha ih
  | hole hw' hocc hfn hlo hhi hlen hfree => exact .hole (hw hw') hocc hfn hlo hhi hlen hfree
  | frameHole hw' hocc hfn hlo hhi hk hfree har =>
    exact .frameHole (hw hw') hocc hfn hlo hhi hk hfree har
  | contNew hw' hocc hfn hnm hC hlen hquot hidx hds hdsw hnI hhead hsc _ ih =>
    exact .contNew (hw hw') hocc hfn hnm hC hlen hquot hidx hds hdsw hnI hhead hsc ih
  | contHit hw' hocc hfn hnm hC hlen hquot hidx hds hdsw hnI hmem _ ih =>
    exact .contHit (hw hw') hocc hfn hnm hC hlen hquot hidx hds hdsw hnI hmem ih
  | frame hne hhd hhdC hnd hinst hblk hgrp hctors hkty _ ih =>
    exact .frame hne hhd hhdC hnd hinst hblk hgrp hctors
      (let ⟨ty, h⟩ := hkty; ⟨ty, hi h⟩) ih
  | ctorsNil => exact .ctorsNil
  | ctorsCons hnd hcrest hty hsort _ hu4 hres hidx _ hrec iht ihr =>
    exact .ctorsCons hnd hcrest (hi hty) (hs hsort) iht hu4 hres hidx ihr (hR _ hrec)
  | teleNil => exact .teleNil
  | teleCons _ _ iha ihb => exact .teleCons iha ihb
  | seed hnm hquot hC hds hdsw hleaf hmem _ ih => exact .seed hnm hquot hC hds hdsw hleaf hmem ih

/-! ## The record, read off the derivation -/

section Rec

variable {J : Judgements md} {env : Env md} {ctx : NestCtx md} {R : NestCtorNf md → Prop}

/-- **A walked constructor's entry**: every constructor of a derived
constructor list has, at its instantiated crest, a derived telescope whose
normal form is recorded. -/
theorem posD_ctors_entry {prog : List (NestHole md)} {hi : Nat} {us : List Level}
    {ds : List (Expr md)} {names : List (Key md)} {holes : List (Expr md)} :
    ∀ {cs : List (ConstantVal md × Nat)} {ts : List (PosTree md)},
      PosD J env ctx R (.ctors prog hi us ds names holes cs) ts →
      ∀ x ∈ cs, ∀ crest,
        nestCrest names us ds holes (x.1.type.instantiateLevelParams x.1.levelParams us)
          = some crest →
        ∃ ks nds cur ts', PosD J env ctx R (.tele prog hi x.2 0 crest ks nds cur) ts' ∧
          R (nestCtorNf ctx prog hi us ds x.1 nds cur) := by
  intro cs ts h
  generalize hj : (PosJ.ctors prog hi us ds names holes cs) = j at h
  induction h generalizing cs with
  | ctorsNil =>
    cases hj
    intro x hx; exact nomatch hx
  | @ctorsCons _ _ _ _ _ _ cv nF cs' crest₀ _ _ ks nds cur _ _ _ hcrest _ _ htele _ _ _ _ hrec _ ihr =>
    cases hj
    intro x hx crest hcr
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hcrest] at hcr
      cases hcr
      exact ⟨ks, nds, cur, _, htele, hrec⟩
    · exact ihr rfl x hx crest hcr
  | _ => cases hj

/-- **A derived frame's constructor entry** (the consumer's reading of the
recorded constructor normal forms): at the frame's constructor listing, a
constructor's telescope is derived, and its normal form recorded, by the
frame's own derivation. -/
theorem posD_frame_entry {prog : List (NestHole md)} {us : List Level} {ds : List (Expr md)}
    {grp : List (Key md × Expr md)} {ts : List (PosTree md)}
    (h : PosD J env ctx R (.frame prog us ds grp) ts)
    {ctors : List (ConstantVal md × Nat)} (hc : groupCtors ctx ds.length (grp.map (·.1)) = some ctors)
    {x : ConstantVal md × Nat} (hx : x ∈ ctors) {crest : Expr md}
    (hcr : nestCrest (grp.map (·.1)) us ds (grpHoles (ctx.hiAt prog.length) grp)
      (x.1.type.instantiateLevelParams x.1.levelParams us) = some crest) :
    ∃ ks nds cur ts',
      PosD J env ctx R (.tele ((grpNews us ds (ctx.hiAt prog.length) grp).reverse ++ prog)
        (ctx.hiAt prog.length + grp.length) x.2 0 crest ks nds cur) ts' ∧
      R (nestCtorNf ctx ((grpNews us ds (ctx.hiAt prog.length) grp).reverse ++ prog)
        (ctx.hiAt prog.length + grp.length) us ds x.1 nds cur) := by
  cases h with
  | frame _ _ _ _ _ _ _ hctors _ hwalk =>
    rw [hc] at hctors
    cases hctors
    exact posD_ctors_entry hwalk x hx crest hcr

end Rec

/-- A derivation at the rules tier whose record is the run's table, from a
derivation at any package that maps into the rules tier. -/
theorem posD_to_rulesJ {J : Judgements md} {env : Env md} {ctx : NestCtx md}
    {tbl : List (NestCtorNf md)}
    (hw : ∀ {d e w}, J.whnf env d e w → Rules.Red env d e w)
    (hi : ∀ {d e t}, J.infer env d e t → Rules.Infer env .full d e t)
    (hs : ∀ {d t u}, J.sort env d t u → (Model.rulesJ (md := md)).sort env d t u)
    {j : PosJ md} {ts : List (PosTree md)} (h : PosD J env ctx (· ∈ tbl) j ts) :
    PosD (Model.rulesJ (md := md)) env ctx (· ∈ tbl) j ts :=
  PosD.map hw hi hs (fun _ hx => hx) h

end Ix.Kernel
