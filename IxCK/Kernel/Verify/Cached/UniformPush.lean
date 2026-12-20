module

public import IxCK.Kernel.Verify.Cached.PushChain
public import IxCK.Kernel.Verify.Cached.UniformBlock
import all IxCK.Kernel.Verify.Cached.PushChain
import IxCK.Kernel.Verify.Inductives.CheckDeclInv
import IxCK.Kernel.Verify.Inductives.GenRecRun
import IxCK.Kernel.Verify.Inductives.RecStage
import IxCK.Kernel.Semantics.Inductives.DeclBlockJRoute

public section

/-! # Prefix preservation for the uniform block installer

The three batches check their names against the environment before the batch.
Within a batch the declaration and recursor name checks give pairwise distinctness.
The projection tables check freshness one push at a time.
-/

namespace Ix.Kernel.Cached

open Ix.Kernel Ix.Kernel.Semantics

variable {md : Mode}

private theorem pushFresh {env e : Env md} (h : PushChain env (mkFEnv e))
    (ci : ConstantInfo md) (hf : e.find? ci.name = none) :
    PushChain env (mkFEnv ⟨ci :: e.consts⟩) :=
  h.push (ci := ci) (by rwa [mkFEnv_find?])

private theorem formers_push (p : BlockShape md) (isRec : Bool) {env : Env md} :
    ∀ (cvs : List (ConstantVal md)) (i : Nat) {e : Env md},
      PushChain env (mkFEnv e) → FreshNames e (cvs.map (·.name)) →
      PushChain env (mkFEnv (consBlockInds p isRec cvs i e))
  | [], _, _, h, _ => h
  | cv :: rest, i, _, h, hf =>
    let ci := ConstantInfo.indInfo cv (blockCapsAt p i isRec)
    formers_push p isRec rest (i + 1) (pushFresh h ci (hf.2 _ List.mem_cons_self))
      (FreshNames.step (c := ci) hf)

private theorem consCtors_flatten (nP : Nat) (css : List (List (ConstantVal md × Nat)))
    (e : Env md) :
    consBlockCtors nP css e = consSumCtors nP css.flatten e := by
  induction css generalizing e with
  | nil => rfl
  | cons cs rest ih =>
    rw [consBlockCtors, ih, List.flatten_cons]
    induction cs generalizing e with
    | nil => rfl
    | cons c cs ih' => exact ih' ⟨.ctorInfo c.1 nP c.2 :: e.consts⟩

private theorem recs_push (find? : Key md → Option (ConstantInfo md)) (res : Expr md → Bool)
    (p : BlockShape md) {env : Env md} :
    ∀ (i : Nat) (rs : List (ConstantVal md × TargetMajor md × List (Expr md))) {e : Env md},
      PushChain env (mkFEnv e) → FreshNames e (rs.map (·.1.name)) →
      PushChain env (mkFEnv (consBlockRecsT find? res p i rs e))
  | _, [], _, h, _ => h
  | i, (cv, major, rhss) :: rest, _, h, hf =>
    let ci := ConstantInfo.recInfo cv (p.majorIdxAt i) (p.rulePrefixAt i)
      (tgtStoredRules find? res cv (p.majorIdxAt i) (p.rulePrefixAt i) major rhss)
    recs_push find? res p (i + 1) rest (pushFresh h ci (hf.2 _ List.mem_cons_self))
      (FreshNames.step (c := ci) hf)

private theorem tables_push {env : Env md} {p : BlockShape md} :
    ∀ {l : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level) × Level)}
      {e e' : Env md}, PushChain env (mkFEnv e) →
      checkBlockTables (m := CheckM md) p l e = .ok e' → PushChain env (mkFEnv e')
  | [], _, _, h, hr => by cases hr; exact h
  | (ms, cs, sorts, s) :: rest, e, e', h, hr => by
    unfold checkBlockTables at hr
    obtain ⟨next, ht, hr⟩ := exceptBind_ok hr
    refine tables_push ?_ hr
    split at ht
    · split at ht
      · obtain ⟨_, _, _, _, hf, rfl⟩ := checkStructProjTable_inv ht
        exact pushFresh h _ hf
      · cases ht; exact h
    · cases ht; exact h

private theorem recs_fresh {ops : CheckerOps md (CheckM md)} {env : Env md}
    {p : BlockParts md} {nested : Bool} {params : List (Expr md)}
    {tbl : List (NestCtorNf md)} {rd : ClassRead md} {Ms : List (TargetMajor md)}
    {block : List (ConstantInfo md)} {cvTas : List (ConstantVal md)}
    {out out' : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (hg : checkBlockRec ops env p nested params tbl rd Ms block cvTas = .ok out)
    (hs : checkStoredRecs (m := CheckM md) env.find? p.toBlockShape rd block out = .ok out') :
    FreshNames env (out'.map (·.1.name)) := by
  obtain ⟨R⟩ := checkBlockRec_run hg
  obtain ⟨cvTs, ctors, rs, hsplit, hlen, _, hnames, _⟩ := checkStoredRecs_inv hs
  rw [hnames]
  refine ⟨?_, fun n hn => ?_⟩
  · obtain ⟨_, _, rs', hsplit', _, hlen', _⟩ := targetRecPins_split R.pins
    obtain rfl : rs = rs' := (Prod.mk.inj (Prod.mk.inj (Option.some.inj
      (hsplit.symm.trans hsplit'))).2).2
    obtain ⟨_, htypes⟩ := classRecTysOk_run R.hcvGs
    obtain ⟨_, hrules⟩ := classRecsRulesOk_run R.hrules
    have names : out.map (·.1.name) = p.recs.map (·.cvR.name) := by
      apply List.ext_getElem (by simp only [List.length_map]; exact hlen.symm.trans hlen')
      intro i hi hi'
      have hiR : i < p.recs.length := by simpa using hi'
      obtain ⟨c, cv, hc, hcv, ⟨T⟩⟩ := htypes i p.recs[i] (List.getElem?_eq_getElem hiR)
      obtain ⟨rhs, ho, _⟩ := hrules i cv c hcv hc
      simp only [List.getElem_map]
      rw [(List.getElem?_eq_some_iff.mp ho).2, (classConstOk_freshAt T.hcv).1]
    rw [names]
    exact (targetRecPins_inv R.pins).nodup
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hn
    exact (checkBlockRec_freshAt hg o ho).1

private theorem checkBlock_push {ops : CheckerOps md (CheckM md)} {recs? : Option (BlockRecords md)}
    {env e e' : Env md} {block : List (ConstantInfo md)} {p : BlockParts md}
    (h : PushChain env (mkFEnv e)) (hr : checkBlock recs? ops e block p = .ok e') :
    PushChain env (mkFEnv e') := by
  obtain ⟨hndC, hndI, _, _, q, hpass, _, htail, _⟩ := checkBlock_inv hr
  obtain ⟨p₁, _, _, _, _, hI, hC, _⟩ := checkBlockPass_invAt hpass
  obtain ⟨hcons, ⟨s, ss, hp⟩, names, fresh⟩ := checkBlockInds_freshAt hI
  have h₁ : PushChain env (mkFEnv q.env₁) := by
    rw [hcons]
    apply formers_push _ _ _ _ h
    refine ⟨by rw [names]; exact hndI, ?_⟩
    intro n hn
    obtain ⟨cv, hcv, rfl⟩ := List.mem_map.mp hn
    exact (fresh cv hcv).1
  have h₂ : PushChain env (mkFEnv (consBlockCtors q.p.nP q.ctorsAs q.env₁)) := by
    rw [consCtors_flatten, ← consSumCtorsF_mkFEnv]
    apply consSumCtorsF_push _ h₁
    obtain ⟨hmap, hf⟩ := checkBlockCtors_freshAt hC
    refine ⟨?_, ?_⟩
    · have hlen : p.members.length = q.cvTas.length := by
        simpa using (congrArg List.length names).symm
      have hzip : ((p.complete p₁).members.zip q.cvTas).map Prod.fst = p.members := by
        rw [hp]
        exact List.map_fst_zip (Nat.le_of_eq hlen)
      have hn : q.ctorsAs.map (·.map (·.1.name)) =
          p.members.map (fun ms => ms.ctors.map (·.1.name)) := by
        have hm := congrArg (List.map (List.map Prod.fst)) hmap
        rw [← hzip]
        simpa only [List.map_map, Function.comp_def] using hm
      rw [List.map_flatten, hn]
      simpa only [BlockShape.allCtors, List.map_flatten, List.map_map, Function.comp_def] using hndC
    · intro n hn
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
      obtain ⟨xs, hxs, hx⟩ := List.mem_flatten.mp hx
      exact (hf xs hxs x hx).1
  obtain ⟨_, _, _, _, hg, hs, _, ht⟩ := checkBlockTail_invAt htail
  exact tables_push (recs_push _ _ _ 0 _ h₂ (recs_fresh hg hs)) ht

private theorem basis_push {env e e' : Env md} {cs : List (ConstantInfo md)}
    (h : PushChain env (mkFEnv e))
    (hs : cs.foldlM (m := CheckM md) installBasisDecl e = .ok e') :
    PushChain env (mkFEnv e') := by
  induction cs generalizing e with
  | nil => cases hs; exact h
  | cons ci rest ih =>
    rw [List.foldlM_cons] at hs
    obtain ⟨next, hi, hs⟩ := exceptBind_ok hs
    unfold installBasisDecl at hi
    split at hi
    · rename_i hf
      cases hi
      exact ih (pushFresh h ci (Option.isNone_iff_eq_none.mp hf)) hs
    · cases hi

theorem checkIndDeclUFC_push (mode : CheckMode) {env : Env md} {fe : FEnv md}
    (h : PushChain env fe) (block : List (ConstantInfo md)) (nP : Nat)
    (recs? : Option (BlockRecords md)) :
    Yields (checkIndDeclUFC mode fe block nP recs?) (fun fe' => PushChain env fe') := by
  intro s fe' s' hr
  rw [h.canon] at hr
  obtain ⟨_, hc, hrun⟩ := checkIndDeclUFC_run mode [] hr
  rw [hc]
  have h₀ : PushChain env (mkFEnv fe.env) := h.canon ▸ h
  obtain ⟨_, _, hh⟩ := checkDeclU_indDecl_inv hrun
  rcases hh with ⟨kind, _, hb⟩ | ⟨_, _, p, _, hu⟩
  · unfold checkBasisDecl at hb
    split at hb
    · split at hb
      · exact basis_push h₀ hb
      · cases hb
    · exact basis_push h₀ hb
  · exact checkBlock_push h₀ hu

end Ix.Kernel.Cached
