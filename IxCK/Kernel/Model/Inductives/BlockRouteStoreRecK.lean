module

public import IxCK.Kernel.Model.NoRecBlock
public import IxCK.Kernel.Semantics.Inductives.DeclBlockJStored
public import IxCK.Kernel.Semantics.Inductives.DeclBlockJCtorStored
public import IxCK.Kernel.Verify.Inductives.SumRec
public import IxCK.Kernel.Verify.Inductives.SumWF
public import IxCK.Kernel.Verify.Inductives.BlockWF
public import IxCK.Kernel.Verify.Inductives.StructWF
public import IxCK.Kernel.Verify.EnvPreds

@[expose] public section

/-!
# The uniform route's recursors and the K bit

The recursors the uniform inductive route stores (`BlockRouteJ`) are the checked family consed
at their majors (`consBlockRecsT`, rules `tgtStoredRules`). This file reads off them:

* a rule's K bit, when set, is the store's verdict `recRuleKOf` at the route's end
  (`blockRoute_recK_exact`): the bit is stamped at the constructors' environment, and the
  recursor and table stages after it store no constructor and no inductive; a rule at an
  auxiliary (outside) major carries no K bit;
* a rule with the K bit is its recursor's only rule (`blockRoute_recK_new`), when every stored
  inductive with the K capability lists at most one constructor (`KCapCtors`). At a member
  major the K family is the member itself, whose capability record (`blockCapsAt`) grants K at a
  one-constructor member only. At an auxiliary (outside) major the rules are the container's
  constructors, read off the container's stored record (`targetCtorsOf`), and the K family is the
  container: its record bounds the rule count. The route keeps `KCapCtors`
  (`blockRoute_kCapCtors`).
-/

namespace Ix.Kernel.Model

open Ix.Kernel.Semantics
open Ix.Kernel (Env Key Expr Level ConstantInfo ConstantVal RecRule IndCaps BlockShape
  MemberShape TargetMajor CheckerOps CheckM FEnv ClassGen ClassRead NestCtx BlockParts
  consBlockCtors consBlockInds consBlockRecsT tgtStoredRules sumRules recRuleKOf blockCapsAt
  nestContainer nestCtorEntry targetCtorsOf mkFEnv exceptBind_ok)

variable {md : Ix.Kernel.Mode}

/-- **Every stored inductive with the K capability lists at most one constructor.** -/
def KCapCtors (env : Env md) : Prop :=
  ∀ I cv caps, env.find? I = some (.indInfo cv caps) → caps.ruleK = true →
    (caps : IndCaps md).ctors.length ≤ 1

/-! ## The K verdict under an extension storing no constructor and no inductive -/

/-- The K verdict is kept by an extension whose new entries are neither inductives nor
constructors. -/
theorem recRuleKOf_eq_of_newEntries {f g : Key md → Option (ConstantInfo md)}
    (hext : ∀ {k : Key md} {x : ConstantInfo md}, f k = some x → g k = some x)
    (hnew : ∀ k x, g k = some x → f k = some x ∨
      ((∀ cv caps, x ≠ .indInfo cv caps) ∧ ∀ cv a b, x ≠ .ctorInfo cv a b))
    (c : Key md) : recRuleKOf f c = recRuleKOf g c := by
  unfold Ix.Kernel.recRuleKOf
  cases hfc : f c with
  | some x =>
    rw [hext hfc]
    cases x with
    | ctorInfo cvj a b =>
      dsimp only
      split
      · next T us _ =>
        cases hfT : f T with
        | some y => rw [hext hfT]
        | none =>
          cases hgT : g T with
          | none => rfl
          | some y =>
            rcases hnew T y hgT with h | ⟨hi, -⟩
            · rw [hfT] at h; exact nomatch h
            · cases y with
              | indInfo cv caps => exact absurd rfl (hi cv caps)
              | _ => rfl
      · rfl
    | _ => rfl
  | none =>
    cases hgc : g c with
    | none => rfl
    | some y =>
      rcases hnew c y hgc with h | ⟨-, hc⟩
      · rw [hfc] at h; exact nomatch h
      · cases y with
        | ctorInfo cv a b => exact absurd rfl (hc cv a b)
        | _ => rfl

/-! ## The stages after the constructors -/

/-- A lookup through the recursors' conses is the base's or one of the consed recursors. -/
theorem consBlockRecsT_find?_inv {f : Key md → Option (ConstantInfo md)} {res : Expr md → Bool}
    {q : BlockShape md} {n : Key md} {x : ConstantInfo md} :
    ∀ {m : Nat} {out : List (ConstantVal md × TargetMajor md × List (Expr md))} {X : Env md},
      (consBlockRecsT f res q m out X).find? n = some x →
      X.find? n = some x ∨ ∃ j t, out[j]? = some t ∧
        x = .recInfo t.1 (q.majorIdxAt (m + j)) (q.rulePrefixAt (m + j))
          (tgtStoredRules f res t.1 (q.majorIdxAt (m + j)) (q.rulePrefixAt (m + j)) t.2.1 t.2.2)
  | _, [], _, h => .inl h
  | m, (cv, M, rhss) :: rest, X, h => by
    simp only [Ix.Kernel.consBlockRecsT] at h
    rcases consBlockRecsT_find?_inv h with h' | ⟨j, t, hj, rfl⟩
    · rw [Ix.Kernel.Env.find?_cons] at h'
      split at h'
      · obtain rfl := Option.some.inj h'
        exact .inr ⟨0, (cv, M, rhss), rfl, by simp⟩
      · exact .inl h'
    · refine .inr ⟨j + 1, t, by simpa using hj, ?_⟩
      rw [show m + (j + 1) = m + 1 + j by omega]

/-- The tables' stage keeps every lookup. -/
private theorem checkBlockTables_find_keep {q : BlockShape md} :
    ∀ {l : List (MemberShape md × List (ConstantVal md × Nat) × List (List Level) × Level)}
      {X X₂ : Env md}, Ix.Kernel.checkBlockTables (m := CheckM md) q l X = .ok X₂ →
      ∀ {k : Key md} {x : ConstantInfo md}, X.find? k = some x → X₂.find? k = some x
  | [], X, X₂, h => by
    simp only [Ix.Kernel.checkBlockTables, pure, Except.pure, Except.ok.injEq] at h
    exact fun hk => h ▸ hk
  | (ms, ctorsA, sortss, s) :: rest, X, X₂, h => by
    unfold Ix.Kernel.checkBlockTables at h
    obtain ⟨X', hX', h⟩ := exceptBind_ok h
    intro hk
    refine checkBlockTables_find_keep h ?_
    split at hX'
    · split at hX'
      · obtain ⟨bodies, -, -, -, hfresh, rfl⟩ := Ix.Kernel.checkStructProjTable_inv hX'
        exact Ix.Kernel.Env.find?_cons_of_fresh hfresh hk
      · obtain rfl := Except.ok.inj hX'; exact hk
    · obtain rfl := Except.ok.inj hX'; exact hk

/-! ## The stored rules -/

theorem blockSumRules_length_le {find? : Key md → Option (ConstantInfo md)} {recName : Key md}
    {nP mI rP : Nat} {recTy : Expr md} :
    ∀ {ctorsA : List (ConstantVal md × Nat)} {rhss : List (Expr md)},
      (sumRules find? recName nP mI rP recTy ctorsA rhss).length ≤ ctorsA.length
  | [], _ => by simp [Ix.Kernel.sumRules]
  | _ :: _, [] => by simp [Ix.Kernel.sumRules]
  | _ :: cs, _ :: rhss => by
    simp only [Ix.Kernel.sumRules, List.length_cons]
    have := blockSumRules_length_le (find? := find?) (recName := recName) (nP := nP) (mI := mI)
      (rP := rP) (recTy := recTy) (ctorsA := cs) (rhss := rhss)
    omega

/-- A stored rule at a major: its K bit, when set, is the verdict at the stamping lookup, and
its constructor is one the major lists. -/
theorem tgtStoredRules_mem {f : Key md → Option (ConstantInfo md)} {res : Expr md → Bool}
    {cv : ConstantVal md} {mI rP : Nat} {M : TargetMajor md} {rhss : List (Expr md)}
    {r : RecRule md} (hr : r ∈ tgtStoredRules f res cv mI rP M rhss) :
    (r.k = true → r.k = recRuleKOf f r.ctor) ∧ ∃ c ∈ M.ctors, r.ctor = c.1.name := by
  have key : ∀ r' ∈ sumRules f cv.name M.nPc mI rP cv.type M.ctors rhss,
      r'.k = recRuleKOf f r'.ctor ∧ ∃ c ∈ M.ctors, r'.ctor = c.1.name := by
    intro r' hr'
    obtain ⟨j, cA, rhs, hj, -, rfl⟩ := Ix.Kernel.sumRules_getElem? hr'
    exact ⟨rfl, cA, List.mem_of_getElem? hj, rfl⟩
  unfold Ix.Kernel.tgtStoredRules at hr
  split at hr
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    exact ⟨fun h => absurd h Bool.false_ne_true, (key r' hr').2⟩
  · exact ⟨fun _ => (key r hr).1, (key r hr).2⟩

theorem tgtStoredRules_length_le {f : Key md → Option (ConstantInfo md)} {res : Expr md → Bool}
    {cv : ConstantVal md} {mI rP : Nat} {M : TargetMajor md} {rhss : List (Expr md)} :
    (tgtStoredRules f res cv mI rP M rhss).length ≤ M.ctors.length := by
  unfold Ix.Kernel.tgtStoredRules
  split
  · rw [List.length_map]; exact blockSumRules_length_le
  · exact blockSumRules_length_le

/-! ## The majors -/

section Majors

variable {ops : CheckerOps md (CheckM md)}

theorem genRec_majorCtors_of {o₁ o₂ : CheckerOps md (CheckM md)} {w : Ix.Kernel.StructWalkers md}
    {feT feR : FEnv md} {g : ClassGen md} {recOf : Nat → Option (Key md)}
    {pw : Ix.Kernel.PropWhen} {cvs : List (ConstantVal md)} {cs : List Nat}
    {out : List (ConstantVal md × TargetMajor md × List (Expr md))} {env : Env md}
    {p : BlockShape md} {formerTys : List (Expr md)} {tbl : List (Ix.Kernel.NestCtorNf md)}
    {Ms : List (TargetMajor md)}
    (hR : Ix.Kernel.classRecsRulesOk o₁ w feT feR g recOf pw cvs cs = .ok out)
    (hN : Ix.Kernel.classesNfs o₂ env p formerTys tbl Ms = .ok g.cls) :
    ∀ o ∈ out, o.2.1.ctors = [] ∨ ∃ M ∈ Ms, o.2.1.ctors = M.ctors := by
  intro o ho
  obtain ⟨i, hi⟩ := classRecsRulesOk_majors hR o ho
  rw [hi, List.getD_eq_getElem?_getD]
  cases hgi : g.cls[i]? with
  | none => exact .inl rfl
  | some M' =>
    obtain ⟨M, hM, heq⟩ := classesNfs_ctors hN M' (List.mem_of_getElem? hgi)
    exact .inr ⟨M, hM, by rw [Option.getD_some]; exact heq⟩

/-- **The generated recursor stage, at its majors**: a generated recursor's major lists no
constructor or exactly one class's constructors. -/
theorem genRecCheck_majorCtors {fe : FEnv md} {p : BlockShape md} {nestedBit : Bool}
    {params : List (Expr md)} {tbl : List (Ix.Kernel.NestCtorNf md)} {rd : ClassRead md}
    {Ms : List (TargetMajor md)} {cvTas : List (ConstantVal md)} {block : List (ConstantInfo md)}
    {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (h : Ix.Kernel.genRecCheck (Ix.Kernel.ShadowOps.ofOps ops) fe p nestedBit params tbl rd Ms
      cvTas block = .ok out) :
    ∀ o ∈ out, o.2.1.ctors = [] ∨ ∃ M ∈ Ms, o.2.1.ctors = M.ctors := by
  unfold Ix.Kernel.genRecCheck at h
  simp only [Ix.Kernel.ShadowOps.ofOps] at h
  repeat' (first
    | (exfalso; exact Ix.Kernel.structThrow_ne_ok h)
    | (exfalso; exact Ix.Kernel.structThrow_ne_ok (by simpa [bind, Except.bind] using h))
    | (obtain ⟨_, _, h⟩ := exceptBind_ok h)
    | (split at h)
    | (simp only at h))
  obtain rfl := Except.ok.inj h
  apply genRec_majorCtors_of <;> assumption

theorem checkBlockRec_majorCtors {env : Env md} {p : BlockParts md} {nested : Bool}
    {params : List (Expr md)} {tbl : List (Ix.Kernel.NestCtorNf md)} {rd : ClassRead md}
    {Ms : List (TargetMajor md)} {block : List (ConstantInfo md)} {cvTas : List (ConstantVal md)}
    {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (h : Ix.Kernel.checkBlockRec ops env p nested params tbl rd Ms block cvTas = .ok out) :
    ∀ o ∈ out, o.2.1.ctors = [] ∨ ∃ M ∈ Ms, o.2.1.ctors = M.ctors := by
  unfold Ix.Kernel.checkBlockRec at h
  obtain ⟨out₀, hg, h⟩ := exceptBind_ok h
  obtain ⟨_, -, h⟩ := exceptBind_ok h
  obtain rfl := Except.ok.inj h
  exact genRecCheck_majorCtors hg

/-! ## A member constructor's family -/

theorem checkDeclCtor_head {env₀ env : Env md} {T : Key md}
    {lps : List Ix.Kernel.LevelParam} {nP nIdx : Nat} {resSort : Level} {isProp large : Bool}
    {cvC cvTa cvCa : ConstantVal md} {nF : Nat} {sorts : List Level}
    (h : Ix.Kernel.checkDeclCtor ops env₀ env T lps nP nIdx resSort isProp large cvC nF cvTa
      = .ok (cvCa, sorts)) :
    ∃ us, cvCa.type.piResult.getAppFn = .const T us := by
  unfold Ix.Kernel.checkDeclCtor at h
  obtain ⟨cvCa', -, h⟩ := exceptBind_ok h
  obtain ⟨q, hq, h⟩ := exceptBind_ok h
  obtain ⟨cbs, cbody⟩ := q
  have hq' := Ix.Kernel.unwrapOr_ok hq
  try simp only at h
  by_cases hc : Ix.Kernel.structCtorResidOk T lps nP nF nIdx cbody = true
  case neg => rw [if_neg hc] at h; exact nomatch h
  rw [if_pos hc] at h
  obtain ⟨cq, -, h⟩ := exceptBind_ok h
  obtain ⟨fvsP, crest⟩ := cq
  obtain ⟨tq, -, h⟩ := exceptBind_ok h
  obtain ⟨tfvs, trest⟩ := tq
  try simp only at h
  obtain ⟨u, -, h⟩ := exceptBind_ok h
  obtain ⟨xq, -, h⟩ := exceptBind_ok h
  obtain ⟨xFvs, xrest⟩ := xq
  try simp only at h
  by_cases h2 : (xrest.getAppFn == Expr.const T (lps.map .param) &&
      xrest.getAppArgs.take nP == fvsP && xrest.getAppArgs.length == nP + nIdx) = true
  case neg => rw [if_neg h2] at h; exact nomatch h
  rw [if_pos h2] at h
  by_cases h3 : (xFvs.all fun x => Expr.constsResolve env₀ x.fvarTypeD) = true
  case neg => rw [if_neg h3] at h; exact nomatch h
  rw [if_pos h3] at h
  by_cases h4 : ((xrest.getAppArgs.drop nP).all fun e => Expr.constsResolve env₀ e) = true
  case neg => rw [if_neg h4] at h; exact nomatch h
  rw [if_pos h4] at h
  obtain ⟨sorts', -, h⟩ := exceptBind_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  simp only [Ix.Kernel.structCtorResidOk, Bool.and_eq_true, beq_iff_eq] at hc
  refine ⟨lps.map .param, ?_⟩
  rw [piResult_of_stripPis _ hq', piResult_of_getAppFn_const hc.1.1, hc.1.1]

theorem checkDeclCtors_head {env₀ env : Env md} {T : Key md}
    {lps : List Ix.Kernel.LevelParam} {nP nIdx : Nat} {resSort : Level} {isProp large : Bool}
    {cvTa : ConstantVal md} :
    ∀ {cs ctorsA : List (ConstantVal md × Nat)} {sortss : List (List Level)},
      Ix.Kernel.checkDeclCtors ops env₀ env T lps nP nIdx resSort isProp large cvTa cs
        = .ok (ctorsA, sortss) →
      ∀ cA ∈ ctorsA, ∃ us, cA.1.type.piResult.getAppFn = .const T us
  | [], ctorsA, sortss, h => by
    simp only [Ix.Kernel.checkDeclCtors, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact fun _ hc => nomatch hc
  | c :: cs, ctorsA, sortss, h => by
    unfold Ix.Kernel.checkDeclCtors at h
    obtain ⟨⟨cvCa, sorts⟩, hc, h⟩ := exceptBind_ok h
    try simp only at h
    obtain ⟨⟨rest, srest⟩, hrest, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact checkDeclCtor_head hc
    · exact checkDeclCtors_head hrest x hx

/-- **The constructors' stage, at the families**: member `i`'s stored constructors end in the
member. -/
theorem checkBlockCtors_head {env₀ env : Env md} {q : BlockShape md} :
    ∀ {l : List (MemberShape md × ConstantVal md)} {ctorsAs : List (List (ConstantVal md × Nat))}
      {sortsss : List (List (List Level))},
      Ix.Kernel.checkBlockCtors ops env₀ env q l = .ok (ctorsAs, sortsss) →
      ∀ (i : Nat) (A : List (ConstantVal md × Nat)), ctorsAs[i]? = some A →
        ∃ mc, l[i]? = some mc ∧ ∀ cA ∈ A, ∃ us, cA.1.type.piResult.getAppFn = .const mc.1.cvT.name us
  | [], ctorsAs, sortsss, h => by
    simp only [Ix.Kernel.checkBlockCtors, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro i A hA; simp at hA
  | (ms, cvTa) :: rest, ctorsAs, sortsss, h => by
    unfold Ix.Kernel.checkBlockCtors at h
    obtain ⟨⟨ctorsA, sortss⟩, hc, h⟩ := exceptBind_ok h
    try simp only at h
    obtain ⟨⟨restC, restS⟩, hrest, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro i A hA
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hA
      subst hA
      exact ⟨(ms, cvTa), rfl, checkDeclCtors_head hc⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hA ⊢
      exact checkBlockCtors_head hrest i A hA

theorem blockCtorsRunJ_head {J : Judgements md} {env₀ env : Env md} {q : BlockShape md}
    {l : List (MemberShape md × ConstantVal md)} {ctorsAs : List (List (ConstantVal md × Nat))}
    {sortsss : List (List (List Level))}
    (h : BlockCtorsRunJ J env₀ env q l ctorsAs sortsss) :
    ∀ (i : Nat) (A : List (ConstantVal md × Nat)), ctorsAs[i]? = some A →
      ∃ mc, l[i]? = some mc ∧ ∀ cA ∈ A, ∃ us, cA.1.type.piResult.getAppFn = .const mc.1.cvT.name us := by
  obtain ⟨hlen, -, hall⟩ := h
  intro i A hA
  have hil : i < l.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hA).1
  obtain ⟨A', sortss, hA', -, hcs⟩ := hall i l[i] (List.getElem?_eq_getElem hil)
  obtain rfl : A = A' := Option.some.inj (hA.symm.trans hA')
  refine ⟨l[i], List.getElem?_eq_getElem hil, fun cA hcA => ?_⟩
  obtain ⟨hlenC, -, hallc⟩ := hcs
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hcA
  have hjl : j < l[i].1.ctors.length := by
    rw [← hlenC]; exact (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨-, sorts, -, hrun⟩ := hallc j l[i].1.ctors[j] cA (List.getElem?_eq_getElem hjl) hj
  obtain ⟨-, ⟨cbs, cbody, hstrip, hres⟩, -⟩ := hrun
  simp only [Ix.Kernel.structCtorResidOk, Bool.and_eq_true, beq_iff_eq] at hres
  exact ⟨q.lps.map .param, by
    rw [piResult_of_stripPis _ hstrip, piResult_of_getAppFn_const hres.1.1, hres.1.1]⟩

end Majors

/-! ## Capability records -/

theorem blockCapsAt_ruleK {p : BlockShape md} {mi : Nat} {isRec : Bool}
    (h : (blockCapsAt p mi isRec).ruleK = true) :
    p.k = 1 ∧ ∃ c, (p.members.getD mi default).ctors = [c] ∧
      (blockCapsAt p mi isRec).ctors = [c.1.name] := by
  unfold Ix.Kernel.blockCapsAt at h ⊢
  split at h
  · next _ _ c hc =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1, c, hc, rfl⟩
  · simp at h

/-- A container's constructor list is at most its record's. -/
theorem nestContainer_length {ctx : NestCtx md} {C : Key md} {nP : Nat}
    {L : List (ConstantVal md × Nat)} (h : nestContainer ctx C = some (nP, L))
    {cv : ConstantVal md} {caps : IndCaps md} (hC : ctx.find? C = some (.indInfo cv caps)) :
    L.length ≤ caps.ctors.length := by
  unfold Ix.Kernel.nestContainer at h
  rw [hC] at h
  dsimp only at h
  have hle := List.length_filterMap_le (fun n => (ctx.find? n).bind (nestCtorEntry C)) caps.ctors
  revert h hle
  generalize List.filterMap _ caps.ctors = cs
  intro h hle
  cases cs with
  | nil =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp
  | cons y rest =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simpa using hle

theorem blockList_eq_singleton {l : List α} {r : α} (hl : l.length ≤ 1) (hr : r ∈ l) :
    l = [r] := by
  match l, hl, hr with
  | [a], _, hr => rw [List.mem_singleton.mp hr]
  | _ :: _ :: _, hl, _ => simp at hl

/-! ## The route -/

/-- **The uniform route past its constructors' environment `envC`**: `envC` keeps `KCapCtors`
and its lookups; the entries the route stores after it are neither inductives nor
constructors; every recursor it stores fresh carries the rules `tgtStoredRules` stamped at
`envC`, at a major whose constructor list has at most one entry once one of them gets the K
verdict, when the base keeps `KCapCtors`. -/
theorem blockRoute_newRec {J : Judgements md} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} (hB : BlockRouteJ J env block nP env₂) :
    ∃ envC : Env md,
      (KCapCtors env → KCapCtors envC) ∧
      (∀ {k : Key md} {x : ConstantInfo md}, envC.find? k = some x → env₂.find? k = some x) ∧
      (∀ k x, env₂.find? k = some x → envC.find? k = some x ∨
        ((∀ cv caps, x ≠ .indInfo cv caps) ∧ ∀ cv a b, x ≠ .ctorInfo cv a b)) ∧
      ∀ n cv mI rP rules, env₂.find? n = some (.recInfo cv mI rP rules) → env.find? n = none →
        ∃ (res : Expr md → Bool) (M : TargetMajor md) (rhss : List (Expr md)),
          rules = tgtStoredRules envC.find? res cv mI rP M rhss ∧
          (KCapCtors env → ∀ c ∈ M.ctors, recRuleKOf envC.find? c.1.name = true →
            M.ctors.length ≤ 1) := by
  obtain ⟨p₀, -, hnd, -, ops, -, eqLvl, heqLvl, -, -, isRec, env₁, cvTas, p₁, p, ctorsAs, sortsss,
    ctx, holes, rd, Ms, kinds, nfs, pos, st, isorts, out, out', hInd, hp, hCtors, -, hcls, -, -,
    -, -, hRec, hSt, -, hTbl, -⟩ := hB
  subst hp
  simp only [BlockParts.complete_toBlockShape] at hCtors hcls hRec hSt hTbl
  obtain ⟨henv₁, ⟨s0, ss, hp₁⟩, hnT, hfT⟩ := blockIndsRunJ_freshAt hInd
  have hmem₁ : p₁.members = p₀.members := by rw [hp₁]; rfl
  have hlenCv : cvTas.length = p₁.members.length := by
    have := congrArg List.length hnT
    simp only [List.length_map] at this
    rw [this, hmem₁]
  obtain ⟨hnames₀, hfC₀⟩ := blockCtorsRunJ_freshAt hCtors
  have hfr : ∀ A ∈ ctorsAs, ∀ cA ∈ A, env₁.find? cA.1.name = none :=
    fun A hA cA hcA => (hfC₀ A hA cA hcA).1
  have hnames : ctorsAs.map (·.map (fun cA => (cA.1.name, cA.2)))
      = p₁.members.map (fun ms => ms.ctors.map (fun c => (c.1.name, c.2))) := by
    have hz : (p₁.members.zip cvTas).map Prod.fst = p₁.members :=
      List.map_fst_zip (Nat.le_of_eq hlenCv.symm)
    calc _ = ((p₁.members.zip cvTas).map Prod.fst).map
            (fun ms => ms.ctors.map (fun c => (c.1.name, c.2))) := by
          rw [hnames₀, List.map_map]; rfl
      _ = _ := by rw [hz]
  have hndAll : ((ctorsAs.map (·.map (·.1.name))).flatten).Nodup := by
    have hmap : ctorsAs.map (·.map (·.1.name))
        = p₁.members.map (fun ms => ms.ctors.map (·.1.name)) := by
      have := congrArg (List.map (List.map Prod.fst)) hnames
      simpa [List.map_map, Function.comp_def] using this
    have hall : p₁.allCtors = p₀.allCtors := by
      rw [hp₁]; rfl
    rw [hmap]
    have : p₁.allCtors.map (·.1.name)
        = (p₁.members.map (fun ms => ms.ctors.map (·.1.name))).flatten := by
      rw [Ix.Kernel.BlockShape.allCtors, List.map_flatten, List.map_map]
      rfl
    rw [← this, hall]
    exact hnd
  -- a member constructor's count
  have hlenA : ∀ (t : Nat) (A : List (ConstantVal md × Nat)) (ms : MemberShape md),
      ctorsAs[t]? = some A → p₁.members[t]? = some ms → A.length = ms.ctors.length := by
    intro t A ms hA hms
    have := congrArg (·[t]?) hnames
    simp only [List.getElem?_map, hA, hms, Option.map_some, Option.some.injEq] at this
    have := congrArg List.length this
    simpa using this
  -- the formers' lookups
  have hind : ∀ T cvT caps, (consBlockCtors p₁.nP ctorsAs env₁).find? T
      = some (.indInfo cvT caps) →
      (∃ j cv, cvTas[j]? = some cv ∧ cv.name = T ∧ caps = blockCapsAt p₁ j isRec) ∨
      env.find? T = some (.indInfo cvT caps) := by
    intro T cvT caps hf
    have h1 := consBlockCtors_find?_indInfo hf
    rw [henv₁] at h1
    rcases Ix.Kernel.find?_consBlockInds_indInfo h1 with ⟨j, hj, hname, hcaps⟩ | h0
    · exact .inl ⟨j, cvT, hj, hname, by rw [hcaps, Nat.zero_add]⟩
    · exact .inr h0
  -- the base's entries below the constructors are no recursors
  have hnoRec : ∀ k cv mI rP rules, (consBlockCtors p₁.nP ctorsAs env₁).find? k
      = some (.recInfo cv mI rP rules) → env.find? k = some (.recInfo cv mI rP rules) := by
    obtain ⟨AI, hAI, hAIm⟩ := consBlockInds_added p₁ isRec cvTas 0
    obtain ⟨AC, hAC, hACm⟩ := consBlockCtors_added p₁.nP ctorsAs
    have hE : consBlockCtors p₁.nP ctorsAs env₁ = ⟨(AC ++ AI) ++ env.consts⟩ := by
      rw [henv₁, hAC, hAI, List.append_assoc]
    have hQ : StoresNew env ⟨(AC ++ AI) ++ env.consts⟩
        (fun x => ∀ cv mI rP rules, x ≠ .recInfo cv mI rP rules) := by
      refine newSat_append fun c hc => ?_
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨_, -, _, -, rfl⟩ := hACm c hc; exact fun _ _ _ _ h => nomatch h
      · obtain ⟨_, -, _, rfl⟩ := hAIm c hc; exact fun _ _ _ _ h => nomatch h
    intro k cv mI rP rules hf
    rw [hE] at hf
    rcases hQ k _ hf with h0 | h0
    · exact h0
    · exact absurd rfl (h0 cv mI rP rules)
  generalize hC : consBlockCtors p₁.nP ctorsAs env₁ = envC at hRec hSt hTbl hind hnoRec
  -- the recursors are fresh at `envC`
  have hfR := checkBlockRec_freshAt hRec
  obtain ⟨_, _, _, -, hlr, hlen', hnamesR, hall⟩ := hSt.inv
  have hfR' : ∀ o ∈ out', envC.find? o.1.name = none ∧ o.1.name.isProjFnShape = false := by
    intro o' ho'
    have hmem : o'.1.name ∈ out.map (·.1.name) := by
      rw [← hnamesR]; exact List.mem_map.mpr ⟨o', ho', rfl⟩
    obtain ⟨o, ho, hno⟩ := List.mem_map.mp hmem
    rw [← hno]
    exact hfR o ho
  have hX := EnvExt.consBlockRecsT_base (find? := envC.find?) (res := (·.constsResolve envC))
    (q := p₁) (m := 0) (out := out') (Ix.Kernel.EnvExt.refl envC) hfR'
  have hnew₂ := checkBlockTables_newSat (Q := fun x => ∃ t, x = .projInfo t)
    (fun t => ⟨t, rfl⟩) hTbl
  refine ⟨envC, ?_, fun hk => checkBlockTables_find_keep hTbl (hX.find hk), ?_, ?_⟩
  · intro hKC I cvI capsI hf hK
    rcases hind I cvI capsI hf with ⟨j, cv, -, -, hcaps⟩ | h0
    · subst hcaps
      obtain ⟨-, c, -, hcs⟩ := blockCapsAt_ruleK hK
      rw [hcs]; simp
    · exact hKC I cvI capsI h0 hK
  · intro k x hf
    rcases hnew₂ k x hf with h1 | ⟨t, rfl⟩
    · rcases consBlockRecsT_find?_inv h1 with h2 | ⟨j, t, -, rfl⟩
      · exact .inl h2
      · exact .inr ⟨fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
    · exact .inr ⟨fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩
  · intro n cv mI rP rules hf hn0
    have h1 : (consBlockRecsT envC.find? (·.constsResolve envC) p₁ 0 out' envC).find? n
        = some (.recInfo cv mI rP rules) := by
      rcases hnew₂ n _ hf with h1 | ⟨t, ht⟩
      · exact h1
      · exact nomatch ht
    rcases consBlockRecsT_find?_inv h1 with h2 | ⟨j, t, hj, heq⟩
    · rw [hnoRec n cv mI rP rules h2] at hn0
      exact nomatch hn0
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ConstantInfo.recInfo.inj heq
    refine ⟨_, t.2.1, t.2.2, rfl, fun hKC c hc hk => ?_⟩
    -- the checked entry's major is the generated one's
    have hjlt : j < out.length := by
      rw [← hlen']; exact (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨s, x, -, hx, -, -, -, hmaj, -, -⟩ := hall j out[j] (List.getElem?_eq_getElem hjlt)
    rw [hj] at hx
    obtain rfl := Option.some.inj hx
    rw [hmaj] at hc ⊢
    rcases checkBlockRec_majorCtors hRec out[j] (List.getElem_mem hjlt) with h0 | ⟨M, hM, hMc⟩
    · rw [h0]; simp
    rw [hMc] at hc ⊢
    obtain ⟨mty, hmty⟩ := checkBlockClassesAt_majors hcls M hM
    obtain ⟨⟨R⟩, -⟩ := Ix.Kernel.targetMajorOfAt_run heqLvl hmty
    obtain ⟨cvj, cnP, T, us, cvT, caps, hcj, hhead, hfT', hK⟩ := Ix.Kernel.recRuleKOf_inv hk
    cases R with
    | member I t ms ctorsA hfn ht hms hctors hpar nfs =>
      dsimp only at hc ⊢
      have hfC : envC.find? c.1.name = some (.ctorInfo c.1 p₁.nP c.2) := by
        rw [← hC]; exact consBlockCtors_find?_mem hndAll (List.mem_of_getElem? hctors) hc
      rw [hfC] at hcj
      obtain ⟨rfl, -, -⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj hcj)
      obtain ⟨mc, hmc, hheads⟩ := blockCtorsRunJ_head hCtors t ctorsA hctors
      obtain ⟨hmc1, -⟩ := List.getElem?_zip_eq_some.mp hmc
      rw [hms] at hmc1
      obtain rfl := Option.some.inj hmc1
      obtain ⟨us', hh'⟩ := hheads c hc
      rw [hh'] at hhead
      obtain ⟨rfl, -⟩ := Expr.const.inj hhead
      have htlt : t < p₁.members.length := (List.getElem?_eq_some_iff.mp hms).1
      rcases hind _ cvT caps hfT' with ⟨j', cv', hj', -, hcaps⟩ | h0
      · subst hcaps
        obtain ⟨hk1, c', hc', -⟩ := blockCapsAt_ruleK hK
        have hj'lt : j' < p₁.members.length := by
          rw [← hlenCv]; exact (List.getElem?_eq_some_iff.mp hj').1
        have hk1' : p₁.members.length = 1 := hk1
        have hjt : j' = t := by omega
        subst hjt
        rw [List.getD_eq_getElem?_getD, hms, Option.getD_some] at hc'
        rw [hlenA j' ctorsA mc.1 hctors hms, hc']
        simp
      · exfalso
        have hm : mc.1.cvT.name ∈ cvTas.map (·.name) := by
          rw [hnT, ← hmem₁]
          exact List.mem_map.mpr ⟨mc.1, List.mem_of_getElem? hms, rfl⟩
        obtain ⟨cv', hcv', hn'⟩ := List.mem_map.mp hm
        have := (hfT cv' hcv').1
        rw [hn', h0] at this
        exact nomatch this
    | outside I us₀ nPc nIdx ctors sI hfn ht hnq hct hdsLen hdsSc hment hinst hsort nfs =>
      dsimp only at hc ⊢
      unfold Ix.Kernel.targetCtorsOf at hct
      obtain ⟨⟨cvI, capsI, hI⟩, hallC⟩ := nestContainer_entries hct
      have hlen := nestContainer_length hct hI
      simp only [Ix.Kernel.mkFEnv_find?] at hI hallC
      obtain ⟨n', ci, nPx, hn', he⟩ := hallC c hc
      obtain ⟨rfl, bs, body, us0, hs, hfn0⟩ := nestCtorEntry_some he
      have hname : c.1.name = n' := Env.find?_name hn'
      subst hname
      have hfCx : envC.find? c.1.name = some (.ctorInfo c.1 nPx c.2) := by
        rw [← hC]; exact consBlockCtors_find?_of_base hfr hn'
      rw [hfCx] at hcj
      obtain ⟨rfl, -, -⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj hcj)
      rw [piResult_of_stripPis _ hs, piResult_of_getAppFn_const hfn0, hfn0] at hhead
      obtain ⟨rfl, -⟩ := Expr.const.inj hhead
      have hIC : envC.find? I = some (.indInfo cvI capsI) := by
        rw [← hC]; exact consBlockCtors_find?_of_base hfr hI
      rw [hIC] at hfT'
      obtain ⟨-, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj hfT')
      have hcap : capsI.ctors.length ≤ 1 := by
        rcases hind I cvI capsI hIC with ⟨j', cv', -, -, hcaps⟩ | h0
        · subst hcaps
          obtain ⟨-, c', -, hcs⟩ := blockCapsAt_ruleK hK
          rw [hcs]; simp
        · exact hKC I cvI capsI h0 hK
      omega

/-- **A set K bit of a rule the uniform route stores is the store's K verdict** at the route's
end. -/
theorem blockRoute_recK_exact {J : Judgements md} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} (hB : BlockRouteJ J env block nP env₂) :
    ∀ n cv mI rP rules, env₂.find? n = some (.recInfo cv mI rP rules) → env.find? n = none →
      ∀ r ∈ rules, r.k = true → r.k = recRuleKOf env₂.find? r.ctor := by
  obtain ⟨envC, -, hext, hnew, hrec⟩ := blockRoute_newRec hB
  intro n cv mI rP rules hf hn r hr hk
  obtain ⟨res, M, rhss, rfl, -⟩ := hrec n cv mI rP rules hf hn
  rw [(tgtStoredRules_mem hr).1 hk]
  exact recRuleKOf_eq_of_newEntries hext hnew r.ctor

/-- **The uniform route's recursors keep the K facts**: every set K bit is the verdict at
the route's end, and a rule with the K bit is its recursor's only rule, when every stored
inductive with the K capability lists at most one constructor. -/
theorem blockRoute_recK_new {J : Judgements md} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} (hKC : KCapCtors env)
    (hB : BlockRouteJ J env block nP env₂) :
    ∀ n cv mI rP rules, env₂.find? n = some (.recInfo cv mI rP rules) → env.find? n = none →
      (∀ r ∈ rules, r.k = true → r.k = recRuleKOf env₂.find? r.ctor) ∧
      (¬ HasModel env₂ n → ∀ r ∈ rules, r.k = true → rules = [r]) := by
  obtain ⟨envC, -, hext, hnew, hrec⟩ := blockRoute_newRec hB
  intro n cv mI rP rules hf hn
  obtain ⟨res, M, rhss, rfl, hone⟩ := hrec n cv mI rP rules hf hn
  refine ⟨fun r hr hk => ?_, fun _ r hr hk => ?_⟩
  · rw [(tgtStoredRules_mem hr).1 hk]
    exact recRuleKOf_eq_of_newEntries hext hnew r.ctor
  · obtain ⟨hkr, c, hc, hrc⟩ := tgtStoredRules_mem hr
    have h1 := hone hKC c hc (by rw [← hrc, ← hkr hk]; exact hk)
    exact blockList_eq_singleton (Nat.le_trans tgtStoredRules_length_le h1) hr

/-- **The uniform route keeps `KCapCtors`.** -/
theorem blockRoute_kCapCtors {J : Judgements md} {env env₂ : Env md}
    {block : List (ConstantInfo md)} {nP : Nat} (hKC : KCapCtors env)
    (hB : BlockRouteJ J env block nP env₂) : KCapCtors env₂ := by
  obtain ⟨envC, hC, -, hnew, -⟩ := blockRoute_newRec hB
  intro I cv caps hf hK
  rcases hnew I _ hf with h1 | ⟨hi, -⟩
  · exact hC hKC I cv caps h1 hK
  · exact absurd rfl (hi cv caps)

end Ix.Kernel.Model
