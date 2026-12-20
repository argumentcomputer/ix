module

public import IxCK.Kernel.Semantics.Inductives.DeclBlockJReplayFront
public import IxCK.Kernel.Semantics.Inductives.DeclBlockJRoute
public import IxCK.Kernel.Verify.Inductives.RecCheckRun
public import IxCK.Kernel.Verify.EnvBound
public import IxCK.Kernel.Semantics.EnvFacts

set_option linter.unusedSimpArgs false

@[expose] public section

/-!
# The stored family's rule constructors are stored

Every constructor that a class major of the checked recursor family lists (the family
`checkStoredRecs` returns, which the install conses) is read the same at any simulating
lookup (`CtorStoredAt`) of the constructors' environment `consBlockCtors p.nP ctorsAs env₁`
(`declBlockJ_ctorStored`), at any operations:

* the checked family's majors are the generated family's, position by position
  (`checkStoredRecs_inv`);
* a generated recursor's major is one of the classes, up to the classes' normal forms, or the
  default major, which lists no constructor (`genRecCheck_majors`);
* every class is a major resolved by `targetMajorOf` over the formers' environment
  (`checkBlockClasses_majors`): a member's constructors are the stored ones, consed by
  `consBlockCtors` at their own records, with types resolving at the formers' environment
  (`checkBlockCtors_resolvesAt`); an outside container's constructors are stored constructors
  of the container, which is a stored inductive (`nestContainer_entries`), found below the
  conses since the consed constructor names are fresh there.
-/

namespace Ix.Kernel.Semantics

open Ix.Kernel (Env Expr Key Level ConstantVal ConstantInfo CheckerOps CheckM BlockShape
  BlockParts MemberShape TargetMajor ClassGen ClassRead ClassKey FEnv NestCtx IndCaps
  exceptBind_ok consBlockCtors consBlockInds nestContainer nestCtorEntry targetCtorsOf
  targetMajorOf classMajors classesNfs mkFEnv)

variable {md : Mode}

/-! ## The constructors' types resolve at the formers' environment -/

section Resolve

variable {ops : CheckerOps md (CheckM md)}

theorem checkConstantVal_resolvesAt {env : Env md} {cv cvA : ConstantVal md}
    (h : Ix.Kernel.checkConstantVal ops env cv = .ok cvA) :
    cvA.type.constsResolve env = true := by
  unfold Ix.Kernel.checkConstantVal at h
  by_cases hdup : (env.find? cv.name).isSome = true
  · rw [if_pos hdup] at h; exact nomatch h
  simp only [if_neg hdup, pure_bind] at h
  by_cases hres : Ix.Kernel.reservedBasisNames.contains cv.name = true
  · rw [if_pos hres] at h; exact nomatch h
  simp only [if_neg hres, pure_bind] at h
  by_cases hpsh : cv.name.isProjFnShape = true
  · rw [if_pos hpsh] at h; exact nomatch h
  simp only [if_neg hpsh, pure_bind] at h
  by_cases hnd : Ix.Kernel.LevelParam.nodup cv.levelParams = true
  case neg => rw [if_neg hnd] at h; exact nomatch h
  simp only [if_pos hnd, pure_bind] at h
  by_cases hlb : cv.type.looseBVarsBounded 0 = true
  case neg => rw [if_neg hlb] at h; exact nomatch h
  simp only [if_pos hlb, pure_bind] at h
  by_cases hfv : cv.type.hasFvar = true
  · rw [if_pos hfv] at h; exact nomatch h
  simp only [if_neg hfv, pure_bind] at h
  obtain ⟨type', -, h⟩ := exceptBind_ok h
  by_cases hlp : (cv.type.allLevelParamsDefined cv.levelParams &&
      type'.allLevelParamsDefined cv.levelParams) = true
  case neg => rw [if_neg hlp] at h; exact nomatch h
  simp only [if_pos hlp, pure_bind] at h
  by_cases hcr : type'.constsResolve env = true
  case neg => rw [if_neg hcr] at h; exact nomatch h
  simp only [if_pos hcr, pure_bind] at h
  obtain ⟨stype, -, h⟩ := exceptBind_ok h
  obtain ⟨u, -, h⟩ := exceptBind_ok h
  obtain rfl := Except.ok.inj h
  exact hcr

theorem checkDeclCtor_resolvesAt {env₀ env : Env md} {T : Key md}
    {lps : List Ix.Kernel.LevelParam} {nP nIdx : Nat} {resSort : Level} {isProp large : Bool}
    {cvC cvTa cvCa : ConstantVal md} {nF : Nat} {sorts : List Level}
    (h : Ix.Kernel.checkDeclCtor ops env₀ env T lps nP nIdx resSort isProp large cvC nF cvTa
      = .ok (cvCa, sorts)) :
    cvCa.type.constsResolve env = true := by
  unfold Ix.Kernel.checkDeclCtor at h
  obtain ⟨cvCa', hccv, h⟩ := exceptBind_ok h
  obtain ⟨q, -, h⟩ := exceptBind_ok h
  obtain ⟨cbs, cbody⟩ := q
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
  exact checkConstantVal_resolvesAt hccv

theorem checkDeclCtors_resolvesAt {env₀ env : Env md} {T : Key md}
    {lps : List Ix.Kernel.LevelParam} {nP nIdx : Nat} {resSort : Level} {isProp large : Bool}
    {cvTa : ConstantVal md} :
    ∀ {cs ctorsA : List (ConstantVal md × Nat)} {sortss : List (List Level)},
      Ix.Kernel.checkDeclCtors ops env₀ env T lps nP nIdx resSort isProp large cvTa cs
        = .ok (ctorsA, sortss) →
      ∀ cA ∈ ctorsA, cA.1.type.constsResolve env = true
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
    · exact checkDeclCtor_resolvesAt hc
    · exact checkDeclCtors_resolvesAt hrest x hx

/-- **The constructors' stage (`BlockCtorsRunJ`)**: every stored constructor's type resolves at
the checking environment. -/
theorem blockCtorsRunJ_resolvesAt {J : Judgements md} {env₀ env : Env md} {q : BlockShape md}
    {l : List (MemberShape md × ConstantVal md)} {ctorsAs : List (List (ConstantVal md × Nat))}
    {sortsss : List (List (List Level))}
    (h : BlockCtorsRunJ J env₀ env q l ctorsAs sortsss) :
    ∀ ctorsA ∈ ctorsAs, ∀ cA ∈ ctorsA, cA.1.type.constsResolve env = true := by
  obtain ⟨hlen, -, hall⟩ := h
  intro A hA cA hcA
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hA
  have hil : i < l.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨ctorsA, sortss, hcA', -, hcs⟩ := hall i l[i] (List.getElem?_eq_getElem hil)
  obtain rfl : A = ctorsA := Option.some.inj (hi.symm.trans hcA')
  obtain ⟨hlenC, -, hallc⟩ := hcs
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hcA
  have hjl : j < l[i].1.ctors.length := by
    rw [← hlenC]; exact (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨-, sorts, -, hrun⟩ := hallc j l[i].1.ctors[j] cA (List.getElem?_eq_getElem hjl) hj
  obtain ⟨-, -, -, -, -, -, _, _, _, -, -, hres, -, -, hcvEq⟩ := hrun.1.inv
  rw [hcvEq]
  exact hres

/-- **The constructors' stage**: every stored constructor's type resolves at the checking
environment. -/
theorem checkBlockCtors_resolvesAt {env₀ env : Env md} {q : BlockShape md} :
    ∀ {l : List (MemberShape md × ConstantVal md)} {ctorsAs : List (List (ConstantVal md × Nat))}
      {sortsss : List (List (List Level))},
      Ix.Kernel.checkBlockCtors ops env₀ env q l = .ok (ctorsAs, sortsss) →
      ∀ ctorsA ∈ ctorsAs, ∀ cA ∈ ctorsA, cA.1.type.constsResolve env = true
  | [], ctorsAs, sortsss, h => by
    simp only [Ix.Kernel.checkBlockCtors, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact fun _ h => nomatch h
  | (ms, cvTa) :: rest, ctorsAs, sortsss, h => by
    unfold Ix.Kernel.checkBlockCtors at h
    obtain ⟨⟨ctorsA, sortss⟩, hc, h⟩ := exceptBind_ok h
    try simp only at h
    obtain ⟨⟨restC, restS⟩, hrest, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro A hA
    rcases List.mem_cons.mp hA with rfl | hA
    · exact checkDeclCtors_resolvesAt hc
    · exact checkBlockCtors_resolvesAt hrest A hA

end Resolve

/-! ## Lookups through the constructors' conses -/

/-- A lookup that succeeds below the constructors' conses, whose names are all absent there,
succeeds above them with the same answer. -/
theorem consBlockCtors_find?_of_base {nP : Nat} {ctorsAs : List (List (ConstantVal md × Nat))}
    {env : Env md} {n : Key md} {ci : ConstantInfo md}
    (hfr : ∀ A ∈ ctorsAs, ∀ cA ∈ A, env.find? cA.1.name = none) (h : env.find? n = some ci) :
    (consBlockCtors nP ctorsAs env).find? n = some ci := by
  rw [consBlockCtors_find?_of_ne]
  · exact h
  · intro A hA hmem
    obtain ⟨cA, hcA, hn⟩ := List.mem_map.mp hmem
    have := hfr A hA cA hcA
    rw [hn, h] at this
    exact nomatch this

/-- The head of a resolving type's result is stored. -/
theorem find?_isSome_of_resolve_head {E : Env md} {e : Expr md} (h : e.constsResolve E = true)
    {T : Key md} {us : List Level} (hd : e.piResult.getAppFn = .const T us) :
    (E.find? T).isSome = true := by
  have hfn := constsResolve_getAppFn (constsResolve_piResult h)
  rw [hd] at hfn
  simpa only [Ix.Kernel.Expr.constsResolve] using hfn

/-- **A member's constructor is read the same**: consed at its own record, its type resolving
below the conses. -/
theorem ctorStoredAt_member {nP : Nat} {ctorsAs : List (List (ConstantVal md × Nat))}
    {env : Env md} (hnd : ((ctorsAs.map (·.map (·.1.name))).flatten).Nodup)
    (hfr : ∀ A ∈ ctorsAs, ∀ cA ∈ A, env.find? cA.1.name = none)
    (hres : ∀ A ∈ ctorsAs, ∀ cA ∈ A, cA.1.type.constsResolve env = true)
    {A : List (ConstantVal md × Nat)} {c : ConstantVal md × Nat} (hA : A ∈ ctorsAs) (hc : c ∈ A) :
    CtorStoredAt (consBlockCtors nP ctorsAs env).find? c.1.name := by
  have hf := consBlockCtors_find?_mem (nP := nP) (env := env) hnd hA hc
  refine ⟨by rw [hf]; rfl, fun cvj nP' nF' h T us hd => ?_⟩
  rw [hf] at h
  have hcv : c.1 = cvj := by
    simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at h; exact h.1
  subst hcv
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp (find?_isSome_of_resolve_head (hres A hA c hc) hd)
  rw [consBlockCtors_find?_of_base hfr hci]
  rfl

/-- A constructor entry of `C` is a stored constructor whose stripped body is headed by `C`. -/
theorem nestCtorEntry_some {C : Key md} {ci : ConstantInfo md} {cv : ConstantVal md}
    {nPc nF : Nat} (h : nestCtorEntry C ci = some (cv, nPc, nF)) :
    ci = .ctorInfo cv nPc nF ∧ ∃ bs body us, cv.type.stripPis (nPc + nF) = some (bs, body) ∧
      body.getAppFn = .const C us := by
  unfold nestCtorEntry at h
  split at h
  · rename_i cv' nPc' nF'
    split at h
    · rename_i bs body hs
      split at h
      · rename_i n us hfn
        by_cases hn : n = C
        · subst hn
          rw [if_pos (beq_self_eq_true n)] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨rfl, bs, body, us, hs, hfn⟩
        · rw [if_neg (by simpa using hn)] at h
          exact nomatch h
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

/-- **A container's constructors, at their entries**: the container is a stored inductive, and
each constructor it lists is the entry of a stored constant. -/
theorem nestContainer_entries {ctx : NestCtx md} {C : Key md} {nP : Nat}
    {L : List (ConstantVal md × Nat)} (h : nestContainer ctx C = some (nP, L)) :
    (∃ cv caps, ctx.find? C = some (.indInfo cv caps)) ∧
    ∀ x ∈ L, ∃ n ci nPc, ctx.find? n = some ci ∧ nestCtorEntry C ci = some (x.1, nPc, x.2) := by
  unfold nestContainer at h
  split at h
  · rename_i cv caps hC
    refine ⟨⟨cv, caps, hC⟩, ?_⟩
    dsimp only at h
    generalize hcs : List.filterMap _ caps.ctors = cs at h
    have hall : ∀ y ∈ cs, ∃ n ci, ctx.find? n = some ci ∧ nestCtorEntry C ci = some y := by
      intro y hy
      rw [← hcs] at hy
      obtain ⟨n, -, hn⟩ := List.mem_filterMap.mp hy
      cases hf : ctx.find? n with
      | none => rw [hf] at hn; exact nomatch hn
      | some ci =>
        rw [hf, Option.bind_some] at hn
        exact ⟨n, ci, hf, hn⟩
    cases cs with
    | nil =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      intro x hx; exact nomatch hx
    | cons y0 rest =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨n, ci, hn, he⟩ := hall y hy
      exact ⟨n, ci, y.2.1, hn, he⟩
  · exact nomatch h

/-- An expression headed by a constant is its own telescope body. -/
theorem piResult_of_getAppFn_const {e : Expr md} {C : Key md} {us : List Level}
    (h : e.getAppFn = .const C us) : e.piResult = e := by
  cases e <;> simp_all [Ix.Kernel.Expr.getAppFn, Ix.Kernel.Expr.piResult]

/-- **An outside container's constructor is read the same**: a stored constructor below the
conses, whose type ends in the container, a stored inductive. -/
theorem ctorStoredAt_container {nP : Nat} {ctorsAs : List (List (ConstantVal md × Nat))}
    {env : Env md} (hfr : ∀ A ∈ ctorsAs, ∀ cA ∈ A, env.find? cA.1.name = none)
    {I : Key md} {nPc : Nat} {L : List (ConstantVal md × Nat)}
    (hC : targetCtorsOf (mkFEnv env) I = some (nPc, L)) {x : ConstantVal md × Nat} (hx : x ∈ L) :
    CtorStoredAt (consBlockCtors nP ctorsAs env).find? x.1.name := by
  unfold targetCtorsOf at hC
  obtain ⟨⟨cvI, capsI, hI⟩, hall⟩ := nestContainer_entries hC
  obtain ⟨n, ci, nPx, hn, he⟩ := hall x hx
  simp only [Ix.Kernel.mkFEnv_find?] at hI hn
  obtain ⟨rfl, bs, body, us, hs, hfn⟩ := nestCtorEntry_some he
  have hname : x.1.name = n := Env.find?_name hn
  subst hname
  have hf := consBlockCtors_find?_of_base (nP := nP) hfr hn
  refine ⟨by rw [hf]; rfl, fun cvj nP' nF' h T us' hd => ?_⟩
  rw [hf] at h
  have hcv : x.1 = cvj := by
    simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at h; exact h.1
  subst hcv
  rw [piResult_of_stripPis hs, piResult_of_getAppFn_const hfn, hfn] at hd
  obtain ⟨rfl, -⟩ := Expr.const.inj hd
  rw [consBlockCtors_find?_of_base hfr hI]
  rfl

/-! ## The majors of the generated and checked families -/

section Majors

variable {ops : CheckerOps md (CheckM md)}

theorem classesNfs_ctors {env : Env md} {p : BlockShape md} {formerTys : List (Expr md)}
    {tbl : List (Ix.Kernel.NestCtorNf md)} :
    ∀ {Ms Ms' : List (TargetMajor md)}, classesNfs ops env p formerTys tbl Ms = .ok Ms' →
      ∀ M' ∈ Ms', ∃ M ∈ Ms, M'.ctors = M.ctors
  | [], Ms', h, M', hM' => by
    simp only [classesNfs, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact nomatch hM'
  | M :: Ms, Ms', h, M', hM' => by
    unfold classesNfs at h
    obtain ⟨es, -, h⟩ := exceptBind_ok h
    obtain ⟨rest, hrest, h⟩ := exceptBind_ok h
    obtain rfl := Except.ok.inj h
    rcases List.mem_cons.mp hM' with rfl | hM'
    · exact ⟨M, List.mem_cons_self, rfl⟩
    · obtain ⟨N, hN, hc⟩ := classesNfs_ctors hrest M' hM'
      exact ⟨N, List.mem_cons_of_mem _ hN, hc⟩

theorem classRecsRulesOk_majors {w : Ix.Kernel.StructWalkers md} {feT feR : FEnv md}
    {g : ClassGen md} {recOf : Nat → Option (Key md)} {pw : Ix.Kernel.PropWhen} :
    ∀ {cvs : List (ConstantVal md)} {cs : List Nat}
      {out : List (ConstantVal md × TargetMajor md × List (Expr md))},
      Ix.Kernel.classRecsRulesOk ops w feT feR g recOf pw cvs cs = .ok out →
      ∀ o ∈ out, ∃ c, o.2.1 = g.cls.getD c default
  | cvG :: cvs, c :: cs, out, h => by
    unfold Ix.Kernel.classRecsRulesOk at h
    obtain ⟨rhss, -, h⟩ := exceptBind_ok h
    obtain ⟨xs, hxs, h⟩ := exceptBind_ok h
    obtain rfl := Except.ok.inj h
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    · exact ⟨c, rfl⟩
    · exact classRecsRulesOk_majors hxs o ho
  | [], [], out, h => by
    unfold Ix.Kernel.classRecsRulesOk at h
    obtain rfl := Except.ok.inj h
    intro o ho; exact nomatch ho
  | [], _ :: _, _, h => nomatch h
  | _ :: _, [], _, h => nomatch h

theorem genRec_majors_of {o₁ o₂ : CheckerOps md (CheckM md)} {w : Ix.Kernel.StructWalkers md}
    {feT feR : FEnv md} {g : ClassGen md} {recOf : Nat → Option (Key md)}
    {pw : Ix.Kernel.PropWhen} {cvs : List (ConstantVal md)} {cs : List Nat}
    {out : List (ConstantVal md × TargetMajor md × List (Expr md))} {env : Env md}
    {p : BlockShape md} {formerTys : List (Expr md)} {tbl : List (Ix.Kernel.NestCtorNf md)}
    {Ms : List (TargetMajor md)}
    (hR : Ix.Kernel.classRecsRulesOk o₁ w feT feR g recOf pw cvs cs = .ok out)
    (hN : classesNfs o₂ env p formerTys tbl Ms = .ok g.cls) :
    ∀ o ∈ out, ∀ c ∈ o.2.1.ctors, ∃ M ∈ Ms, c ∈ M.ctors := by
  intro o ho c hc
  obtain ⟨i, hi⟩ := classRecsRulesOk_majors hR o ho
  rw [hi, List.getD_eq_getElem?_getD] at hc
  cases hgi : g.cls[i]? with
  | none => rw [hgi] at hc; exact nomatch hc
  | some M' =>
    rw [hgi, Option.getD_some] at hc
    obtain ⟨M, hM, heq⟩ := classesNfs_ctors hN M' (List.mem_of_getElem? hgi)
    exact ⟨M, hM, heq ▸ hc⟩

/-- **The generated recursor stage, at its majors**: every constructor a generated
recursor's major lists is listed by one of the classes. -/
theorem genRecCheck_majors {fe : FEnv md} {p : BlockShape md} {nestedBit : Bool}
    {params : List (Expr md)} {tbl : List (Ix.Kernel.NestCtorNf md)} {rd : ClassRead md}
    {Ms : List (TargetMajor md)} {cvTas : List (ConstantVal md)} {block : List (ConstantInfo md)}
    {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (h : Ix.Kernel.genRecCheck (Ix.Kernel.ShadowOps.ofOps ops) fe p nestedBit params tbl rd Ms
      cvTas block = .ok out) :
    ∀ o ∈ out, ∀ c ∈ o.2.1.ctors, ∃ M ∈ Ms, c ∈ M.ctors := by
  unfold Ix.Kernel.genRecCheck at h
  simp only [Ix.Kernel.ShadowOps.ofOps] at h
  repeat' (first
    | (exfalso; exact Ix.Kernel.structThrow_ne_ok h)
    | (exfalso; exact Ix.Kernel.structThrow_ne_ok (by simpa [bind, Except.bind] using h))
    | (obtain ⟨_, _, h⟩ := exceptBind_ok h)
    | (split at h)
    | (simp only at h))
  obtain rfl := Except.ok.inj h
  apply genRec_majors_of <;> assumption

theorem checkBlockRec_majors {env : Env md} {p : BlockParts md} {nested : Bool}
    {params : List (Expr md)} {tbl : List (Ix.Kernel.NestCtorNf md)} {rd : ClassRead md}
    {Ms : List (TargetMajor md)} {block : List (ConstantInfo md)} {cvTas : List (ConstantVal md)}
    {out : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (h : Ix.Kernel.checkBlockRec ops env p nested params tbl rd Ms block cvTas = .ok out) :
    ∀ o ∈ out, ∀ c ∈ o.2.1.ctors, ∃ M ∈ Ms, c ∈ M.ctors := by
  unfold Ix.Kernel.checkBlockRec at h
  obtain ⟨out₀, hg, h⟩ := exceptBind_ok h
  obtain ⟨_, -, h⟩ := exceptBind_ok h
  obtain rfl := Except.ok.inj h
  exact genRecCheck_majors hg

theorem classMajors_of_mem {fe : FEnv md} {p : BlockShape md}
    {ctorsAs : List (List (ConstantVal md × Nat))} {pfvs : List (Expr md)} :
    ∀ {keys : List (ClassKey md)} {Ms : List (TargetMajor md)},
      classMajors ops fe p ctorsAs pfvs keys = .ok Ms → ∀ M ∈ Ms,
        ∃ mty, targetMajorOf (m := CheckM md) fe p ctorsAs pfvs pfvs mty = .ok M
  | [], Ms, h, M, hM => by
    simp only [classMajors, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact nomatch hM
  | key :: keys, Ms, h, M, hM => by
    unfold classMajors at h
    obtain ⟨M₀, hM₀, h⟩ := exceptBind_ok h
    obtain ⟨u, -, h⟩ := exceptBind_ok h
    obtain ⟨Ms', hMs, h⟩ := exceptBind_ok h
    obtain rfl := Except.ok.inj h
    rcases List.mem_cons.mp hM with rfl | hM
    · exact ⟨_, hM₀⟩
    · exact classMajors_of_mem hMs M hM

/-- **The classes**: every class is a major resolved by `targetMajorOf` over the classes'
index. -/
theorem checkBlockClasses_majors {fe₁ : FEnv md} {env₁ : Env md} {p : BlockShape md}
    {params : List (Expr md)} {ctorsAs : List (List (ConstantVal md × Nat))} {rd : ClassRead md}
    {Ms : List (TargetMajor md)}
    (h : Ix.Kernel.checkBlockClasses ops fe₁ env₁ p params ctorsAs = .ok (rd, Ms)) :
    ∀ M ∈ Ms, ∃ mty, targetMajorOf (m := CheckM md) fe₁ p ctorsAs params params mty = .ok M := by
  unfold Ix.Kernel.checkBlockClasses at h
  obtain ⟨rd₀, -, h⟩ := exceptBind_ok h
  obtain ⟨keys, -, h⟩ := exceptBind_ok h
  obtain ⟨Ms₀, hMs, h⟩ := exceptBind_ok h
  dsimp only at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact classMajors_of_mem hMs
  · exact nomatch h

theorem classMajorsAt_of_mem {eqLvl : Level → Level → CheckM md Bool}
    {fe : FEnv md} {p : BlockShape md}
    {ctorsAs : List (List (ConstantVal md × Nat))} {pfvs : List (Expr md)} :
    ∀ {keys : List (ClassKey md)} {Ms : List (TargetMajor md)},
      classMajorsAt eqLvl ops fe p ctorsAs pfvs keys = .ok Ms →
      ∀ M ∈ Ms, ∃ mty, targetMajorOfAt eqLvl fe p ctorsAs pfvs pfvs mty = .ok M
  | [], Ms, h, M, hM => by
    simp only [classMajorsAt, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact nomatch hM
  | key :: keys, Ms, h, M, hM => by
    unfold classMajorsAt at h
    obtain ⟨M₀, hM₀, h⟩ := exceptBind_ok h
    obtain ⟨u, -, h⟩ := exceptBind_ok h
    obtain ⟨Ms', hMs, h⟩ := exceptBind_ok h
    obtain rfl := Except.ok.inj h
    rcases List.mem_cons.mp hM with rfl | hM
    · exact ⟨_, hM₀⟩
    · exact classMajorsAt_of_mem hMs M hM

theorem checkBlockClassesAt_majors {eqLvl : Level → Level → CheckM md Bool}
    {fe₁ : FEnv md} {env₁ : Env md} {p : BlockShape md}
    {params : List (Expr md)} {ctorsAs : List (List (ConstantVal md × Nat))} {rd : ClassRead md}
    {Ms : List (TargetMajor md)}
    (h : Ix.Kernel.checkBlockClassesAt eqLvl ops fe₁ env₁ p params ctorsAs = .ok (rd, Ms)) :
    ∀ M ∈ Ms, ∃ mty, targetMajorOfAt eqLvl fe₁ p ctorsAs params params mty = .ok M := by
  unfold Ix.Kernel.checkBlockClassesAt at h
  obtain ⟨rd₀, -, h⟩ := exceptBind_ok h
  obtain ⟨keys, -, h⟩ := exceptBind_ok h
  obtain ⟨Ms₀, hMs, h⟩ := exceptBind_ok h
  dsimp only at h
  split at h
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact classMajorsAt_of_mem hMs
  · exact nomatch h

end Majors

/-! ## The stored family's rule constructors -/

theorem ctorStoredAt_of_targetMajorOfAt {eqLvl : Level → Level → CheckM md Bool}
    (heq : EqLvlSound eqLvl) {p : BlockShape md}
    {ctorsAs : List (List (ConstantVal md × Nat))} {env : Env md} {nP : Nat}
    (hnd : ((ctorsAs.map (·.map (·.1.name))).flatten).Nodup)
    (hfr : ∀ A ∈ ctorsAs, ∀ cA ∈ A, env.find? cA.1.name = none)
    (hres : ∀ A ∈ ctorsAs, ∀ cA ∈ A, cA.1.type.constsResolve env = true)
    {pfvs fvs : List (Expr md)} {mty : Expr md} {M : TargetMajor md}
    (h : targetMajorOfAt eqLvl (mkFEnv env) p ctorsAs pfvs fvs mty = .ok M) :
    ∀ c ∈ M.ctors, CtorStoredAt (consBlockCtors nP ctorsAs env).find? c.1.name := by
  obtain ⟨⟨R⟩, -⟩ := Ix.Kernel.targetMajorOfAt_run heq h
  intro c hc
  cases R with
  | member I t ms ctorsA hfn ht hms hctors hpar nfs =>
    exact ctorStoredAt_member hnd hfr hres (List.mem_of_getElem? hctors) hc
  | outside I us nPc nIdx ctors sI hfn ht hnq hct hl hsc hment hinst hs nfs =>
    exact ctorStoredAt_container hfr hct hc

/-- A class major's constructor is read the same at the constructors' environment: a member's
constructors are consed there, an outside container's are stored below the conses. -/
theorem ctorStoredAt_of_targetMajorOf {p : BlockShape md}
    {ctorsAs : List (List (ConstantVal md × Nat))} {env : Env md} {nP : Nat}
    (hnd : ((ctorsAs.map (·.map (·.1.name))).flatten).Nodup)
    (hfr : ∀ A ∈ ctorsAs, ∀ cA ∈ A, env.find? cA.1.name = none)
    (hres : ∀ A ∈ ctorsAs, ∀ cA ∈ A, cA.1.type.constsResolve env = true)
    {pfvs fvs : List (Expr md)} {mty : Expr md} {M : TargetMajor md}
    (h : targetMajorOf (m := CheckM md) (mkFEnv env) p ctorsAs pfvs fvs mty = .ok M) :
    ∀ c ∈ M.ctors, CtorStoredAt (consBlockCtors nP ctorsAs env).find? c.1.name := by
  obtain ⟨⟨R⟩, -⟩ := Ix.Kernel.targetMajorOf_run h
  intro c hc
  cases R with
  | member I t ms ctorsA hfn ht hms hctors hpar nfs =>
    exact ctorStoredAt_member hnd hfr hres (List.mem_of_getElem? hctors) hc
  | outside I us nPc nIdx ctors sI hfn ht hnq hct hl hsc hment hinst hs nfs =>
    exact ctorStoredAt_container hfr hct hc

/-- **The stored family's rule constructors are stored**: every constructor a major of the
checked recursor family lists is read the same at any lookup simulating the constructors'
environment, at any operations. -/
theorem declBlockJ_ctorStored {ops : CheckerOps md (CheckM md)} {J : Judgements md}
    {env env₁ : Env md}
    {p₀ p : BlockParts md} {isRec : Bool} {cvTas : List (ConstantVal md)} {p₁ : BlockShape md}
    {ctorsAs : List (List (ConstantVal md × Nat))} {sortsss : List (List (List Level))}
    {params params' : List (Expr md)} {nested : Bool} {tbl : List (Ix.Kernel.NestCtorNf md)}
    {rd : ClassRead md} {Ms : List (TargetMajor md)} {block : List (ConstantInfo md)}
    {out out' : List (ConstantVal md × TargetMajor md × List (Expr md))}
    (hnd : (p₀.allCtors.map (·.1.name)).Nodup)
    (hInd : BlockIndsRunJ J env p₀ isRec env₁ cvTas p₁)
    (hp : p = p₀.complete p₁)
    (hCtors : BlockCtorsRunJ J env₁ env₁ p.toBlockShape (p.members.zip cvTas) ctorsAs sortsss)
    (hcls : Ix.Kernel.checkBlockClasses ops (mkFEnv env₁) env₁ p.toBlockShape params ctorsAs
      = .ok (rd, Ms))
    (hRec : Ix.Kernel.checkBlockRec ops (consBlockCtors p.nP ctorsAs env₁) p nested params' tbl
      rd Ms block cvTas = .ok out)
    (hSt : Ix.Kernel.StoredRecsRun (consBlockCtors p.nP ctorsAs env₁).find?
      p.toBlockShape rd block out out') :
    ∀ t ∈ out', ∀ c ∈ t.2.1.ctors, CtorStoredAt (consBlockCtors p.nP ctorsAs env₁).find? c.1.name := by
  subst hp
  obtain ⟨-, ⟨s0, ss, hp₁⟩, hnT, -⟩ := blockIndsRunJ_freshAt hInd
  have hlenCv : cvTas.length = p₁.members.length := by
    have := congrArg List.length hnT
    simp only [List.length_map] at this
    rw [this, hp₁]; rfl
  obtain ⟨hnames₀, hfC₀⟩ := blockCtorsRunJ_freshAt hCtors
  have hfr : ∀ A ∈ ctorsAs, ∀ cA ∈ A, env₁.find? cA.1.name = none :=
    fun A hA cA hcA => (hfC₀ A hA cA hcA).1
  have hres := blockCtorsRunJ_resolvesAt hCtors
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
  intro t ht c hc
  obtain ⟨cvTs, cs, rs, -, -, hlen', -, hall⟩ := hSt.inv
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
  have hilt : i < out.length := by
    rw [← hlen']; exact (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨s, x, -, hx, -, -, -, hmaj, -, -⟩ := hall i out[i] (List.getElem?_eq_getElem hilt)
  rw [hi] at hx
  obtain rfl := Option.some.inj hx
  rw [hmaj] at hc
  obtain ⟨M, hM, hcM⟩ := checkBlockRec_majors hRec out[i] (List.getElem_mem hilt) c hc
  obtain ⟨mty, hmty⟩ := checkBlockClasses_majors hcls M hM
  exact ctorStoredAt_of_targetMajorOf hndAll hfr hres hmty c hcM

end Ix.Kernel.Semantics
