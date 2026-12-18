module

public import IxCK.Kernel.Verify.BlockFastPos
public import IxCK.Kernel.Checker.BlockFastRec
public import IxCK.Kernel.Verify.AbstractRange

public section

/-!
# The recursor builders' first-order copies equal the generator's

Each builder of `IxCK/Kernel/Checker/BlockFastRec.lean` equals its counterpart in
`IxCK/Kernel/Inductives/GenRec.lean`: the telescope closers, a class's major and motive type,
the minor premise types, the prefix binders, the generated recursor type and rules, the minor
premise slot, the field kinds and the class former types.
-/

namespace Ix.Kernel.BlockFast

open Ix.Kernel

variable {md : Mode}

/-- Splits the first-order side's `match`es one at a time, rewriting the generator's binds at each
branch. -/
local macro "osplit" : tactic =>
  `(tactic| repeat' (first
    | rfl
    | (split <;> simp_all only [Option.bind_eq_bind, Option.bind_some, Option.bind_none,
        Option.pure_def])))

/-! ## Telescopes -/

/-- Peeling the bottom variable off a bulk abstraction: the range from one variable higher, then
`abstract1` of the bottom variable at the cursor past the range. -/
theorem abstract1_abstractRange_bot :
    ∀ (e : Expr md) (i k c : Nat),
      (e.abstractRange (i + 1) k c).abstract1 i (c + k) = e.abstractRange i (k + 1) c := by
  intro e
  induction e with
  | fvar idx ty _ih =>
    intro i k c
    by_cases hin : i + 1 ≤ idx ∧ idx < i + 1 + k
    · have hin1 : i ≤ idx ∧ idx < i + (k + 1) := by omega
      simp only [Expr.abstractRange, if_pos hin, if_pos hin1, Expr.abstract1]
      congr 1
      omega
    · by_cases hbot : idx = i
      · subst hbot
        have hout : ¬ (idx + 1 ≤ idx ∧ idx < idx + 1 + k) := by omega
        have hin1 : idx ≤ idx ∧ idx < idx + (k + 1) := by omega
        simp only [Expr.abstractRange, if_neg hout, if_pos hin1, Expr.abstract1, if_true]
        congr 1
        omega
      · have hout1 : ¬ (i ≤ idx ∧ idx < i + (k + 1)) := by omega
        simp only [Expr.abstractRange, if_neg hin, if_neg hout1, Expr.abstract1, if_neg hbot]
  | lam ty body m iht ihb =>
    intro i k c
    simp only [Expr.abstractRange, Expr.abstract1, iht, ← ihb, Nat.add_right_comm c 1 k]
  | forallE ty body m iht ihb =>
    intro i k c
    simp only [Expr.abstractRange, Expr.abstract1, iht, ← ihb, Nat.add_right_comm c 1 k]
  | letE ty v body m iht ihv ihb =>
    intro i k c
    simp only [Expr.abstractRange, Expr.abstract1, iht, ihv, ← ihb, Nat.add_right_comm c 1 k]
  | _ =>
    intro i k c
    simp_all [Expr.abstractRange, Expr.abstract1]

theorem abstract1_closePisFromFO (i : Nat) :
    ∀ (bs : List (Expr md × BinderMeta)) (j : Nat) (B : Expr md),
      (closePisFromFO (i + 1) j bs B).abstract1 i j = closePisFromFO i (j + 1) bs B
  | [], j, B => by
    have := abstract1_abstractRange_bot B i j 0
    simp only [Nat.zero_add] at this
    simp only [closePisFromFO, abstractRangeFO_eq, this]
  | (dom, bm) :: bs, j, B => by
    have := abstract1_abstractRange_bot dom i j 0
    simp only [Nat.zero_add] at this
    simp only [closePisFromFO, Expr.abstract1, abstractRangeFO_eq, this,
      abstract1_closePisFromFO i bs (j + 1) B]

theorem abstract1_closeLamsFromFO (i : Nat) :
    ∀ (bs : List (Expr md × BinderMeta)) (j : Nat) (B : Expr md),
      (closeLamsFromFO (i + 1) j bs B).abstract1 i j = closeLamsFromFO i (j + 1) bs B
  | [], j, B => by
    have := abstract1_abstractRange_bot B i j 0
    simp only [Nat.zero_add] at this
    simp only [closeLamsFromFO, abstractRangeFO_eq, this]
  | (dom, bm) :: bs, j, B => by
    have := abstract1_abstractRange_bot dom i j 0
    simp only [Nat.zero_add] at this
    simp only [closeLamsFromFO, Expr.abstract1, abstractRangeFO_eq, this,
      abstract1_closeLamsFromFO i bs (j + 1) B]

theorem closeTelescopeFO_eq :
    ∀ (bs : List (Expr md × BinderMeta)) (i : Nat) (body : Expr md),
      closeTelescopeFO bs i body = closeTelescope bs i body
  | [], i, body => by
    simp only [closeTelescopeFO, closePisFromFO, abstractRangeFO_eq, abstractRange_zero,
      closeTelescope]
  | (dom, bm) :: bs, i, body => by
    rw [closeTelescope, ← closeTelescopeFO_eq bs (i + 1) body]
    simp only [closeTelescopeFO, closePisFromFO, abstractRangeFO_eq, abstractRange_zero,
      abstract1_closePisFromFO]

theorem closeLamsFO_eq :
    ∀ (bs : List (Expr md × BinderMeta)) (i : Nat) (body : Expr md),
      closeLamsFO bs i body = closeLams bs i body
  | [], i, body => by
    simp only [closeLamsFO, closeLamsFromFO, abstractRangeFO_eq, abstractRange_zero, closeLams]
  | (dom, bm) :: bs, i, body => by
    rw [closeLams, ← closeLamsFO_eq bs (i + 1) body]
    simp only [closeLamsFO, closeLamsFromFO, abstractRangeFO_eq, abstractRange_zero,
      abstract1_closeLamsFromFO]

theorem targetPiDomsWithFO_eq :
    ∀ (xs : List (Expr md)) (e : Expr md), targetPiDomsWithFO xs e = targetPiDomsWith xs e
  | [], _ => rfl
  | x :: xs, e => by
    cases e with
    | forallE d b _ =>
      rw [targetPiDomsWithFO, targetPiDomsWith, instantiate1FO_eq, targetPiDomsWithFO_eq xs]
      cases targetPiDomsWith xs (b.instantiate1 x 0) <;> rfl
    | _ => rfl

theorem classBindersFO_eq :
    ∀ xs : List (Expr md), classBindersFO xs = xs.map classBinder
  | [] => rfl
  | x :: xs => by rw [classBindersFO, classBindersFO_eq xs, List.map_cons]

theorem genBindersFO_eq (g : ClassGen md) :
    ∀ xs : List (Expr md), genBindersFO g xs = xs.map g.binder
  | [] => rfl
  | x :: xs => by rw [genBindersFO, genBindersFO_eq g xs, List.map_cons]

/-! ## A class's major, motive and inductive hypotheses -/

theorem classIsMotiveAtFO_fun (slots : List (ClassSlot md)) :
    classIsMotiveAtFO slots = fun s =>
      match slots[s]? with
      | some (ClassSlot.motive _) => true
      | _ => false := by
  funext s
  unfold classIsMotiveAtFO
  rcases slots[s]? with _ | (_ | _) <;> rfl

theorem motVarFO_eq (g : ClassGen md) (c : Nat) : motVarFO g c = g.motVar c := by
  unfold motVarFO ClassGen.motVar ClassRead.motiveSlot
  dsimp only
  rw [classMotivePosFO_eq g.slots _ (fun s => rfl), ← List.range_eq_range',
    classIsMotiveAtFO_fun]
  rfl

theorem majorFO_eq (g : ClassGen md) (c d : Nat) : majorFO g c d = g.major c d := by
  unfold majorFO ClassGen.major
  dsimp only
  simp only [instPisWithFO_eq, openPisAtFvarsFO_eq]
  osplit

theorem motiveTyFO_eq (g : ClassGen md) (c d : Nat) : motiveTyFO g c d = g.motiveTy c d := by
  unfold motiveTyFO ClassGen.motiveTy
  dsimp only
  simp only [majorFO_eq, classBindersFO_eq, closeTelescopeFO_eq]
  osplit

theorem ihPartsFO_eq (g : ClassGen md) (t tele : Nat) (w : Expr md) (d : Nat) :
    ihPartsFO g t tele w d = g.ihParts t tele w d := by
  unfold ihPartsFO ClassGen.ihParts
  dsimp only
  simp only [openPisAtFvarsFO_eq]
  osplit

theorem minorRecsFO_gen (kinds : List ClassField) (f : Nat → Option (Nat × Nat × Nat))
    (hf : ∀ i, f i = minorRecFO kinds i) :
    ∀ i n, minorRecsFO kinds i n = (List.range' i n).filterMap f
  | _, 0 => rfl
  | i, n + 1 => by
    rw [minorRecsFO, List.range'_succ, List.filterMap_cons, hf, minorRecsFO_gen kinds f hf (i + 1) n]
    cases minorRecFO kinds i <;> rfl

theorem minorIhsFO_gen (g : ClassGen md) (d nF : Nat) (fvs ws : List (Expr md))
    (recs : List (Nat × Nat × Nat)) (F : Nat → Option (Expr md × BinderMeta))
    (hF : ∀ l, F l = minorIhFO g d nF fvs ws recs l) :
    ∀ l n, minorIhsFO g d nF fvs ws recs l n = (List.range' l n).mapM F
  | _, 0 => rfl
  | l, n + 1 => by
    rw [minorIhsFO, List.range'_succ, List.mapM_cons, hF,
      minorIhsFO_gen g d nF fvs ws recs F hF (l + 1) n]
    cases minorIhFO g d nF fvs ws recs l with
    | none => rfl
    | some b =>
      dsimp only
      cases (List.range' (l + 1) n).mapM F <;> rfl

theorem minorTyFO_eq (g : ClassGen md) (c : Nat) (x : ClassCtor md) (d : Nat) :
    minorTyFO g c x d = g.minorTy c x d := by
  unfold minorTyFO ClassGen.minorTy
  dsimp only
  simp only [List.range_eq_range', openPisAtFvarsFO_eq, targetPiDomsWithFO_eq]
  cases openPisAtFvars x.nF x.tyD d with
  | none => rfl
  | some q =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases targetPiDomsWith q.1 x.tyN with
    | none => rfl
    | some ws =>
      simp only [Option.bind_some]
      rw [← minorRecsFO_gen x.kinds _ ?hf 0 x.nF,
        ← minorIhsFO_gen g d x.nF q.1 ws (minorRecsFO x.kinds 0 x.nF) _ ?hF 0]
      case hf => intro i; simp only [minorRecFO]; osplit
      case hF =>
        intro l
        simp only [minorIhFO, ihPartsFO_eq, genBindersFO_eq, closeTelescopeFO_eq, motVarFO_eq]
        osplit
      cases minorIhsFO g d x.nF q.1 ws (minorRecsFO x.kinds 0 x.nF) 0
          (minorRecsFO x.kinds 0 x.nF).length with
      | none => rfl
      | some ihs =>
        (simp only [Option.bind_some, genBindersFO_eq, closeTelescopeFO_eq, motVarFO_eq]) <;> rfl

/-! ## The prefix, the recursor type and the rules -/

theorem classCtorFindFO_eq (C : Key md) :
    ∀ xs : List (ClassCtor md), classCtorFindFO C xs = xs.find? (·.cv.name == C)
  | [] => rfl
  | x :: xs => by
    rw [classCtorFindFO, List.find?_cons, classCtorFindFO_eq C xs]
    cases x.cv.name == C <;> rfl

theorem motiveCountFO_gen (slots : List (ClassSlot md)) (p : Nat → Bool)
    (hp : ∀ s, p s = isMotiveDFO slots s) :
    ∀ s n, motiveCountFO slots s n = ((List.range' s n).filter p).length
  | _, 0 => rfl
  | s, n + 1 => by
    rw [motiveCountFO, List.range'_succ, List.filter_cons, hp, motiveCountFO_gen slots p hp (s + 1) n]
    cases isMotiveDFO slots s <;> rfl

theorem prefixSlotsFO_gen (g : ClassGen md) (F : Nat → Option (Expr md × BinderMeta))
    (hF : ∀ s, F s = prefixSlotFO g s) :
    ∀ s n, prefixSlotsFO g s n = (List.range' s n).mapM F
  | _, 0 => rfl
  | s, n + 1 => by
    rw [prefixSlotsFO, List.range'_succ, List.mapM_cons, hF, prefixSlotsFO_gen g F hF (s + 1) n]
    cases prefixSlotFO g s with
    | none => rfl
    | some b =>
      dsimp only
      cases (List.range' (s + 1) n).mapM F <;> rfl

theorem prefixBindersFO_eq (g : ClassGen md) : prefixBindersFO g = g.prefixBinders := by
  unfold prefixBindersFO ClassGen.prefixBinders
  dsimp only
  simp only [List.range_eq_range']
  rw [← prefixSlotsFO_gen g _ ?hF 0]
  case hF =>
    intro s
    unfold prefixSlotFO
    dsimp only
    rw [← motiveCountFO_gen g.slots _ ?hp 0 s]
    case hp => intro s'; simp only [isMotiveDFO]; cases g.slots.getD s' default <;> rfl
    simp only [motiveTyFO_eq, classCtorFindFO_eq, minorTyFO_eq]
    osplit
  cases prefixSlotsFO g 0 g.slots.length with
  | none => rfl
  | some slotBs => (simp only [genBindersFO_eq]) <;> rfl

theorem classGenRecTyFO_eq (g : ClassGen md) (c : Nat) : classGenRecTyFO g c = classGenRecTy g c := by
  unfold classGenRecTyFO classGenRecTy
  dsimp only
  simp only [majorFO_eq, genBindersFO_eq, closeTelescopeFO_eq, motVarFO_eq]
  osplit

theorem ruleSlotFO_gen (c : Nat) (C : Key md) (p : Nat × ClassSlot md → Bool)
    (hp : ∀ q, p q = ruleSlotPredFO c C q.2) :
    ∀ (s : Nat) (sls : List (ClassSlot md)),
      ruleSlotFO c C s sls = ((List.range' s sls.length).zip sls).find? p
  | _, [] => rfl
  | s, sl :: sls => by
    rw [ruleSlotFO, List.length_cons, List.range'_succ, List.zip_cons_cons, List.find?_cons, hp,
      ruleSlotFO_gen c C p hp (s + 1) sls]
    cases ruleSlotPredFO c C sl <;> rfl

theorem rulePvarsFO_eq (g : ClassGen md) :
    ∀ i n, rulePvarsFO g i n = (List.range' i n).map fun i =>
      if i < g.nP then g.params.getD i default else g.slotVar (i - g.nP)
  | _, 0 => rfl
  | i, n + 1 => by rw [rulePvarsFO, List.range'_succ, List.map_cons, rulePvarsFO_eq g (i + 1) n]

theorem classRecOfFO_eq (recCls : List Nat) (cvGs : List (ConstantVal md)) (t : Nat) :
    ∀ r n, classRecOfFO recCls cvGs t r n =
      ((List.range' r n).find? fun r => recCls.getD r 0 == t).map fun r => (cvGs.getD r default).name
  | _, 0 => rfl
  | r, n + 1 => by
    rw [classRecOfFO, List.range'_succ, List.find?_cons, classRecOfFO_eq recCls cvGs t (r + 1) n]
    cases recCls.getD r 0 == t <;> rfl

theorem classRecOfFO_classRecOf (recCls : List Nat) (cvGs : List (ConstantVal md)) (t : Nat) :
    classRecOfFO recCls cvGs t 0 cvGs.length = classRecOf recCls cvGs t := by
  rw [classRecOfFO_eq, classRecOf, List.range_eq_range']

theorem ruleIhsFO_gen (g : ClassGen md) (recCls : List Nat) (cvGs : List (ConstantVal md))
    (rlvls : List Level) (x : ClassCtor md) (rP : Nat) (fvs ws pvars : List (Expr md))
    (F : Nat → Option (Option (Expr md)))
    (hF : ∀ i, F i = ruleIhFO g recCls cvGs rlvls x rP fvs ws pvars i) :
    ∀ i n, ruleIhsFO g recCls cvGs rlvls x rP fvs ws pvars i n = (List.range' i n).filterMapM F
  | _, 0 => rfl
  | i, n + 1 => by
    rw [ruleIhsFO, List.range'_succ, List.filterMapM_cons, hF,
      ruleIhsFO_gen g recCls cvGs rlvls x rP fvs ws pvars F hF (i + 1) n]
    cases ruleIhFO g recCls cvGs rlvls x rP fvs ws pvars i with
    | none => rfl
    | some o =>
      dsimp only
      cases o <;> cases (List.range' (i + 1) n).filterMapM F <;> rfl

theorem classGenRuleFO_eq (g : ClassGen md) (recCls : List Nat) (cvGs : List (ConstantVal md))
    (rlvls : List Level) (c : Nat) (x : ClassCtor md) :
    classGenRuleFO g recCls cvGs rlvls c x = classGenRule g (classRecOf recCls cvGs) rlvls c x := by
  unfold classGenRuleFO classGenRule
  dsimp only
  simp only [List.range_eq_range', openPisAtFvarsFO_eq, targetPiDomsWithFO_eq]
  rw [← ruleSlotFO_gen c x.cv.name _ ?hp 0 g.slots]
  case hp => intro q; rcases q with ⟨_, sl⟩; cases sl <;> rfl
  cases ruleSlotFO c x.cv.name 0 g.slots with
  | none => rfl
  | some sq =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases openPisAtFvars x.nF x.tyD g.pre.length with
    | none => rfl
    | some q =>
      simp only [Option.bind_some]
      cases targetPiDomsWith q.1 x.tyN with
      | none => rfl
      | some ws =>
        simp only [Option.bind_some]
        rw [← rulePvarsFO_eq g 0 g.pre.length,
          ← ruleIhsFO_gen g recCls cvGs rlvls x g.pre.length q.1 ws (rulePvarsFO g 0 g.pre.length)
            _ ?hF 0 x.nF]
        case hF =>
          intro i
          simp only [ruleIhFO, ihPartsFO_eq, classRecOfFO_classRecOf, closeLamsFO_eq,
            genBindersFO_eq]
          osplit
        cases ruleIhsFO g recCls cvGs rlvls x g.pre.length q.1 ws (rulePvarsFO g 0 g.pre.length)
            0 x.nF with
        | none => rfl
        | some ihs => (simp only [Option.bind_some, closeLamsFO_eq, genBindersFO_eq]) <;> rfl

/-! ## Class data -/

theorem classMinorHitsFO_gen (slots : List (ClassSlot md)) (c : Nat) (C : Key md)
    (f : Nat → Option (Nat × List (Nat × Nat))) (hf : ∀ s, f s = classMinorHitFO slots c C s) :
    ∀ s n, classMinorHitsFO slots c C s n = (List.range' s n).filterMap f
  | _, 0 => rfl
  | s, n + 1 => by
    rw [classMinorHitsFO, List.range'_succ, List.filterMap_cons, hf,
      classMinorHitsFO_gen slots c C f hf (s + 1) n]
    cases classMinorHitFO slots c C s <;> rfl

theorem classMinorSlotFO_eq (rd : ClassRead md) (c : Nat) (C : Key md) :
    classMinorSlotFO rd c C = classMinorSlot (m := SilentM md) rd c C := by
  unfold classMinorSlotFO classMinorSlot
  dsimp only
  simp only [List.range_eq_range']
  rw [← classMinorHitsFO_gen rd.slots c C _ ?hf 0]
  case hf => intro s; simp only [classMinorHitFO]; rcases rd.slots[s]? with _ | (_ | _) <;> rfl
  rcases classMinorHitsFO rd.slots c C 0 rd.slots.length with _ | ⟨q, _ | _⟩ <;> rfl

theorem ihsAtFO_eq (i : Nat) : ∀ ihs : List (Nat × Nat), ihsAtFO i ihs = ihs.filter (·.1 == i)
  | [] => rfl
  | q :: qs => by
    rw [ihsAtFO, List.filter_cons, ihsAtFO_eq i qs]

theorem classFieldsOfFO_eq (p : BlockShape md) (ctor : Key md) (ihs : List (Nat × Nat)) :
    ∀ (i : Nat) (fs : List (Expr md)),
      classFieldsOfFO p.memberNames ihs i fs = classFieldsOf (m := SilentM md) p ctor ihs i fs
  | _, [] => rfl
  | i, f :: fs => by
    rw [classFieldsOfFO, classFieldsOf, nestOccFO_eq, ← ihsAtFO_eq]
    cases f.fvarTypeD.nestOcc p.memberNames 0 0 <;>
      rcases ihsAtFO i ihs with _ | ⟨⟨_, t⟩, _ | _⟩ <;>
      first
      | rfl
      | (dsimp only
         rw [classFieldsOfFO_eq p ctor ihs (i + 1) fs]
         cases classFieldsOf (m := SilentM md) p ctor ihs (i + 1) fs with
         | error u => cases u; rfl
         | ok _ => rfl)

theorem nfsOfCtorFO_eq (C : Key md) :
    ∀ es : List (NestCtorNf md), nfsOfCtorFO C es = es.filter (·.ctor == C)
  | [] => rfl
  | e :: es => by rw [nfsOfCtorFO, List.filter_cons, nfsOfCtorFO_eq C es]

theorem targetCtorAtFO_eq (M : TargetMajor md) (c : ConstantVal md) :
    targetCtorAtFO M c = targetCtorAt M c := by
  unfold targetCtorAtFO targetCtorAt
  cases M.member <;> simp only [exprInstLevelParamsFO_eq]

theorem classFormerTyFO_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (cvTas : List (ConstantVal md)) (M : TargetMajor md) :
    classFormerTyFO trie cvTas M = classFormerTy (m := SilentM md) (mkFEnv env) cvTas M := by
  unfold classFormerTyFO classFormerTy
  rw [hag, mkFEnv_find?]
  cases M.member with
  | some _ => rfl
  | none =>
    dsimp only
    rcases env.find? M.ind with _ | (_ | _ | _ | _ | ⟨cv, _⟩ | _ | _ | _) <;>
      simp only [exprInstLevelParamsFO_eq] <;> rfl

theorem classFormerTysFO_eq {trie : FinalTrie md} {env : Env md}
    (hag : EnvAgree trie 0 env) (cvTas : List (ConstantVal md)) :
    ∀ Ms : List (TargetMajor md),
      classFormerTysFO trie cvTas Ms = Ms.mapM (classFormerTy (m := SilentM md) (mkFEnv env) cvTas)
  | [] => rfl
  | M :: Ms => by
    rw [classFormerTysFO, List.mapM_cons, classFormerTyFO_eq hag, classFormerTysFO_eq hag cvTas Ms]
    cases classFormerTy (m := SilentM md) (mkFEnv env) cvTas M with
    | error u => cases u; rfl
    | ok _ =>
      cases Ms.mapM (classFormerTy (m := SilentM md) (mkFEnv env) cvTas) with
      | error u => cases u; rfl
      | ok _ => rfl

theorem cvTypesFO_eq : ∀ cvs : List (ConstantVal md), cvTypesFO cvs = cvs.map (·.type)
  | [] => rfl
  | cv :: cvs => by rw [cvTypesFO, cvTypesFO_eq cvs, List.map_cons]

theorem anyOutsideFO_eq : ∀ Ms : List (TargetMajor md), anyOutsideFO Ms = Ms.any (·.member.isNone)
  | [] => rfl
  | M :: Ms => by rw [anyOutsideFO, anyOutsideFO_eq Ms, List.any_cons]

theorem minorCountFO_eq :
    ∀ sls : List (ClassSlot md), minorCountFO sls = (sls.filter ClassSlot.isMinor).length
  | [] => rfl
  | sl :: sls => by
    rw [minorCountFO, List.filter_cons, minorCountFO_eq sls]
    cases sl.isMinor <;> rfl

theorem lengthsSumFO_eq :
    ∀ xss : List (List (ClassCtor md)), lengthsSumFO xss = (xss.map List.length).sum
  | [] => rfl
  | xs :: xss => by rw [lengthsSumFO, lengthsSumFO_eq xss, List.map_cons, List.sum_cons]

end Ix.Kernel.BlockFast
