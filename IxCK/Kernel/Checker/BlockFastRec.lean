module

public import IxCK.Kernel.Checker.BlockFastPos

@[expose] public section

/-!
# First-order uniform installer: the recursor builders

Concrete copies of the parts of the generated recursor stage (`IxCK/Kernel/Inductives/GenRec.lean`)
that build terms and read class data without calling the core: the telescope closers, a
class's major and motive type, the inductive hypotheses, the minor premise types, the prefix
binders, the generated recursor type and rules, the minor premise slot, the field kinds, the
class former types and the recursor a call names.  Each list combinator over a closure is a
named recursion.  The equalities are in `IxCK/Kernel/Verify/BlockFastRec.lean`.
-/

namespace Ix.Kernel

variable {md : Mode}

/-! ## Telescopes -/

/-- First-order `closeTelescope`. -/
def closeTelescopeFO : List (Expr md × BinderMeta) → Nat → Expr md → Expr md
  | [], _, body => body
  | (dom, bm) :: bs, i, body => .forallE dom (abstract1FO (closeTelescopeFO bs (i + 1) body) i 0) bm

/-- First-order `closeLams`. -/
def closeLamsFO : List (Expr md × BinderMeta) → Nat → Expr md → Expr md
  | [], _, body => body
  | (dom, bm) :: bs, i, body => .lam dom (abstract1FO (closeLamsFO bs (i + 1) body) i 0) bm

/-- First-order `targetPiDomsWith`. -/
def targetPiDomsWithFO : List (Expr md) → Expr md → Option (List (Expr md))
  | [], _ => some []
  | x :: xs, e =>
    match e with
    | .forallE d b _ =>
      match targetPiDomsWithFO xs (instantiate1FO b x 0) with
      | some ds => some (d :: ds)
      | none => none
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
    | .app _ _ => none | .lam _ _ _ => none | .letE _ _ _ _ => none | .lit _ => none
    | .proj _ _ _ => none

/-- First-order `xs.map classBinder`. -/
def classBindersFO : List (Expr md) → List (Expr md × BinderMeta)
  | [] => []
  | x :: xs => classBinder x :: classBindersFO xs

/-- First-order `xs.map g.binder`. -/
def genBindersFO (g : ClassGen md) : List (Expr md) → List (Expr md × BinderMeta)
  | [] => []
  | x :: xs => g.binder x :: genBindersFO g xs

/-! ## A class's major, motive and inductive hypotheses -/

/-- First-order `g.motVar c`. -/
def motVarFO (g : ClassGen md) (c : Nat) : Expr md :=
  g.slotVar (((classMotivePosFO g.slots 0 g.slots.length)[c]?).getD 0)

/-- First-order `g.major c d`. -/
def majorFO (g : ClassGen md) (c d : Nat) : Option (List (Expr md) × Expr md) :=
  let ci := g.cls.getD c default
  match instPisWithFO ci.ds (g.formerTys.getD c default) with
  | none => none
  | some ty =>
    match openPisAtFvarsFO ci.nIdx ty d with
    | none => none
    | some (ifs, _) => some (ifs, Expr.mkAppN (.const ci.ind ci.lvls) (ci.ds ++ ifs))

/-- First-order `g.motiveTy c d`. -/
def motiveTyFO (g : ClassGen md) (c d : Nat) : Option (Expr md) :=
  match majorFO g c d with
  | none => none
  | some (ifs, maj) =>
    some (closeTelescopeFO (classBindersFO ifs) d (.forallE maj (.sort g.elim) default))

/-- First-order `g.ihParts t tele w d`. -/
def ihPartsFO (g : ClassGen md) (t tele : Nat) (w : Expr md) (d : Nat) :
    Option (List (Expr md) × List (Expr md)) :=
  match openPisAtFvarsFO tele w d with
  | none => none
  | some (xs, leaf) => some (xs, leaf.getAppArgs.drop (g.cls.getD t default).nPc)

/-- First-order `(List.range' i n).filterMap` of a constructor's recursive fields. -/
def minorRecsFO (kinds : List ClassField) : Nat → Nat → List (Nat × Nat × Nat)
  | _, 0 => []
  | i, n + 1 =>
    match kinds.getD i .ordinary with
    | .recursive t tele => (i, t, tele) :: minorRecsFO kinds (i + 1) n
    | .ordinary => minorRecsFO kinds (i + 1) n

/-- First-order `(List.range' l n).mapM` of a minor premise's inductive hypotheses. -/
def minorIhsFO (g : ClassGen md) (d nF : Nat) (fvs ws : List (Expr md))
    (recs : List (Nat × Nat × Nat)) : Nat → Nat → Option (List (Expr md × BinderMeta))
  | _, 0 => some []
  | l, n + 1 =>
    let (i, t, tele) := recs.getD l default
    let e := d + nF + l
    match ihPartsFO g t tele (ws.getD i default) e with
    | none => none
    | some (xs, idx) =>
      match minorIhsFO g d nF fvs ws recs (l + 1) n with
      | none => none
      | some rest =>
        some ((closeTelescopeFO (genBindersFO g xs) e
          (Expr.mkAppN (motVarFO g t) (idx ++ [Expr.mkAppN (fvs.getD i default) xs])), g.bm) :: rest)

/-- First-order `g.minorTy c x d`. -/
def minorTyFO (g : ClassGen md) (c : Nat) (x : ClassCtor md) (d : Nat) : Option (Expr md) :=
  let ci := g.cls.getD c default
  match openPisAtFvarsFO x.nF x.tyD d with
  | none => none
  | some (fvs, res) =>
    match targetPiDomsWithFO fvs x.tyN with
    | none => none
    | some ws =>
      let recs := minorRecsFO x.kinds 0 x.nF
      match minorIhsFO g d x.nF fvs ws recs 0 recs.length with
      | none => none
      | some ihs =>
        let concl := Expr.mkAppN (motVarFO g c)
          (res.getAppArgs.drop ci.nPc ++ [Expr.mkAppN (.const x.cv.name ci.lvls) (ci.ds ++ fvs)])
        some (closeTelescopeFO (genBindersFO g fvs ++ ihs) d concl)

/-! ## The prefix, the recursor type and the rules -/

/-- First-order `xs.find? (·.cv.name == C)`. -/
def classCtorFindFO (C : Key md) : List (ClassCtor md) → Option (ClassCtor md)
  | [] => none
  | x :: xs => if x.cv.name == C then some x else classCtorFindFO C xs

/-- First-order `(List.range' s n).mapM` of the prefix slots' binders. -/
def prefixSlotsFO (g : ClassGen md) : Nat → Nat → Option (List (Expr md × BinderMeta))
  | _, 0 => some []
  | s, n + 1 =>
    let d := g.nP + s
    let hd : Option (Expr md × BinderMeta) :=
      match g.slots.getD s default with
      | .motive _ =>
        match motiveTyFO g (classMotivePosFO g.slots 0 s).length d with
        | none => none
        | some ty => some (ty, g.bm)
      | .minor c C _ =>
        match classCtorFindFO C (g.ctors.getD c []) with
        | none => none
        | some x =>
          match minorTyFO g c x d with
          | none => none
          | some ty => some (ty, g.bm)
    match hd with
    | none => none
    | some b =>
      match prefixSlotsFO g (s + 1) n with
      | none => none
      | some rest => some (b :: rest)

/-- First-order `g.prefixBinders`. -/
def prefixBindersFO (g : ClassGen md) : Option (List (Expr md × BinderMeta)) :=
  match prefixSlotsFO g 0 g.slots.length with
  | none => none
  | some slotBs => some (genBindersFO g g.params ++ slotBs)

/-- First-order `classGenRecTy g c`. -/
def classGenRecTyFO (g : ClassGen md) (c : Nat) : Option (Expr md) :=
  let pre := g.pre
  let rP := pre.length
  match majorFO g c rP with
  | none => none
  | some (ifs, maj) =>
    let t : Expr md := .fvar (rP + ifs.length) maj
    some (closeTelescopeFO (pre ++ genBindersFO g ifs ++ [(maj, g.bm)]) 0
      (Expr.mkAppN (motVarFO g c) (ifs ++ [t])))

/-- First-order `(List.range' s n).zip slots |>.find?` of the minor premise slot of class `c`'s
constructor `C`. -/
def ruleSlotFO (c : Nat) (C : Key md) : Nat → List (ClassSlot md) → Option (Nat × ClassSlot md)
  | _, [] => none
  | s, sl :: sls =>
    match sl with
    | .minor c' C' _ =>
      if c' == c && C' == C then some (s, sl) else ruleSlotFO c C (s + 1) sls
    | .motive _ => ruleSlotFO c C (s + 1) sls

/-- First-order `(List.range' i n).map` of a rule's prefix variables. -/
def rulePvarsFO (g : ClassGen md) : Nat → Nat → List (Expr md)
  | _, 0 => []
  | i, n + 1 =>
    (if i < g.nP then g.params.getD i default else g.slotVar (i - g.nP)) :: rulePvarsFO g (i + 1) n

/-- First-order `classRecOf recCls cvGs t`, from recursor `r` on (`n` left). -/
def classRecOfFO (recCls : List Nat) (cvGs : List (ConstantVal md)) (t : Nat) :
    Nat → Nat → Option (Key md)
  | _, 0 => none
  | r, n + 1 =>
    if recCls.getD r 0 == t then some (cvGs.getD r default).name
    else classRecOfFO recCls cvGs t (r + 1) n

/-- First-order `(List.range' i n).filterMapM` of a rule's inductive hypotheses, the callee of a
call at class `t` read by `classRecOfFO recCls cvGs t 0 cvGs.length`. -/
def ruleIhsFO (g : ClassGen md) (recCls : List Nat) (cvGs : List (ConstantVal md))
    (rlvls : List Level) (x : ClassCtor md) (rP : Nat) (fvs ws pvars : List (Expr md)) :
    Nat → Nat → Option (List (Expr md))
  | _, 0 => some []
  | i, n + 1 =>
    let hd : Option (Option (Expr md)) :=
      match x.kinds.getD i .ordinary with
      | .ordinary => some none
      | .recursive t tele =>
        let f := fvs.getD i default
        match ihPartsFO g t tele (ws.getD i default) (rP + x.nF) with
        | none => none
        | some (xs, idx) =>
          match classRecOfFO recCls cvGs t 0 cvGs.length with
          | none => none
          | some r =>
            some (some (closeLamsFO (genBindersFO g xs) (rP + x.nF)
              (Expr.mkAppN (.const r rlvls) (pvars ++ idx ++ [Expr.mkAppN f xs]))))
    match hd with
    | none => none
    | some o =>
      match ruleIhsFO g recCls cvGs rlvls x rP fvs ws pvars (i + 1) n with
      | none => none
      | some rest =>
        match o with
        | some b => some (b :: rest)
        | none => some rest

/-- First-order `classGenRule g (classRecOf recCls cvGs) rlvls c x`. -/
def classGenRuleFO (g : ClassGen md) (recCls : List Nat) (cvGs : List (ConstantVal md))
    (rlvls : List Level) (c : Nat) (x : ClassCtor md) : Option (Expr md) :=
  let pre := g.pre
  let rP := pre.length
  match ruleSlotFO c x.cv.name 0 g.slots with
  | none => none
  | some (s, _) =>
    match openPisAtFvarsFO x.nF x.tyD rP with
    | none => none
    | some (fvs, _) =>
      match targetPiDomsWithFO fvs x.tyN with
      | none => none
      | some ws =>
        let pvars := rulePvarsFO g 0 rP
        match ruleIhsFO g recCls cvGs rlvls x rP fvs ws pvars 0 x.nF with
        | none => none
        | some ihs =>
          some (closeLamsFO (pre ++ genBindersFO g fvs) 0 (Expr.mkAppN (g.slotVar s) (fvs ++ ihs)))

/-! ## Class data -/

/-- First-order `(List.range' s n).filterMap` of the minor premise slots of class `c`'s
constructor `C`, read at `slots[s]?`. -/
def classMinorHitsFO (slots : List (ClassSlot md)) (c : Nat) (C : Key md) :
    Nat → Nat → List (Nat × List (Nat × Nat))
  | _, 0 => []
  | s, n + 1 =>
    match slots[s]? with
    | some (.minor c' C' ihs) =>
      if c' == c && C' == C then (s, ihs) :: classMinorHitsFO slots c C (s + 1) n
      else classMinorHitsFO slots c C (s + 1) n
    | some (.motive _) => classMinorHitsFO slots c C (s + 1) n
    | none => classMinorHitsFO slots c C (s + 1) n

/-- First-order `classMinorSlot rd c C`. -/
def classMinorSlotFO (rd : ClassRead md) (c : Nat) (C : Key md) :
    SilentM md (Nat × List (Nat × Nat)) :=
  match classMinorHitsFO rd.slots c C 0 rd.slots.length with
  | [x] => .ok x
  | _ => .error ()

/-- First-order `ihs.filter (·.1 == i)`. -/
def ihsAtFO (i : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | q :: qs => if q.1 == i then q :: ihsAtFO i qs else ihsAtFO i qs

/-- First-order `classFieldsOf p ctor ihs`, the members' names `names`. -/
def classFieldsOfFO (names : List (Key md)) (ihs : List (Nat × Nat)) :
    Nat → List (Expr md) → SilentM md (List ClassField)
  | _, [] => .ok []
  | i, f :: fs =>
    let w := f.fvarTypeD
    let k' : SilentM md ClassField :=
      match nestOccFO names 0 0 w, ihsAtFO i ihs with
      | false, [] => .ok .ordinary
      | true, [(_, t)] => .ok (.recursive t w.piBinders.1.length)
      | _, _ => .error ()
    match k' with
    | .error _ => .error ()
    | .ok k =>
      match classFieldsOfFO names ihs (i + 1) fs with
      | .error _ => .error ()
      | .ok ks => .ok (k :: ks)

/-- First-order `nfs.filter (·.ctor == C)`. -/
def nfsOfCtorFO (C : Key md) : List (NestCtorNf md) → List (NestCtorNf md)
  | [] => []
  | e :: es => if e.ctor == C then e :: nfsOfCtorFO C es else nfsOfCtorFO C es

/-- First-order `targetCtorAt M c`. -/
def targetCtorAtFO (M : TargetMajor md) (c : ConstantVal md) : Expr md :=
  match M.member with
  | some _ => c.type
  | none => exprInstLevelParamsFO c.levelParams M.lvls c.type

/-- First-order `classFormerTy fe cvTas M` at the lookup of `trie`. -/
def classFormerTyFO (trie : FinalTrie md) (cvTas : List (ConstantVal md)) (M : TargetMajor md) :
    SilentM md (Expr md) :=
  match M.member with
  | some t => .ok (cvTas.getD t default).type
  | none =>
    match indexedFind? trie 0 M.ind with
    | some (.indInfo cv _) => .ok (exprInstLevelParamsFO cv.levelParams M.lvls cv.type)
    | _ => .error ()

/-- First-order `Ms.mapM (classFormerTy fe cvTas)`. -/
def classFormerTysFO (trie : FinalTrie md) (cvTas : List (ConstantVal md)) :
    List (TargetMajor md) → SilentM md (List (Expr md))
  | [] => .ok []
  | M :: Ms =>
    match classFormerTyFO trie cvTas M with
    | .error _ => .error ()
    | .ok ty =>
      match classFormerTysFO trie cvTas Ms with
      | .error _ => .error ()
      | .ok tys => .ok (ty :: tys)

/-- First-order `cvs.map (·.type)`. -/
def cvTypesFO : List (ConstantVal md) → List (Expr md)
  | [] => []
  | cv :: cvs => cv.type :: cvTypesFO cvs

/-- First-order `Ms.any (·.member.isNone)`. -/
def anyOutsideFO : List (TargetMajor md) → Bool
  | [] => false
  | M :: Ms => M.member.isNone || anyOutsideFO Ms

/-- First-order `(slots.filter ClassSlot.isMinor).length`. -/
def minorCountFO : List (ClassSlot md) → Nat
  | [] => 0
  | sl :: sls => if sl.isMinor then minorCountFO sls + 1 else minorCountFO sls

/-- First-order `(xss.map List.length).sum`. -/
def lengthsSumFO : List (List (ClassCtor md)) → Nat
  | [] => 0
  | xs :: xss => xs.length + lengthsSumFO xss

end Ix.Kernel
