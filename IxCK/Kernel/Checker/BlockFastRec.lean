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

/-- `closePisFromFO` (`IxCK/Kernel/Checker/BlockFastPos.lean`) with λ binders. -/
def closeLamsFromFO (i : Nat) : Nat → List (Expr md × BinderMeta) → Expr md → Expr md
  | j, [], body => abstractRangeFO body i j 0
  | j, (dom, bm) :: bs, body =>
    .lam (abstractRangeFO dom i j 0) (closeLamsFromFO i (j + 1) bs body) bm

/-- First-order `closeLams`. -/
def closeLamsFO (bs : List (Expr md × BinderMeta)) (i : Nat) (body : Expr md) : Expr md :=
  closeLamsFromFO i 0 bs body

/-- `targetPiDomsWith` one binder at a time, each argument instantiated into the rest in its own
pass. -/
def targetPiDomsWithStepFO : List (Expr md) → Expr md → Option (List (Expr md))
  | [], _ => some []
  | x :: xs, e =>
    match e with
    | .forallE d b _ =>
      match targetPiDomsWithStepFO xs (instantiate1FO b x 0) with
      | some ds => some (d :: ds)
      | none => none
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
    | .app _ _ => none | .lam _ _ _ => none | .letE _ _ _ _ => none | .lit _ => none
    | .proj _ _ _ => none

/-- The domains of one syntactic Π per argument, each instantiated in one pass with the
arguments before it (`acc`, innermost first). -/
def targetPiDomsPeelFO : List (Expr md) → List (Expr md) → Expr md → Option (List (Expr md))
  | _, [], _ => some []
  | acc, x :: xs, e =>
    match e with
    | .forallE d b _ =>
      match targetPiDomsPeelFO (x :: acc) xs b with
      | some ds => some (instantiateListClosedFO d acc 0 :: ds)
      | none => none
    | .bvar _ => none | .fvar _ _ => none | .sort _ => none | .const _ _ => none
    | .app _ _ => none | .lam _ _ _ => none | .letE _ _ _ _ => none | .lit _ => none
    | .proj _ _ _ => none

/-- First-order `targetPiDomsWith`: when the arguments are closed and the term has a syntactic Π
per argument, each domain instantiated in one pass; otherwise one binder at a time. -/
def targetPiDomsWithFO (xs : List (Expr md)) (e : Expr md) : Option (List (Expr md)) :=
  match (if allBVarClosedFO xs then targetPiDomsPeelFO [] xs e else none) with
  | some ds => some ds
  | none => targetPiDomsWithStepFO xs e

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
    | some q => some (q.1, Expr.mkAppN (.const ci.ind ci.lvls) (ci.ds ++ q.1))

/-- First-order `g.motiveTy c d`. -/
def motiveTyFO (g : ClassGen md) (c d : Nat) : Option (Expr md) :=
  match majorFO g c d with
  | none => none
  | some q =>
    some (closeTelescopeFO (classBindersFO q.1) d (.forallE q.2 (.sort g.elim) default))

/-- First-order `g.ihParts t tele w d`. -/
def ihPartsFO (g : ClassGen md) (t tele : Nat) (w : Expr md) (d : Nat) :
    Option (List (Expr md) × List (Expr md)) :=
  match openPisAtFvarsFO tele w d with
  | none => none
  | some q => some (q.1, q.2.getAppArgs.drop (g.cls.getD t default).nPc)

/-- Field `i` with its class and telescope length, when it is recursive. -/
def minorRecFO (kinds : List ClassField) (i : Nat) : Option (Nat × Nat × Nat) :=
  match kinds.getD i .ordinary with
  | .recursive t tele => some (i, t, tele)
  | .ordinary => none

/-- First-order `(List.range' i n).filterMap (minorRecFO kinds)`. -/
def minorRecsFO (kinds : List ClassField) : Nat → Nat → List (Nat × Nat × Nat)
  | _, 0 => []
  | i, n + 1 =>
    match minorRecFO kinds i with
    | some r => r :: minorRecsFO kinds (i + 1) n
    | none => minorRecsFO kinds (i + 1) n

/-- The inductive hypothesis of the `l`-th recursive field of a minor premise at depth `d`. -/
def minorIhFO (g : ClassGen md) (d nF : Nat) (fvs ws : List (Expr md))
    (recs : List (Nat × Nat × Nat)) (l : Nat) : Option (Expr md × BinderMeta) :=
  let r := recs.getD l default
  let e := d + nF + l
  match ihPartsFO g r.2.1 r.2.2 (ws.getD r.1 default) e with
  | none => none
  | some q =>
    some (closeTelescopeFO (genBindersFO g q.1) e
      (Expr.mkAppN (motVarFO g r.2.1) (q.2 ++ [Expr.mkAppN (fvs.getD r.1 default) q.1])), g.bm)

/-- First-order `(List.range' l n).mapM (minorIhFO g d nF fvs ws recs)`. -/
def minorIhsFO (g : ClassGen md) (d nF : Nat) (fvs ws : List (Expr md))
    (recs : List (Nat × Nat × Nat)) : Nat → Nat → Option (List (Expr md × BinderMeta))
  | _, 0 => some []
  | l, n + 1 =>
    match minorIhFO g d nF fvs ws recs l with
    | none => none
    | some b =>
      match minorIhsFO g d nF fvs ws recs (l + 1) n with
      | none => none
      | some rest => some (b :: rest)

/-- First-order `g.minorTy c x d`. -/
def minorTyFO (g : ClassGen md) (c : Nat) (x : ClassCtor md) (d : Nat) : Option (Expr md) :=
  let ci := g.cls.getD c default
  match openPisAtFvarsFO x.nF x.tyD d with
  | none => none
  | some q =>
    match targetPiDomsWithFO q.1 x.tyN with
    | none => none
    | some ws =>
      let recs := minorRecsFO x.kinds 0 x.nF
      match minorIhsFO g d x.nF q.1 ws recs 0 recs.length with
      | none => none
      | some ihs =>
        let concl := Expr.mkAppN (motVarFO g c)
          (q.2.getAppArgs.drop ci.nPc ++ [Expr.mkAppN (.const x.cv.name ci.lvls) (ci.ds ++ q.1)])
        some (closeTelescopeFO (genBindersFO g q.1 ++ ihs) d concl)

/-! ## The prefix, the recursor type and the rules -/

/-- First-order `xs.find? (·.cv.name == C)`. -/
def classCtorFindFO (C : Key md) : List (ClassCtor md) → Option (ClassCtor md)
  | [] => none
  | x :: xs => if x.cv.name == C then some x else classCtorFindFO C xs

/-- Is prefix slot `s` a motive, read at `slots.getD s default`? -/
def isMotiveDFO (slots : List (ClassSlot md)) (s : Nat) : Bool :=
  match slots.getD s default with
  | .motive _ => true
  | .minor _ _ _ => false

/-- First-order `((List.range' s n).filter (isMotiveDFO slots)).length`. -/
def motiveCountFO (slots : List (ClassSlot md)) : Nat → Nat → Nat
  | _, 0 => 0
  | s, n + 1 =>
    if isMotiveDFO slots s then motiveCountFO slots (s + 1) n + 1 else motiveCountFO slots (s + 1) n

/-- The binder of prefix slot `s`. -/
def prefixSlotFO (g : ClassGen md) (s : Nat) : Option (Expr md × BinderMeta) :=
  let d := g.nP + s
  match g.slots.getD s default with
  | .motive _ =>
    match motiveTyFO g (motiveCountFO g.slots 0 s) d with
    | none => none
    | some ty => some (ty, g.bm)
  | .minor c C _ =>
    match classCtorFindFO C (g.ctors.getD c []) with
    | none => none
    | some x =>
      match minorTyFO g c x d with
      | none => none
      | some ty => some (ty, g.bm)

/-- First-order `(List.range' s n).mapM (prefixSlotFO g)`. -/
def prefixSlotsFO (g : ClassGen md) : Nat → Nat → Option (List (Expr md × BinderMeta))
  | _, 0 => some []
  | s, n + 1 =>
    match prefixSlotFO g s with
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
  | some q =>
    let t : Expr md := .fvar (rP + q.1.length) q.2
    some (closeTelescopeFO (pre ++ genBindersFO g q.1 ++ [(q.2, g.bm)]) 0
      (Expr.mkAppN (motVarFO g c) (q.1 ++ [t])))

/-- Is `sl` the minor premise slot of class `c`'s constructor `C`? -/
def ruleSlotPredFO (c : Nat) (C : Key md) (sl : ClassSlot md) : Bool :=
  match sl with
  | .minor c' C' _ => c' == c && C' == C
  | .motive _ => false

/-- First-order `((List.range' s sls.length).zip sls).find? (ruleSlotPredFO c C ·.2)`. -/
def ruleSlotFO (c : Nat) (C : Key md) : Nat → List (ClassSlot md) → Option (Nat × ClassSlot md)
  | _, [] => none
  | s, sl :: sls => if ruleSlotPredFO c C sl then some (s, sl) else ruleSlotFO c C (s + 1) sls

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

/-- The inductive hypothesis a rule passes for field `i`, the callee of a call at class `t` read
by `classRecOfFO recCls cvGs t 0 cvGs.length`; `some none` at an ordinary field. -/
def ruleIhFO (g : ClassGen md) (recCls : List Nat) (cvGs : List (ConstantVal md))
    (rlvls : List Level) (x : ClassCtor md) (rP : Nat) (fvs ws pvars : List (Expr md)) (i : Nat) :
    Option (Option (Expr md)) :=
  match x.kinds.getD i .ordinary with
  | .ordinary => some none
  | .recursive t tele =>
    let f := fvs.getD i default
    match ihPartsFO g t tele (ws.getD i default) (rP + x.nF) with
    | none => none
    | some q =>
      match classRecOfFO recCls cvGs t 0 cvGs.length with
      | none => none
      | some r =>
        some (some (closeLamsFO (genBindersFO g q.1) (rP + x.nF)
          (Expr.mkAppN (.const r rlvls) (pvars ++ q.2 ++ [Expr.mkAppN f q.1]))))

/-- First-order `(List.range' i n).filterMapM (ruleIhFO g recCls cvGs rlvls x rP fvs ws pvars)`. -/
def ruleIhsFO (g : ClassGen md) (recCls : List Nat) (cvGs : List (ConstantVal md))
    (rlvls : List Level) (x : ClassCtor md) (rP : Nat) (fvs ws pvars : List (Expr md)) :
    Nat → Nat → Option (List (Expr md))
  | _, 0 => some []
  | i, n + 1 =>
    match ruleIhFO g recCls cvGs rlvls x rP fvs ws pvars i with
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
  | some sq =>
    match openPisAtFvarsFO x.nF x.tyD rP with
    | none => none
    | some q =>
      match targetPiDomsWithFO q.1 x.tyN with
      | none => none
      | some ws =>
        let pvars := rulePvarsFO g 0 rP
        match ruleIhsFO g recCls cvGs rlvls x rP q.1 ws pvars 0 x.nF with
        | none => none
        | some ihs =>
          some (closeLamsFO (pre ++ genBindersFO g q.1) 0
            (Expr.mkAppN (g.slotVar sq.1) (q.1 ++ ihs)))

/-! ## Class data -/

/-- Slot `s` with its inductive hypotheses, when it is the minor premise of class `c`'s
constructor `C` (read at `slots[s]?`). -/
def classMinorHitFO (slots : List (ClassSlot md)) (c : Nat) (C : Key md) (s : Nat) :
    Option (Nat × List (Nat × Nat)) :=
  match slots[s]? with
  | some (.minor c' C' ihs) => if c' == c && C' == C then some (s, ihs) else none
  | some (.motive _) => none
  | none => none

/-- The slots from position `s` on that are the minor premise of class `c`'s constructor `C`,
with their inductive hypotheses: `(List.range' s n).filterMap (classMinorHitFO slots c C)` read
by walking the slots once. -/
def classMinorWalkFO (c : Nat) (C : Key md) :
    Nat → List (ClassSlot md) → List (Nat × List (Nat × Nat))
  | _, [] => []
  | s, .minor c' C' ihs :: rest =>
    if c' == c && C' == C then (s, ihs) :: classMinorWalkFO c C (s + 1) rest
    else classMinorWalkFO c C (s + 1) rest
  | s, .motive _ :: rest => classMinorWalkFO c C (s + 1) rest

/-- First-order `classMinorSlot rd c C`. -/
def classMinorSlotFO (rd : ClassRead md) (c : Nat) (C : Key md) :
    SilentM md (Nat × List (Nat × Nat)) :=
  match classMinorWalkFO c C 0 rd.slots with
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
