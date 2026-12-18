module

public import IxCK.Kernel.Inductives.RecCheck
public import IxCK.Kernel.Inductives.NestedAux

@[expose] public section

/-!
# Generated recursor stage with Gate G3, G4, G5, G7 (`GenRec`)

Ported from `con-leche` `7efab4142:ConLeche/Kernel/Inductives/GenRec.lean`
with Gate G (`R30 §1`):
* **Gate G3**: `checkBlockClasses` computes Lean's exact ordered auxiliary list
  `A_L` via `computeAuxClasses` and checks that the stream's motive classes equal
  `[members 0..k-1] ++ A_L` as an ordered list (declining on Gate G3 hazard 2).
* **Gate G4**: `classFieldsOf` derives every recursive/nested field's target
  class directly from Lean's `auxTargetClassIdx?` on the walked field type
  (rather than trusting defeq-matched minor-premise IH targets from `ClassRead`).
* **Gate G5**: `genRecCheck` enforces Lean's exact **two-way**
  `blockElimOnlyAtZero` rule (counting `k + |A_L|` and checking per-field
  subsingleton whenever `!p.resSort.isNeverZero`, blocking BOTH `Foo.big` AND
  `Foo.atProp`).
* **Gate G7**: requires `p.recs.length == k + |A_L|` with `rd.recCls == List.range (k + |A_L|)`
  (exactly one recursor per class in motive order).
-/

set_option linter.unusedSimpArgs false

namespace Ix.Kernel

/-- One constructor field as the recursor generator reads it. -/
inductive ClassField where
  | ordinary
  | recursive (cls : Nat) (tele : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- One constructor of a class as the recursor generator reads it. -/
structure ClassCtor (md : Mode) where
  cv : ConstantVal md
  nF : Nat
  kinds : List ClassField
  tyD : Expr md
  tyN : Expr md
  deriving Inhabited

/-- Close a telescope of `λ` binders (`closeTelescope`'s twin). -/
def closeLams : List (Expr md × BinderMeta) → Nat → Expr md → Expr md
  | [], _, body => body
  | (dom, bm) :: bs, i, body => .lam dom ((closeLams bs (i + 1) body).abstract1 i 0) bm

/-- Recursor generation data for a block. -/
structure ClassGen (md : Mode) where
  nP : Nat
  params : List (Expr md)
  cls : List (TargetMajor md)
  formerTys : List (Expr md)
  slots : List (ClassSlot md)
  ctors : List (List (ClassCtor md))
  elim : Level
  pre : List (Expr md × BinderMeta) := []

def classBinder (x : Expr md) : Expr md × BinderMeta := (x.fvarTypeD, default)

def ClassGen.bm (g : ClassGen md) : BinderMeta := { pw := Level.zeronessOf g.elim }
def ClassGen.binder (g : ClassGen md) (x : Expr md) : Expr md × BinderMeta := (x.fvarTypeD, g.bm)
def ClassGen.slotVar (g : ClassGen md) (s : Nat) : Expr md := .fvar (g.nP + s) (.sort .zero)
def ClassGen.motVar (g : ClassGen md) (c : Nat) : Expr md :=
  g.slotVar ((ClassRead.motiveSlot ⟨g.slots, []⟩ c).getD 0)

/-- Class `c`'s index telescope opened at `d`, and its major domain. -/
def ClassGen.major (g : ClassGen md) (c : Nat) (d : Nat) : Option (List (Expr md) × Expr md) := do
  let ci := g.cls.getD c default
  let ty ← instPisWith ci.ds (g.formerTys.getD c default)
  let (ifs, _) ← openPisAtFvars ci.nIdx ty d
  pure (ifs, Expr.mkAppN (.const ci.ind ci.lvls) (ci.ds ++ ifs))

/-- Class `c`'s motive type at depth `d`: `∀ ı⃗ (t : I D⃗ ı⃗), Sort ℓ`. -/
def ClassGen.motiveTy (g : ClassGen md) (c d : Nat) : Option (Expr md) := do
  let (ifs, maj) ← g.major c d
  pure (closeTelescope (ifs.map classBinder) d (.forallE maj (.sort g.elim) default))

/-- Inductive hypothesis telescope and index arguments for a recursive field. -/
def ClassGen.ihParts (g : ClassGen md) (t : Nat) (tele : Nat) (w : Expr md) (d : Nat) :
    Option (List (Expr md) × List (Expr md)) := do
  let (xs, leaf) ← openPisAtFvars tele w d
  pure (xs, leaf.getAppArgs.drop (g.cls.getD t default).nPc)

/-- Minor premise type for constructor `x` of class `c` at depth `d`. -/
def ClassGen.minorTy (g : ClassGen md) (c : Nat) (x : ClassCtor md) (d : Nat) :
    Option (Expr md) := do
  let ci := g.cls.getD c default
  let (fvs, res) ← openPisAtFvars x.nF x.tyD d
  let ws ← targetPiDomsWith fvs x.tyN
  let recs := (List.range x.nF).filterMap fun i =>
    match x.kinds.getD i .ordinary with
    | .recursive t tele => some (i, t, tele)
    | .ordinary => none
  let ihs ← (List.range recs.length).mapM fun l => do
    let (i, t, tele) := recs.getD l default
    let e := d + x.nF + l
    let (xs, idx) ← g.ihParts t tele (ws.getD i default) e
    pure (closeTelescope (xs.map g.binder) e
      (Expr.mkAppN (g.motVar t) (idx ++ [Expr.mkAppN (fvs.getD i default) xs])), g.bm)
  let concl := Expr.mkAppN (g.motVar c)
    (res.getAppArgs.drop ci.nPc ++ [Expr.mkAppN (.const x.cv.name ci.lvls) (ci.ds ++ fvs)])
  pure (closeTelescope (fvs.map g.binder ++ ihs) d concl)

/-- Shared prefix binders (parameters, motives, minor premises in slot order). -/
def ClassGen.prefixBinders (g : ClassGen md) : Option (List (Expr md × BinderMeta)) := do
  let slotBs ← (List.range g.slots.length).mapM fun s => do
    let d := g.nP + s
    match g.slots.getD s default with
    | .motive _ =>
      let c := ((List.range s).filter fun s' =>
        match g.slots.getD s' default with | .motive _ => true | _ => false).length
      pure ((← g.motiveTy c d), g.bm)
    | .minor c C _ =>
      let x ← (g.ctors.getD c []).find? (·.cv.name == C)
      pure ((← g.minorTy c x d), g.bm)
  pure (g.params.map g.binder ++ slotBs)

/-- Generated recursor type for class `c`. -/
def classGenRecTy (g : ClassGen md) (c : Nat) : Option (Expr md) := do
  let pre := g.pre
  let rP := pre.length
  let (ifs, maj) ← g.major c rP
  let t : Expr md := .fvar (rP + ifs.length) maj
  pure (closeTelescope (pre ++ ifs.map g.binder ++ [(maj, g.bm)]) 0
    (Expr.mkAppN (g.motVar c) (ifs ++ [t])))

/-- Generated ι-rule RHS for recursor of class `c` and constructor `x`. -/
def classGenRule (g : ClassGen md) (recOf : Nat → Option (Key md)) (rlvls : List Level)
    (c : Nat) (x : ClassCtor md) : Option (Expr md) := do
  let pre := g.pre
  let rP := pre.length
  let (s, _) ← (List.range g.slots.length).zip g.slots |>.find? fun (_, sl) =>
    match sl with | .minor c' C _ => c' == c && C == x.cv.name | _ => false
  let (fvs, _) ← openPisAtFvars x.nF x.tyD rP
  let ws ← targetPiDomsWith fvs x.tyN
  let pvars := (List.range rP).map fun i =>
    if i < g.nP then g.params.getD i default else g.slotVar (i - g.nP)
  let ihs ← (List.range x.nF).filterMapM fun i =>
    match x.kinds.getD i .ordinary with
    | .ordinary => some none
    | .recursive t tele => do
      let f := fvs.getD i default
      let (xs, idx) ← g.ihParts t tele (ws.getD i default) (rP + x.nF)
      let r ← recOf t
      pure (some (closeLams (xs.map g.binder) (rP + x.nF)
        (Expr.mkAppN (.const r rlvls) (pvars ++ idx ++ [Expr.mkAppN f xs]))))
  pure (closeLams (pre ++ fvs.map g.binder) 0 (Expr.mkAppN (g.slotVar s) (fvs ++ ihs)))

/-! ## The recursor generation & checking stage -/

section Stage

variable {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]

def ClassSlot.isMinor : ClassSlot md → Bool
  | .minor .. => true
  | .motive _ => false

def classMinorSlot (rd : ClassRead md) (c : Nat) (C : Key md) : m (Nat × List (Nat × Nat)) := do
  let hits := (List.range rd.slots.length).filterMap fun s =>
    match (rd.slots[s]? : Option (ClassSlot md)) with
    | some (.minor c' C' ihs) => if c' == c && C' == C then some (s, ihs) else none
    | _ => none
  match hits with
  | [x] => pure x
  | _ => throw (.invalid msg!"generated recursor: the recursors' prefix does not have exactly \
      one minor premise for {C}")

/-- Classify each field `i` of constructor `C` using **Gate G4** (Lean's exact
target class lookup against `[members 0..k-1] ++ auxList`, verified against the
stream's minor-premise IH list `ihs`). -/
def classFieldsOf (p : BlockShape md) (params : List (Expr md))
    (auxList : List (AuxClassEntry md)) (C : Key md) (ihs : List (Nat × Nat)) :
    Nat → List (Expr md) → m (List ClassField)
  | _, [] => pure []
  | i, fv :: fvs => do
    let dom := fv.fvarTypeD
    let (tele, leaf) := dom.piBinders
    let hits := ihs.filter (·.1 == i)
    let kind ← if !dom.nestOccMemo p.memberNames 0 0 then
        -- Non-recursive field: stream minor premise MUST NOT attach an IH to field `i`
        if !hits.isEmpty then
          throw (.invalid msg!"generated recursor: minor premise of {C} has an induction \
            hypothesis for non-recursive field {i}")
        pure .ordinary
      else
        -- Gate G4: determine the exact target class from Lean's auxiliary list `A_L`
        match leaf.getAppFn with
        | .const I us =>
          let t ← unwrapOr
            (auxTargetClassIdx? p.memberNames (p.lps.map .param) p.nP params auxList I us
              leaf.getAppArgs)
            (.invalid msg!"generated recursor: recursive field {i} of {C} targets no class \
              in Lean's auxiliary list (Gate G4)")
          -- Confirm the stream minor premise has the exact single matching IH `(i, t)`
          unless hits == [(i, t)] do
            throw (.invalid msg!"generated recursor: minor premise of {C} disagrees on target \
              class {t} for recursive field {i} (Gate G4)")
          pure (.recursive t tele.length)
        | _ =>
          throw (.invalid msg!"generated recursor: recursive field {i} of {C} does not head \
            a class inductive")
    let rest ← classFieldsOf p params auxList C ihs (i + 1) fvs
    pure (kind :: rest)

def classLeafAt (M : TargetMajor md) (leaf : Expr md) : Bool :=
  match leaf.getAppFn with
  | .const I _ => I == M.ind
  | _ => false

/-- Check K.53′ agreement across all table entries `E` for constructor `C` of class `c`. -/
def classFieldsAgree (ops : (CheckerOps md) m) (env : Env md) (p : BlockShape md)
    (formerTys : List (Expr md)) (Ms : List (TargetMajor md)) (fvs : List (Expr md))
    (C : Key md) (E : List (NestCtorNf md)) : Nat → List ClassField → m Unit
  | _, [] => pure ()
  | i, .ordinary :: ks => classFieldsAgree ops env p formerTys Ms fvs C E (i + 1) ks
  | i, .recursive t _ :: ks => do
    let fv := fvs.getD i default
    let (tele, majDom) := fv.fvarTypeD.piBinders
    let Mc := Ms.getD t default
    unless classLeafAt Mc majDom do
      throw (.invalid msg!"generated recursor: field {i} of {C} does not end in its inductive \
        hypothesis's class")
    for e in E do
      let ws ← unwrapOr (targetPiDomsWith fvs e.ty)
        (.internal "generated recursor: table entry telescope")
      unless ← targetK53 ops env p formerTys Mc tele majDom (ws.getD i default) do
        throw (.invalid msg!"generated recursor: K.53' node agreement failed on field {i} of {C}")
    classFieldsAgree ops env p formerTys Ms fvs C E (i + 1) ks

def classCtorOf (ops : (CheckerOps md) m) (env : Env md) (p : BlockShape md)
    (params : List (Expr md)) (auxList : List (AuxClassEntry md))
    (formerTys : List (Expr md)) (rd : ClassRead md) (Ms : List (TargetMajor md))
    (c : Nat) (cA : ConstantVal md × Nat) : m (ClassCtor md) := do
  let (_, ihs) ← classMinorSlot rd c cA.1.name
  let M := Ms.getD c default
  let E := M.nfs.filter (·.ctor == cA.1.name)
  let e0 ← unwrapOr E.head?
    (.invalid msg!"generated recursor: constructor {cA.1.name} has no walked normal form")
  let (fvs, _) ← unwrapOr (openPisAtFvars cA.2 e0.ty (p.nP + p.k))
    (.internal "generated recursor: datum telescope")
  let kinds ← classFieldsOf p params auxList cA.1.name ihs 0 fvs
  -- Ensure no extra IHs in minor premise beyond recursive fields
  let nRec := (kinds.filter fun | .recursive .. => true | .ordinary => false).length
  unless ihs.length == nRec do
    throw (.invalid msg!"generated recursor: minor premise for {cA.1.name} has extraneous \
      induction hypotheses")
  classFieldsAgree ops env p formerTys Ms fvs cA.1.name E 0 kinds
  let tyD ← unwrapOr (instPisWith M.ds (targetCtorAt M cA.1))
    (.internal "generated recursor: constructor parameter telescope")
  pure ⟨cA.1, cA.2, kinds, tyD, e0.ty⟩

def classCtorsOf (ops : (CheckerOps md) m) (env : Env md) (p : BlockShape md)
    (params : List (Expr md)) (auxList : List (AuxClassEntry md))
    (formerTys : List (Expr md)) (rd : ClassRead md) (Ms : List (TargetMajor md))
    (c : Nat) : List (ConstantVal md × Nat) → m (List (ClassCtor md))
  | [] => pure []
  | cA :: cs => do
    let x ← classCtorOf ops env p params auxList formerTys rd Ms c cA
    let xs ← classCtorsOf ops env p params auxList formerTys rd Ms c cs
    pure (x :: xs)

def classesCtors (ops : (CheckerOps md) m) (env : Env md) (p : BlockShape md)
    (params : List (Expr md)) (auxList : List (AuxClassEntry md))
    (formerTys : List (Expr md)) (rd : ClassRead md) (Ms : List (TargetMajor md)) :
    Nat → List (TargetMajor md) → m (List (List (ClassCtor md)))
  | _, [] => pure []
  | c, M :: rest => do
    let xs ← classCtorsOf ops env p params auxList formerTys rd Ms c M.ctors
    let xss ← classesCtors ops env p params auxList formerTys rd Ms (c + 1) rest
    pure (xs :: xss)

def classMajors (ops : (CheckerOps md) m) (fe : FEnv md) (p : BlockShape md)
    (ctorsAs : List (List (ConstantVal md × Nat))) (pfvs : List (Expr md)) :
    List (ClassKey md) → m (List (TargetMajor md))
  | [] => pure []
  | key :: keys => do
    let M ← targetMajorOf fe p ctorsAs pfvs pfvs (Expr.mkAppN (.const key.ind key.lvls) key.ds)
    targetMajorPins ops fe.env p.nP M
    let Ms ← classMajors ops fe p ctorsAs pfvs keys
    pure (M :: Ms)

def classesNfs (ops : (CheckerOps md) m) (env : Env md) (p : BlockShape md)
    (formerTys : List (Expr md)) (tbl : List (NestCtorNf md)) :
    List (TargetMajor md) → m (List (TargetMajor md))
  | [] => pure []
  | M :: Ms => do
    let es ← targetMajorNfs ops env p formerTys M.pfvs M.lvls M.ds M.ctors tbl
    let rest ← classesNfs ops env p formerTys tbl Ms
    pure ({ M with nfs := es } :: rest)

def classFormerTy (fe : FEnv md) (cvTas : List (ConstantVal md)) (M : TargetMajor md) :
    m (Expr md) :=
  match M.member with
  | some t => pure (cvTas.getD t default).type
  | none => match fe.find? M.ind with
    | some (.indInfo cv _) => pure (cv.type.instantiateLevelParams cv.levelParams M.lvls)
    | _ => throw (.internal "generated recursor: a class's former vanished")

/-- Check a generated constant without re-annotating (binder data are written). -/
def classConstOk (ops : (CheckerOps md) m) (fe : FEnv md) (cv : ConstantVal md) :
    m (ConstantVal md) := do
  if (fe.find? cv.name).isSome then
    throw (.invalid msg!"duplicate declaration {cv.name}")
  if reservedBasisNames.contains cv.name then
    throw (.invalid msg!"reserved basis name {cv.name}")
  if cv.name.isProjFnShape then
    throw (.invalid msg!"reserved projection name {cv.name}")
  unless LevelParam.nodup cv.levelParams do
    throw (.invalid msg!"duplicate universe parameters in {cv.name}")
  unless cv.type.looseBVarsBounded 0 do
    throw (.internal msg!"generated recursor: loose bound variable in type of {cv.name}")
  if cv.type.hasFvar then
    throw (.internal msg!"generated recursor: free variable in type of {cv.name}")
  unless cv.type.allLevelParamsDefined cv.levelParams do
    throw (.invalid msg!"undeclared universe parameter in type of {cv.name}")
  unless cv.type.constsResolveF fe do
    throw (unresolvedConstsError msg!"type of {cv.name}" cv.type)
  let stype ← ops.inferType fe.env 0 cv.type
  let _u ← ops.ensureSort fe.env 0 stype
  pure cv

def classRecTyOk (ops : (CheckerOps md) m) (fe : FEnv md) (g : ClassGen md) (k : Nat)
    (rc : RecShape md) (cvRi : ConstantVal md) (c : Nat) : m (ConstantVal md) := do
  let ci := g.cls.getD c default
  unless rc.tgt == ci.member.getD k do
    throw (.invalid "generated recursor: the recursor record's member is not its class's")
  unless rc.rP == g.nP + g.slots.length && rc.mI == rc.rP + ci.nIdx do
    throw (.invalid "generated recursor: the recursor record's rule prefix or major index is \
      not the generated one")
  let gty ← unwrapOr (classGenRecTy g c) (.internal "generated recursor: recursor type")
  let cvG ← checkConstantValF ops fe { rc.cvR with type := gty }
  unless cvG.type == gty || exprEqPW gty cvG.type do
    throw (.invalid msg!"generated recursor: annotated type of {rc.cvR.name} diverges")
  unless ← ops.isDefEq fe.env 0 cvRi.type cvG.type do
    throw (.invalid msg!"generated recursor: the type of {rc.cvR.name} is not the generated one")
  pure cvG

def classRecTysOk (ops : (CheckerOps md) m) (fe : FEnv md) (g : ClassGen md) (k : Nat) :
    List (RecShape md) → List (ConstantVal md) → List Nat → m (List (ConstantVal md))
  | rc :: rcs, cvRi :: cvs, c :: cs => do
    let x ← classRecTyOk ops fe g k rc cvRi c
    let xs ← classRecTysOk ops fe g k rcs cvs cs
    pure (x :: xs)
  | [], [], [] => pure []
  | _, _, _ => throw (.internal "generated recursor: recursor list length mismatch")

def classRuleOk (ops : (CheckerOps md) m) (w : StructWalkers md) (feT feR : FEnv md)
    (cvR : ConstantVal md) (pw : PropWhen) (n : Nat) (gen : Expr md) : m (Expr md) := do
  unless gen.looseBVarsBounded 0 && !gen.hasFvar do
    throw (.internal msg!"generated recursor: a rule of {cvR.name} is not closed")
  let genA ← ops.annotate feR.env 0 gen
  unless genA.allLevelParamsDefined cvR.levelParams do
    throw (.internal msg!"generated recursor: a rule of {cvR.name} names an undeclared universe \
      parameter")
  unless w.resolve feR genA do
    throw (unresolvedConstsError msg!"generated rule of {cvR.name}" genA)
  let _ ← ops.inferType feR.env 0 genA
  let (rbs, _) ← unwrapOr (genA.stripLams n)
    (.internal msg!"generated recursor: a rule of {cvR.name} is not a λ-telescope over the \
      recursor's prefix and the constructor's fields")
  unless rbs.all (fun b => w.resolve feT b.1) do
    throw (unresolvedConstsError msg!"the domains of a generated rule of {cvR.name}" genA)
  unless rbs.all (fun b => b.2.pw == pw) do
    throw (.internal msg!"generated recursor: a rule of {cvR.name} does not annotate its \
      λ-binders with the family's elimination datum")
  unless genA == gen || exprEqPW gen genA do
    throw (.internal msg!"generated recursor: annotated rule of {cvR.name} diverges")
  pure genA

def classRulesOk (ops : (CheckerOps md) m) (w : StructWalkers md) (feT feR : FEnv md)
    (g : ClassGen md) (recOf : Nat → Option (Key md)) (cvR : ConstantVal md)
    (pw : PropWhen) (c : Nat) : List (ClassCtor md) → m (List (Expr md))
  | [] => pure []
  | x :: xs => do
    let gen ← unwrapOr (classGenRule g recOf (cvR.levelParams.map .param) c x)
      (.invalid msg!"generated recursor: the rule of {x.cv.name} calls a class whose recursor \
        the stream omits")
    let r ← classRuleOk ops w feT feR cvR pw (g.nP + g.slots.length + x.nF) gen
    let rs ← classRulesOk ops w feT feR g recOf cvR pw c xs
    pure (r :: rs)

def classRecsRulesOk (ops : (CheckerOps md) m) (w : StructWalkers md) (feT feR : FEnv md)
    (g : ClassGen md) (recOf : Nat → Option (Key md)) (pw : PropWhen) :
    List (ConstantVal md) → List Nat → m (List (ConstantVal md × TargetMajor md × List (Expr md)))
  | cvG :: cvs, c :: cs => do
    let rhss ← classRulesOk ops w feT feR g recOf cvG pw c (g.ctors.getD c [])
    let xs ← classRecsRulesOk ops w feT feR g recOf pw cvs cs
    pure ((cvG, g.cls.getD c default, rhss) :: xs)
  | _, _ => pure []

def classStreamRecs (ops : (CheckerOps md) m) (fe : FEnv md) :
    List (RecShape md) → m (List (ConstantVal md))
  | [] => pure []
  | rc :: rcs => do
    let cv ← checkConstantValF ops fe rc.cvR
    let cvs ← classStreamRecs ops fe rcs
    pure (cv :: cvs)

def classKeyCanon (params : List (Expr md)) (k : ClassKey md) : ClassKey md :=
  { k with ds := k.ds.map (targetCanonParams params) }

def classNPcOf (p : BlockShape md) (fe : FEnv md) (I : Key md) : Nat :=
  if p.memberNames.contains I then p.nP else
    match fe.find? I with
    | some (.indInfo _ caps) => caps.nparams
    | _ => 0

def classSeeds (ctx : NestCtx md) (holes : List (Expr md)) (Ms : List (TargetMajor md)) :
    List (NestKey md × Nat) :=
  Ms.filterMap fun M =>
    if M.member.isNone then some (nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc) else none

def classKeyOf (ops : (CheckerOps md) m) (env : Env md) (nP : Nat) (params : List (Expr md))
    (k : ClassKey md) : m (ClassKey md) := do
  let k := classKeyCanon params k
  unless k.ds.all (fun x => x.bvarB == 0 && x.fvarB ≤ nP) do
    throw (.invalid "target rec: the major's parameters mention more than the \
      recursor's parameters")
  let ds ← k.ds.mapM (ops.annotate env nP)
  pure { k with ds := ds }

/-- Mutual container mates sharing exact `(lvls, ds)` in `auxList` must also share exact
`(lvls, ds)` in `gotAux`. -/
def auxMatesAgree (auxList gotAux : List (AuxClassEntry md)) : Bool :=
  let pairs := auxList.zip gotAux
  pairs.all fun p1 =>
    pairs.all fun p2 =>
      !(p1.1.lvls == p2.1.lvls && p1.1.ds == p2.1.ds) ||
        (p1.2.lvls == p2.2.lvls && p1.2.ds == p2.2.ds)

/-- **Gate G3 + Gate G7 class reading & validation**:
Reads the stream's motive classes, derives Lean's exact ordered auxiliary list
`A_L` via `computeAuxClasses`, verifies:
1. First `k` motive classes are members `0..k-1` in block order;
2. Remaining motive classes equal `A_L` as an ordered list (with Gate G3 hazard 2 decline);
3. Gate G7: `p.recs.length == k + |A_L|` with `rd.recCls == List.range (k + |A_L|)`. -/
def checkBlockClasses (ops : (CheckerOps md) m) (fe₁ : FEnv md) (env₁ : Env md)
    (p : BlockShape md) (params : List (Expr md))
    (ctorsAs : List (List (ConstantVal md × Nat))) :
    m (ClassRead md × List (TargetMajor md) × List (AuxClassEntry md)) := do
  let rd ← unwrapOr (classRead p.nP (classNPcOf p fe₁) p.recs)
    (.invalid "generated recursor: the recursor family is not of the generated shape")
  let keys ← rd.classes.mapM (classKeyOf ops env₁ p.nP params)
  let Ms ← classMajors ops fe₁ p ctorsAs params keys
  -- First `k` motive classes must be members `0..k-1` in exact block order
  unless (Ms.take p.k).map (·.member) == (List.range p.k).map some do
    throw (.invalid "generated recursor: first k motive classes must be block members in order")
  let outMs := Ms.drop p.k
  unless outMs.all (·.member.isNone) do
    throw (.invalid "generated recursor: duplicate member motive class")
  -- Gate G3: derive Lean's exact ordered auxiliary list `A_L` and compare as an ordered list
  let auxList ← computeAuxClasses fe₁.find? p.memberNames p.nP params p.allCtors p.recs.length
  let gotAux : List (AuxClassEntry md) := outMs.map fun M => ⟨M.ind, M.lvls, M.ds⟩
  checkAuxClassesMatch auxList gotAux
  unless auxMatesAgree auxList gotAux do
    throw (.invalid "generated recursor: mutual auxiliary classes disagree on levels or parameters")
  -- Gate G7: exactly 1 recursor per class in motive order (`recursorFamilyPosition`)
  unless p.recs.length == Ms.length && rd.recCls == List.range Ms.length do
    throw (.invalid "generated recursor: must provide exactly one recursor per class in \
      motive order (Gate G7)")
  pure (rd, Ms, auxList)

def classRecOf (recCls : List Nat) (cvGs : List (ConstantVal md)) (t : Nat) : Option (Key md) :=
  ((List.range cvGs.length).find? fun r => recCls.getD r 0 == t).map fun r =>
    (cvGs.getD r default).name

def classFeR (p : BlockShape md) (Ms : List (TargetMajor md)) (cvGs : List (ConstantVal md))
    (recCls : List Nat) (fe : FEnv md) : FEnv md :=
  consBlockRecsBareF p 0 ((cvGs.zip recCls).map fun (cv, c) => (cv, (Ms.getD c default).nIdx)) fe

/-- **Generated recursor stage** (with Gate G4, Gate G5 two-way elim check,
returning BOTH the generated family AND the bare recursor environment `feR` +
stream checked types `cvRis` for Gate G6 / `#645` in `StreamRecs`). -/
def genRecCheck (so : ShadowOps md m) (fe : FEnv md) (p : BlockShape md) (nestedBit : Bool)
    (singleCtorSubsingleton : Bool) (params : List (Expr md)) (tbl : List (NestCtorNf md))
    (rd : ClassRead md) (Ms : List (TargetMajor md)) (auxList : List (AuxClassEntry md))
    (cvTas : List (ConstantVal md)) (block : List (ConstantInfo md)) :
    m (List (ConstantVal md × TargetMajor md × List (Expr md)) × FEnv md × List (ConstantVal md)) := do
  targetRecPins p block
  let ops := so.opsAt fe
  let cvRis ← classStreamRecs ops fe p.recs
  unless 0 < p.k do
    throw (.invalid "generated recursor: the block declares no family")
  -- Gate G5: exact two-way `elim_only_at_universe_zero` counting `k + |A_L|`
  let elimZero := blockElimOnlyAtZero p auxList.length (nestedBit || !auxList.isEmpty)
    singleCtorSubsingleton
  unless p.large == !elimZero do
    if p.large then
      throw (.invalid "generated recursor: large eliminator on a block whose sort may be Prop \
        (official: elim_only_at_universe_zero)")
    else
      throw (.invalid "generated recursor: Prop-only eliminator on a block requiring large \
        elimination (Gate G5)")
  let formerTys := cvTas.map (·.type)
  let Ms ← classesNfs ops fe.env p formerTys tbl Ms
  let ctors ← classesCtors ops fe.env p params auxList formerTys rd Ms 0 Ms
  unless (rd.slots.filter ClassSlot.isMinor).length == (ctors.map List.length).sum do
    throw (.invalid "generated recursor: the recursors' prefix has a minor premise for no \
      constructor of a class")
  let formerTysC ← Ms.mapM (classFormerTy fe cvTas)
  let elim := structElimLevel p.elim p.large
  let g0 : ClassGen md := ⟨p.nP, params, Ms, formerTysC, rd.slots, ctors, elim, []⟩
  let pre ← unwrapOr g0.prefixBinders (.internal "generated recursor: recursor prefix")
  let g := { g0 with pre := pre }
  let cvGs ← classRecTysOk ops fe g p.k p.recs cvRis rd.recCls
  let feR := classFeR p Ms cvGs rd.recCls fe
  so.flush
  let out ← classRecsRulesOk (so.opsRuleR feR) so.walkers fe feR g
    (classRecOf rd.recCls cvGs) (Level.zeronessOf elim) cvGs rd.recCls
  so.flush
  pure (out, feR, cvRis)

end Stage

end Ix.Kernel
