module

public import IxCK.Kernel.Inductives.RecCheck
public import IxCK.Kernel.Inductives.ClassRead

@[expose] public section

/-!
# The recursor family, GENERATED

The recursor stage in official's shape (`mk_rec_infos`/`mk_rec_rules`,
`inductive.cpp`): the checker GENERATES the block's recursor family —
types and rules — from the CLASSES the stream's family eliminates and
the positivity check's recorded constructor normal forms, compares each
generated TYPE with the stream's by `isDefEq`, and INSTALLS the generated
recursors.  The stream's recursor rules are never read.

* **The classes** (`checkBlockClasses`, in the install's PASS, before the
  positivity check).  An UNVERIFIED pre-pass (`ClassRead.lean`) reads the
  classes (one per motive), the prefix layout (motives, minor premises,
  their inductive hypotheses) and every recursor's class off the stream's
  RAW recursor types (they mention the constructors, so they are checked
  only here, at the constructors' environment).  Every class key is moved
  to the block's canonical parameters and annotated (`classKeyOf`), then
  checked as a major (`targetMajorOf`: a member at the block's levels and
  parameters, or a stored inductive at an auxiliary type of the block,
  `is_nested`), with exactly one class per member.
* **The table.**  The pass's positivity check walks every class from the
  empty frame stack — the members as the root frame, then every outside
  class (`nestSeeds`) — so every class is a node of the walk by
  construction; the walk's recorded constructor normal forms (the TABLE,
  `NestCtorNf`, with their readings) are the generator's input.  The stage
  consumes the table and the classes, nothing else of the walk.
* **Per class and constructor** the entries of the table at a key the
  class matches per component (`targetMajorNfs`); the first is the
  generator's DATUM (its telescope and field kinds).  The minor premise's
  inductive hypotheses must be exactly the datum's recursive fields, one
  each (the classes they name come from the pre-pass); and — NODE
  AGREEMENT — at EVERY entry of the pair, every recursive field
  has the datum's telescope, the same leaf head and indices, and a leaf
  class matching the inductive hypothesis's class per component
  (`targetK53`).  Only a class with two or more nodes gives the second
  half work.
* **Generation** (`ClassGen`): the shared prefix (parameters, motives,
  minor premises in the stream's order), each recursor's type
  (`classGenRecTy`) and each rule (`classGenRule`: the minor premise
  applied to the fields and, per recursive field, `λ a⃗, rec_t p⃗ e⃗ (f a⃗)`
  at the recursor of the class the field lands at).
* **Installation.**  Each generated type is checked as a constant
  (`checkConstantValF`) under the stream's name and level parameters and
  must be `isDefEq` to the stream's (checked) type; each generated rule is
  annotated, resolved and typed at the environment holding the rule-less
  generated recursors.  What is stored is the generated family.
-/

namespace Ix.Kernel

variable {md : Mode}

/-! ## The generator -/

/-- A field of a class's constructor, as the generator reads it:
ordinary, or recursive at class `cls` with a telescope of `tele` binders
(the inductive hypothesis's). -/
inductive ClassField where
  | ordinary
  | recursive (cls : Nat) (tele : Nat)
  deriving DecidableEq, Inhabited

/-- A class's constructor as the generator reads it (official's
`mk_rec_infos` shape): its DECLARED type at the class's levels and
parameters `tyD` — the minor premise's fields and conclusion, the rule's
fields — and the datum entry's WALKED telescope `tyN` (read back, over the
canonical parameters) — every inductive hypothesis's telescope and
indices (official: `whnf (infer_type u_i)`) — with the field count and
the fields' kinds. -/
structure ClassCtor (md : Mode) where
  cv : (ConstantVal md)
  nF : Nat
  kinds : List ClassField
  tyD : (Expr md)
  tyN : (Expr md)
  deriving Inhabited

/-- Close a telescope of `λ`s (`closeTelescope`'s twin). -/
def closeLams : List ((Expr md) × BinderMeta) → Nat → (Expr md) → (Expr md)
  | [], _, body => body
  | (dom, bm) :: bs, i, body => .lam dom ((closeLams bs (i + 1) body).abstract1 i 0) bm

/-- Open `n` leading `λ`s at the variables `i, i+1, …` (`openPisAtFvars`'s
twin): each variable annotated with its domain instantiated at the earlier
ones; the variables and the opened body. -/
def openLamsAtFvars : Nat → (Expr md) → Nat → Option (List (Expr md) × (Expr md))
  | 0, e, _ => some ([], e)
  | n + 1, .lam dom body _, i =>
    let fv : (Expr md) := .fvar i dom
    match openLamsAtFvars n (body.instantiate1 fv) (i + 1) with
    | some (fvs, e) => some (fv :: fvs, e)
    | none => none
  | _ + 1, _, _ => none

/-- What generation reads: the block, the classes, the layout, the
constructors, the elimination level. -/
structure ClassGen (md : Mode) where
  nP : Nat
  params : List (Expr md)
  cls : List (TargetMajor md)
  /-- per class, the former's type (its own levels instantiated) -/
  formerTys : List (Expr md)
  slots : List (ClassSlot md)
  ctors : List (List (ClassCtor md))
  elim : Level
  /-- the generated prefix binders (`ClassGen.prefixBinders`), computed once -/
  pre : List ((Expr md) × BinderMeta) := []

/-- The binder of an opened variable (the motive types' binders: their
codomains are sorts, never zero). -/
def classBinder (x : (Expr md)) : (Expr md) × BinderMeta := (x.fvarTypeD, default)

/-- **The generated binders' datum**: every binder of a recursor type, a
minor premise, an inductive hypothesis and a rule concludes in a motive
application, a proposition exactly where the elimination level is zero —
the generator WRITES this datum and nothing is annotated (inference
validates every written datum at the verified modes). -/
def ClassGen.bm (g : (ClassGen md)) : BinderMeta := { pw := Level.zeronessOf g.elim }

/-- A generated binder of an opened variable. -/
def ClassGen.binder (g : (ClassGen md)) (x : (Expr md)) : (Expr md) × BinderMeta := (x.fvarTypeD, g.bm)

/-- The prefix variable of slot `s`. -/
def ClassGen.slotVar (g : (ClassGen md)) (s : Nat) : (Expr md) := .fvar (g.nP + s) (.sort .zero)

/-- Class `c`'s motive variable. -/
def ClassGen.motVar (g : (ClassGen md)) (c : Nat) : (Expr md) :=
  g.slotVar ((ClassRead.motiveSlot ⟨g.slots, []⟩ c).getD 0)

/-- Class `c`'s index telescope opened at `d`, and its major domain. -/
def ClassGen.major (g : (ClassGen md)) (c : Nat) (d : Nat) : Option (List (Expr md) × (Expr md)) := do
  let ci := g.cls.getD c default
  let ty ← instPisWith ci.ds (g.formerTys.getD c default)
  let (ifs, _) ← openPisAtFvars ci.nIdx ty d
  pure (ifs, Expr.mkAppN (.const ci.ind ci.lvls) (ci.ds ++ ifs))

/-- Class `c`'s motive type at depth `d`: `∀ ı⃗ (t : I D⃗ ı⃗), Sort ℓ`. -/
def ClassGen.motiveTy (g : (ClassGen md)) (c d : Nat) : Option (Expr md) := do
  let (ifs, maj) ← g.major c d
  pure (closeTelescope (ifs.map classBinder) d (.forallE maj (.sort g.elim) default))

/-- The inductive hypothesis of a recursive field whose WALKED type is `w`
(`∀ a⃗, J E⃗ e⃗`, landing at class `t`), opened at `d`: its telescope and its
index arguments. -/
def ClassGen.ihParts (g : (ClassGen md)) (t : Nat) (tele : Nat) (w : (Expr md)) (d : Nat) :
    Option (List (Expr md) × List (Expr md)) := do
  let (xs, leaf) ← openPisAtFvars tele w d
  pure (xs, leaf.getAppArgs.drop (g.cls.getD t default).nPc)

/-- Constructor `x`'s minor premise type at depth `d`, of class `c`: its
declared fields, then per recursive field `f` (walked type `w`) the
inductive hypothesis `∀ a⃗, motive_t e⃗ (f a⃗)`, over the motive at the
declared result indices and the constructor applied. -/
def ClassGen.minorTy (g : (ClassGen md)) (c : Nat) (x : (ClassCtor md)) (d : Nat) : Option (Expr md) := do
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

/-- The prefix binders (parameters, then every slot in the stream's
order). -/
def ClassGen.prefixBinders (g : (ClassGen md)) : Option (List ((Expr md) × BinderMeta)) := do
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

/-- **The generated recursor type** at class `c`. -/
def classGenRecTy (g : (ClassGen md)) (c : Nat) : Option (Expr md) := do
  let pre := g.pre
  let rP := pre.length
  let (ifs, maj) ← g.major c rP
  let t : (Expr md) := .fvar (rP + ifs.length) maj
  pure (closeTelescope (pre ++ ifs.map g.binder ++ [(maj, g.bm)]) 0
    (Expr.mkAppN (g.motVar c) (ifs ++ [t])))

/-- **The generated rule** of a recursor at class `c` for its constructor
`x`: `λ p⃗ (prefix) f⃗, minor f⃗ (λ a⃗, rec_t p⃗ (prefix) e⃗ (f a⃗))…`, the
callee `rec_t` the family's recursor at the landing class `t`
(`recOf`). -/
def classGenRule (g : (ClassGen md)) (recOf : Nat → Option (Key md)) (rlvls : List Level) (c : Nat)
    (x : (ClassCtor md)) : Option (Expr md) := do
  let pre := g.pre
  let rP := pre.length
  let (s, _) ← (List.range g.slots.length).zip g.slots |>.find? fun (_, sl) =>
    match sl with | .minor c' C _ => c' == c && C == x.cv.name | _ => false
  let (fvs, _) ← openPisAtFvars x.nF x.tyD rP
  let ws ← targetPiDomsWith fvs x.tyN
  let pvars := (List.range rP).map fun i => if i < g.nP then g.params.getD i default else
    g.slotVar (i - g.nP)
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

/-! ## The stage -/

variable {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]

/-- A minor premise's slot. -/
def ClassSlot.isMinor : ClassSlot md → Bool
  | .minor .. => true
  | .motive _ => false

/-- The minor premise slot of class `c`'s constructor `C`: exactly one. -/
def classMinorSlot (rd : (ClassRead md)) (c : Nat) (C : Key md) : m (Nat × List (Nat × Nat)) := do
  let hits := (List.range rd.slots.length).filterMap fun s =>
    match (rd.slots[s]? : Option (ClassSlot md)) with
    | some (.minor c' C' ihs) => if c' == c && C' == C then some (s, ihs) else none
    | _ => none
  match hits with
  | [x] => pure x
  | _ => throw (.invalid msg!"generated recursor: the recursors' prefix does not have exactly one \
      minor premise for {C} (official: invalid recursor)")

/-- **The minor premise's inductive hypotheses are the datum's recursive
fields**, one each (`ihs` the pre-pass's `(field, class)` pairs; `fvs` the
datum's opened fields from field `i` on): a field is RECURSIVE when its
walked type names a member of the block (the positivity check classifies
every such field as recursive or nested; the others are ordinary), and
then it has exactly one inductive hypothesis, an ordinary one none.
Returns the generator's kinds (a recursive field at its `ih`'s class, with
its walked telescope's length). -/
def classFieldsOf (p : (BlockShape md)) (ctor : Key md) (ihs : List (Nat × Nat)) :
    Nat → List (Expr md) → m (List ClassField)
  | _, [] => pure []
  | i, f :: fs => do
    let w := f.fvarTypeD
    let k' ← match w.nestOcc p.memberNames 0 0, ihs.filter (·.1 == i) with
      | false, [] => pure ClassField.ordinary
      | true, [(_, t)] => pure (.recursive t w.piBinders.1.length)
      | _, _ =>
        throw (.invalid msg!"generated recursor: the inductive hypotheses of {ctor}'s minor \
          premise are not its recursive fields (official: invalid recursor)")
    let ks' ← classFieldsOf p ctor ihs (i + 1) fs
    pure (k' :: ks')

/-- **Node agreement at one recursive field**: at every entry
`E` of the constructor, field `i` (opened at the datum's variables `fvs`)
has the datum's telescope `tele`, the datum's leaf head and indices, and
a leaf class matching the inductive hypothesis's class `Mc` per component
(`targetK53`). -/
def classNodesAgree (ops : CheckerOps md m) (env : (Env md)) (p : (BlockShape md)) (formerTys : List (Expr md))
    (Mc : (TargetMajor md)) (tele : List ((Expr md) × BinderMeta)) (leaf : (Expr md)) (fvs : List (Expr md))
    (i : Nat) (ctor : Key md) : List (NestCtorNf md) → m Unit
  | [] => pure ()
  | e :: es => do
    let some f := ((targetPiDomsWith fvs e.ty).getD [])[i]?
      | throw (.invalid msg!"generated recursor: a recorded normal form of {ctor} is too short")
    unless ← targetK53 ops env p formerTys Mc tele leaf f do
      throw (.invalid msg!"generated recursor: field {i} of {ctor} does not land at its inductive \
        hypothesis's class at every node of the positivity check (official: invalid recursor)")
    classNodesAgree ops env p formerTys Mc tele leaf fvs i ctor es

/-- A walked field's leaf is headed by class `M`'s inductive. -/
def classLeafAt (M : (TargetMajor md)) (leaf : (Expr md)) : Bool :=
  match leaf.getAppFn with
  | .const I _ => I == M.ind
  | _ => false

/-- Node agreement at every recursive field of the datum (`ks` from field
`i` on). -/
def classFieldsAgree (ops : CheckerOps md m) (env : (Env md)) (p : (BlockShape md)) (formerTys : List (Expr md))
    (Ms : List (TargetMajor md)) (fvs : List (Expr md)) (ctor : Key md) (E : List (NestCtorNf md)) :
    Nat → List ClassField → m Unit
  | _, [] => pure ()
  | i, .ordinary :: ks => classFieldsAgree ops env p formerTys Ms fvs ctor E (i + 1) ks
  | i, .recursive t tele :: ks => do
    let (teleB, leaf) ← unwrapOr ((fvs.getD i default).fvarTypeD.stripPis tele)
      (.internal "generated recursor: field telescope")
    unless classLeafAt (Ms.getD t default) leaf do
      throw (.invalid msg!"generated recursor: field {i} of {ctor} does not end in its inductive \
        hypothesis's class (official: invalid recursor)")
    classNodesAgree ops env p formerTys (Ms.getD t default) teleB leaf fvs i ctor E
    classFieldsAgree ops env p formerTys Ms fvs ctor E (i + 1) ks

/-- **One constructor of class `c`, read for the generator**: its entries
`E` in the class's table (`M.nfs`), the first the DATUM; the minor
premise's inductive hypotheses against the datum's recursive fields
(`classFieldsOf`); node agreement at every entry (`classFieldsAgree`). -/
def classCtorOf (ops : CheckerOps md m) (env : (Env md)) (p : (BlockShape md)) (formerTys : List (Expr md))
    (rd : (ClassRead md)) (Ms : List (TargetMajor md)) (c : Nat) (cA : (ConstantVal md) × Nat) :
    m (ClassCtor md) := do
  let E := (Ms.getD c default).nfs.filter (·.ctor == cA.1.name)
  let e0 ← unwrapOr E.head? (.internal msg!"generated recursor: the constructor {cA.1.name} of a \
    class has no entry in the positivity check's table")
  let (_, ihs) ← classMinorSlot rd c cA.1.name
  let (fvs, _) ← unwrapOr (openPisAtFvars cA.2 e0.ty (p.nP + p.k))
    (.internal "generated recursor: datum telescope")
  let kinds ← classFieldsOf p cA.1.name ihs 0 fvs
  classFieldsAgree ops env p formerTys Ms fvs cA.1.name E 0 kinds
  let M := Ms.getD c default
  let tyD ← unwrapOr (instPisWith M.ds (targetCtorAt M cA.1))
    (.internal "generated recursor: constructor parameter telescope")
  pure ⟨cA.1, cA.2, kinds, tyD, e0.ty⟩

/-- Every constructor of class `c` (`classCtorOf`). -/
def classCtorsOf (ops : CheckerOps md m) (env : (Env md)) (p : (BlockShape md)) (formerTys : List (Expr md))
    (rd : (ClassRead md)) (Ms : List (TargetMajor md)) (c : Nat) :
    List ((ConstantVal md) × Nat) → m (List (ClassCtor md))
  | [] => pure []
  | cA :: cs => do
    let x ← classCtorOf ops env p formerTys rd Ms c cA
    let xs ← classCtorsOf ops env p formerTys rd Ms c cs
    pure (x :: xs)

/-- Every class's constructors, from class `c` on. -/
def classesCtors (ops : CheckerOps md m) (env : (Env md)) (p : (BlockShape md)) (formerTys : List (Expr md))
    (rd : (ClassRead md)) (Ms : List (TargetMajor md)) : Nat → List (TargetMajor md) → m (List (List (ClassCtor md)))
  | _, [] => pure []
  | c, M :: rest => do
    let xs ← classCtorsOf ops env p formerTys rd Ms c M.ctors
    let xss ← classesCtors ops env p formerTys rd Ms (c + 1) rest
    pure (xs :: xss)

/-- Every class checked as a major (`targetMajorOf`, `targetMajorPins`),
over the stream's first recursor's parameter openers `pfvs`. -/
def classMajors (ops : CheckerOps md m) (fe : (FEnv md)) (p : (BlockShape md))
    (ctorsAs : List (List ((ConstantVal md) × Nat))) (pfvs : List (Expr md)) :
    List (ClassKey md) → m (List (TargetMajor md))
  | [] => pure []
  | key :: keys => do
    let M ← targetMajorOf fe p ctorsAs pfvs pfvs (Expr.mkAppN (.const key.ind key.lvls) key.ds)
    targetMajorPins ops fe.env p.nP M
    let Ms ← classMajors ops fe p ctorsAs pfvs keys
    pure (M :: Ms)

/-- Parameterized `classMajors` using `eqLvl`. -/
def classMajorsAt (eqLvl : Level → Level → m Bool) (ops : CheckerOps md m) (fe : (FEnv md))
    (p : (BlockShape md)) (ctorsAs : List (List ((ConstantVal md) × Nat))) (pfvs : List (Expr md)) :
    List (ClassKey md) → m (List (TargetMajor md))
  | [] => pure []
  | key :: keys => do
    let M ← targetMajorOfAt eqLvl fe p ctorsAs pfvs pfvs
      (Expr.mkAppN (.const key.ind key.lvls) key.ds)
    targetMajorPins ops fe.env p.nP M
    let Ms ← classMajorsAt eqLvl ops fe p ctorsAs pfvs keys
    pure (M :: Ms)

theorem classMajors_eq_at (ops : CheckerOps md m) (fe : FEnv md) (p : BlockShape md)
    (ctorsAs : List (List (ConstantVal md × Nat))) (pfvs : List (Expr md)) :
    ∀ keys : List (ClassKey md),
      classMajors ops fe p ctorsAs pfvs keys =
        classMajorsAt defaultEqLvl ops fe p ctorsAs pfvs keys
  | [] => rfl
  | key :: keys => by
    simp only [classMajors, classMajorsAt, targetMajorOf_eq_at]
    congr 1; funext M; congr 1; funext _
    rw [classMajors_eq_at ops fe p ctorsAs pfvs keys]

/-- Every class with its entries of the table `tbl` (`targetMajorNfs`). -/
def classesNfs (ops : CheckerOps md m) (env : (Env md)) (p : (BlockShape md)) (formerTys : List (Expr md))
    (tbl : List (NestCtorNf md)) : List (TargetMajor md) → m (List (TargetMajor md))
  | [] => pure []
  | M :: Ms => do
    let es ← targetMajorNfs ops env p formerTys M.pfvs M.lvls M.ds M.ctors tbl
    let rest ← classesNfs ops env p formerTys tbl Ms
    pure ({ M with nfs := es } :: rest)

/-- A class's former type: a member's own, an outside class's stored
former at the class's levels. -/
def classFormerTy (fe : (FEnv md)) (cvTas : List (ConstantVal md)) (M : (TargetMajor md)) : m (Expr md) :=
  match M.member with
  | some t => pure (cvTas.getD t default).type
  | none => match fe.find? M.ind with
    | some (.indInfo cv _) => pure (cv.type.instantiateLevelParams cv.levelParams M.lvls)
    | _ => throw (.internal "generated recursor: a class's former vanished")

/-- **A generated constant, checked** — `checkConstantValF` without the
annotation pass: the generator writes every binder datum (`ClassGen.bm`)
and its pieces are annotated terms already, so the type is stored as
generated; inference validates the data. -/
def classConstOk (ops : CheckerOps md m) (fe : (FEnv md)) (cv : (ConstantVal md)) : m (ConstantVal md) := do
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

/-- **One recursor's generated type, checked and compared**: the record's
member, rule prefix and major index are the generated ones; the generated
type is checked as a constant under the record's name and level
parameters (`checkConstantValF`) and must be `isDefEq` to the stream's
checked type `cvRi`.  Returns the generated constant (what is stored). -/
def classRecTyOk (ops : CheckerOps md m) (fe : (FEnv md)) (g : (ClassGen md)) (k : Nat) (rc : (RecShape md))
    (cvRi : (ConstantVal md)) (c : Nat) : m (ConstantVal md) := do
  let ci := g.cls.getD c default
  unless rc.tgt == ci.member.getD k do
    throw (.invalid "generated recursor: the recursor record's member is not its class's")
  unless rc.rP == g.nP + g.slots.length && rc.mI == rc.rP + ci.nIdx do
    throw (.invalid "generated recursor: the recursor record's rule prefix or major index is \
      not the generated one")
  let gty ← unwrapOr (classGenRecTy g c) (.internal "generated recursor: recursor type")
  let cvG ← classConstOk ops fe { rc.cvR with type := gty }
  unless ← ops.isDefEq fe.env 0 cvRi.type cvG.type do
    throw (.invalid msg!"generated recursor: the type of {rc.cvR.name} is not the generated one \
      (official: invalid recursor)")
  pure cvG

/-- Every recursor's generated type, pairwise with the stream's checked
types and the recursors' classes. -/
def classRecTysOk (ops : CheckerOps md m) (fe : (FEnv md)) (g : (ClassGen md)) (k : Nat) :
    List (RecShape md) → List (ConstantVal md) → List Nat → m (List (ConstantVal md))
  | rc :: rcs, cvRi :: cvs, c :: cs => do
    let x ← classRecTyOk ops fe g k rc cvRi c
    let xs ← classRecTysOk ops fe g k rcs cvs cs
    pure (x :: xs)
  | [], [], [] => pure []
  | _, _, _ => throw (.internal "generated recursor: recursor list")

/-- **The innermost opened λ's datum**, validated as the core validates a
λ's (`Core.lean`): when the opened body `rest` is itself a λ, the datum is
the body's (lam-cod-chain); otherwise it is the zero-ness of the sort of
the body's type `ty` (lam-cod-leaf).  Nothing to check with no λ opened.

The leaf first reads the datum off `ty` without the environment
(`typeSortPW` with no constants), as the core's λ case reads it
(lam-cod-leaf by `typeSortPW`); only when that read does not give `pw` is
the sort of `ty` inferred. A read that gives `pw` is a datum in its own
right (it reads the same with any environment), so it accepts exactly
where the core's syntactic λ case does. The read suffices for generated
rules: the body's type is a motive application, headed by the motive's
variable, so `typeSortPW` takes its variable branch and reads the
elimination sort off that variable's own type, with no constant looked
up and so the same in every environment. -/
def classRuleDatumOk (ops : CheckerOps md m) (env : (Env md)) (pw : PropWhen) (rP : Nat)
    (rest ty : (Expr md)) : m Unit :=
  if rP == 0 then pure () else
    match rest.lamPw with
    | some pwI => do
      unless pw == pwI do
        throw (.notImplemented "sort-annotation mismatch (lam-cod-chain)")
    | none => do
      if typeSortPW (fun _ => none) ty == some pw then pure () else
      let tt ← ops.inferType env rP ty
      let v ← ops.ensureSort env rP tt
      unless Level.zeronessOf v == pw do
        throw (.notImplemented "sort-annotation mismatch (lam-cod-leaf)")

/-- **One generated rule, installed** (as generated: its binder data are
written): resolved and typed at the
rule-less recursors' environment `feR` (its level parameters the
recursor's), its λ-telescope over the prefix and the fields `n` long,
its λ-domains resolving at the constructors' environment `feT` and
annotated with the family's elimination datum `pw`.  Returns the
annotated rule (stored).

The rule is typed OPENED: its first `rP` λs are opened and the body
after them is inferred at depth `rP`, the innermost opened λ's datum
validated as the core validates a λ's (`classRuleDatumOk`). The stage
opens every λ (`rP = n`). Their domains are checked elsewhere: the
prefix's are the generated recursor type's first Π-domains (both close
the generator's `ClassGen.pre`), checked when that type is
(`classConstOk`); the fields' are the constructor's minor premise's own
Π-domains (both open the constructor's declared type), part of that
prefix. -/
def classRuleOk (ops : CheckerOps md m) (w : (StructWalkers md)) (feT feR : (FEnv md)) (cvR : (ConstantVal md))
    (pw : PropWhen) (rP n : Nat) (gen : (Expr md)) : m (Expr md) := do
  unless gen.looseBVarsBounded 0 && !gen.hasFvar do
    throw (.internal msg!"generated recursor: a rule of {cvR.name} is not closed")
  let genA := gen
  unless genA.allLevelParamsDefined cvR.levelParams do
    throw (.internal msg!"generated recursor: a rule of {cvR.name} names an undeclared universe \
      parameter")
  unless w.resolve feR genA do
    throw (unresolvedConstsError msg!"generated rule of {cvR.name}" genA)
  let (_, rest) ← unwrapOr (openLamsAtFvars rP genA 0)
    (.internal msg!"generated recursor: a rule of {cvR.name} does not bind the recursor's prefix")
  let ty ← ops.inferType feR.env rP rest
  classRuleDatumOk ops feR.env pw rP rest ty
  let (rbs, _) ← unwrapOr (genA.stripLams n)
    (.internal msg!"generated recursor: a rule of {cvR.name} is not a λ-telescope over the \
      recursor's prefix and the constructor's fields")
  unless rbs.all (fun b => w.resolve feT b.1) do
    throw (unresolvedConstsError msg!"the domains of a generated rule of {cvR.name}" genA)
  unless rbs.all (fun b => b.2.pw == pw) do
    throw (.internal msg!"generated recursor: a rule of {cvR.name} does not annotate its \
      λ-binders with the family's elimination datum")
  pure genA

/-- A recursor's generated rules, one per constructor of its class. -/
def classRulesOk (ops : CheckerOps md m) (w : (StructWalkers md)) (feT feR : (FEnv md)) (g : (ClassGen md))
    (recOf : Nat → Option (Key md)) (cvR : (ConstantVal md)) (pw : PropWhen) (c : Nat) :
    List (ClassCtor md) → m (List (Expr md))
  | [] => pure []
  | x :: xs => do
    let gen ← unwrapOr (classGenRule g recOf (cvR.levelParams.map .param) c x)
      (.invalid msg!"generated recursor: the rule of {x.cv.name} calls a class whose recursor the \
        stream omits (official: unknown constant)")
    let r ← classRuleOk ops w feT feR cvR pw (g.nP + g.slots.length + x.nF)
      (g.nP + g.slots.length + x.nF) gen
    let rs ← classRulesOk ops w feT feR g recOf cvR pw c xs
    pure (r :: rs)

/-- Every recursor's generated rules, at the rule-less recursors'
environment `feR`, with its class. -/
def classRecsRulesOk (ops : CheckerOps md m) (w : (StructWalkers md)) (feT feR : (FEnv md)) (g : (ClassGen md))
    (recOf : Nat → Option (Key md)) (pw : PropWhen) :
    List (ConstantVal md) → List Nat → m (List ((ConstantVal md) × (TargetMajor md) × List (Expr md)))
  | cvG :: cvs, c :: cs => do
    let rhss ← classRulesOk ops w feT feR g recOf cvG pw c (g.ctors.getD c [])
    let xs ← classRecsRulesOk ops w feT feR g recOf pw cvs cs
    pure ((cvG, g.cls.getD c default, rhss) :: xs)
  | [], [] => pure []
  | _, _ => throw (.internal "generated recursor: the recursors and their classes differ in length")

/-- The stream's recursor constants, checked (`checkConstantValF`): what
the pre-pass reads and the generated types are compared with. -/
def classStreamRecs (ops : CheckerOps md m) (fe : (FEnv md)) : List (RecShape md) → m (List (ConstantVal md))
  | [] => pure []
  | rc :: rcs => do
    let cv ← checkConstantValF ops fe rc.cvR
    let cvs ← classStreamRecs ops fe rcs
    pure (cv :: cvs)

/-- A class key moved to the block's canonical parameter variables
`params` (the pre-pass reads it over the stream recursor's own openers). -/
def classKeyCanon (params : List (Expr md)) (k : (ClassKey md)) : (ClassKey md) :=
  { k with ds := k.ds.map (targetCanonParams params) }

/-- An inductive's parameter count as the pre-pass reads it: the block's
at a member, the stored `IndCaps`' otherwise. -/
def classNPcOf (p : (BlockShape md)) (fe : (FEnv md)) (I : Key md) : Nat :=
  if p.memberNames.contains I then p.nP else
    match fe.find? I with
    | some (.indInfo _ caps) => caps.nparams
    | _ => 0

/-- The seeds: every OUTSIDE class in the positivity check's
representation (`nestSeedOf`), in order. -/
def classSeeds (ctx : (NestCtx md)) (holes : List (Expr md)) (Ms : List (TargetMajor md)) :
    List ((NestKey md) × Nat) :=
  Ms.filterMap fun M =>
    if M.member.isNone then some (nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc) else none

/-- **A class key, made checkable** (the pre-pass reads it off the
stream's RAW recursor types): moved to the block's canonical parameter
variables `params` (`classKeyCanon`), its parameters closed over them
(no loose bound variable, no free variable past the parameters — the
guard `targetMajorOf` repeats at an outside class), and annotated at the
formers' environment `env` over the parameters (depth `nP`): the raw
stream carries no binder datum, and both the positivity check's seed and
the generated recursor types read the annotated parameters. -/
def classKeyOf (ops : CheckerOps md m) (env : (Env md)) (nP : Nat) (params : List (Expr md))
    (k : (ClassKey md)) : m (ClassKey md) := do
  let k := classKeyCanon params k
  unless k.ds.all (fun x => x.bvarB == 0 && x.fvarB ≤ nP) do
    throw (.invalid "target rec: the major's parameters mention more than the \
      recursor's parameters")
  let ds ← k.ds.mapM (ops.annotate env nP)
  pure { k with ds := ds }

/-- **The classes, read and checked** (before the positivity check, at the
formers' environment `fe₁`/`env₁`): the UNVERIFIED pre-pass on the
stream's raw recursor types (`classRead`), every class key made checkable
(`classKeyOf`), every class checked as a major over the block's canonical
parameters `params` (`classMajors`), exactly one class per member.
Returns the pre-pass's reading and the classes. -/
def checkBlockClasses (ops : CheckerOps md m) (fe₁ : (FEnv md)) (env₁ : (Env md)) (p : (BlockShape md))
    (params : List (Expr md)) (ctorsAs : List (List ((ConstantVal md) × Nat))) :
    m ((ClassRead md) × List (TargetMajor md)) := do
  -- [UNVERIFIED] the pre-pass: the classes, the layout, each recursor's class
  let rd ← unwrapOr (classRead p.nP (classNPcOf p fe₁) p.recs)
    (.invalid "generated recursor: the recursor family is not of the generated shape \
      (official: invalid recursor)")
  let keys ← rd.classes.mapM (classKeyOf ops env₁ p.nP params)
  let Ms ← classMajors ops fe₁ p ctorsAs params keys
  unless (List.range p.k).all (fun t => (Ms.filter (·.member == some t)).length == 1) do
    throw (.invalid "generated recursor: the recursor family does not have exactly one class \
      per member (official: invalid recursor)")
  pure (rd, Ms)

/-- Parameterized `checkBlockClasses` using `eqLvl`. -/
def checkBlockClassesAt (eqLvl : Level → Level → m Bool) (ops : CheckerOps md m) (fe₁ : (FEnv md))
    (env₁ : (Env md)) (p : (BlockShape md)) (params : List (Expr md))
    (ctorsAs : List (List ((ConstantVal md) × Nat))) :
    m ((ClassRead md) × List (TargetMajor md)) := do
  let rd ← unwrapOr (classRead p.nP (classNPcOf p fe₁) p.recs)
    (.invalid "generated recursor: the recursor family is not of the generated shape \
      (official: invalid recursor)")
  let keys ← rd.classes.mapM (classKeyOf ops env₁ p.nP params)
  let Ms ← classMajorsAt eqLvl ops fe₁ p ctorsAs params keys
  unless (List.range p.k).all (fun t => (Ms.filter (·.member == some t)).length == 1) do
    throw (.invalid "generated recursor: the recursor family does not have exactly one class \
      per member (official: invalid recursor)")
  pure (rd, Ms)

theorem checkBlockClasses_eq_at (ops : CheckerOps md m) (fe₁ : FEnv md) (env₁ : Env md)
    (p : BlockShape md) (params : List (Expr md))
    (ctorsAs : List (List (ConstantVal md × Nat))) :
    checkBlockClasses ops fe₁ env₁ p params ctorsAs =
      checkBlockClassesAt defaultEqLvl ops fe₁ env₁ p params ctorsAs := by
  simp only [checkBlockClasses, checkBlockClassesAt, classMajors_eq_at]

/-- The recursor a call at class `t` names: the family's first recursor
at that class (`recCls` the pre-pass's reading, `cvGs` the generated
constants). -/
def classRecOf (recCls : List Nat) (cvGs : List (ConstantVal md)) (t : Nat) : Option (Key md) :=
  ((List.range cvGs.length).find? fun r => recCls.getD r 0 == t).map fun r =>
    (cvGs.getD r default).name

/-- The rule-less generated recursors consed onto the constructors'
environment `fe`. -/
def classFeR (p : (BlockShape md)) (Ms : List (TargetMajor md)) (cvGs : List (ConstantVal md))
    (recCls : List Nat) (fe : (FEnv md)) : (FEnv md) :=
  consBlockRecsBareF p 0 ((cvGs.zip recCls).map fun (cv, c) => (cv, (Ms.getD c default).nIdx)) fe

/-- **The generated recursor stage** (see the module header), at the constructors' environment `fe`, on the CLASSES (the
pre-pass's reading `rd` and the checked classes `Ms`, `checkBlockClasses`)
and the positivity check's TABLE `tbl` (every class is one of its walked
nodes: the pass walked every class from the empty stack); `params` are
the block's canonical parameter variables, `nestedBit` the elimination
guard's container bit as the caller reads it (`blockNestedBit`), to which
every outside class adds.  Returns every recursor, generated, with its
class and its generated annotated rules (what the install stores). -/
def genRecCheck (so : ShadowOps md m) (fe : (FEnv md)) (p : (BlockShape md)) (nestedBit : Bool)
    (params : List (Expr md)) (tbl : List (NestCtorNf md)) (rd : (ClassRead md)) (Ms : List (TargetMajor md))
    (cvTas : List (ConstantVal md)) (block : List (ConstantInfo md)) :
    m (List ((ConstantVal md) × (TargetMajor md) × List (Expr md))) := do
  targetRecPins p block
  let ops := so.opsAt fe
  -- the stream's recursor types, checked: the generated types are compared with them
  let cvRis ← classStreamRecs ops fe p.recs
  -- the elimination guard
  unless 0 < p.k do
    throw (.invalid "generated recursor: the block declares no family")
  if p.large && !blockLargeElimAllowed p (nestedBit || Ms.any (·.member.isNone)) then
    throw (.invalid "generated recursor: large eliminator on a block whose sort may be Prop \
      (official: elim_only_at_universe_zero)")
  let formerTys := cvTas.map (·.type)
  let Ms ← classesNfs ops fe.env p formerTys tbl Ms
  -- per class and constructor: the datum, the inductive hypotheses, node agreement
  let ctors ← classesCtors ops fe.env p formerTys rd Ms 0 Ms
  unless (rd.slots.filter ClassSlot.isMinor).length == (ctors.map List.length).sum do
    throw (.invalid "generated recursor: the recursors' prefix has a minor premise for no \
      constructor of a class (official: invalid recursor)")
  -- generation
  let formerTysC ← Ms.mapM (classFormerTy fe cvTas)
  let elim := structElimLevel p.elim p.large
  let g0 : (ClassGen md) := ⟨p.nP, params, Ms, formerTysC, rd.slots, ctors, elim, []⟩
  let pre ← unwrapOr g0.prefixBinders (.internal "generated recursor: recursor prefix")
  let g := { g0 with pre := pre }
  let cvGs ← classRecTysOk ops fe g p.k p.recs cvRis rd.recCls
  let feR := classFeR p Ms cvGs rd.recCls fe
  so.flush
  let out ← classRecsRulesOk (so.opsRuleR feR) so.walkers fe feR g
    (classRecOf rd.recCls cvGs) (Level.zeronessOf elim) cvGs rd.recCls
  so.flush
  pure out

end Ix.Kernel
