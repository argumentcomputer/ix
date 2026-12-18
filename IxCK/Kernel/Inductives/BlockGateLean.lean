module

public import IxCK.Kernel.Inductives.BlockTail
public import IxCK.Kernel.Inductives.Gate

@[expose] public section

/-!
# The inductive installer with Lean's admission checks

`leanGate` is the one `BlockGate` the executed entries run: every check of
`IxCK/Kernel/Inductives/Gate.lean`'s table, each at the call point where its
inputs are in hand, and `checkBlock` is the installer at that gate.  A check's
`reject` is thrown as `.invalid`, its `decline` as `.notImplemented`, so every
verdict other than `ok` refuses the block.

| check | call point | read from |
|---|---|---|
| G2 `uniformOccs`, `paramsSyntactic` | `declared` | the declared formers and constructors, stored order |
| `rawIsRec` | `rawRec` | the declared constructors, against `blockRawRec` |
| G3 `auxClasses` | `pass` | the declared constructors, the environment's inductives (`gateContainerView`), the motives the pre-pass read, the first recursor's type |
| G7 `oneRecPerClass` | `pass` | G3's list, the recursor types, Lean's prefix length |
| G5 `elimLevel`, K `kTarget` | `pass` | the former stage's result sort, the first constructor's field sorts |
| G1 `recordPins` | `pass` | the block's stored records (`BlockRecords`), tied to the declaration (`gateRecordsTied`), with Lean's facts: index counts (members: the former stage's; auxiliary types: a `whnf` telescope), G3, G5, K |
| G4 `auxRewrite`, `validIndApp` | `pass` | the AUXILIARY-REWRITTEN constructors, members' and auxiliary types', reduced with `ops.whnf` at the formers' environment extended by the auxiliary keys as axioms (`gateCtorIHs`); compared with the inductive hypotheses the recursors' minor premises carry |
| member-freeness `memberFree` | `pass` | the member constructors' walked normal forms (`BlockPass.nfs`, member-abstracted); not the table (`BlockPass.tbl`), whose entries carry the members by construction (`nestCtorNf` moves the holes back to their instantiations) |
| G6 `recursorsEq` | `installed` | each stored recursor, as stored, against the generated one installed under its key: type, rule count, rules' field counts and right-hand sides, syntactically up to level equivalence (binder annotations not compared: the generated recursor is installed); a block with a `let` in a former, constructor or auxiliary type is declined at `pass` |
| eta, unit-likeness, K | `installed` | the installed formers' capabilities, against `nonRecStructure`, `unitLike`, `kTarget` |

G1 reads the stored record fields a declaration does not carry (each
recursor's level count, its parameter, motive, minor and index counts, its K
flag; each inductive's parameter and index counts).  They reach the installer
as `BlockRecords`, beside the declaration; a block without them is rejected.
-/

namespace Ix.Kernel

open Ix.Kernel.Inductives.Gate

variable {md : Mode}

/-- **A block's stored record fields**, as the front end read them: the
inductive records in member order, each member's constructor records in
order, the recursor records in the block's order.  G1 compares each with
Lean's value. -/
structure BlockRecords (md : Mode) where
  inds : List IndRecord
  ctors : List (List (CtorRecord md))
  recs : List RecRecord
  deriving Inhabited

variable {m : Type → Type} [Monad m] [MonadExcept (CheckError md) m]

/-- A gate verdict as the installer's outcome: `reject` is `.invalid`,
`decline` is `.notImplemented`. -/
def gateVerdict (check : String) : Verdict → m Unit
  | .ok => pure ()
  | .reject why => throw (.invalid s!"{check}: {why}")
  | .decline why => throw (.notImplemented s!"{check}: {why}")

/-- A gate result carrying a value: its error verdict refuses the block. -/
def gateExcept (check : String) : Except Verdict α → m α
  | .ok a => pure a
  | .error v => do
    gateVerdict check v
    throw (.internal s!"{check}: an ok verdict in the error position")

/-- **The environment's inductive type `I`, as Lean's `get_all` sees it**
(`ContainerView`): its parameter and level parameter counts and its block's
types, each with its constructor types, in the block's order, read from the
installed formers' records (`IndCaps.all`, `nparams`, `ctors`).  `none` for a
member of the block being checked, for anything that is not an installed
inductive, and for an inductive installed without its block's record
(`all = []`): a nested occurrence through it is then not in G3's list, and
G3 refuses the block. -/
def gateContainerView (find? : Key md → Option (ConstantInfo md)) (names : List (Key md))
    (I : Key md) : Option (ContainerView md) :=
  if memKey names I then none
  else
    match find? I with
    | some (.indInfo cv caps) =>
      if caps.all.isEmpty then none
      else do
        let members ← caps.all.mapM fun J =>
          match find? J with
          | some (.indInfo cvJ capsJ) => do
            let cts ← capsJ.ctors.mapM fun c =>
              match find? c with
              | some (.ctorInfo cvC _ _) => some cvC.type
              | _ => none
            pure ({ key := J, type := cvJ.type, ctorTypes := cts } : ContainerMember md)
          | _ => none
        pure { nParams := caps.nparams, nLvls := cv.levelParams.length, members }
    | _ => none

/-- The key the gate gives auxiliary type `j` of a block whose first member
is `n0`, while it reduces the auxiliary-rewritten constructors. -/
def gateAuxKey (n0 : Key md) (j : Nat) : Key md :=
  .aux (.aux (.aux n0 .auxFamily) .recursor) (.member j)

/-- The bound on a `whnf` telescope's length. -/
def gateFuel : Nat := 1 <<< 20

/-- The binders of `e`'s `whnf` telescope at depth `d` (Lean's
`m_nindices` loop, IC:263-284). -/
def gateWhnfPis (ops : CheckerOps md m) (env : Env md) : Nat → Nat → Expr md → m Nat
  | 0, _, _ => throw (.notImplemented "gate: whnf telescope out of fuel")
  | fuel + 1, d, e => do
    match ← ops.whnf env d e with
    | .forallE dom body _ =>
      let n ← gateWhnfPis ops env fuel (d + 1) (body.instantiate1 (.fvar d dom))
      pure (n + 1)
    | _ => pure 0

/-- **Lean's `check_positivity` and `is_rec_argument` on one field domain**
`e` at depth `d` (IC:424-452): `whnf`; no class occurs: not recursive; a
`∀` whose domain names a class: a non-positive occurrence; a `∀`: the body;
otherwise `is_valid_ind_app` (`validIndApp`) gives the class, and an
occurrence that is no valid application is Lean's reject. -/
def gatePositive (ops : CheckerOps md m) (env : Env md) (classes : List (Key md))
    (nLvls nP : Nat) (classIdx : List Nat) : Nat → Nat → Expr md → m (Option Nat)
  | 0, _, _ => throw (.notImplemented "G4: whnf telescope out of fuel")
  | fuel + 1, d, e => do
    let t ← ops.whnf env d e
    if !occConst classes t then pure none
    else
      match t with
      | .forallE dom body _ =>
        if occConst classes dom then
          throw (.invalid "G4: a constructor field has a non positive occurrence of the \
            datatypes being declared")
        else
          let body' := body.instantiate1 (.fvar d dom)
          gatePositive ops env classes nLvls nP classIdx fuel (d + 1) body'
      | _ =>
        match validIndApp classes nLvls nP classIdx d (t.abstractRange 0 d) with
        | some (some c) => pure (some c)
        | some none =>
          throw (.invalid "G4: invalid occurrence of a datatype being declared in a \
            constructor's field")
        | none =>
          throw (.notImplemented "G4: a recursive field's levels equal the block's only up \
            to equivalence")

/-- **The inductive hypotheses Lean's recursor gives one constructor** of the
auxiliary declaration: `(field, class)` for each field (binders after the
`nP` parameters, syntactic, IC:506-511) whose domain is a valid application
of a class.  `ty` is the constructor's auxiliary-rewritten type, as stored;
it has no `let` (`gatePass` declines a block with one before G4), so
`ops.whnf` can reduce its domains as they are. -/
def gateCtorIHs (ops : CheckerOps md m) (env : Env md) (classes : List (Key md))
    (nLvls nP : Nat) (classIdx : List Nat) (ty : Expr md) : m (List (Nat × Nat)) := do
  let some (fvs, _) := openPisAtFvars (piCount ty) ty 0
    | throw (.internal "G4: constructor telescope")
  let fields := (fvs.drop nP).zipIdx
  fields.foldlM (init := []) fun acc (fv, i) => do
    let dom := fv.fvarTypeD
    if occConst classes dom then
      match ← gatePositive ops env classes nLvls nP classIdx gateFuel (nP + i) dom with
      | some c => pure (acc ++ [(i, c)])
      | none => pure acc
    else pure acc

/-- The inductive hypotheses the recursors' minor premises carry for each
constructor of class `c`, in minor order (the pre-pass's reading). -/
def gateMinorIHs (rd : ClassRead md) (c : Nat) : List (List (Nat × Nat)) :=
  rd.slots.filterMap fun
    | .minor cls _ ihs => if cls == c then some ihs else none
    | .motive _ => none

/-- **The stored records belong to this declaration**: one record per
member, constructor and recursor, in the declaration's order, each agreeing
with what the declaration carries (level counts, a constructor's type,
parameter and field counts, a recursor's argument sums `rulePrefix` and
`majorIdx` and its rules' field counts). -/
def gateRecordsTied (r : BlockRecords md) (members : List (MemberShape md))
    (cs : List (ConstantVal md × Nat × Nat))
    (rs : List (ConstantVal md × Nat × Nat × List (RecRule md))) : Bool :=
  r.inds.length == members.length &&
  (r.inds.zip members).all (fun (i, ms) => i.lvls == ms.cvT.levelParams.length) &&
  r.ctors.length == members.length &&
  (r.ctors.zip members).all (fun (crs, ms) =>
    crs.length == ms.ctors.length &&
    (crs.zip ms.ctors).all fun (cr, c) => cr.type == c.1.type) &&
  r.ctors.flatten.length == cs.length &&
  (r.ctors.flatten.zip cs).all (fun (cr, cv, nPc, nF) =>
    cr.lvls == cv.levelParams.length && cr.params == nPc && cr.fields == nF) &&
  r.recs.length == rs.length &&
  (r.recs.zip rs).all fun (rr, cv, mI, rP, rules) =>
    rr.lvls == cv.levelParams.length &&
    rr.params + rr.motives + rr.minors == rP &&
    rP + rr.indices == mI &&
    rr.ruleFields == rules.map (·.nfields)

/-- **`BlockGate.declared`**: G2 and the syntactic parameter reading, on the
declared constructors and the first declared former. -/
def gateDeclared (p₀ : BlockParts md) : m Unit := do
  let ctorTys := p₀.allCtors.map (·.1.type)
  gateVerdict "G2" (uniformOccs p₀.memberNames p₀.lps.length p₀.nP ctorTys)
  let some ms0 := p₀.members.head? | throw (.internal "gate: a block without a member")
  gateVerdict "parameters" (paramsSyntactic p₀.nP ms0.cvT.type ctorTys)

/-- **`BlockGate.rawRec`**: the installer's `is_rec` is Lean's. -/
def gateRawRec (p₀ : BlockParts md) (isRec : Bool) : m Unit :=
  unless isRec == rawIsRec p₀.memberNames (p₀.allCtors.map (·.1.type)) do
    throw (.invalid "raw is_rec: the installer's verdict is not Lean's")

/-- Does `e` contain a `let`? -/
def gateHasLet : Expr md → Bool
  | .letE .. => true
  | .app f a => gateHasLet f || gateHasLet a
  | .lam t b _ | .forallE t b _ => gateHasLet t || gateHasLet b
  | .proj _ _ e => gateHasLet e
  | .fvar _ t => gateHasLet t
  | .bvar _ | .sort _ | .const _ _ | .lit _ => false

/-- **`BlockGate.pass`**: G3, G7, G5 and K, G1, G4 and the member-freeness
scan, in that order. -/
def gatePass (recs? : Option (BlockRecords md)) (ops : CheckerOps md m)
    (block : List (ConstantInfo md)) (q : BlockPass md (Env md)) : m Unit := do
  let p := q.p
  let names := p.memberNames
  let nP := p.nP
  let nLvls := p.lps.length
  let k := names.length
  let some ms0 := p.members.head? | throw (.internal "gate: a block without a member")
  let some (_, cs, rs) := blockSplit block | throw (.invalid "gate: the block does not split")
  let some rc0 := p.recs.head?
    | throw (.notImplemented "gate: a block without a recursor")
  let memberCtors := p.allCtors.map (·.1.type)
  let lookup := gateContainerView q.env₁.find? names
  -- G3
  let aux ← gateExcept "G3"
    (auxClasses names nP memberCtors lookup q.rd.classes.length rc0.cvR.type)
  let nClasses := k + aux.length
  let nMinors := p.numCtors + (aux.map (·.ctorBodies.length)).sum
  -- G6's precondition: Lean builds its recursors from these terms, keeping
  -- their `let`s; the generated recursors are built from annotated, let-free
  -- terms, so with a `let` here no stored recursor can be compared
  -- syntactically with Lean's
  if (p.members.any fun ms => gateHasLet ms.cvT.type) || memberCtors.any gateHasLet ||
      aux.any (fun a => gateHasLet a.type || a.ctorBodies.any gateHasLet) then
    throw (.notImplemented "G6: a former, constructor or auxiliary type with a `let`: the \
      generated recursors are let-free and Lean's are not, so the stored ones cannot be \
      compared with Lean's")
  -- G7
  gateVerdict "G7"
    (oneRecPerClass names nP (nP + nClasses + nMinors) aux lookup (p.recs.map (·.cvR.type)))
  -- G5 and K
  let ctor0 := (ms0.ctors.head?.map (·.1.type)).getD (.sort .zero)
  let fieldSorts := (q.sortsss.head?.bind (·.head?)).getD []
  gateVerdict "G5" (elimLevel p.large p.resSort nClasses ms0.ctors.length nP ctor0 fieldSorts)
  let kT := kTarget p.resSort nClasses ms0.ctors.length nP ctor0
  -- Lean's index counts: the members' from the former stage, the auxiliary
  -- types' from their `whnf` telescopes in the parameter context
  let some (ps, _) := openPisAtFvars nP ms0.cvT.type 0
    | throw (.invalid "gate: the first former has fewer binders than parameters")
  let memberIdx := p.members.map (·.nIdx)
  let auxIdx ← aux.mapM fun a =>
    gateWhnfPis ops q.env₁ gateFuel nP (a.type.instantiateList ps.reverse)
  -- G1
  let some recs := recs?
    | throw (.invalid "G1: the block's stored record fields (recursor level, parameter, \
        motive, minor and index counts, K flags) are not in hand")
  unless gateRecordsTied recs p.members cs rs do
    throw (.invalid "G1: the stored records are not this declaration's")
  let facts : BlockFacts :=
    { nP, nLvls, memberIdx, auxIdx, auxCtorFields := aux.map (·.ctorFields),
      large := p.large, k := kT }
  gateVerdict "G1" (recordPins facts recs.inds recs.ctors recs.recs)
  -- G4: the auxiliary-rewritten constructors, reduced with the auxiliary keys stuck
  let auxKeys := (List.range aux.length).map (gateAuxKey ms0.cvT.name)
  unless auxKeys.all (fun key => (q.env₁.find? key).isNone) do
    throw (.notImplemented "G4: an auxiliary key is already declared")
  let envA : Env md :=
    ⟨(aux.zip auxKeys).map (fun (a, key) =>
        .axiomInfo ⟨key, p.lps, rewrapParams ms0.cvT.type a.type nP⟩) ++ q.env₁.consts⟩
  let classes := names ++ auxKeys
  let classIdx := memberIdx ++ auxIdx
  let memberRw ← p.members.mapM fun ms => ms.ctors.mapM fun c =>
    gateExcept "G4" (auxRewrite names lookup nLvls nP aux auxKeys c.1.type)
  let auxRw ← aux.mapM fun a => a.ctorBodies.mapM fun b => do
    let body ← gateExcept "G4" (rewriteNested names lookup nLvls nP aux auxKeys 0 b)
    pure (rewrapParams ms0.cvT.type body nP)
  let ihss ← (memberRw ++ auxRw).mapM fun tys =>
    tys.mapM (gateCtorIHs ops envA classes nLvls nP classIdx)
  unless ihss == (List.range nClasses).map (gateMinorIHs q.rd) do
    throw (.invalid "G4: the recursors' inductive hypotheses are not at the classes Lean's \
      recursive fields name")
  -- member-freeness of the member constructors' walked normal forms
  gateVerdict "member-freeness" (memberFree names q.nfs.flatten)

/-- **`BlockGate.installed`**: G6, then the installed formers' capabilities
against Lean's (eta, unit-likeness and K only where Lean has them).

G6 compares each stored recursor as stored: `recursorsEq` (syntactic up to
level equivalence; binder annotations (`BinderMeta.pw`) are IxCK's, not
Lean's, and are not compared: the installed recursor is the generated one,
so the stored annotations reach nothing).  It is reached only for a
block whose formers, constructors and auxiliary types have no `let`
(`gatePass` declines the others), where Lean's recursors are let-free like
the generated ones. -/
def gateInstalled (_ops : CheckerOps md m) (block : List (ConstantInfo md))
    (q : BlockPass md (Env md)) (env' : Env md) : m Unit := do
  let p := q.p
  let some (_, _, rs) := blockSplit block | throw (.invalid "gate: the block does not split")
  let input := rs.map fun (cv, _, _, rules) =>
    ({ type := cv.type, rules := rules.map fun r => (r.nfields, r.rhs) } : RecTerms md)
  let gen ← rs.mapM fun (cv, _, _, _) =>
    match env'.find? cv.name with
    | some (.recInfo cvG _ _ rulesG) =>
      pure ({ type := cvG.type, rules := rulesG.map fun r => (r.nfields, r.rhs) } : RecTerms md)
    | _ => throw (.invalid "G6: a recursor of the block is not installed under its key")
  gateVerdict "G6" (recursorsEq input gen)
  let isRec := rawIsRec p.memberNames (p.allCtors.map (·.1.type))
  let some ms0 := p.members.head? | throw (.internal "gate: a block without a member")
  let ctor0 := (ms0.ctors.head?.map (·.1.type)).getD (.sort .zero)
  let kT := kTarget p.resSort p.recs.length ms0.ctors.length p.nP ctor0
  p.members.forM fun ms => do
    match env'.find? ms.cvT.name with
    | some (.indInfo _ caps) =>
      let nF := (ms.ctors.head?.map (·.2)).getD 0
      if caps.eta && !nonRecStructure isRec ms.ctors.length ms.nIdx then
        throw (.invalid "eta: the installed former has structure eta where Lean's has none")
      if caps.unitlike && !unitLike isRec ms.ctors.length ms.nIdx nF then
        throw (.invalid "unit-like: the installed former is unit-like where Lean's is not")
      if caps.ruleK && !kT then
        throw (.invalid "K: the installed former has K where Lean's recursor has none")
    | _ => throw (.internal "gate: an installed former is missing")

/-- **The one gate the entries run**: every check of the gate table, at the
call points of `BlockGate`, with the block's stored records `recs?`. -/
def leanGate (recs? : Option (BlockRecords md)) : BlockGate md m where
  declared _ p₀ := gateDeclared p₀
  rawRec _ p₀ isRec := gateRawRec p₀ isRec
  pass ops block q := gatePass recs? ops block q
  installed ops block q env' := gateInstalled ops block q env'

/-- **Check and install an inductive block** with every Lean-faithfulness
check (`leanGate`), given the block's stored records. -/
def checkBlock (recs? : Option (BlockRecords md)) (ops : CheckerOps md m) (env : Env md)
    (block : List (ConstantInfo md)) (p₀ : BlockParts md) : m (Env md) :=
  checkBlockGated (leanGate recs?) ops env block p₀

end Ix.Kernel
