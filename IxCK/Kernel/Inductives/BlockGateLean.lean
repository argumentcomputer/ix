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
| G6 `checkStoredRecs` | the tail (`checkBlockTail`, every gate) | each stored recursor, as stored, against the generated one: name, level parameters, rule count, rules' constructor keys and field counts, type and right-hand sides, up to level equivalence and Lean's type-annotation consumption (`leanRecEq`: by name and mandatory in Source mode, by role and per layer in the address modes), at member and outside majors alike; in a block whose declared terms carry a `let`, stored `let`s compared by their ζ-reducts and each the declared one (`checkStoredLets`); the stored recursor, let-free, is installed. A block with a `let` elsewhere than `gateLetsPlaced` allows, a nested block with a `let`, or a block whose auxiliary types carry one, is declined at `pass` |
| eta, unit-likeness, K | `installed` | the installed formers' capabilities, against `nonRecStructure`, `unitLike`, `kTarget` |

G1 reads the stored record fields a declaration does not carry (each
recursor's level count, its parameter, motive, minor and index counts, its K
flag; each inductive's parameter and index counts).  They reach the installer
as `BlockRecords`, beside the declaration; a block without them is rejected.
-/

namespace Ix.Kernel

open Ix.Kernel.Inductives.Gate

variable {md : Mode}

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
G3 refuses the block.

The records are trusted, not checked: `all` is taken as the block's complete former list,
`nparams` as its parameter count and each member's `ctors` as its complete constructor list.
That is sound because every stored `.indInfo` with `all ≠ []` was stored by `consBlockInds`
with `blockCapsAt` of its own checked block, or is a basis pin whose record lists its own block
and constructors. Installs never change a stored constant (see `nestContainer`). -/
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
a domain it reduces has no `let` (`gatePass` declines a block with one, before G4, unless no
field domain of a constructor with a `let` names a member, `gateLetsPlaced`), so `ops.whnf` can
reduce those domains as they are. -/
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

/-- **Where a block's declared `let`s may sit**: in the first former's parameter domains, and
in a constructor's parameter and field domains, provided that no field domain of a constructor
with a `let` names a member (G4 reduces such domains with `ops.whnf`, which takes let-free
terms). Lean's recursors keep the `let`s of exactly these domains (the first former's
parameters, `check_inductive_types`, IC:253-285; the fields, `mk_rec_infos`, IC:661-676; a
constructor's parameter domains are only compared with the former's, IC:470-476), and
`checkStoredLets` compares them with the stored recursors. -/
def gateLetsPlaced (names : List (Key md)) (p : BlockParts md) : Bool :=
  (match p.members with
   | ms0 :: rest =>
     (match ms0.cvT.type.stripPis p.nP with
      | some (_, body) => !gateHasLet body
      | none => false) &&
     rest.all (fun ms => !gateHasLet ms.cvT.type)
   | [] => false) &&
  p.allCtors.all fun (cv, nF) =>
    if gateHasLet cv.type then
      match cv.type.stripPis (p.nP + nF) with
      | some (bs, res) => !gateHasLet res && (bs.drop p.nP).all (fun (d, _) => !occConst names d)
      | none => false
    else true

/-- **The `let`s G6 does not compare**: with a `let` in a declared former or constructor
(`memberCtors`, the declared constructor types), a block with auxiliary types `aux` or a `let`
outside `gateLetsPlaced`; otherwise a `let` in an auxiliary type. -/
def gateLetsDecline (names : List (Key md)) (p : BlockParts md) (memberCtors : List (Expr md))
    (aux : List (AuxType md)) : Bool :=
  if (p.members.any fun ms => gateHasLet ms.cvT.type) || memberCtors.any gateHasLet then
    !(aux.isEmpty && gateLetsPlaced names p)
  else aux.any (fun a => gateHasLet a.type || a.ctorBodies.any gateHasLet)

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
  -- G6's precondition: Lean builds its recursors from the declared terms,
  -- keeping their `let`s, and the generated recursors from annotated, let-free
  -- terms. The stored `let`s are compared with the declared ones where
  -- `gateLetsPlaced` allows them; G3 reads the auxiliary types off the declared
  -- terms, `let`s included, and the generator off the ζ-reduced ones, so a
  -- nested block with a `let` is declined
  if gateLetsDecline names p memberCtors aux then
    throw (.notImplemented "G6: a `let` whose recursor counterpart is not compared with Lean's \
      (in a nested block, an auxiliary type, a former outside the first former's parameter \
      domains, a constructor's result type, or a constructor whose fields name a member)")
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

/-- **`BlockGate.installed`**: the installed formers' capabilities against
Lean's (eta, unit-likeness and K only where Lean has them).  G6 runs in the
tail (`checkStoredRecs`), whose comparison the model's theorems rest on. -/
def gateInstalled (_ops : CheckerOps md m) (_block : List (ConstantInfo md))
    (q : BlockPass md (Env md)) (env' : Env md) : m Unit := do
  let p := q.p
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
