import IxCCCorrect.VerifySoundShipped
import IxCCCorrect.GroundArray
import IxCCCorrect.CompileCertified
import IxCCCorrect.GroundCheck
import IxCCCorrect.GroundShape
import IxCC.Compile
import IxCC.Src.AutoHints
import IxCC.Shape.Src.ProduceT

/-! # `ixmp-ground`: the grounded verifier's verdict on a compiled program (lane R, harness mode)

For lane S's coverage table (the column "grounded"): compiles a closure on the certified plain-RC
route exactly as the command line's certified path does (ingress with the `ix compile` sidecar,
`Compile.certify .on` under `withRetry`, `Compile.build`), then runs the grounded verifier
`IxCC.Correct.verifySound` (and, when it accepts, `verifySoundShipped` on the file with an
attached trailer) with the witnesses its producer side computes (`shapeCertOf`, the reading's key
map, `closureOf`, `instWalk`), as `IxCCTests/EvalCert/VerifySoundProbe.lean` does for `fib`.
First it runs `verifySoundShipped` with the certificate of the shape producer for arrays
(`produceAllT`): when its array route accepts (`verifySoundShippedA`: `certOkT`, `NeverStuck`, a trap
allowed and reported; the array family's grounding `groundPredA`), the verdict says so. The array
family's parts and the array route's shape decision are printed under `ground` refusals.

An accepted program is **accepted by the grounded verifier** (`verifySoundShipped_sound`: `Tier1 ∧
Tier2`, relative to the kernel's meaning). A refused one gets the first refusing stage, in
`verifySoundCore`'s order, and the conjunct that refuses: `replay`, `build`, `bytes`, `shape`
(`SrcShape.certOk`, with the first instances `entryOk` refuses), `ground` (`budget`, then
`groundOkB`'s first refusal by name, `groundRefusal`, then `shapeRoot`, then `abi`). The word
conjunct's view of the closure (how many entries of each kind, and which `.array`/`.limb` entries
`wordB` refuses) is printed under `ground` refusals.

This is a test program: it reports and asserts nothing; its exit code is `0` (accepted), `1`
(refused) or `2` (did not compile). -/

namespace IxCCTests.IxMP.Ground

open IxCC IxCC.Correct

/-- The reading's key map as the grounded verifier takes it (`verifySound`'s `κ`). -/
def keyMapOf (rd : Src.KernelFront.Reading) (src : Src.Program) : Src.NatMap IxCC.Grounding.KKey :=
  src.consts.toList.foldl (fun m (c, _) =>
    match rd.key? c with
    | some k => m.insert c k
    | none => m) .leaf

/-- A constant's name from the closure's metadata, else its address. -/
def nameOf (names : Std.HashMap String Ixon.Address) (p : Src.Program) (c : Src.CId) : String :=
  let a := p.addr c
  match names.toList.find? (fun (_, b) => b == a) with
  | some (n, _) => n
  | none => s!"#{((toString a).take 10).toString}"

/-- The kind of a table resolution. -/
def kindOf : Option Src.Resolve → String
  | some (.prim op) => s!"prim {op.name}"
  | some (.csimp ..) => "csimp"
  | some (.eqn ..) => "eqn"
  | some (.case _) => "case"
  | some (.word w op _) => s!"word {op.leanName w}"
  | some (.array op _) => s!"array {repr op}"
  | some (.limb op _) => s!"limb {op.leanName}"
  | none => "body"

/-- Which of the array clause's keys `arrayAuxOf?` finds (diagnostic). -/
def arrayKeysReport (r : EnvReading) : String :=
  let pins := Src.Table.ArrayPins.fixed
  let key := fun (n : Option Nat) => n.bind fun n => r.keyAt (Src.Pinned.addrOfNat n)
  let pinned := [("Array", pins.arrayType), ("Array.mk", pins.arrayMk), ("Array.toList", pins.arrayToList),
    ("List.length", pins.listLength), ("List.concat", pins.listConcat),
    ("List.dropLast", pins.listDropLast), ("List.set", pins.listSet), ("List.getD", pins.listGetD)]
  let missingPins := (pinned.filter fun (_, n) => (key n).isNone).map (·.1)
  let listRec := (r.kenv.consts.find? fun ci =>
    match ci with
    | .recInfo _ 4 4 [r0, _] => r0.ctor == Ix.Kernel.listNilName
    | _ => false).map (·.name)
  let idEq := listRec.bind fun k => (thm0Keys r.kenv).find? fun t =>
    IxCC.Grounding.listCanonB r.kenv { listRec := k, listIdEq := t }
  let ops := match key pins.listLength, key pins.listConcat, key pins.listDropLast, key pins.listSet,
      key pins.listGetD with
    | some a, some b, some c, some d, some e => (listOpsKeysOf? r.kenv a b c d e).isSome
    | _, _, _, _, _ => false
  s!"pinned keys missing {missingPins}, List.rec {listRec.isSome}, list_id_eq {idEq.isSome}, \
    List helpers {ops}"

/-- The array family's grounding (`groundPredA`, E1) on the closure, with its parts (diagnostic). -/
def arrayFamilyNotes (claim : Claim) (r : EnvReading) (κ : Src.NatMap IxCC.Grounding.KKey)
    (Sl : List Src.CId) (Inst : List (Src.CId × Src.Levels)) (src : Src.Program)
    (checked : Src.Relevance.Checked) (ann : Src.Relevance.Ann)
    (view0 : Option Sem.Obs → Option (Option Sem.Obs)) (target : Ixon.Address) (root : Src.CId)
    (res : IxCC.Grounding.FoTy) : List String :=
  let InstA := instWithArrays src Inst
  let Sl := slWithArrays src Sl
  let κFn := keyFnOfMap κ
  let tab := IxCC.Grounding.KTab.of r.kenv
  let lpsOf := lpsMapK tab κFn
  let env' := IxCC.Grounding.selEnv src r.kenv κFn Sl
  let I := Lam.Erase.Input.ofProgram src checked
  let predA := groundPredA claim r κ Sl Inst src checked ann view0
  match arrayAuxOf? r with
  | none => [s!"array family (E1): groundPredA {predA}; keys not found: {arrayKeysReport r}"]
  | some aux =>
    let parts := IxCC.Grounding.checkPartsBigNat src env' κFn lpsOf ann Sl aux limbAuxNone
    let badArr := Sl.filter fun c => match src.table.resolveOf c with
      | some (.array op thm) =>
        !(IxCC.Grounding.arrayHeadB env' (κFn c) op &&
          (IxCC.Grounding.arrayStmtOkB env' aux.ak aux.lo (κFn c) (κFn thm) op ||
            IxCC.Grounding.arrayMkOkB aux.ak (κFn c) op))
      | _ => false
    let gA := groundOkBA src ann I view0 r.keyAt claim.target target root res κFn lpsOf Sl env'
      InstA aux limbAuxNone
    let rootOk := IxCC.Grounding.rootCheck src env' κFn Sl ann root
      (List.replicate (arityOf src root) IxCC.Grounding.FoTy.nat) res
    let falseParts := (parts.filter (!·.2)).map (·.1)
    let punit := Sl.all (IxCC.Grounding.punitSortB src env' κFn)
    let noCanon := IxCC.Grounding.noCanonAB src env' κFn Sl
    let litDefs := IxCC.Grounding.litDefsB env'
    let instOk := IxCC.Grounding.instCheckB src env' κFn lpsOf [root] InstA
    let headOk := IxCC.Grounding.headRegimeSB src env' κFn lpsOf ann Sl
    let bigOk := arrOkB src ann InstA
    let resOk := resultOkB src I view0 r.keyAt κFn res
    let pinNotes := [("Array.mk", src.known.arrayMk, ([0] : Src.Levels)),
        ("List.nil", src.known.listNil, [0]), ("List.cons", src.known.listCons, [0]),
        ("Prod.mk", src.known.prodMk, [0, 0])].map fun (n, oc, ls) =>
      match oc with
      | none => s!"{n} not pinned"
      | some c => s!"{n}: in Sl {Sl.contains c}, class {(IxCC.Grounding.constClass ann c).isSome}, \
          okIn {IxCC.Grounding.okInB src ann InstA c ls}"
    let common := [("eqBasis", IxCC.Grounding.eqBasisB env'), ("listBasis", IxCC.Grounding.listBasisB env'),
      ("arrayBasis", IxCC.Grounding.arrayBasisB env' aux.ak),
      ("listCanon", IxCC.Grounding.listCanonB env' aux.lc),
      ("listOpsStored", IxCC.Grounding.listOpsStoredB env' aux.lo),
      ("arrayPinsOk", IxCC.Grounding.arrayPinsOkB src env' κFn lpsOf Sl aux.ak)]
    let commonFalse := (common.filter (!·.2)).map (·.1)
    [s!"array family (E1): groundPredA {predA}; groundOkBA {gA}; rootCheck {rootOk}, false parts \
        {falseParts}, punitSort {punit}, noCanonAB {noCanon}, litDefs {litDefs}, instCheck {instOk}, \
        headRegime {headOk}, arrOk {bigOk}, noLimb {noLimbB src Sl}, result {resOk}"] ++
      [s!"array family: false common parts {commonFalse}; pins {pinNotes}"] ++
      (badArr.take 12).map fun c => s!"array family: arrayB refuses the entry {c} ({kindOf (src.table.resolveOf c)})"

/-- What the tool found. -/
structure Verdict where
  accepted : Bool
  stage : String
  detail : String
  notes : List String := []
  /-- a negative control was accepted (a failure of the verifier) -/
  controlFailed : Bool := false

/-- The reading with the projection guards of the structure stored at `k` set to a data sort
(`Sort 1`): the negative control of the relaxed `proj` conjunct (IxMP lane R, task 3). -/
def guardsToData (env : IxCC.Grounding.KEnv) (k : IxCC.Grounding.KKey) : IxCC.Grounding.KEnv :=
  { env with consts := env.consts.map fun ci =>
      if ci.name == Ix.Kernel.projTableName k then
        match ci with
        | .projInfo tbl => .projInfo { tbl with guards := tbl.guards.map fun _ => .succ .zero }
        | ci => ci
      else ci }

/-- The constants of `Sl` (at most six) whose run terms name the constructor of the one-constructor
inductive `c` (diagnostic: where a refused structure's constructor is reached from). -/
def projReachers (src : Src.Program) (Sl : List Src.CId) (c : Src.CId) : List Src.CId :=
  match src.decl? c with
  | some (.induct _ _ _ _ _ [c₁]) =>
    (Sl.filter fun d => (IxCC.Grounding.runTerms src d).any fun t =>
      (IxCC.Grounding.constsOf t).contains c₁).take 6
  | _ => []

/-- The structures of `Sl` the relaxed `proj` conjunct admits only because every field is a proof
(`projPropB`, not `projB`), by name. -/
def propStructs (src : Src.Program) (env' : IxCC.Grounding.KEnv) (κFn : Src.CId → IxCC.Grounding.KKey)
    (Sl : List Src.CId) : List Src.CId :=
  Sl.filter fun c => IxCC.Grounding.projPropB src env' κFn c && !IxCC.Grounding.projB src env' κFn Sl c &&
    match src.decl? c with
    | some (.induct _ _ _ _ _ [c₁]) => Sl.contains c₁
    | _ => false

/-- A kernel term is first-order: applications of constants, variables and literals only. -/
def firstOrderK : IxCC.Grounding.KExpr → Bool
  | .app f a => firstOrderK f && firstOrderK a
  | .const _ _ | .bvar _ | .lit _ | .sort _ => true
  | _ => false

/-- **Why `corrStrSB` refuses** (the first failing node, for the census): structural on the Src term,
as `corrStrSB`; at a `let` whose copy is under a binder and fits neither the closure-capture nor the
witness shape, the path's λ domains (closed constants or not) and whether the copy is first-order. -/
def corrWhy (κ : Src.CId → IxCC.Grounding.KKey) (lps : List Nat) :
    IxCC.Grounding.Sig → Src.Term → IxCC.Grounding.KExpr → Option String
  | σ, .app f a _ _, .app f' a' =>
    (corrWhy κ lps σ f f').orElse fun _ => corrWhy κ lps σ a a'
  | σ, .lam _ d b, .lam d' b' _ =>
    (corrWhy κ lps σ d d').orElse fun _ => corrWhy κ lps (IxCC.Grounding.liftσ σ) b b'
  | σ, .pi _ d c, .forallE d' c' _ =>
    (corrWhy κ lps σ d d').orElse fun _ => corrWhy κ lps (IxCC.Grounding.liftσ σ) c c'
  | σ, .proj s i x, .proj k j x' =>
    if k == κ s && i == j then corrWhy κ lps σ x x' else some "projection mismatch"
  | σ, .letE _ _ _ _ v b, e =>
    match IxCC.Grounding.zcopy b e with
    | some v' =>
      let body := fun (_ : Unit) => corrWhy κ lps (some v' :: σ) b e
      if IxCC.Grounding.subAt0B v' e then (corrWhy κ lps σ v v').orElse body
      else if IxCC.Grounding.cloShapeB b e v' then
        (corrWhy κ lps (σ.map (·.map (Ix.Kernel.Expr.liftLooseBVars 1 0))) v
          (v'.liftLooseBVars 1 0)).orElse body
      else
        match IxCC.Grounding.witSite? b e with
        | some (Δ, cp) =>
          (corrWhy κ lps (σ.map (·.map (Ix.Kernel.Expr.liftLooseBVars Δ.length 0))) v cp).orElse body
        | none =>
          let doms := match IxCC.Grounding.lamPath v' 0 e with
            | some Δ => s!"{Δ.length} λ(s) on the path, closed-constant domains \
                {Δ.map IxCC.Grounding.constDomB}"
            | none => "no λ path (under a ∀ or deeper)"
          some s!"deep let: copy under a binder, neither closure-capture nor witness shape; {doms}; \
            copy first-order {firstOrderK v'}"
    | none => corrWhy κ lps (none :: σ) b e
  | σ, t, e =>
    if IxCC.Grounding.corrStrSB κ lps σ t e then none
    else some s!"node mismatch ({match t with
      | .var _ => "var" | .sort _ => "sort" | .const .. => "const" | .app .. => "app"
      | .lam .. => "lam" | .pi .. => "pi" | .letE .. => "let" | .proj .. => "proj"
      | .natLit _ => "natLit" | .strLit _ => "strLit"} against the kernel term)"

/-! ## The negative control of class `noParamsRec` (IxMP lane R, class 1)

A recursor of a recursive inductive without parameters is admitted with rule bodies that call it
(`RecBodiesSelf`). The control redirects a recursive call off its recursive field: in one rule, the
self-call whose major is a field of the inductive's type is made to take a field of another type
instead (a `Nat` key of a tree node), in the kernel's stored rule and in the program's rule alike
(so the rule still corresponds, `RecStored`), and once in the program's rule only. The check must
refuse both (`recShapeB` false). -/

/-- The sub-checks of `recShapeB` at a recursor, by name (diagnostic). -/
def recParts (src : Src.Program) (env : IxCC.Grounding.KEnv) (κFn : Src.CId → IxCC.Grounding.KKey)
    (lpsOf : Src.CId → List Nat) (Sl : List Src.CId) (c : Src.CId) : List (String × Bool) :=
  [("stored", IxCC.Grounding.recStoredB src env κFn lpsOf c),
   ("tele", IxCC.Grounding.recTeleB env (κFn c)),
   ("prog", IxCC.Grounding.recProgB src κFn Sl c),
   ("ctorsRaw", IxCC.Grounding.recCtorsRawB src env κFn c),
   ("fields", IxCC.Grounding.recFieldsB env (κFn c)),
   ("bodies", IxCC.Grounding.recBodiesB src env κFn lpsOf c),
   ("ordRules", IxCC.Grounding.recOrdRulesB env (κFn c)),
   ("bodiesSelf", IxCC.Grounding.recBodiesSelfB src env κFn lpsOf c),
   ("sites", IxCC.Grounding.recSitesB src env κFn lpsOf c),
   ("ctorsNoLevels", IxCC.Grounding.recCtorsNoLevelsB env (κFn c))]

/-- In a kernel term, every call of the recursor `kr` whose last argument is the variable `i` made to
take the variable `j` (applications only, no binder entered: a generated rule body's recursive calls
are arguments of the minor premise's application). -/
def redirK (kr : IxCC.Grounding.KKey) (i j : Nat) : IxCC.Grounding.KExpr → IxCC.Grounding.KExpr
  | .app f a =>
    let f' := redirK kr i j f
    match f.getAppFn, a with
    | .const k _, .bvar n => if k == kr && n == i then .app f' (.bvar j) else .app f' a
    | _, _ => .app f' (redirK kr i j a)
  | e => e

/-- The head of a Src application spine. -/
def headS : Src.Term → Src.Term
  | .app f _ _ _ => headS f
  | t => t

/-- `redirK` on a Src term (the recursor `r`). -/
def redirS (r : Src.CId) (i j : Nat) : Src.Term → Src.Term
  | .app f a b rr =>
    let f' := redirS r i j f
    match headS f, a with
    | .const c _, .var n => if c == r && n == i then .app f' (.var j) b rr else .app f' a b rr
    | _, _ => .app f' (redirS r i j a) b rr
  | t => t

/-- `g` applied under the first `n` λs of a kernel term. -/
def underLamsK (g : IxCC.Grounding.KExpr → IxCC.Grounding.KExpr) :
    Nat → IxCC.Grounding.KExpr → IxCC.Grounding.KExpr
  | 0, e => g e
  | n + 1, .lam d b m => .lam d (underLamsK g n b) m
  | _ + 1, e => e

/-- `g` applied under the first `n` λs of a Src term. -/
def underLamsS (g : Src.Term → Src.Term) : Nat → Src.Term → Src.Term
  | 0, t => g t
  | n + 1, .lam b d t => .lam b d (underLamsS g n t)
  | _ + 1, t => t

/-- For the recursor `r` (inductive stored at `kind`): the first rule with a field of the inductive's
type and a field of another type, as (rule index, the recursive field's variable, the other field's
variable) in the rule body's scope (the last field is variable `0`). -/
def redirSite? (env : IxCC.Grounding.KEnv) (kr kind : IxCC.Grounding.KKey) :
    Option (Nat × Nat × Nat) :=
  match env.find? kr with
  | some (.recInfo _ _ rP krules) =>
    (krules.zipIdx).findSome? fun (krl, jr) =>
      match IxCC.Grounding.lamSplit (rP + krl.nfields) krl.rhs with
      | some (bs, _) =>
        let doms := (bs.drop rP).map (·.1)
        let isRec : IxCC.Grounding.KExpr → Bool := fun d => match d.getAppFn with
          | .const k _ => k == kind
          | _ => false
        let nF := krl.nfields
        let recF := (List.range nF).find? fun f => (doms[f]?.map isRec).getD false
        let othF := (List.range nF).find? fun f => (doms[f]?.map (!isRec ·)).getD false
        match recF, othF with
        | some fr, some fo => some (jr, nF - 1 - fr, nF - 1 - fo)
        | _, _ => none
      | none => none
  | _ => none

/-- The closure's reading and program with rule `jr` of the recursor `r` redirected (`redirK` and
`redirS`, variable `i` to `j`), in the kernel's reading too when `kernel`. -/
def redirectRule (src : Src.Program) (env : IxCC.Grounding.KEnv) (κFn : Src.CId → IxCC.Grounding.KKey)
    (r : Src.CId) (jr i j : Nat) (kernel : Bool) : Src.Program × IxCC.Grounding.KEnv :=
  let env' : IxCC.Grounding.KEnv := if !kernel then env else
    { env with consts := env.consts.map fun ci =>
        if ci.name == κFn r then
          match ci with
          | .recInfo cv mI rP rules =>
            .recInfo cv mI rP (rules.mapIdx fun k krl =>
              if k == jr then { krl with rhs := underLamsK (redirK (κFn r) i j) (rP + krl.nfields) krl.rhs }
              else krl)
          | ci => ci
        else ci }
  let src' := match src.entry? r with
    | some e =>
      match e.decl with
      | .recr sf kk lv np nmot nmin ni ind rules ty =>
        let rules' := rules.mapIdx fun k rl =>
          if k == jr then { rl with rhs := underLamsS (redirS r i j) (np + nmot + nmin + rl.fields) rl.rhs }
          else rl
        { src with consts := src.consts.insert r { e with decl := .recr sf kk lv np nmot nmin ni ind rules' ty } }
      | _ => src
    | none => src
  (src', env')

/-- **The control**, at every recursor of `Sl` of class `noParamsRec` with a rule that has a field of
the inductive's type and one of another type: each line, and whether the check accepted a redirected
rule (a failure). -/
def selfCallControl (src : Src.Program) (env : IxCC.Grounding.KEnv) (κFn : Src.CId → IxCC.Grounding.KKey)
    (lpsOf : Src.CId → List Nat) (Sl : List Src.CId) (names : Std.HashMap String Ixon.Address) :
    List (String × Bool) :=
  (Sl.filter fun c => IxCC.Grounding.recClassB src env κFn c == some .noParamsRec).flatMap fun r =>
    match src.decl? r with
    | some (.recr _ _ _ _ _ _ _ ind _ _) =>
      match redirSite? env (κFn r) (κFn ind) with
      | some (jr, i, j) =>
        [true, false].map fun kernel =>
          let (src', env') := redirectRule src env κFn r jr i j kernel
          let ok := IxCC.Grounding.recShapeB src' env' κFn lpsOf Sl r
          let parts := recParts src' env' κFn lpsOf Sl r
          (s!"control: {nameOf names src r}'s rule {jr}: the self-call on field variable {i} (the \
            inductive's type) redirected to field variable {j} (another type), \
            {if kernel then "kernel rule and program rule alike" else "program rule only"}: class \
            {repr (IxCC.Grounding.recClassB src' env' κFn r)}, recShape \
            {if ok then "ACCEPTED (failure)" else "refused"} (false sub-checks \
            {(parts.filter (!·.2)).map (·.1)})", ok)
      | none => [(s!"control: {nameOf names src r}: no rule with a field of the inductive's type \
          and one of another type (not run)", false)]
    | _ => []

def Verdict.render (label : String) (v : Verdict) : List String :=
  let head := if v.accepted then
      s!"ground {label}: accepted by the grounded verifier (Tier1 ∧ Tier2, relative to the kernel's meaning)"
    else s!"ground {label}: refused at {v.stage}: {v.detail}"
  head :: v.notes.map ("  " ++ ·)

/-- The tool's run on one closure. -/
def run (ixe eqs rootName : String) : IO (Option Verdict) := do
  let bytes ← IO.FS.readBinFile ixe
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile eqs))
  -- as the command line's certified path: an `ix/compile-equations/2` sidecar is normalized
  -- against the closure's names, and ingress then takes its roots
  let env0 ← IO.ofExcept ((Ixon.V3.decodeAnonymousEnv bytes).mapError fun m => IO.userError m)
  let (json, roots) ← match Src.AutoHints.normalizeEquationsJson env0 json [rootName] with
    | .ok (k1, true) => pure (k1, ([] : List String))
    | .ok (j, false) => pure (j, [rootName])
    | .error m => IO.println s!"hints: {m}"; return none
  let inp ← match Recheck.ingress bytes json roots with
    | .ok i => pure i
    | .error e => IO.println s!"ingress: {e.render}"; return none
  let some (target, root) := inp.program.roots.head?
    | IO.println "ingress: no root"; return none
  let some roleTable := inp.env.bindingAddress
    | IO.println "ingress: the environment is not role-bound"; return none
  let cfg : Recheck.Config := ({} : Recheck.Config).forInput inp
  let certified ← match Compile.withRetry cfg (fun cfg => Compile.certify .on cfg inp) with
    | .ok c => pure c
    | .error e => IO.println s!"compile: {e.stage.name}: {e.code}: {e.message}"; return none
  let checked : Compile.Checked := { certified with inp, roleTable }
  let opts : Compile.Options := { rc := .on, name := some rootName }
  let out ← match Compile.build target opts checked with
    | .ok o => pure o
    | .error e => IO.println s!"build: {e.stage.name}: {e.code}: {e.message}"; return none
  let tup : ZeroOrRcRawCert × Src.Program × Src.Relevance.Checked ×
      Src.Relevance.Ann × (Option Sem.Obs → Option (Option Sem.Obs)) :=
    match checked.replay with
    | .zero c a => (.zero c, a.src, a.checked, c.relevance, a.front.view 0)
    | .plain c rc _ =>
      (.plainRc (Recheck.RcReplay.RcRawCert.ofOwned c.base rc.front.fir rc.front.own.bodies
          rc.front.own.borrows rc.front.own.uniqs),
        rc.front.src, rc.front.checked, c.base.relevance, rc.front.view 0)
  let (cert, src, srcChecked, ann, view0) := tup
  let env ← IO.ofExcept ((Ixon.V3.decodeAnonymousEnv bytes).mapError fun m => IO.userError m)
  let r ← match readEnv env opts.kernelLimits with
    | .ok r => pure r
    | .error e => IO.println s!"readEnv: {e.report}"; return none
  let names := (Src.AutoHints.extractNamedMap env).toOption.getD {}
  let κ := keyMapOf inp.kernel.rd src
  let Sl := closureOf src root
  let walk := IxCC.Grounding.instWalk src [root] instFuel
  let Inst := walk.getD []
  let sc := shapeCertOf src
  let I := Lam.Erase.Input.ofProgram src srcChecked
  let κFn := keyFnOfMap κ
  let tab := IxCC.Grounding.KTab.of r.kenv
  let lpsOf := lpsMapK tab κFn
  let env' := IxCC.Grounding.selEnv src r.kenv κFn Sl
  -- class 1's negative control (a recursive call redirected off its recursive field)
  let recCtl := selfCallControl src env' κFn lpsOf Sl names
  let res? := resTy src root
  let abi : Abi := match res? with
    | some res => abiOf src I view0 root res
    | none => { params := List.replicate (arityOf src root) .nat, result := .nat }
  let claim : Claim :=
    { env := env.root, roleTable, target, exeCore := Ixon.Address.blake3Pure out.exe
      platform := .x86_64Linux, abi, policy := checked.policy
      resources := { stack := opts.layout.stack, region := opts.layout.region,
                     stackBound := none, heapBound := none }
      kernelLimits := opts.kernelLimits, checker := default
      tiers := { functional := true, safety := true, total := false } }
  let kinds := Sl.foldl (fun acc c =>
    let k := (kindOf (src.table.resolveOf c)).splitOn " " |>.head!
    match acc.find? (·.1 == k) with
    | some _ => acc.map fun (k', n) => if k' == k then (k', n + 1) else (k', n)
    | none => acc ++ [(k, 1)]) ([] : List (String × Nat))
  -- the stored helper theorems the array firing reads (`IxCCGrounding.ArrayFire.ArrayAuxKeys`, as
  -- `IxCCTests/Grounding/BigNat.lean` names them), present in the closure or not
  let auxNames := ["Array", "Array.mk", "Array.toList", "List.rec", "List.length", "List.concat",
    "List.dropLast", "List.set", "List.getD", "IxCC.BigNat.Bootstrap.list_id_eq",
    "IxCC.BigNat.Bootstrap.list_length_nil", "IxCC.BigNat.Bootstrap.list_getD_succ"]
  let missing := auxNames.filter fun n => (names.get? n).isNone
  let thmOf : Src.CId → String := fun c => match src.table.resolveOf c with
    | some (.array _ thm) | some (.word _ _ thm) | some (.limb _ thm) => nameOf names src thm
    | _ => ""
  let wordEntries := (Sl.filter fun c => match src.table.resolveOf c with
    | some (.word ..) => true
    | _ => false).map fun c => s!"{nameOf names src c} ({kindOf (src.table.resolveOf c)}, {thmOf c})"
  let wordNotes : List String :=
    s!"array firing helpers missing from the closure: {missing}" ::
    s!"word entries: {wordEntries}" ::
    s!"closure: {Sl.length} constants; entries {kinds.map fun (k, n) => s!"{k} {n}"}" ::
    ((Sl.filter fun c => match src.table.resolveOf c with
        | some (.array ..) | some (.limb ..) => true
        | _ => false).take 12 |>.map fun c =>
      s!"word conjunct (wordB) refuses {nameOf names src c} ({kindOf (src.table.resolveOf c)}, {thmOf c})")
  -- the array route (E7): `verifySoundShipped` on the trailered file with the producer's
  -- certificate for `certOkT` (`produceAllT`); the verifier checks the trailer's assembly, not the
  -- payload's content, so the payload carries the metrics computed from the replay
  let scT := SrcShape.Produce.produceAllT src (src.roots.map (·.2))
  let arrayNotes : List String := match replayOne cfg inp.program cert with
    | none => []
    | some rep =>
      let shapeT := SrcShape.certOkT rep.src scT
      let rootT := match res? with
        | some res => shapeRootB rep.src scT root (arityOf rep.src root) res
        | none => false
      [s!"array route (E7): certOkT {shapeT} ({scT.insts.length} instances), shapeRoot {rootT}"]
  let arrayRun : Option (QualityMetrics × Bool × ByteArray × ByteArray) := do
    let rep ← replayOne cfg inp.program cert
    let m0 := computeQualityMetrics rep.artifact out.exe rep.policyTier
    let payload := X86.Exe.Cert.encodeMode02Payload
      { coreHash := Ixon.Address.blake3Pure (X86.Exe.Cert.zeroShdr out.exe)
        claimEnvAddr := claim.env, roleTableAddr := claim.roleTable, targetAddr := claim.target
        layout := claim.layout, metrics := m0, certKind := .soundness
        proofProtocol := .bn254Plonk, proofBytes := ByteArray.empty, bundleBytes := ByteArray.empty }
    let shipped ← (X86.Exe.Cert.attachTrailer out.exe payload).toOption
    let m ← verifySoundShipped claim r out.exe payload shipped cfg inp.program cert scT κ Sl Inst
    pure (m, (verifySoundShippedA claim r out.exe payload shipped cfg inp.program cert scT κ Sl
      Inst).isSome, payload, shipped)
  if let some (m, viaA, payload, shipped) := arrayRun then
    if viaA then
      -- the negative control of the relaxed `proj` conjunct (task 3): each structure it admits
      -- because every field is a proof, with its projection guards set to a data sort
      let props := propStructs src env' κFn Sl
      let ctl := props.map fun c =>
        let r' : EnvReading := { r with kenv := guardsToData r.kenv (κFn c) }
        let projOk := IxCC.Grounding.projGB src (IxCC.Grounding.selEnv src r'.kenv κFn Sl) κFn Sl c
        let acc := (verifySoundShipped claim r' out.exe payload shipped cfg inp.program cert scT κ Sl
          Inst).isSome
        (s!"control: {nameOf names src c}'s projection guards set to a data sort: proj {projOk}, \
          verifier {if acc then "ACCEPTED (failure)" else "refused"}", acc)
      let propNote := s!"structures the proj conjunct admits because every field is a proof: \
        {props.map fun c => (nameOf names src c, (projReachers src Sl c).map (nameOf names src))} \
        (each with the constants whose run terms name its constructor)"
      return some { accepted := true, stage := "none", detail := ""
                    notes := [s!"route: array (certOkT, NeverStuck; groundPredA)", s!"metrics: {repr m}",
                      propNote] ++ ctl.map (·.1) ++ recCtl.map (·.1)
                    controlFailed := ctl.any (·.2) || recCtl.any (·.2) }
  match verifySound claim r out.exe cfg inp.program cert sc κ Sl Inst with
  | some m =>
    let payload := X86.Exe.Cert.encodeMode02Payload
      { coreHash := Ixon.Address.blake3Pure (X86.Exe.Cert.zeroShdr out.exe)
        claimEnvAddr := claim.env, roleTableAddr := claim.roleTable, targetAddr := claim.target
        layout := claim.layout, metrics := m, certKind := .soundness
        proofProtocol := .bn254Plonk, proofBytes := ByteArray.empty, bundleBytes := ByteArray.empty }
    let shipped? := (X86.Exe.Cert.attachTrailer out.exe payload).toOption
    let shippedOk := match shipped? with
      | some shipped =>
        (verifySoundShipped claim r out.exe payload shipped cfg inp.program cert sc κ Sl Inst).isSome
      | none => false
    return some { accepted := shippedOk, stage := if shippedOk then "none" else "shipped"
                  detail := if shippedOk then "" else "verifySound accepted the core, verifySoundShipped refused the trailered file"
                  notes := [s!"route: existing (certOk, NeverWrong; groundShapePred)", s!"metrics: {repr m}"] ++
                    recCtl.map (·.1)
                  controlFailed := recCtl.any (·.2) }
  | none =>
    let some rep := replayOne cfg inp.program cert
      | return some { accepted := false, stage := "replay", detail := "replayOne refused the certificate" }
    if (buildExeK rep.artifact claim.layout).isNone then
      return some { accepted := false, stage := "build", detail := "buildExeK refused" }
    -- every conjunct of `verifySoundCore` after the rebuild, so the account sees all refusals
    let mut notes : List String := []
    let mut first : Option (String × String) := none
    let bad := sc.insts.filter fun e => !SrcShape.entryOk rep.src sc e.1 e.2.1 e.2.2
    let badEnums := sc.enums.filter fun e => !SrcShape.enumOk rep.src e.1 0 e.2
    notes := notes ++ [s!"shape: certOk {SrcShape.certOk rep.src sc}: {sc.insts.length} instances \
      ({bad.length} refused), {sc.enums.length} enumerations ({badEnums.length} refused), \
      {sc.datas.length} data entries, {sc.words.length} word entries"] ++
      ((bad.take 12).map fun e =>
        s!"shape: entryOk refuses {nameOf names src e.1} ({kindOf (src.table.resolveOf e.1)}) at {repr e.2.2}")
    if !SrcShape.certOk rep.src sc then
      first := some ("shape", s!"SrcShape.certOk false: {bad.length} of {sc.insts.length} instances refused")
    match res? with
    | none =>
      first := first <|> some ("ground", "resultType: the root's type does not end in a constant")
    | some res =>
      let budget := budgetBK src tab κFn Sl
      let gok := groundOkB src ann I view0 r.keyAt claim.target target root res κFn lpsOf Sl env' Inst
      let sroot := shapeRootB src sc root (arityOf src root) res
      let abiOk := decide (abiOf src I view0 root res = claim.abi)
      let refusal := if gok then "none"
        else groundRefusal src ann I view0 r.keyAt claim.target target root res κFn lpsOf Sl env' Inst walk.isSome
      notes := notes ++ [s!"ground: budget {budget}, groundOkB {gok} (first refusal: {refusal}), \
        shapeRoot {sroot}, abi {abiOk}"]
      let parts := IxCC.Grounding.checkPartsWP src env' κFn lpsOf ann Sl
      notes := notes ++ [s!"ground: false parts of the check: {(parts.filter (!·.2)).map (·.1)}"]
      let badProj := Sl.filter fun c => !IxCC.Grounding.projGB src env' κFn Sl c
      notes := notes ++ (badProj.take 8).map fun c =>
        let via := (projReachers src Sl c).map (nameOf names src)
        s!"ground: proj refuses {nameOf names src c} (constructor reached from {via})"
      -- the value correspondence (`valueCorrStr`, the array family's; `valueCorr`, the word family's):
      -- a δ-unfolded definition whose Src body does not correspond to its stored value
      let badValue := Sl.filter fun c => !IxCC.Grounding.valueCorrStrB src env' κFn lpsOf c
      notes := notes ++ [s!"ground: valueCorrStr refuses {(badValue.take 8).map (nameOf names src)}"]
      notes := notes ++ (badValue.take 8).map fun c =>
        let why := match src.decl? c, env'.find? (κFn c) with
          | some (.defn .defn .safe _ _ v), some (.defnInfo _ val _) =>
            (corrWhy κFn (lpsOf c) [] v val).getD "?"
          | _, _ => "not a δ value"
        s!"ground: valueCorrStr at {nameOf names src c}: {why}"
      -- the same for an `eqn` entry's body (a definition by well-founded recursion runs it)
      let badEqn := Sl.filter fun c => !IxCC.Grounding.eqnCorrStrB src env' κFn lpsOf c
      notes := notes ++ [s!"ground: eqnCorrStr refuses {(badEqn.take 8).map (nameOf names src)}"]
      notes := notes ++ (badEqn.take 8).map fun c =>
        let why := match src.table.resolveOf c with
          | some (.eqn thm body) =>
            match IxCC.Grounding.eqnData? env' (κFn c) (κFn thm) with
            | some d => (corrWhy κFn (lpsOf c) [] body d.body).getD "?"
            | none => "no equation data"
          | _ => "not an eqn entry"
        s!"ground: eqnCorrStr at {nameOf names src c}: {why}"
      -- the recursors `recShape` refuses, with their class and the false sub-checks
      let badRec := Sl.filter fun c => !IxCC.Grounding.recShapeB src env' κFn lpsOf Sl c
      notes := notes ++ (badRec.take 8).map fun c =>
        let parts := recParts src env' κFn lpsOf Sl c
        s!"ground: recShape refuses {nameOf names src c} (class \
          {repr (IxCC.Grounding.recClassB src env' κFn c)}; false sub-checks \
          {(parts.filter (!·.2)).map (·.1)})"
      notes := notes ++ wordNotes
      notes := notes ++ arrayFamilyNotes claim r κ Sl Inst src srcChecked ann view0 target root res
      notes := notes ++ arrayNotes
      if !budget then first := first <|> some ("ground", "budget")
      if !gok then first := first <|> some ("ground", s!"groundOkB: {refusal}")
      if !sroot then first := first <|> some ("ground", "shapeRoot")
      if !abiOk then first := first <|> some ("ground", "abi")
    let (stage, detail) := first.getD ("bytes", "the rebuilt executable is not the compiled one")
    return some { accepted := false, stage, detail, notes := notes ++ recCtl.map (·.1)
                  controlFailed := recCtl.any (·.2) }

end IxCCTests.IxMP.Ground
