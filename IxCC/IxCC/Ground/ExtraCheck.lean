import IxCC.Ground.WordCheck
import IxCC.Ground.RootCheck

/-!
# Production `Denotes`-free grounding decisions (`IxCC.Ground.ExtraCheck`)

Collects the remaining pure Boolean grounding decisions currently defined beside their semantic
soundness proofs in `IxCCGrounding.{RecLevels,CaseLevels,GradedHead,SelRetype,PcRoot,PcProp}`:
- `levelsAtB`, `instRecB`, `ruleBodies`, `posIn`, `φAt`, `instCheckB`, `instWalk`, `noCanonAB`
- `LChain`, `chainFn`, `pwChain`, `lamPeel`, `lamPeelMax`, `Bnd`, `headFuel`, `tyReadB`,
  `spineReadB`, `evalSitesPs`, `headRegimeGB1`, `headRegimeGB`, `SpineAt`, `spineHere`,
  `spinesPs`, `headRegimeSB1`, `headRegimeSB`
- `selIdx`, `selDomB`, `selTeleB`, `retypeCI`, `selEnv`
- `pwNamed`, `famSort?`, `punitClauses`, `punitShapeB`, `caseRecPB`, `caseShapePB`,
  `checkPartsWP`, `groundCheckWP`, `pcInstB`, `punitSortB`, `groundCheckWPP`

All stay in `namespace IxCC.Grounding` so every downstream proof in `IxCCGrounding` and
`IxCCCorrect` uses the exact same production definitions without duplication. Imports neither
`IxCCGrounding`, `IxCCCorrect`, nor `IxCK.Kernel.Denotes`.
-/

namespace IxCC.Grounding

open Ix.Kernel
open IxCC.Src (Value Slot Term CId Program Levels)

/-! ## Recursor & case level uniformity (`RecLevels`, `CaseLevels`) -/

/-- `lsc` is `ls0` read at the concrete levels `ls` of the parameters `lps`, where each level of
`ls0` is a parameter of `lps`. -/
def levelsAtB (lps : List Nat) (ls : Levels) (ls0 : List Level) (lsc : Levels) : Bool :=
  lsc.length == ls0.length &&
    (List.range ls0.length).all fun k =>
      match ls0[k]? with
      | some (.param q) =>
        (List.range lps.length).any fun j => lps[j]? == some q && lsc[k]? == ls[j]?
      | _ => false

/-- **`InstUniformRec`, decided**: per instance of an `ordinary` recursor, every constructor
instance of its inductive against `ls0` at the recursor's instance (`levelsAtB`). -/
def instRecB (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (Inst : List (CId × Levels)) : Bool :=
  Inst.all fun x =>
    match recClassB p env κ x.1 with
    | some .ordinary =>
      match p.decl? x.1, env.find? (κ x.1) with
      | some (.recr _ _ _ _ _ _ _ ind _ _), some (.recInfo cvr mI _ _) =>
        match piBody mI cvr.type with
        | .forallE dom _ _ =>
          match dom.getAppFn with
          | .const _ ls0 =>
            Inst.all fun y =>
              match p.decl? y.1 with
              | some (.ctor _ _ ind' _ _ _ _) => ind' != ind || levelsAtB (lpsOf x.1) x.2 ls0 y.2
              | _ => true
          | _ => false
        | _ => false
      | _, _ => false
    | _ => true

/-- The rule bodies of a recursor (the instance walk enters them: F2 runs them at the recursor's
levels). -/
def ruleBodies (p : Program) (c : CId) : List Term :=
  match p.decl? c with
  | some (.recr _ _ _ _ _ _ _ _ rules _) => rules.map (·.rhs)
  | _ => []

/-- The position of `q` in `l`. -/
def posIn (q : Nat) : List Nat → Option Nat
  | [] => none
  | x :: xs => if x == q then some 0 else (posIn q xs).map (· + 1)

theorem posIn_spec (q : Nat) : ∀ {l : List Nat}, q ∈ l → ∃ k, posIn q l = some k ∧ l[k]? = some q
  | x :: xs, h => by
    by_cases hx : x = q
    · exact ⟨0, by simp [posIn, hx], by simp [hx]⟩
    · have hq : q ∈ xs := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hx
        · exact h
      obtain ⟨k, hk, hkq⟩ := posIn_spec q hq
      exact ⟨k + 1, by simp [posIn, hx, hk], by simpa using hkq⟩

/-- The assignment concrete levels `ls` give the parameters `lps` (others `0`). -/
def φAt (lps : List Nat) (ls : Levels) : LevelParam → Nat := fun q =>
  match posIn q lps with
  | some k => ls.getD k 0
  | none => 0

/-- Pure universe-level evaluation (identical to `Ix.Kernel.Level.eval`, without importing `IxCK.Kernel.Verify`). -/
def levelEval (φ : LevelParam → Nat) : Level → Nat
  | .zero => 0
  | .succ l => levelEval φ l + 1
  | .max l r => Max.max (levelEval φ l) (levelEval φ r)
  | .imax l r => if levelEval φ r = 0 then 0 else Max.max (levelEval φ l) (levelEval φ r)
  | .param n => φ n

/-- The assignment of a parameter substitution under `levelEval` (identical to
`Ix.Kernel.Level.substFn`, without importing `IxCK.Kernel.Verify`). -/
def levelSubstFn (φ : LevelParam → Nat) : List LevelParam → List Level → LevelParam → Nat
  | k :: ks, v :: vs, n => if k = n then levelEval φ v else levelSubstFn φ ks vs n
  | _, _, n => φ n

/-- **The restriction, decided on a given `Inst`** (computed by the instance walk; the check
verifies, so the walk is not trusted). -/
def instCheckB (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (seeds : List CId) (Inst : List (CId × Levels)) : Bool :=
  seeds.all (fun c => decide ((c, ([] : Levels)) ∈ Inst)) &&
  Inst.all (fun x => (runTerms p x.1 ++ ruleBodies p x.1).all fun t =>
    (evalConsts x.2 t).all fun y => decide ((y.1, y.2.map (IxCC.Src.evalUniv x.2)) ∈ Inst)) &&
  (Inst.all fun x =>
    match p.table.resolveOf x.1 with
    | some (.case r) =>
      match caseShape? env (κ x.1) (κ r), p.decl? r with
      | some sh, some (.recr _ _ _ _ _ _ _ ind _ _) =>
        sh.indLevels.all (·.allParamsDefined (lpsOf x.1)) &&
        Inst.all fun y =>
          match p.decl? y.1 with
          | some (.ctor _ _ ind' _ _ _ _) =>
            ind' != ind || y.2 == sh.indLevels.map (levelEval (φAt (lpsOf x.1) x.2))
          | _ => true
      | _, _ => true
    | _ => true) &&
  instRecB p env κ lpsOf Inst

/-- **The instance walk** (a producer, not trusted: `instCheckB` verifies what it returns). -/
def instWalk (p : Program) (seeds : List CId) (fuel : Nat) : Option (List (CId × Levels)) :=
  go fuel (seeds.map fun c => (c, [])) []
where
  go : Nat → List (CId × Levels) → List (CId × Levels) → Option (List (CId × Levels))
    | _, [], acc => some acc.reverse
    | 0, _ :: _, _ => none
    | n + 1, x :: todo, acc =>
      if acc.contains x then go n todo acc
      else
        go n (todo ++ (runTerms p x.1 ++ ruleBodies p x.1).flatMap fun t =>
          (evalConsts x.2 t).map fun y => (y.1, y.2.map (IxCC.Src.evalUniv x.2))) (x :: acc)

/-- `NoCanonA`, decided (`noCanonB` less `ctorsNoLevelsB` at `case` entries). -/
def noCanonAB (p : Program) (env : KEnv) (κ : CId → KKey) (Sl : List CId) : Bool :=
  let tab := KTab.of env
  Sl.all fun c =>
    (match p.table.resolveOf c with
      | some (.case r) =>
        match tab[κ r]? with
        | some (.recInfo _ _ _ rules) => rules.all fun rl => !rl.compareParams
        | _ => false
      | _ => true) &&
    (match recClassB p env κ c with
      | some .flat | some .noParams =>
        match tab[κ c]? with
        | some (.recInfo _ _ _ rules) => ctorsNoLevelsB tab rules
        | _ => false
      | _ => true)

/-! ## Graded head regime (`GradedHead`) -/

/-- Level instantiations, innermost first: `(ks, vs)` reads a datum over `ks` at `vs`. -/
abbrev LChain := List (List LevelParam × List Level)

/-- A datum read through the chain, down to the enclosing constant's parameters. -/
def pwChain : LChain → PropWhen → PropWhen
  | [], pw => pw
  | (ks, vs) :: ch, pw => pwChain ch (Level.substPW ks vs pw)

/-- Peel `k` λs, with their data. -/
def lamPeel : Nat → KExpr → Option (List PropWhen × KExpr)
  | 0, e => some ([], e)
  | k + 1, .lam _ b m => (lamPeel k b).map fun r => (m.pw :: r.1, r.2)
  | _ + 1, _ => none

/-- Peel at most `k` λs: their data, the body, and how many were peeled (the η-short step). -/
def lamPeelMax : Nat → KExpr → List PropWhen × KExpr × Nat
  | 0, e => ([], e, 0)
  | k + 1, .lam _ b m => let r := lamPeelMax k b; (m.pw :: r.1, r.2.1, r.2.2 + 1)
  | _ + 1, e => ([], e, 0)

/-- What a type's bound variables stand for, innermost first. -/
abbrev Bnd := List (Option KExpr)

/-- The bound on δ steps, bound-variable steps and λ steps per site. -/
def headFuel : Nat := 16

/-- `TyRead`, decided. -/
def tyReadB (tab : KTab) : Nat → List KExpr → LChain → Bnd → KExpr → Option (List PropWhen)
  | _, [], ch, _, .forallE _ _ m => some [pwChain ch m.pw]
  | fuel, a :: as, ch, bnd, .forallE _ b m =>
    (tyReadB tab fuel as ch (some a :: bnd) b).map (pwChain ch m.pw :: ·)
  | 0, _, _, _, _ => none
  | fuel + 1, as, ch, bnd, T =>
    match T.getAppFn with
    | .const D vs =>
      match tab[D]? with
      | some (.defnInfo cv val _) =>
        if vs.length = cv.levelParams.length then
          match lamPeel T.getAppArgs.length val with
          | some (lds, body) =>
            (tyReadB tab fuel as ((cv.levelParams, vs) :: ch) [] body).map
              (lds.map (pwChain ((cv.levelParams, vs) :: ch)) ++ ·)
          | none =>
            if cv.levelParams = [] then
              (tyReadB tab fuel as ch []
                (Expr.mkAppN (lamPeelMax T.getAppArgs.length val).2.1
                  ((T.getAppArgs.drop (lamPeelMax T.getAppArgs.length val).2.2).map
                    (·.liftLooseBVars (lamPeelMax T.getAppArgs.length val).2.2 0)))).map
                ((lamPeelMax T.getAppArgs.length val).1.map (pwChain ch) ++ ·)
            else none
        else none
      | _ => none
    | .bvar i =>
      match bnd[i]? with
      | some (some a) =>
        match lamPeel T.getAppArgs.length a with
        | some (lds, body) => (tyReadB tab fuel as [] [] body).map (lds ++ ·)
        | none => none
      | _ => none
    | _ => none
termination_by fuel as => fuel + as.length

/-- `SpineRead`, decided. -/
def spineReadB (tab : KTab) : Nat → List KExpr → KExpr → List KExpr → Option (List PropWhen)
  | fuel, _, .const k us, as =>
    match tab[k]? with
    | some ci =>
      if us.length = ci.toConstantVal.levelParams.length then
        tyReadB tab fuel as [(ci.toConstantVal.levelParams, us)] [] ci.toConstantVal.type
      else none
    | none => none
  | fuel, Γ, .bvar i, as =>
    match Γ[i]? with
    | some T => tyReadB tab fuel as [] [] T
    | none => none
  | _, _, .lam _ _ m, [] => some [m.pw]
  | fuel + 1, Γ, .lam d b m, _ :: as =>
    (spineReadB tab fuel (d :: Γ) b.getAppFn (b.getAppArgs ++ as.map (·.liftLooseBVars 1 0))).map
      (m.pw :: ·)
  | _, _, _, _ => none

/-- `evalSites`, each site with the profiles (of `P`) at which it is evaluated. -/
def evalSitesPs : List IxCC.Src.Profile → List KExpr → Term → KExpr →
    List (Site × List IxCC.Src.Profile)
  | P, Γ, .app f a _ r, .app f' a' =>
    let P' := P.filter fun prof => !r.irrP prof
    ((Γ, f', a'), P) :: (evalSitesPs P Γ f f' ++ (if P'.isEmpty then [] else evalSitesPs P' Γ a a'))
  | P, Γ, .lam _ _ body, .lam d' body' _ => evalSitesPs P (d' :: Γ) body body'
  | P, Γ, .proj _ _ e, .proj _ _ e' => evalSitesPs P Γ e e'
  | P, Γ, .letE _ _ r _ v b, e =>
    (match zcopy b e with
      | some v' =>
        if !subAt0B v' e then [] else
          let P' := P.filter fun prof => !r.irrP prof
          if P'.isEmpty then [] else evalSitesPs P' Γ v v'
      | none => []) ++
    ((match cloSite? b e with
      | some (A, cp) =>
        let P' := P.filter fun prof => !r.irrP prof
        if P'.isEmpty then [] else evalSitesPs P' (A :: Γ) v cp
      | none => []) ++
    ((match witSite? b e with
      | some (Δ, cp) =>
        let P' := P.filter fun prof => !r.irrP prof
        if P'.isEmpty then [] else evalSitesPs P' (Δ.reverse ++ Γ) v cp
      | none => []) ++ evalSitesPs P Γ b e))
  | _, _, _, _ => []

/-- `headRegimeGB` at one constant, its level parameters `lps` computed once. -/
def headRegimeGB1 (tab : KTab) (lps : List Nat) (p : Program) (env : KEnv) (κ : CId → KKey)
    (ann : IxCC.Src.Relevance.Ann) (c : CId) : Bool :=
  decide (lvlsOf p c ≤ maxDirectParams) && (runPairsB p env κ c).all fun x =>
    (evalSitesPs (okProfiles p ann c) [] x.1 x.2).all fun sP =>
      match spineReadB tab headFuel sP.1.1 sP.1.2.1.getAppFn sP.1.2.1.getAppArgs with
      | some ds => sP.2.all fun prof => ds.all fun pw => pwAt lps prof pw == some false
      | none => false

/-- **`HeadRegime`, decided per site**. -/
def headRegimeGB (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) : Bool :=
  let tab := KTab.of env
  Sl.all fun c => headRegimeGB1 tab (lpsOf c) p env κ ann c

/-- A maximal application spine of a run term. -/
structure SpineAt where
  ctx : List KExpr
  head : KExpr
  args : List KExpr
  profs : List IxCC.Src.Profile

/-- The spine ending at `e` with the arguments `acc` peeled above it. -/
def spineHere (P : List IxCC.Src.Profile) (Γ : List KExpr) (e : KExpr) (acc : List KExpr) :
    List SpineAt :=
  if acc.isEmpty then [] else [⟨Γ, e.getAppFn, e.getAppArgs ++ acc, P⟩]

/-- **The maximal spines SrcEval may evaluate**, with their profiles. -/
def spinesPs : List IxCC.Src.Profile → List KExpr → Term → KExpr → List KExpr → List SpineAt
  | P, Γ, .app f a _ r, .app f' a', acc =>
    spinesPs P Γ f f' (a' :: acc) ++
      (let P' := P.filter fun prof => !r.irrP prof
       if P'.isEmpty then [] else spinesPs P' Γ a a' [])
  | P, Γ, .lam _ _ body, .lam d' body' m, acc =>
    spineHere P Γ (.lam d' body' m) acc ++ spinesPs P (d' :: Γ) body body' []
  | P, Γ, .proj _ _ x, .proj s i x', acc =>
    spineHere P Γ (.proj s i x') acc ++ spinesPs P Γ x x' []
  | P, Γ, .letE _ _ r _ v b, e, acc =>
    (match zcopy b e with
      | some v' =>
        if !subAt0B v' e then [] else
          let P' := P.filter fun prof => !r.irrP prof
          if P'.isEmpty then [] else spinesPs P' Γ v v' []
      | none => []) ++
    ((match cloSite? b e with
      | some (A, cp) =>
        let P' := P.filter fun prof => !r.irrP prof
        if P'.isEmpty then [] else spinesPs P' (A :: Γ) v cp []
      | none => []) ++
    ((match witSite? b e with
      | some (Δ, cp) =>
        let P' := P.filter fun prof => !r.irrP prof
        if P'.isEmpty then [] else spinesPs P' (Δ.reverse ++ Γ) v cp []
      | none => []) ++ spinesPs P Γ b e acc))
  | P, Γ, _, e, acc => spineHere P Γ e acc

/-- `headRegimeSB` at one constant, its level parameters `lps` computed once. -/
def headRegimeSB1 (tab : KTab) (lps : List Nat) (p : Program) (env : KEnv) (κ : CId → KKey)
    (ann : IxCC.Src.Relevance.Ann) (c : CId) : Bool :=
  decide (lvlsOf p c ≤ maxDirectParams) && (runPairsB p env κ c).all fun x =>
    (spinesPs (okProfiles p ann c) [] x.1 x.2 []).all fun sp =>
      match spineReadB tab headFuel sp.ctx sp.head sp.args.dropLast with
      | some ds => sp.profs.all fun prof => ds.all fun pw => pwAt lps prof pw == some false
      | none => false

/-- **`HeadRegime`, decided per maximal spine**. -/
def headRegimeSB (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) : Bool :=
  let tab := KTab.of env
  Sl.all fun c => headRegimeSB1 tab (lpsOf c) p env κ ann c

/-! ## Selector-domain retyping (`SelRetype`) -/

/-- `λ x₀ … x_{k-1}. x_j`, every λ's datum `never`: `some (k, j)` (`k` counts the λs peeled). -/
def selIdx : Nat → KExpr → Option (Nat × Nat)
  | k, .lam _ b m => if m.pw = PropWhen.never then selIdx (k + 1) b else none
  | k, .bvar i => if i < k then some (k, k - 1 - i) else none
  | _, _ => none

def selDomB (tab : KTab) (a b : KExpr) : Bool :=
  a == b ||
  match a.getAppFn with
  | .const D vs =>
    match tab.get? D with
    | some (.defnInfo cv val _) =>
      vs.length == cv.levelParams.length &&
      match selIdx 0 val with
      | some (k, j) => a.getAppArgs.length == k && a.getAppArgs[j]? == some b
      | none => false
    | _ => false
  | _ => false

def selTeleB (tab : KTab) : KExpr → KExpr → Bool
  | .forallE d b m, .forallE d' b' m' =>
    (d == d' && b == b' && m == m') || (m == m' && selDomB tab d d' && selTeleB tab b b')
  | T, T' => T == T'

/-- A definition's type replaced (other constants unchanged). -/
def retypeCI : ConstantInfo .anon → KExpr → ConstantInfo .anon
  | .defnInfo cv v h, T' => .defnInfo { cv with type := T' } v h
  | ci, _ => ci

/-- **The reading the check reads**: each `eqn` function of `Sl` whose stored type agrees with
`∀ Ds, R` up to selector domains, retyped so. -/
def selEnv (p : Program) (env : KEnv) (κ : CId → KKey) (Sl : List CId) : KEnv :=
  let tab := KTab.of env
  let targets : List (KKey × KExpr) := Sl.filterMap fun c =>
    match p.table.resolveOf c with
    | some (.eqn thm _) =>
      match eqnData? env (κ c) (κ thm), tab.get? (κ c) with
      | some d, some ci =>
        let T' := piTele (d.Ds.zipWith (fun b m => (b.1, m)) d.ms) d.R
        if selTeleB tab ci.toConstantVal.type T' then some (κ c, T') else none
      | _, _ => none
    | _ => none
  { consts := env.consts.map fun ci =>
      match targets.find? (·.1 == ci.name) with
      | some (_, T') => if selTeleB tab ci.toConstantVal.type T' then retypeCI ci T' else ci
      | none => ci }

/-! ## Pc & Pc-Prop checks (`PcRoot`, `PcProp`) -/

/-- A Src zero condition over positions, read as the kernel's datum over the parameter names `lps`. -/
def pwNamed (lps : List Nat) : IxCC.Src.PropWhen → Option PropWhen
  | .never => some .never
  | .allZero ps => (ps.mapM fun q => lps[q]?).map PropWhen.ifAllZero

/-- The family's level-parameter names and its stored final sort. -/
def famSort? (env : KEnv) (ind : KKey) : Option (List Nat × Level) :=
  match env.find? ind with
  | some (.indInfo cvD _) => (finalSort cvD.type).map (cvD.levelParams, ·)
  | _ => none

/-- **The PUnit shape's clauses**, by name, at a `case` entry `c` whose recursor `r` is of kind
`subsingleton w srcs`. -/
def punitClauses (p : Program) (env : KEnv) (κ : CId → KKey) (ann : IxCC.Src.Relevance.Ann)
    (Sl : List CId) (c r : CId) (w : IxCC.Src.PropWhen) (srcs : List IxCC.Src.FieldSrc) :
    List (String × Bool) :=
  [("srcs", srcs.isEmpty)] ++
  match caseShape? env (κ c) (κ r), p.decl? r with
  | some sh, some (.recr _ _ _ np _ _ ni ind _ _) =>
    let fam := famSort? env sh.ind
    [("np", np == 0 && sh.nP == 0),
     ("ni", ni == 0),
     ("oneCtorNoField", sh.ctors.map (·.nF) == [0]),
     ("w", match fam with
       | some (fl, s) => pwNamed sh.lps w == some (Level.zeronessOf (Level.subst fl sh.indLevels s))
       | none => false),
     ("class", match fam with
       | some (fl, s) => Sl.all fun c' => match p.decl? c' with
         | some (.ctor _ _ ind' _ _ _ _) => ind' != ind ||
           match constClass ann c', env.find? (κ c') with
           | some (.proof w'), some (.ctorInfo cvC _ _) =>
             pwNamed cvC.levelParams w' ==
               some (Level.zeronessOf (Level.subst fl (cvC.levelParams.map .param) s))
           | _, _ => false
         | _ => true
       | none => false)]
  | none, _ => [("shapeRead", false)]
  | _, _ => [("recrDecl", false)]

/-- **The PUnit shape**: every clause of `punitClauses`. -/
def punitShapeB (p : Program) (env : KEnv) (κ : CId → KKey) (ann : IxCC.Src.Relevance.Ann)
    (Sl : List CId) (c r : CId) (w : IxCC.Src.PropWhen) (srcs : List IxCC.Src.FieldSrc) : Bool :=
  (punitClauses p env κ ann Sl c r w srcs).all (·.2)

/-- **`caseRecP`**: a `case` entry's recursor is of kind `ordinary` or `empty`, or of kind
`subsingleton` in the PUnit shape; and the stored constant has a binder for every argument. -/
def caseRecPB (p : Program) (env : KEnv) (κ : CId → KKey) (ann : IxCC.Src.Relevance.Ann)
    (Sl : List CId) (c : CId) : Bool :=
  match p.table.resolveOf c with
  | some (.case r) =>
    (match p.table.recKindOf r with
      | some .ordinary => true
      | some .empty => true
      | some (.subsingleton w srcs) => punitShapeB p env κ ann Sl c r w srcs
      | none => false) &&
    (match env.find? (κ c) with
      | some ci => decide (p.headArity (.cases c) ≤ kPis ci.toConstantVal.type)
      | none => false)
  | _ => true

/-- **`caseShapeP`**: a `case` entry's stored shape (`caseShapeB`), without the sort clause at an
entry of kind `subsingleton`. -/
def caseShapePB (p : Program) (env : KEnv) (κ : CId → KKey) (c : CId) : Bool :=
  match p.table.resolveOf c with
  | some (.case r) =>
    match p.table.recKindOf r with
    | some .empty => true
    | some (.subsingleton _ _) =>
      match caseShape? env (κ c) (κ r) with
      | some sh => caseStoredWithB (fun _ _ => true) env (κ c) (κ r) sh
      | none => false
    | _ =>
      match caseShape? env (κ c) (κ r) with
      | some sh => caseStoredB env (κ c) (κ r) sh
      | none => false
  | _ => true

/-- **The conjuncts of the Pc family's check**: the word family's, `caseRec` replaced by `caseRecP`
and `caseShape` by `caseShapeP`. -/
def checkPartsWP (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) : List (String × Bool) :=
  (checkPartsW p env κ lpsOf ann Sl).map fun nb =>
    if nb.1 = "caseRec" then ("caseRecP", Sl.all (caseRecPB p env κ ann Sl))
    else if nb.1 = "caseShape" then ("caseShapeP", Sl.all (caseShapePB p env κ))
    else nb

/-- **The Pc family's check.** -/
def groundCheckWP (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) : Bool :=
  (checkPartsWP p env κ lpsOf ann Sl).all (·.2)

/-- **The instance condition**: at every instance of `Inst` whose `case` recursor is of kind
`subsingleton w _`, `w` fails at the instance's levels. -/
def pcInstB (p : Program) (Inst : List (CId × Levels)) : Bool :=
  Inst.all fun x => match p.table.resolveOf x.1 with
    | some (.case r) => match p.table.recKindOf r with
      | some (.subsingleton w _) => !w.holds x.2
      | _ => true
    | _ => true

/-- At a `subsingleton`-kind `case` entry, check that the inductive's stored type is directly
`.sort s` (no leading `∀` binders). -/
def punitSortB (p : Program) (env : KEnv) (κ : CId → KKey) (c : CId) : Bool :=
  match p.table.resolveOf c with
  | some (.case r) =>
    match p.table.recKindOf r with
    | some (.subsingleton _ _) =>
      match caseShape? env (κ c) (κ r) with
      | some sh =>
        match env.find? sh.ind with
        | some (.indInfo cvD _) =>
          match cvD.type with
          | .sort _ => true
          | _ => false
        | _ => false
      | none => false
    | _ => true
  | _ => true

/-- **The Pc-Prop family's check**: `groundCheckWP` plus `punitSortB` on `Sl`. -/
def groundCheckWPP (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) : Bool :=
  groundCheckWP p env κ lpsOf ann Sl && Sl.all (punitSortB p env κ)

/-! ## `.csimp` + `Quot` widened Pc-Prop checks (`S1-06`, `S1-07`) -/

/-- **Pc-Prop conjuncts widened for `.csimp` and `Quot`**: `checkPartsWP` with `"noCsimp"`
replaced by `"csimpOk"` (`csimpOkAllB`), `"declOk"` replaced by `"declOkQuot"`
(`declOkWithQuotB`), plus `"quotOk"` (`quotOkAllB`) and `"csimpOkClosed"` (`csimpOkClosedB`). -/
def checkPartsWPCsimpQuot (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) : List (String × Bool) :=
  ((checkPartsWP p env κ lpsOf ann Sl).map fun nb =>
    if nb.1 = "noCsimp" then ("csimpOk", csimpOkAllB p env κ lpsOf Sl)
    else if nb.1 = "declOk" then ("declOkQuot", Sl.all (declOkWithQuotB p env κ admittedClasses))
    else nb) ++
  [("quotOk", quotOkAllB p env κ lpsOf Sl),
   ("csimpOkClosed", csimpOkClosedB p ann Sl)]

/-- **Pc-Prop check widened for `.csimp` and `Quot`**, plus `punitSortB` on `Sl`. -/
def groundCheckWPPCsimpQuot (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) : Bool :=
  (checkPartsWPCsimpQuot p env κ lpsOf ann Sl).all (·.2) && Sl.all (punitSortB p env κ)

/-- Level uniformity for `Quot.lift` / `Quot.mk` instances in `Inst`: every `Quot.mk` instance's
single universe level agrees with every `Quot.lift` instance's `u` level parameter. -/
def quotInstUniformB (p : Program) (Inst : List (CId × Levels)) : Bool :=
  Inst.all fun x =>
    match p.decl? x.1 with
    | some (.quot .lift ..) =>
      Inst.all fun y =>
        match p.decl? y.1 with
        | some (.quot .ctor ..) => y.2 == [x.2.getD 0 0]
        | _ => true
    | _ => true

/-! ## Production `Denotes`-free `StrLit` and `BigNat` core checks (`S1-07`)

Mirrors the pure Boolean checks of `IxCCGrounding.StrLit` and `IxCCGrounding.BigNatRoot` in
production `IxCC` (zero imports of `IxCCGrounding` / `IxCCCorrect` / `IxCK.Kernel.Denotes`),
with distinct names (`*PB` / `*WPPB` / `*CoreB`) so downstream `IxCCGrounding` modules have
zero name collisions; exact equivalence is proved in `IxCCCorrect.GroundExt`. -/

/-- Production check for `StrBasis`: `natBasisB` plus the kernel's `strLitSupported`. -/
def strBasisPB (env : KEnv) : Bool :=
  natBasisB env && strLitSupported env

/-- Production mirror of `StrLit.corrStrSB`: widens `corrSB` to admit `.strLit s ↔ .lit (.strVal s)`. -/
def corrStrSPB (κ : CId → KKey) (lps : List Nat) : Sig → Term → KExpr → Bool
  | σ, .var i, e => match σ[i]? with | some (some e') => decide (e' = e) | _ => false
  | _, .sort u, .sort l => univCorrB lps u l
  | _, .const c us, .const k ls =>
    decide (k = κ c) && us.length == ls.length && (us.zip ls).all fun ul => univCorrB lps ul.1 ul.2
  | σ, .app f a _ _, .app f' a' => corrStrSPB κ lps σ f f' && corrStrSPB κ lps σ a a'
  | σ, .lam _ d b, .lam d' b' _ => corrStrSPB κ lps σ d d' && corrStrSPB κ lps (liftσ σ) b b'
  | σ, .pi _ d c, .forallE d' c' _ => corrStrSPB κ lps σ d d' && corrStrSPB κ lps (liftσ σ) c c'
  | σ, .proj s i x, .proj k j x' => decide (k = κ s) && i == j && corrStrSPB κ lps σ x x'
  | _, .natLit n, .lit (.natVal m) => n == m
  | _, .strLit s, .lit (.strVal s') => s == s'
  | σ, .letE _ _ _ _ v b, e =>
    match zcopy b e with
    | some v' =>
      (if subAt0B v' e then corrStrSPB κ lps σ v v'
        else if cloShapeB b e v' then
          corrStrSPB κ lps (σ.map (·.map (Expr.liftLooseBVars 1 0))) v (v'.liftLooseBVars 1 0)
        else
          match witSite? b e with
          | some (Δ, cp) => corrStrSPB κ lps (σ.map (·.map (Expr.liftLooseBVars Δ.length 0))) v cp
          | none => false) &&
        corrStrSPB κ lps (some v' :: σ) b e
    | none => corrStrSPB κ lps (none :: σ) b e
  | _, _, _ => false

def eqnCorrStrPB (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (c : CId) : Bool :=
  match p.table.resolveOf c with
  | some (.eqn thm body) =>
    match eqnData? env (κ c) (κ thm) with
    | some d => corrStrSPB κ (lpsOf c) [] body d.body
    | none => false
  | _ => true

def valueCorrStrPB (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (c : CId) : Bool :=
  match p.table.resolveOf c, p.decl? c, env.find? (κ c) with
  | none, some (.defn .defn .safe _ _ v), some (.defnInfo _ val _) =>
    corrStrSPB κ (lpsOf c) [] v val
  | _, _, _ => true

/-- Production string-widened Pc-Prop conjuncts. -/
def checkPartsStrWPPB (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) : List (String × Bool) :=
  (checkPartsWP p env κ lpsOf ann Sl).map fun nb =>
    if nb.1 = "eqnCorr" then ("eqnCorrStr", Sl.all (eqnCorrStrPB p env κ lpsOf))
    else if nb.1 = "valueCorr" then ("valueCorrStr", Sl.all (valueCorrStrPB p env κ lpsOf))
    else nb

/-- Production string-widened Pc-Prop check. -/
def groundCheckStrWPPB (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) : Bool :=
  (checkPartsStrWPPB p env κ lpsOf ann Sl).all (·.2) && Sl.all (punitSortB p env κ)

/-- Production check that `List.nil` (1 param, 0 fields) and `List.cons` (1 param, 2 fields) are
stored in `env`. -/
def listCtorsPB (env : KEnv) : Bool :=
  (match env.find? listNilName with
   | some (.ctorInfo _ 1 0) => true
   | _ => false) &&
  (match env.find? listConsName with
   | some (.ctorInfo _ 1 2) => true
   | _ => false)

/-- Production decidable check for `OkIn p ann Inst c ls`. -/
def okInPB (p : Program) (ann : IxCC.Src.Relevance.Ann) (Inst : List (CId × Levels))
    (c : CId) (ls : Levels) : Bool :=
  (ls.length == lvlsOf p c) &&
  (match constClass ann c with
   | some r => !r.irrAt ls
   | none => false) &&
  Inst.elem (c, ls)

def optOkInPB (p : Program) (ann : IxCC.Src.Relevance.Ann) (Inst : List (CId × Levels))
    (oc : Option CId) (ls : Levels) : Bool :=
  match oc with
  | none => true
  | some c => okInPB p ann Inst c ls

/-- Production check for `OkIn` on `Array.mk`, `List.nil`, `List.cons` (at `[0]`) and `Prod.mk`
(at `[0, 0]`). -/
def bigNatOkPB (p : Program) (ann : IxCC.Src.Relevance.Ann) (Inst : List (CId × Levels)) : Bool :=
  optOkInPB p ann Inst p.known.arrayMk [0] &&
  optOkInPB p ann Inst p.known.listNil [0] &&
  optOkInPB p ann Inst p.known.listCons [0] &&
  optOkInPB p ann Inst p.known.prodMk [0, 0]

def caseShapeOkPPB (p : Program) (env : KEnv) (κ : CId → KKey) (ann : IxCC.Src.Relevance.Ann)
    (c : CId) : Bool :=
  (constClass ann c).isNone || caseShapePB p env κ c

def caseProgOkPPB (p : Program) (env : KEnv) (κ : CId → KKey) (ann : IxCC.Src.Relevance.Ann)
    (Sl : List CId) (c : CId) : Bool :=
  (constClass ann c).isNone || caseProgOkB p env κ Sl c

/-- Production BigNat core conjuncts (`checkPartsStrWPPB` with `"word"` narrowed to `wordBOnly`,
`caseShapeP`/`caseProg` gated on reachable constants, plus `listCtorsPB`). -/
def checkPartsBigNatCoreB (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) : List (String × Bool) :=
  ((checkPartsStrWPPB p env κ lpsOf ann Sl).map fun nb =>
    if nb.1 = "word" then ("wordOnly", wordBOnly p env κ lpsOf Sl)
    else if nb.1 = "caseShapeP" then ("caseShapeOkP", Sl.all (caseShapeOkPPB p env κ ann))
    else if nb.1 = "caseProg" then ("caseProgOkP", Sl.all (caseProgOkPPB p env κ ann Sl))
    else nb) ++
  [("listCtors", listCtorsPB env)]

/-- Production BigNat core check (`checkPartsBigNatCoreB` + `punitSortB`), parameterized by an
optional array/limb checker callback so production stays `Denotes`-free. -/
def groundCheckBigNatCoreB (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId)
    (arrLimbCheck : Program → KEnv → (CId → KKey) → (CId → List Nat) → List CId → Bool :=
      fun _ _ _ _ _ => true) : Bool :=
  (checkPartsBigNatCoreB p env κ lpsOf ann Sl).all (·.2) &&
  arrLimbCheck p env κ lpsOf Sl &&
  Sl.all (punitSortB p env κ)

end IxCC.Grounding
