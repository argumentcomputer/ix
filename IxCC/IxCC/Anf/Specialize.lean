import IxCC.Anf.Walk

/-! # P4: bounded specialisation

`Anf.Specialize` (P4). A **decision** asks for the calls
of a global `g` from a caller `f` to be specialised on the parameters of a
mask. At each such call site the pass

1. checks the mask with the **fixed-parameter checker** (`fixedIn`): every
   call of `g` in `g`'s own body passes each masked parameter unchanged
   (else the site is left alone);
2. builds each masked argument's **value tree** from the caller's
   definitions in scope: constructors (never one whose contract is
   `unique`), literals, function globals and local functions (whose
   free variables are followed in turn); an unknown value is a **hole**,
   i.e. an extra parameter (Lean's abstraction), and so is every operand
   left when the tree walk runs out of fuel;
3. keys the specialisation `GKey.spec (key g) args` (D19), with `args` one
   `ArgKey` per parameter: the masked argument's tree over constructor keys,
   literals and global keys (a local function is named by its origin,
   `glob (lam f [inv, i])`, the `i`-th λ of `f`'s body in invocation `inv`,
   which determines its body and free variables), and `hole k` for an
   unmasked parameter or an abstracted value. A specialisation this run
   made with an equal key is shared when it is exactly the one this site
   would build (same arity, same body calling itself); any other global
   holding the key (an input global, from an earlier invocation, or one
   of this run's that differs) leaves the site alone, so no two globals
   share a key;
3. otherwise creates the specialisation: parameters are the holes;
   a prologue rebuilds the known definitions (a copy of each needed
   binding, in their original order), then `g`'s body follows with each
   masked parameter bound to its tree and every call of `g` whose masked
   arguments are exactly those values redirected to the specialisation;
4. calls it with the holes' values. The generic `g` is kept.

The pass is correct for every decision list (a decision that fails the
checker, or a site where no masked argument is known, changes nothing).
Every call site a decision makes the pass examine is first charged an upper
bound of the work examining it can take and of the nodes it may build
(`siteCost`), and a step whose charges pass `maxWork` or `maxNodes` is
refused, so a certificate cannot make one step's work grow with the product
of call sites and callee size, or with the exponential size of a value tree
over shared definitions.
Recursion is structural or on fuel, maps are `NatMap`s (kernel-evaluable,
D17). Mutually recursive groups are not copied (Phase 1): calls from other
members of `g`'s group keep calling the generic `g`. -/

namespace IxCC.Anf.Specialize

open IxCC.Ixon
open Walk (Ent)

/-- In caller `caller`, specialise the calls of `callee` on the parameters
marked `true`. -/
structure Decision where
  caller : GlobalId
  callee : GlobalId
  mask : List Bool
  deriving Repr, Inhabited

structure Cert where
  /-- The invocation number (names local functions in keys). -/
  inv : Nat := 0
  decisions : List Decision := []
  deriving Repr, Inhabited

/-- What a caller level holds, when known. -/
inductive Def where
  | con (c : Key.CtorKey) (fs : List Opd)
  | lit (n : Nat)
  /-- A function global's closure. -/
  | glob (g : GlobalId)
  /-- A local function: its definition depth, parameters, body and pre-order
  index in the caller. -/
  | fn (d : Nat) (ps : List V3.BinderMode) (body : Exp) (idx : Nat)
  /-- An under-saturated partial application of level `fl` (key `k`, arity `ar`,
  already holding `prev` arguments) to `as` (`0 < as.length`, `prev + as.length < ar`). -/
  | pap (fl : Nat) (k : Key.GKey) (ar : Nat) (prev : Nat) (as : List Opd)
  | blank

/-! ## The fixed-parameter checker -/

/-- Every masked argument of every call of `g` in `e` is the parameter
itself (parameter `i` is level `i`; `e` is under `d` binders). -/
def fixedArgs (mask : List Bool) (d : Nat) (as : List Atom) : Bool :=
  as.length == mask.length &&
  (as.zipIdx.zip mask).all fun ((a, i), m) => !m || a == .var (d - 1 - i) || a == .box

mutual

def fixedIn (g : GlobalId) (mask : List Bool) (d : Nat) : Exp → Bool
  | .bind _ b e => fixedInBind g mask d b && fixedIn g mask (d + 1) e
  | .join n _ b e => fixedIn g mask (d + n) b && fixedIn g mask d e
  | .case _ alts dflt => fixedInAlts g mask d alts && fixedInOpt g mask d dflt
  | .tick e => fixedIn g mask d e
  | .jump .. | .ret _ | .trap => true

def fixedInBind (g : GlobalId) (mask : List Bool) (d : Nat) : Bind → Bool
  | .call g' as => g' != g || fixedArgs mask d as
  | .fn ps b => fixedIn g mask (d + ps.length) b
  | _ => true

def fixedInAlts (g : GlobalId) (mask : List Bool) (d : Nat) : List Alt → Bool
  | [] => true
  | .mk _ n b :: as => fixedIn g mask (d + n) b && fixedInAlts g mask d as

def fixedInOpt (g : GlobalId) (mask : List Bool) (d : Nat) : Option Exp → Bool
  | none => true
  | some e => fixedIn g mask d e

end

/-- The checker on a global: `mask` has its arity and holds. -/
def fixedOk (gd : GDef) (g : GlobalId) (mask : List Bool) : Bool :=
  mask.length == gd.ps.length && fixedIn g mask gd.ps.length gd.body

/-! ## Value trees, holes and keys -/

/-- Where a hole's value comes from at the call site. -/
inductive HoleSrc where
  /-- An unmasked parameter's argument. -/
  | param (i : Nat)
  /-- A caller variable (by level) whose value is not known. -/
  | level (l : Nat)
  /-- A constant operand without a key (□, a string). -/
  | atom (o : Opd)
  deriving Inhabited

/-- The state of the tree walk at one site. -/
structure Trees where
  holes : List HoleSrc := []
  /-- Levels that are holes, with their hole index. -/
  levelHoles : List (Nat × Nat) := []
  /-- Levels to rebuild in the prologue. -/
  needed : List Nat := []

def Trees.hole (t : Trees) (s : HoleSrc) : Trees × Nat :=
  ({ t with holes := t.holes ++ [s] }, t.holes.length)

def Trees.levelHole (t : Trees) (l : Nat) : Trees × Nat :=
  match t.levelHoles.lookup l with
  | some h => (t, h)
  | none =>
    let (t, h) := t.hole (.level l)
    ({ t with levelHoles := t.levelHoles ++ [(l, h)] }, h)

/-- Distinct elements, first occurrences first (structural, `O(k log k)` via `NatSet`). -/
def dedupGo (seen : Src.NatSet) (acc : List Nat) : List Nat → List Nat
  | [] => acc.reverse
  | x :: xs =>
    if seen.contains x then dedupGo seen acc xs
    else dedupGo (seen.insert x) (x :: acc) xs

/-- Distinct elements, first occurrences first. -/
def dedup (xs : List Nat) : List Nat :=
  dedupGo .leaf [] xs

/-- Insert into an ascending list (structural). -/
def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

/-- Ascending order (insertion sort; the lists are short). -/
def sortNats (xs : List Nat) : List Nat := xs.foldl (fun acc x => insertSorted x acc) []

/-- Key of a global. -/
def gkey (P : Program) (g : GlobalId) : Key.GKey := ((P.global? g).map (·.key)).getD (.dispatch 0)

/-- Base origin key of a global (stripping nested `spec`/`worker`/`entry`/`lam` wrappers so
local-function argument keys stay `O(1)` instead of growing as `Θ(k^d)` across `d`-hop
dictionary-specialization cascades). -/
def baseGKey : Key.GKey → Key.GKey
  | .spec g _ | .worker g _ | .entry g _ | .lam g _ => baseGKey g
  | k => k

/-- Rebuild level `l` in the prologue (once). -/
def Trees.need (t : Trees) (l : Nat) : Trees :=
  if t.needed.contains l then t else { t with needed := t.needed ++ [l] }

/-- An unknown value: a hole (one per level). -/
def Trees.holeOf (t : Trees) : Opd → Trees × Key.ArgKey
  | .lvl l => let (t, h) := t.levelHole l; (t, .hole h)
  | o => let (t, h) := t.hole (.atom o); (t, .hole h)

/-- Every operand of a list unknown: holes. -/
def Trees.holesOf (t : Trees) : List Opd → Trees × List Key.ArgKey
  | [] => (t, [])
  | o :: os =>
    let (t, k) := t.holeOf o
    let (t, ks) := t.holesOf os
    (t, k :: ks)

mutual

/-- The key of an operand's value tree, collecting holes and needed
levels. -/
def tree (P : Program) (defs : Src.NatMap Def) (fkey : Key.GKey) (inv : Nat) :
    Nat → Trees → Opd → Trees × Key.ArgKey
  | 0, t, o => t.holeOf o
  | fuel + 1, t, o =>
    match o with
    | .lit (.nat n) => (t, .lit n)
    | .lvl l =>
      -- a shared definition is described again in full (the key describes
      -- the value) and rebuilt once
      match defs.get? l with
      | some (.con c fs) =>
        let (t, ks) := trees P defs fkey inv fuel (t.need l) fs
        (t, .con c ks)
      | some (.lit n) => (t, .lit n)
      | some (.glob g) => (t.need l, .glob (gkey P g))
      | some (.fn df ps b idx) =>
        let frees := (dedup (b.free ps.length)).map fun j => Opd.lvl (df - 1 - j)
        let (t, _) := trees P defs fkey inv fuel (t.need l) frees
        (t, .glob (.lam (baseGKey fkey) [inv, idx]))
      | some (.pap fl k _ prev as) =>
        let (t, ks) := trees P defs fkey inv fuel (t.need l) (.lvl fl :: as)
        (t, .con (.clo k (prev + as.length)) ks)
      | _ => t.holeOf o
    | .lit (.str _) => t.holeOf o
    | .box => (t, .con (.src 0) [])

def trees (P : Program) (defs : Src.NatMap Def) (fkey : Key.GKey) (inv : Nat) :
    Nat → Trees → List Opd → Trees × List Key.ArgKey
  -- out of fuel: the remaining operands are holes (never dropped: a dropped
  -- field would be rebuilt as □)
  | 0, t, os => t.holesOf os
  | _, t, [] => (t, [])
  | fuel + 1, t, o :: os =>
    let (t, k) := tree P defs fkey inv fuel t o
    let (t, ks) := trees P defs fkey inv fuel t os
    (t, k :: ks)

end

/-! ## Building a specialisation -/

/-- The operand of a caller operand inside the specialisation: a rebuilt
level, a hole's parameter, or the literal a level is known to hold. -/
def mapOpd (defs : Src.NatMap Def) (m : List (Nat × Opd)) : Opd → Opd
  | .lvl l =>
    match m.lookup l, defs.get? l with
    | some o, _ => o
    | none, some (.lit n) => .lit (.nat n)
    | none, _ => .box
  | o => o

/-- The prologue: rebuild the needed levels (ascending) from target level
`t`, returning the binders (outermost first) and the level map. -/
def prologue (P : Program) (defs : Src.NatMap Def) (m : List (Nat × Opd)) (t : Nat) :
    List Nat → Except String (List Bind × List (Nat × Opd))
  | [] => pure ([], m)
  | l :: ls => do
    let b ← match defs.get? l with
      | some (.con c fs) => pure (Bind.con c (fs.map fun o => (mapOpd defs m o).atom t))
      | some (.glob g) => pure (Bind.glob g)
      | some (.fn df ps body _) => do
        let n := ps.length
        let captured := (List.range df).map fun j => Ent.opd (mapOpd defs m (.lvl (df - 1 - j)))
        let (body', _) ← (Walk.walk { prog := P } Walk.fuel
          { σ := Walk.entsOf (paramOpds t n) ++ captured }
          { d := t + n, dj := 0, facts := .leaf } body .ret).run {}
        pure (Bind.fn ps body')
      | some (.pap fl _ _ _ as) =>
        pure (Bind.app ((mapOpd defs m (.lvl fl)).atom t) (as.map fun o => (mapOpd defs m o).atom t))
      | _ => throw s!"specialize: level {l} has no definition"
    let (bs, m) ← prologue P defs ((l, .lvl t) :: m) (t + 1) ls
    return (b :: bs, m)

/-- Wrap binders around a body. -/
def binds : List Bind → Exp → Exp
  | [], e => e
  | b :: bs, e => .bind freshLet b (binds bs e)

/-- The state of the pass. -/
structure St where
  /-- The program so far: the input's globals (callers rewritten) and the
  specialisations created. -/
  prog : Program
  /-- The next local function's pre-order index in the current caller. -/
  fns : Nat := 0
  specs : Nat := 0
  /-- The work charged so far for the call sites examined (`siteCost`). -/
  work : Nat := 0
  /-- The nodes charged so far: an upper bound of what the specialisations
  built for the examined sites hold (`siteCost`). -/
  nodes : Nat := 0

abbrev M := StateT St (Except String)

/-! ## The work budget

A decision lists a caller and a callee, and the pass then examines every call
of the callee in the caller: the fixed-parameter checker and the
specialisation's walk read the callee's body, the value trees follow the
caller's definitions (a shared definition is described again in full, so a
tree can be exponentially larger than the caller), and finding or adding the
specialisation reads the program's globals. Each examined site is charged an
upper bound of that work, and of the nodes of the specialisation it may build,
before any of it runs, and the step is refused once the charges pass `maxWork`
or `maxNodes`. -/

/-- Work one specialisation step may charge (`siteCost`); the most a committed
program charges is `tests-corpus`'s budget survey's (`docs/compiler-design.md`,
"Middle-end budgets"). -/
def maxWork : Nat := 1 <<< 26

/-- The trees' work counted per site (`treesWork`): past it, the square alone
passes `maxWork`. -/
def maxTreeWork : Nat := 1 <<< 13

/-- Specialisation nodes one step may charge (`siteCost`): the program budget. -/
def maxNodes : Nat := maxProgramNodes

/-- An upper bound on the work of `trees` on `os`, counted up to `cap + 1` on
a worklist: one per operand visited, following constructor fields and local
functions' free variables however deep the definitions nest (`tree` also stops
at its fuel), plus each constructor's fields and each local function's nodes
and squared free-variable count (`Exp.free`, `dedup`). -/
def treesWork (defs : Src.NatMap Def) (cap : Nat) : Nat → List Opd → Nat → Nat
  | 0, _, acc => acc
  | _, [], acc => acc
  | fuel + 1, o :: todo, acc =>
    if acc > cap then acc
    else
      match o with
      | .lvl l =>
        match defs.get? l with
        | some (.con _ fs) => treesWork defs cap fuel (fs ++ todo) (acc + 1 + fs.length)
        | some (.fn df ps b _) =>
          let n := b.nodesUpTo cap
          if acc + n > cap then acc + n + 1
          else
            let frees := b.free ps.length
            let k := frees.length
            if acc + n + k > cap then acc + n + k + 1
            else
              treesWork defs cap fuel ((dedup frees).map (fun j => Opd.lvl (df - 1 - j)) ++ todo)
                (acc + 1 + n + k)
        | some (.pap fl _ _ _ as) => treesWork defs cap fuel (.lvl fl :: as ++ todo) (acc + 2 + as.length)
        | _ => treesWork defs cap fuel todo (acc + 1)
      | _ => treesWork defs cap fuel todo (acc + 1)

/-- What examining a call of `gd` with arguments `as` (at depth `d`, masked by
`mask`) may cost, in a program of `size` globals of which `specs` are this
step's specialisations: the work (three readings of the callee's body, by the
checker, the walk and the comparison with an equal-keyed specialisation; the
walk's lookups, each of which may read the environment's list as far as the
callee's binders and the holes; the square of the trees' work, since their
holes and needed levels are lists searched at each visit; a pass over the
globals, and a key comparison per specialisation, to find or add one), and
the nodes of the specialisation it may build (the callee's body and the trees'
rebuilt definitions). The counts stop past `maxWork` (the trees' past
`maxTreeWork`). -/
def siteCost (defs : Src.NatMap Def) (d : Nat) (gd : GDef) (mask : List Bool) (as : List Atom)
    (size specs : Nat) : Nat × Nat :=
  let masked := ((as.map (·.opd d)).zip mask).filterMap fun (o, m) => if m then some o else none
  let v := min (treesWork defs maxTreeWork (maxTreeWork + 2) masked 0) (maxTreeWork + 1)
  let body := gd.body.nodesUpTo maxWork
  (3 * body + body * (body + v) + v * v + size + specs * (v + 1), body + v)

/-- Charge a site's work and nodes (`cost` of the program's size and of the
specialisations made so far), refusing the step once either passes its
budget. -/
def charge (cost : Nat → Nat → Nat × Nat) : M Unit := fun st =>
  if st.work + (cost st.prog.size st.specs).1 > maxWork ||
      st.nodes + (cost st.prog.size st.specs).2 > maxNodes then
    .error "specialize: work budget exhausted"
  else .ok ((), { st with work := st.work + (cost st.prog.size st.specs).1
                          nodes := st.nodes + (cost st.prog.size st.specs).2 })

/-- One argument of a site: a masked argument's value tree (and its root),
or a hole for an unmasked one. -/
def siteStep (src : Program) (defs : Src.NatMap Def) (fkey : Key.GKey) (inv : Nat)
    (acc : Trees × List Key.ArgKey × List (Nat × Opd)) (x : (Opd × Nat) × Bool) :
    Trees × List Key.ArgKey × List (Nat × Opd) :=
  let (t, ks, roots) := acc
  let ((o, i), masked) := x
  if masked then
    let (t, k) := tree src defs fkey inv (4 * src.size + 1024) t o
    (t, ks ++ [k], roots ++ [(i, o)])
  else
    let (t, h) := t.hole (.param i)
    (t, ks ++ [.hole h], roots)

/-- A site's trees, its keys parameter by parameter, and its masked
arguments' roots. -/
def siteTrees (src : Program) (defs : Src.NatMap Def) (fkey : Key.GKey) (inv : Nat) (d : Nat)
    (mask : List Bool) (as : List Atom) : Trees × List Key.ArgKey × List (Nat × Opd) :=
  ((as.map (·.opd d)).zipIdx.zip mask).foldl (siteStep src defs fkey inv) (({} : Trees), [], [])

/-- The arguments of a specialised call: each hole's value at the site. -/
def siteArgs (t : Trees) (d : Nat) (as : List Atom) : List Atom :=
  t.holes.map fun
    | .param i => as.getD i .box
    | .level l => Opd.atom d (.lvl l)
    | .atom o => o.atom d

/-- A masked parameter's operand in the specialisation's frame. -/
def specFixed (defs : Src.NatMap Def) (roots : List (Nat × Opd)) (m : List (Nat × Opd)) (i : Nat) :
    Option Opd :=
  (roots.lookup i).map fun o => mapOpd defs m o

/-- The hole of an unmasked parameter. -/
def holeIdx (t : Trees) (i : Nat) : Option Nat :=
  ((t.holes.zipIdx.find? fun (s, _) => match s with
    | .param j => j == i
    | _ => false) : Option (HoleSrc × Nat)).map (·.2)

/-- A parameter's operand in the specialisation's frame. -/
def specParam (defs : Src.NatMap Def) (roots : List (Nat × Opd)) (m : List (Nat × Opd)) (t : Trees)
    (i : Nat) : Opd :=
  match specFixed defs roots m i with
  | some o => o
  | none => .lvl ((holeIdx t i).getD 0)

/-- The redirection of calls of `g` to the specialisation `s`. -/
def specRedirect (defs : Src.NatMap Def) (roots : List (Nat × Opd)) (m : List (Nat × Opd)) (t : Trees)
    (g : GlobalId) (n : Nat) (s : GlobalId) : Walk.Redirect :=
  { g, spec := s, fixedArgs := (List.range n).map (specFixed defs roots m)
    holes := t.holes.zipIdx.map fun (h, k) => match h with
      | .param i => .param i
      | _ => .fixed (.lvl k) }

/-- The specialisation a site builds, calling itself as `s`: holes are its
parameters, the prologue rebuilds the needed definitions, then `g`'s body
walked with each parameter bound to its operand and calls redirected. -/
def buildSpec (src : Program) (defs : Src.NatMap Def) (t : Trees) (roots : List (Nat × Opd))
    (g : GlobalId) (gd : GDef) (key : Key.GKey) (s : GlobalId) : Except String GDef := do
  let H := t.holes.length
  let m0 : List (Nat × Opd) := t.levelHoles.map fun (l, h) => (l, .lvl h)
  let (pro, m) ← prologue src defs m0 H (sortNats t.needed)
  let n := gd.ps.length
  let σ := (List.range n).reverse.map fun i => Ent.opd (specParam defs roots m t i)
  let r := specRedirect defs roots m t g n s
  let (body, _) ← (Walk.walk { prog := src, redirect := some r } Walk.fuel { σ }
    { d := H + pro.length, dj := 0, facts := .leaf } gd.body .ret).run {}
  let ps := t.holes.map fun
    | .param i => gd.ps.getD i .many
    | _ => .many
  return { key, ps, result := gd.result, body := binds pro body }

/-- The specialisation for a site, shared with an equal-keyed global of this run
that is exactly what this site builds, created when no global holds its key;
`none` when no masked argument is known or another global holds the key. -/
def specialize (src : Program) (inv : Nat) (fkey : Key.GKey) (defs : Src.NatMap Def) (d : Nat)
    (g : GlobalId) (gd : GDef) (mask : List Bool) (as : List Atom) :
    M (Option (GlobalId × List Atom)) := do
  let (t, keys, roots) := siteTrees src defs fkey inv d mask as
  -- nothing known, or nothing left to pass (a specialisation is a function,
  -- never a CAF): leave the call
  if t.holes.isEmpty || roots.all (fun (_, o) => match o with
      | .lvl l => (t.levelHoles.lookup l).isSome
      | .lit (.nat _) => false
      | _ => true) then
    return none
  let key := Key.GKey.spec gd.key keys
  let st ← get
  let args := siteArgs t d as
  -- a key some global already holds is never given to a second one (global
  -- keys stay distinct, `WellScoped`): such a site keeps its call
  let create :=
    if st.prog.globalList.any (fun (_, gd') => decide (gd'.key = key)) then pure none
    else do
      let s := st.prog.size
      let spec ← liftM (buildSpec src defs t roots g gd key s)
      let gs := st.prog.globalList.map (fun (p : GlobalId × GDef) => p.2)
      set { st with prog := st.prog.withGlobals (gs ++ [spec]),
                    specs := st.specs + 1 }
      return some (s, args)
  -- a specialisation this run made with this key is shared when it is exactly
  -- the one this site would build (same arity and body, calling itself); the
  -- input's globals never are (a later caller's rewrite may change them)
  match st.prog.globalList.find? (fun (s', gd') => decide (src.size ≤ s') && decide (gd'.key = key)) with
  | some (s, gd') =>
    let spec ← liftM (buildSpec src defs t roots g gd key s)
    if spec.ps.length == gd'.ps.length && spec.body.beq gd'.body then return some (s, args)
    else create
  | none => create
where
  liftM {α : Type} (x : Except String α) : M α := StateT.lift x

/-- The definition a binding gives its level. -/
def defOf (d : Nat) (defs : Src.NatMap Def) (c : V3.LetMode) (b : Bind) (idx : Nat) : Def :=
  match b with
  | .con cc as =>
    if c.isUnique then .blank else .con cc (as.map (·.opd d))
  | .atom (.lit (.nat n)) => .lit n
  | .atom (.var i) => (defs.get? (d - 1 - i)).getD .blank
  | .glob g => .glob g   -- only recorded for function globals (checked by the caller)
  | .fn ps body => .fn d ps body idx
  | _ => .blank

/-- The definition an `app` binding gives its level when it forms an
under-saturated partial application of a known closure. -/
def appDef (src : Program) (fkey : Key.GKey) (inv d : Nat) (defs : Src.NatMap Def)
    (f : Atom) (as : List Atom) : Def :=
  match f with
  | .var i =>
    if i < d && !as.isEmpty then
      let fl := d - 1 - i
      match defs.get? fl with
      | some (.glob g) =>
        let ar := (src.arity? g).getD 0
        if as.length < ar then .pap fl (baseGKey (gkey src g)) ar 0 (as.map (·.opd d)) else .blank
      | some (.fn _ ps _ idx) =>
        if as.length < ps.length then .pap fl (.lam (baseGKey fkey) [inv, idx]) ps.length 0 (as.map (·.opd d)) else .blank
      | some (.pap _ k ar prev prevAs) =>
        let n := prev + prevAs.length
        if n + as.length < ar then .pap fl k ar n (as.map (·.opd d)) else .blank
      | _ => .blank
    else .blank
  | _ => .blank

/-- Rewrite a caller body (in place; levels are depths). -/
def rewrite (src : Program) (inv : Nat) (fkey : Key.GKey) (D : List (GlobalId × List Bool)) :
    Nat → Src.NatMap Def → Nat → Exp → M Exp
  | 0, _, _, _ => throw "specialize: fuel"
  | fuel + 1, defs, d, e =>
    let blank := fun (defs : Src.NatMap Def) (base n : Nat) =>
      (List.range n).foldl (fun m i => m.insert (base + i) Def.blank) defs
    match e with
    | .bind c b body => do
      let idx ← match b with
        | .fn .. => modifyGet fun s => (s.fns, { s with fns := s.fns + 1 })
        | _ => pure 0
      let b' ← match b with
        | .fn ps fb => do
          let fb' ← rewrite src inv fkey D fuel (blank defs d ps.length) (d + ps.length) fb
          pure (Bind.fn ps fb')
        | .call g as =>
          match D.lookup g, src.global? g with
          | some mask, some gd => do
            charge (siteCost defs d gd mask as)
            if fixedOk gd g mask then do
              match ← specialize src inv fkey defs d g gd mask as with
              | some (s, args) => pure (Bind.call s args)
              | none => pure b
            else pure b
          | _, _ => pure b
        | _ => pure b
      let df := match b with
        | .glob g => if ((src.arity? g).getD 0) > 0 then Def.glob g else Def.blank
        | .app f as => appDef src fkey inv d defs f as
        | _ => defOf d defs c b idx
      return .bind c b' (← rewrite src inv fkey D fuel (defs.insert d df) (d + 1) body)
    | .join n r jb body =>
      return .join n r (← rewrite src inv fkey D fuel (blank defs d n) (d + n) jb)
        (← rewrite src inv fkey D fuel defs d body)
    | .case x alts dflt => do
      let alts' ← alts.mapM fun a =>
        match a with
        | .mk key n b => return .mk key n (← rewrite src inv fkey D fuel (blank defs d n) (d + n) b)
      let dflt' ← match dflt with
        | some e => some <$> rewrite src inv fkey D fuel defs d e
        | none => pure none
      return .case x alts' dflt'
    | .tick b => return .tick (← rewrite src inv fkey D fuel defs d b)
    | e => pure e

/-- P4 re-run on its certificate. -/
def run (cert : Cert) (P : Program) : Except String Program := do
  let step := fun (st : St) ((f, gd) : GlobalId × GDef) => do
    let D := (cert.decisions.filter (·.caller == f)).map fun d => (d.callee, d.mask)
    if D.isEmpty then pure st else
    let n := gd.ps.length
    let (body, st) ← (rewrite P cert.inv gd.key D (4 * gd.body.nodesUpTo maxGlobalNodes + 64)
      (Src.NatMap.ofList ((List.range n).map (·, Def.blank))) n gd.body).run { st with fns := 0 }
    let gs := st.prog.globalList.map fun (g, gd') => if g == f then { gd' with body } else gd'
    pure { st with prog := st.prog.withGlobals gs }
  let st ← P.globalList.foldlM step { prog := P }
  return st.prog

/-! ## The default oracle (`produce`; not on the recheck path) -/

/-- The parameters a self-recursive global passes unchanged to every call of
itself (none if it never calls itself). -/
def fixedMask (g : GlobalId) (gd : GDef) : List Bool :=
  if (gd.body.sites.contains g) then
    (List.range gd.ps.length).map fun i =>
      fixedIn g ((List.range gd.ps.length).map (· == i)) gd.ps.length gd.body
  else []

structure Budgets where
  /-- Specialisations per invocation (Lean's `maxRecSpecialize` is 64). -/
  maxSpecs : Nat := 64
  /-- Whether to propose non-recursive `closureDecisions`. -/
  allowNonRecClosure : Bool := true
  /-- Minimum non-recursive callee node count for `closureDecisions` (0 keeps all). -/
  minNonRecClosureNodes : Nat := 0
  /-- Maximum non-recursive callee node count for `closureDecisions` (0 = uncapped). -/
  maxNonRecClosureNodes : Nat := 0
  /-- Maximum masked closure parameters per `closureDecisions` candidate (0 = uncapped). -/
  maxNonRecClosureArgs : Nat := 0
  /-- Maximum closure-passing call sites per `(caller, callee)` pair in `closureDecisions`
  (0 = uncapped). -/
  maxNonRecClosureSites : Nat := 0
  deriving Repr, Inhabited

/-- The most decisions a certificate's specialisation step may hold (the cap
`Recheck.checkMidStep` applies). -/
def maxCertDecisions : Nat := 64

/-- The most parameters a decision's mask may cover (the cap
`Recheck.checkMidStep` applies). -/
def maxCertMask : Nat := 64

mutual

private def bindHasApp : Bind → Bool
  | .app .. => true
  | .fn _ b => expHasApp b
  | _ => false

private def expHasApp : Exp → Bool
  | .bind _ b e => bindHasApp b || expHasApp e
  | .join _ _ b e => expHasApp b || expHasApp e
  | .case _ alts d => altsHasApp alts || optHasApp d
  | .tick e => expHasApp e
  | .jump .. | .ret _ | .trap => false

private def altsHasApp : List Alt → Bool
  | [] => false
  | .mk _ _ b :: rest => expHasApp b || altsHasApp rest

private def optHasApp : Option Exp → Bool
  | none => false
  | some e => expHasApp e

end

/-! ### Non-recursive callees given a known closure

A function value passed to a callee that never calls itself is not covered by
`fixedMask` (which is `[]` there); when that callee is too large to inline, the
value survives to P8 as a closure cell. These decisions ask for such a callee
to be specialised on the arguments that are known closures. `fixedIn` accepts
every mask of a callee with no call of itself, and `run` is correct for every
decision list, so nothing here is trusted. -/

/-- Whether a binding's value is a closure the caller knows (as
`Inline.bindIsClosure`): a local function, a function global's value, a copy
of a variable holding one, or an application of one. -/
private def bindKnownFn (P : Program) (env : List Bool) : Bind → Bool
  | .fn .. => true
  | .glob h => (P.arity? h).any (· > 0)
  | .atom (.var i) => env.getD i false
  | .app (.var i) _ => env.getD i false
  | _ => false

mutual

/-- For each `call` in `e` of a callee in `cands` that passes a known closure
(`bindKnownFn`; `env` says it per variable in scope, innermost first), the
callee and the mask of the arguments that are one. Join, `case` and local
function parameters hold no known closure. -/
private def fnArgSites (P : Program) (cands : Src.NatSet) (env : List Bool) :
    Exp → List (GlobalId × List Bool)
  | .bind _ b e => bindFnArgSites P cands env b ++ fnArgSites P cands (bindKnownFn P env b :: env) e
  | .join n _ b e => fnArgSites P cands (List.replicate n false ++ env) b ++ fnArgSites P cands env e
  | .case _ alts d => altsFnArgSites P cands env alts ++ optFnArgSites P cands env d
  | .tick e => fnArgSites P cands env e
  | .jump .. | .ret _ | .trap => []

private def bindFnArgSites (P : Program) (cands : Src.NatSet) (env : List Bool) :
    Bind → List (GlobalId × List Bool)
  | .call g as =>
    let m := as.map fun | .var i => env.getD i false | _ => false
    if cands.contains g && m.any id then [(g, m)] else []
  | .fn ps b => fnArgSites P cands (List.replicate ps.length false ++ env) b
  | _ => []

private def altsFnArgSites (P : Program) (cands : Src.NatSet) (env : List Bool) :
    List Alt → List (GlobalId × List Bool)
  | [] => []
  | .mk _ n b :: as =>
    fnArgSites P cands (List.replicate n false ++ env) b ++ altsFnArgSites P cands env as

private def optFnArgSites (P : Program) (cands : Src.NatSet) (env : List Bool) :
    Option Exp → List (GlobalId × List Bool)
  | none => []
  | some e => fnArgSites P cands env e

end

/-- Two masks of one callee's sites joined (a parameter is masked if it is at any site). -/
private def orMask : List Bool → List Bool → List Bool
  | [], m => m
  | m, [] => m
  | a :: as, b :: bs => (a || b) :: orMask as bs

/-- Whether a global key originates from an erased inductive recursor (`recStar`). -/
private def isRecStarKey : Key.GKey → Bool
  | .recStar _ _ => true
  | .spec k _ | .worker k _ | .lam k _ | .entry k _ => isRecStarKey k
  | _ => false

/-- Push unseen global IDs onto the reachability worklist. -/
private def pushUnseen (seen : Src.NatSet) (acc : List GlobalId) :
    List GlobalId → Src.NatSet × List GlobalId
  | [] => (seen, acc)
  | x :: xs =>
    if seen.contains x then pushUnseen seen acc xs
    else pushUnseen (seen.insert x) (x :: acc) xs

/-- Bounded call-graph reachability: whether `target` is reachable from `work` in `P`. -/
private def reachesAux (P : Program) (target : GlobalId) :
    Nat → Src.NatSet → List GlobalId → Bool
  | 0, _, _ => false
  | _, _, [] => false
  | fuel + 1, seen, g :: rest =>
    if g == target then true
    else
      let sites := match P.global? g with | some gd => gd.body.sites | none => []
      let (seen', work') := pushUnseen seen rest sites
      reachesAux P target fuel seen' work'

/-- Whether `g` reaches itself in ≥ 1 call steps in `P` (direct or mutual recursion). -/
private def reachesSelf (P : Program) (g : GlobalId) : Bool :=
  match P.global? g with
  | some gd =>
    let (seen0, work0) := pushUnseen .leaf [] gd.body.sites
    reachesAux P g P.size seen0 work0
  | none => false

/-- The closure decisions: in every caller, each acyclic non-recursive callee (`nonRec`)
it passes a known closure to (at most `maxSites` closure-passing sites when `maxSites > 0`),
first call first, masked on the arguments that are known closures at any of its call sites. -/
private def closureDecisions (P : Program) (nonRec : Src.NatSet) (maxSites : Nat) : List Decision :=
  P.globalList.flatMap fun (f, gd) =>
    let sites := (fnArgSites P nonRec (List.replicate gd.ps.length false) gd.body).filter (·.1 != f)
    let callees := (sites.foldl (init := (Src.NatSet.ofList [], ([] : List GlobalId)))
      fun (seen, acc) (g, _) => if seen.contains g then (seen, acc) else (seen.insert g, g :: acc)).2.reverse
    callees.filterMap fun g =>
      let gSites := sites.filter (·.1 == g)
      if maxSites != 0 && gSites.length > maxSites then none
      else
        some { caller := f, callee := g
               mask := gSites.foldl (init := []) fun acc (_, m) => orMask acc m }

mutual

/-- Whether `e` directly applies (`.app`) one of the callee parameters marked `true` in `mask`
(parameter `p` sits at level `p`, i.e., de Bruijn index `d - 1 - p` at depth `d`). -/
private def expAppsMasked (mask : List Bool) (d : Nat) : Exp → Bool
  | .bind _ b e => bindAppsMasked mask d b || expAppsMasked mask (d + 1) e
  | .join n _ b e => expAppsMasked mask (d + n) b || expAppsMasked mask d e
  | .case _ alts dflt => altsAppsMasked mask d alts || optAppsMasked mask d dflt
  | .tick e => expAppsMasked mask d e
  | .jump .. | .ret _ | .trap => false

private def bindAppsMasked (mask : List Bool) (d : Nat) : Bind → Bool
  | .app (.var i) _ => i < d && mask.getD (d - 1 - i) false
  | .fn ps b => expAppsMasked mask (d + ps.length) b
  | _ => false

private def altsAppsMasked (mask : List Bool) (d : Nat) : List Alt → Bool
  | [] => false
  | .mk _ n b :: rest => expAppsMasked mask (d + n) b || altsAppsMasked mask d rest

private def optAppsMasked (mask : List Bool) (d : Nat) : Option Exp → Bool
  | none => false
  | some e => expAppsMasked mask d e

end

/-- Lean's `@[specialize]` default for fixed instance and higher-order
arguments: in every caller, specialise each self-recursive callee on the
parameters it passes unchanged to itself (sites whose masked arguments are
all unknown are left alone by the pass), and each non-recursive callee on the
arguments that are known closures it directly applies (`closureDecisions`:
otherwise a callee too large to inline keeps them as closure cells after P8).
Each caller's callees are taken once each, in first-call order, and their masks
looked up in a map. Decisions are prioritized in 3 tiers so budget capping never
starves recursive loop specializations: (1) recursive higher-order callees
(whose bodies contain an unknown `.app`), (2) non-recursive `closureDecisions`
whose callee applies a masked parameter, and (3) first-order recursive callees.
The first `maxSpecs` decisions are kept (at most `maxCertDecisions`), of
callees of at most `maxCertMask` parameters. -/
def produce (B : Budgets) (inv : Nat) (P : Program) : Cert :=
  let masks : Src.NatMap (List Bool) := Src.NatMap.ofList (P.globalList.map fun (g, gd) => (g, fixedMask g gd))
  let hoCallees : Src.NatSet :=
    P.globalList.foldl (init := .leaf) fun s (g, gd) =>
      if expHasApp gd.body then s.insert g else s
  let ds : List Decision := P.globalList.flatMap fun (f, gd) =>
    let callees := (gd.body.sites.foldl (init := (Src.NatSet.ofList [], ([] : List GlobalId)))
      fun (seen, acc) g => if seen.contains g then (seen, acc) else (seen.insert g, g :: acc)).2.reverse
    callees.filterMap fun g =>
      match masks.get? g with
      | some mask => if g != f && mask.any id then some { caller := f, callee := g, mask } else none
      | none => none
  let nonRec : Src.NatSet :=
    if !B.allowNonRecClosure then .leaf
    else
      P.globalList.foldl (init := .leaf) fun s (g, gd) =>
        if !gd.ps.isEmpty && !isRecStarKey gd.key && !reachesSelf P g &&
            (B.minNonRecClosureNodes == 0 ||
              gd.body.nodesUpTo (B.minNonRecClosureNodes + 1) > B.minNonRecClosureNodes) &&
            (B.maxNonRecClosureNodes == 0 ||
              gd.body.nodesUpTo (B.maxNonRecClosureNodes + 1) ≤ B.maxNonRecClosureNodes) then
          s.insert g
        else s
  let recDs := ds.filter (·.mask.length ≤ maxCertMask)
  let (recHoDs, recFoDs) := recDs.partition fun d => hoCallees.contains d.callee
  let cloDs := (closureDecisions P nonRec B.maxNonRecClosureSites).filter fun d =>
    d.mask.length ≤ maxCertMask &&
    (B.maxNonRecClosureArgs == 0 || (d.mask.filter id).length ≤ B.maxNonRecClosureArgs) &&
    match P.global? d.callee with
    | some gd => expAppsMasked d.mask gd.ps.length gd.body
    | none => false
  let eligible := recHoDs ++ cloDs ++ recFoDs
  let cap := min B.maxSpecs maxCertDecisions
  let chosen :=
    if eligible.length ≤ cap then eligible
    else
      -- Producer-only: when candidates exceed the certificate cap, keep only
      -- decisions that actually specialize at least one call site without
      -- duplicating an existing `GKey` (which `Anf.Defun.checkSources` refuses
      -- if both globals own closures). Two decisions in the same batch that
      -- produce the same key are shared by `Specialize.run`, so first allow
      -- same-batch sharing and verify the combined batch has distinct keys.
      let existingKeys : List Key.GKey := P.globalList.map (·.2.key)
      let select (trackBatch : Bool) : List Decision :=
        (eligible.foldl (init := (existingKeys, ([] : List Decision))) fun (seen, acc) d =>
          if acc.length ≥ cap then (seen, acc)
          else
            match run { inv, decisions := [d] } P with
            | .ok S =>
              if S.size > P.size then
                let newKeys := (S.globalList.filter (fun (g, _) => g ≥ P.size)).map (·.2.key)
                let dup := newKeys.any (fun k => seen.contains k) ||
                  newKeys.length != newKeys.eraseDups.length
                if dup then (seen, acc)
                else (if trackBatch then newKeys ++ seen else seen, d :: acc)
              else (seen, acc)
            | .error _ => (seen, acc)).2.reverse
      let shared := select false
      let okShared : Bool :=
        match run { inv, decisions := shared } P with
        | .ok S =>
          let allKeys := S.globalList.map (·.2.key)
          allKeys.length == allKeys.eraseDups.length
        | .error _ => false
      if okShared then shared else select true
  { inv, decisions := chosen }

end IxCC.Anf.Specialize
