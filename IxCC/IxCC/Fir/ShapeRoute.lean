import IxCC.Fir.ShapeInfer

/-! # The RC route's shape certificate (`Fir.ShapeRoute`)

The reference-counted route reads one shape certificate of the `Fir` program it lowers: the seeds
of its raw-word layout (`Cfg.Rc.Raw.withLayout`) and, with scalar-tail constructor fields (EP1
lane L5, step S3), its data table. Until EP1 lane L1c the route ran the producer with the default
configuration (`Fir.ShapeInfer.run P`). That configuration has no `Config.indOf`, so no
constructor was typed: every field of every cell was `any`, a tagged slot, even in a structure
all of whose fields are 64-bit words (CertiFRI's `GoldilocksExt3`).

`cert P` types the constructors by an `indOf` inferred from the `Fir` program alone
(`inferIndOf`: the source constructors one `case` lists, merged transitively, are one inductive;
every other source constructor is its own), runs the untrusted producer, and keeps its
certificate when the proved checker accepts it (`Fir.Shape.check`, sound by
`Fir.Proof.Shape.checkSound`). Otherwise it is the default configuration's certificate
(`Fir.ShapeInfer.run P`, itself the trivial certificate when the checker refuses it), so no
program loses a shape the route had before. Nothing in it is trusted: the native lowering checks
the raw layout it seeds (`Cfg.Rc.Raw.rawOk`).

Why not the source program's `indOf` (as `tests-fir-shape` gives it): the route's layout function
sees only the `Fir` program, and grouping by `case` is as precise for the data table. Constructors
of one inductive that no `case` lists together get separate entries, which only splits their
field shapes. -/

set_option autoImplicit false

namespace IxCC.Fir.ShapeRoute

open IxCC.Fir (Program Code Alt)

/-- Whether `k` is one of the pinned `Nat`/`Bool` keys of the program (never a data entry's). -/
def pinnedKey (K : Lam.Known) (k : Key.CtorKey) : Bool :=
  K.natZero == some k || K.natSucc == some k || K.boolFalse == some k || K.boolTrue == some k

mutual

/-- The source constructors each `case` of a body lists, prepended to `acc`. -/
def caseGroupsCode : Code → List (List Src.CId) → List (List Src.CId)
  | .bind _ _ k, acc => caseGroupsCode k acc
  | .jp _ _ _ b k, acc => caseGroupsCode k (caseGroupsCode b acc)
  | .case _ alts d, acc =>
    let ks := alts.filterMap fun a => match a.key with | .src c => some c | _ => none
    let acc1 := if ks.isEmpty then acc else ks :: acc
    caseGroupsOpt d (caseGroupsAlts alts acc1)
  | .jmp .., acc | .ret _, acc | .tcall .., acc | .trap, acc => acc

def caseGroupsAlts : List Alt → List (List Src.CId) → List (List Src.CId)
  | [], acc => acc
  | .mk _ b :: rest, acc => caseGroupsAlts rest (caseGroupsCode b acc)

def caseGroupsOpt : Option Code → List (List Src.CId) → List (List Src.CId)
  | none, acc => acc
  | some c, acc => caseGroupsCode c acc

end

/-- Merge a group into a list of disjoint groups, transitively. -/
def mergeGroup (g : List Src.CId) : List (List Src.CId) → List (List Src.CId)
  | [] => [g]
  | h :: rest =>
    if g.any (fun c => h.contains c) then
      let merged := g.foldl (fun acc c => if acc.contains c then acc else acc ++ [c]) h
      mergeGroup merged rest
    else h :: mergeGroup g rest

/-- **An `indOf` from the `Fir` program alone**: the source constructors that one `case` lists are
one inductive (merged transitively), every other source constructor of the program's table but
the pinned `Nat`/`Bool` ones is its own; the representative is the group's first constructor. -/
def inferIndOf (P : Program) : Src.CId → Option Src.CId :=
  let raw := P.funList.foldl (init := []) fun acc (_, fd) => caseGroupsCode fd.body acc
  let merged := raw.foldl (init := []) fun gs g => mergeGroup g gs
  let allSrcs := P.ctors.filterMap fun e =>
    match e.key with
    | .src c => if pinnedKey P.known e.key then none else some c
    | _ => none
  let full := allSrcs.foldl (init := merged) fun gs c =>
    if gs.any (·.contains c) then gs else gs ++ [[c]]
  fun c =>
    match full.find? (·.contains c) with
    | some (rep :: _) => some rep
    | _ => none

/-- **The route's shape certificate** (module docstring): typed by `inferIndOf` when the checker
accepts it, else the default configuration's. `rootParam` defaults to `.any` (sound for every
export ABI, including non-`Nat` roots such as `ByteArray`); callers whose exports take `Nat`
arguments exclusively may pass `.nat`. -/
def cert (P : Program) (rootParam : IxCC.Shape.Shape := .any) : Fir.Shape.ShapeCert :=
  let typed := ShapeInfer.infer P { indOf := inferIndOf P, rootParam }
  if Fir.Shape.check P typed then typed else (ShapeInfer.run P { rootParam }).1

end IxCC.Fir.ShapeRoute
