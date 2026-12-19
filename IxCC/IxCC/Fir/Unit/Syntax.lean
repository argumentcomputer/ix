import IxCC.Fir.Semantics
import IxCC.Fir.WellFormed

/-! # Separate compilation units for Fir

First-order, closure-free, monomorphic compilation units (`FirUnit`) over
acyclic import DAGs (`UnitGraph`), shallow content-addressed cache keys
(`UnitKey`), and deterministic alpha-renaming / symbol-table linking
(`linkUnits`).

Each unit `u` owns local function IDs `0 .. u.prog.size - 1` (defined in
`u.prog.funs`) and binds each declared import `imp ∈ u.imports` to a distinct
local slot `imp.localId ≥ u.prog.size`. Linking topologically orders the
acyclic import DAG, assigns each unit a disjoint global `FunId` range, resolves
every import to its provider's linked `FunId`, alpha-renames all `.call` and
`.tcall` targets, merges constructor tables and pinned `Lam.Known` keys, and
produces a standalone whole-program `Fir.Program`. -/

set_option autoImplicit false

namespace IxCC.Fir.Unit

open IxCC.Ixon

/-- Logical identifier of a compilation unit. -/
abbrev UnitId := String

/-- First-order, closure-free, monomorphic interface signature of an exported
function. -/
structure ExportSig where
  symbol : String
  localId : FunId
  key : Key.GKey
  paramReps : List Rep
  resultMode : V3.ResultMode := .shared
  contracts : List V3.BinderMode := []
  deriving DecidableEq, Repr, Inhabited

def ExportSig.arity (s : ExportSig) : Nat := s.paramReps.length

/-- First-order, closure-free, monomorphic import declaration referencing an
exported symbol of an upstream unit. -/
structure ImportSpec where
  fromUnit : UnitId
  symbol : String
  localId : FunId
  paramReps : List Rep
  resultMode : V3.ResultMode := .shared
  contracts : List V3.BinderMode := []
  deriving DecidableEq, Repr, Inhabited

def ImportSpec.arity (s : ImportSpec) : Nat := s.paramReps.length

/-- Check that an `ImportSpec` matches an upstream `ExportSig` in arity,
monomorphic parameter representations, result mode, and binder contracts. -/
def sigMatches (imp : ImportSpec) (exp : ExportSig) : Bool :=
  imp.paramReps == exp.paramReps &&
  imp.resultMode == exp.resultMode &&
  imp.contracts == exp.contracts

/-- A separate compilation unit at the Fir IR level: local functions
`0 .. prog.size - 1`, declared imports at slots `≥ prog.size`, and declared
exports. -/
structure FirUnit where
  id : UnitId
  imports : List ImportSpec := []
  exports : List ExportSig := []
  prog : Fir.Program
  deriving Inhabited

def FirUnit.importUnitIds (u : FirUnit) : List UnitId :=
  u.imports.map (·.fromUnit)

def FirUnit.importsUnit (u : FirUnit) (target : UnitId) : Bool :=
  u.imports.any (·.fromUnit == target)

/-! ## Structural decidable equality & shallow content-addressed `UnitKey` -/

def knownDecEq (a b : Lam.Known) : Decidable (a = b) :=
  match a, b with
  | ⟨nz1, ns1, bf1, bt1, ln1, lc1⟩, ⟨nz2, ns2, bf2, bt2, ln2, lc2⟩ =>
    if h1 : nz1 = nz2 then
      if h2 : ns1 = ns2 then
        if h3 : bf1 = bf2 then
          if h4 : bt1 = bt2 then
            if h5 : ln1 = ln2 then
              if h6 : lc1 = lc2 then
                isTrue (by subst h1 h2 h3 h4 h5 h6; rfl)
              else isFalse (fun e => by cases e; exact h6 rfl)
            else isFalse (fun e => by cases e; exact h5 rfl)
          else isFalse (fun e => by cases e; exact h4 rfl)
        else isFalse (fun e => by cases e; exact h3 rfl)
      else isFalse (fun e => by cases e; exact h2 rfl)
    else isFalse (fun e => by cases e; exact h1 rfl)

def knownBeq (a b : Lam.Known) : Bool :=
  @decide (a = b) (knownDecEq a b)

theorem knownBeq_eq_true {a b : Lam.Known} : knownBeq a b = true ↔ a = b := by
  unfold knownBeq
  letI : Decidable (a = b) := knownDecEq a b
  exact decide_eq_true_iff

mutual

def codeDecEq : (a b : Code) → Decidable (a = b)
  | .bind x1 r1 k1, .bind x2 r2 k2 =>
    if hx : x1 = x2 then
      if hr : r1 = r2 then
        match codeDecEq k1 k2 with
        | isTrue hk => isTrue (by subst hx hr hk; rfl)
        | isFalse hk => isFalse (fun e => by cases e; exact hk rfl)
      else isFalse (fun e => by cases e; exact hr rfl)
    else isFalse (fun e => by cases e; exact hx rfl)
  | .jp j1 ps1 rec1 b1 k1, .jp j2 ps2 rec2 b2 k2 =>
    if hj : j1 = j2 then
      if hp : ps1 = ps2 then
        if hrc : rec1 = rec2 then
          match codeDecEq b1 b2, codeDecEq k1 k2 with
          | isTrue hb, isTrue hk => isTrue (by subst hj hp hrc hb hk; rfl)
          | isFalse hb, _ => isFalse (fun e => by cases e; exact hb rfl)
          | _, isFalse hk => isFalse (fun e => by cases e; exact hk rfl)
        else isFalse (fun e => by cases e; exact hrc rfl)
      else isFalse (fun e => by cases e; exact hp rfl)
    else isFalse (fun e => by cases e; exact hj rfl)
  | .jmp j1 as1, .jmp j2 as2 =>
    if hj : j1 = j2 then
      if ha : as1 = as2 then isTrue (by subst hj ha; rfl)
      else isFalse (fun e => by cases e; exact ha rfl)
    else isFalse (fun e => by cases e; exact hj rfl)
  | .case x1 alts1 d1, .case x2 alts2 d2 =>
    if hx : x1 = x2 then
      match altsDecEq alts1 alts2, optCodeDecEq d1 d2 with
      | isTrue ha, isTrue hd => isTrue (by subst hx ha hd; rfl)
      | isFalse ha, _ => isFalse (fun e => by cases e; exact ha rfl)
      | _, isFalse hd => isFalse (fun e => by cases e; exact hd rfl)
    else isFalse (fun e => by cases e; exact hx rfl)
  | .ret a1, .ret a2 =>
    if ha : a1 = a2 then isTrue (by subst ha; rfl)
    else isFalse (fun e => by cases e; exact ha rfl)
  | .tcall f1 as1, .tcall f2 as2 =>
    if hf : f1 = f2 then
      if ha : as1 = as2 then isTrue (by subst hf ha; rfl)
      else isFalse (fun e => by cases e; exact ha rfl)
    else isFalse (fun e => by cases e; exact hf rfl)
  | .trap, .trap => isTrue rfl
  | .bind .., .jp .. | .bind .., .jmp .. | .bind .., .case .. | .bind .., .ret ..
  | .bind .., .tcall .. | .bind .., .trap
  | .jp .., .bind .. | .jp .., .jmp .. | .jp .., .case .. | .jp .., .ret ..
  | .jp .., .tcall .. | .jp .., .trap
  | .jmp .., .bind .. | .jmp .., .jp .. | .jmp .., .case .. | .jmp .., .ret ..
  | .jmp .., .tcall .. | .jmp .., .trap
  | .case .., .bind .. | .case .., .jp .. | .case .., .jmp .. | .case .., .ret ..
  | .case .., .tcall .. | .case .., .trap
  | .ret .., .bind .. | .ret .., .jp .. | .ret .., .jmp .. | .ret .., .case ..
  | .ret .., .tcall .. | .ret .., .trap
  | .tcall .., .bind .. | .tcall .., .jp .. | .tcall .., .jmp .. | .tcall .., .case ..
  | .tcall .., .ret .. | .tcall .., .trap
  | .trap, .bind .. | .trap, .jp .. | .trap, .jmp .. | .trap, .case ..
  | .trap, .ret .. | .trap, .tcall .. => isFalse (fun e => by cases e)
  termination_by structural a => a

def altDecEq : (a b : Alt) → Decidable (a = b)
  | .mk k1 b1, .mk k2 b2 =>
    if hk : k1 = k2 then
      match codeDecEq b1 b2 with
      | isTrue hb => isTrue (by subst hk hb; rfl)
      | isFalse hb => isFalse (fun e => by cases e; exact hb rfl)
    else isFalse (fun e => by cases e; exact hk rfl)
  termination_by structural a => a

def altsDecEq : (a b : List Alt) → Decidable (a = b)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
    match altDecEq x y, altsDecEq xs ys with
    | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
    | isFalse h1, _ => isFalse (fun e => by cases e; exact h1 rfl)
    | _, isFalse h2 => isFalse (fun e => by cases e; exact h2 rfl)
  | [], _ :: _ | _ :: _, [] => isFalse (fun e => by cases e)
  termination_by structural a => a

def optCodeDecEq : (a b : Option Code) → Decidable (a = b)
  | none, none => isTrue rfl
  | some c1, some c2 =>
    match codeDecEq c1 c2 with
    | isTrue hc => isTrue (by subst hc; rfl)
    | isFalse hc => isFalse (fun e => by cases e; exact hc rfl)
  | none, some _ | some _, none => isFalse (fun e => by cases e)
  termination_by structural a => a

end

def funDecEq (a b : Fun) : Decidable (a = b) :=
  match a, b with
  | ⟨k1, ps1, b1, r1, c1, lc1, v1, j1⟩, ⟨k2, ps2, b2, r2, c2, lc2, v2, j2⟩ =>
    if hk : k1 = k2 then
      if hp : ps1 = ps2 then
        match codeDecEq b1 b2 with
        | isTrue hb =>
          if hr : r1 = r2 then
            if hc : c1 = c2 then
              if hlc : lc1 = lc2 then
                if hv : v1 = v2 then
                  if hj : j1 = j2 then
                    isTrue (by subst hk hp hb hr hc hlc hv hj; rfl)
                  else isFalse (fun e => by cases e; exact hj rfl)
                else isFalse (fun e => by cases e; exact hv rfl)
              else isFalse (fun e => by cases e; exact hlc rfl)
            else isFalse (fun e => by cases e; exact hc rfl)
          else isFalse (fun e => by cases e; exact hr rfl)
        | isFalse hb => isFalse (fun e => by cases e; exact hb rfl)
      else isFalse (fun e => by cases e; exact hp rfl)
    else isFalse (fun e => by cases e; exact hk rfl)

def optFunDecEq : (a b : Option Fun) → Decidable (a = b)
  | none, none => isTrue rfl
  | some f1, some f2 =>
    match funDecEq f1 f2 with
    | isTrue h => isTrue (by subst h; rfl)
    | isFalse h => isFalse (fun e => by cases e; exact h rfl)
  | none, some _ | some _, none => isFalse (fun e => by cases e)

def optFunListDecEq : (a b : List (Option Fun)) → Decidable (a = b)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
    match optFunDecEq x y, optFunListDecEq xs ys with
    | isTrue h1, isTrue h2 => isTrue (by subst h1 h2; rfl)
    | isFalse h1, _ => isFalse (fun e => by cases e; exact h1 rfl)
    | _, isFalse h2 => isFalse (fun e => by cases e; exact h2 rfl)
  | [], _ :: _ | _ :: _, [] => isFalse (fun e => by cases e)

/-- Shallow, position-independent content-addressed key of a compilation unit.
Captures ONLY the unit's own local IR, constructor table, pinned keys, and
declared import/export signatures — never transitive upstream implementations. -/
structure UnitKey where
  id : UnitId
  imports : List ImportSpec
  exports : List ExportSig
  size : Nat
  localFuns : List (Option Fun)
  ctors : List Lam.CtorInfo
  known : Lam.Known
  deriving Inhabited

def UnitKey.decEq (a b : UnitKey) : Decidable (a = b) :=
  match a, b with
  | ⟨id1, imp1, exp1, sz1, lf1, ct1, kn1⟩, ⟨id2, imp2, exp2, sz2, lf2, ct2, kn2⟩ =>
    if h1 : id1 = id2 then
      if h2 : imp1 = imp2 then
        if h3 : exp1 = exp2 then
          if h4 : sz1 = sz2 then
            match optFunListDecEq lf1 lf2 with
            | isTrue h5 =>
              if h6 : ct1 = ct2 then
                match knownDecEq kn1 kn2 with
                | isTrue h7 => isTrue (by subst h1 h2 h3 h4 h5 h6 h7; rfl)
                | isFalse h7 => isFalse (fun e => by cases e; exact h7 rfl)
              else isFalse (fun e => by cases e; exact h6 rfl)
            | isFalse h5 => isFalse (fun e => by cases e; exact h5 rfl)
          else isFalse (fun e => by cases e; exact h4 rfl)
        else isFalse (fun e => by cases e; exact h3 rfl)
      else isFalse (fun e => by cases e; exact h2 rfl)
    else isFalse (fun e => by cases e; exact h1 rfl)

instance : DecidableEq UnitKey := UnitKey.decEq

/-- Extract the shallow content-addressed key of a `FirUnit`. -/
def FirUnit.unitKey (u : FirUnit) : UnitKey :=
  { id := u.id
    imports := u.imports
    exports := u.exports
    size := u.prog.size
    localFuns := (List.range u.prog.size).map (u.prog.fun? ·)
    ctors := u.prog.ctors
    known := u.prog.known }

/-! ### Pure 64-bit structural FNV-1a fingerprint for `UnitKey` (bucket index only) -/

private def fnvOffset : UInt64 := 14695981039346656037
private def fnvPrime : UInt64 := 1099511628211

private def mixU64 (h v : UInt64) : UInt64 := (h ^^^ v) * fnvPrime
private def mixNat (h : UInt64) (n : Nat) : UInt64 := mixU64 h n.toUInt64
private def mixBool (h : UInt64) (b : Bool) : UInt64 := mixU64 h (if b then 1 else 0)

private def mixString (h : UInt64) (s : String) : UInt64 :=
  s.toUTF8.foldl (fun acc b => mixU64 acc b.toUInt64) (mixNat h s.length)

private def mixRep (h : UInt64) : Rep → UInt64
  | .obj => mixU64 h 1
  | .tobj => mixU64 h 2
  | .word => mixU64 h 3
  | .erased => mixU64 h 4

private def mixResultMode (h : UInt64) (m : V3.ResultMode) : UInt64 :=
  mixU64 h (11 + m.toCode.toUInt64)

private def mixBinderMode (h : UInt64) (m : V3.BinderMode) : UInt64 :=
  mixU64 h (21 + m.toCode.toUInt64)

private def mixLit (h : UInt64) : Lam.Lit → UInt64
  | .nat n => mixNat (mixU64 h 31) n
  | .str s => mixString (mixU64 h 32) s

private def mixArg (h : UInt64) : Arg → UInt64
  | .var x => mixNat (mixU64 h 41) x
  | .lit l => mixLit (mixU64 h 42) l
  | .erased => mixU64 h 43

private def mixList {α : Type} (f : UInt64 → α → UInt64) (h : UInt64) (xs : List α) : UInt64 :=
  xs.foldl f (mixNat h xs.length)

private def mixRhs (h : UInt64) : Rhs → UInt64
  | .arg a => mixArg (mixU64 h 51) a
  | .ctor c as => mixList mixArg (mixNat (mixNat (mixU64 h 52) c.tag) c.arity) as
  | .proj x _ i => mixNat (mixNat (mixU64 h 53) x) i
  | .prim op as => mixList mixArg (mixString (mixU64 h 54) op.name) as
  | .call f as => mixList mixArg (mixNat (mixU64 h 55) f) as

mutual

private def mixCode (h : UInt64) : Code → UInt64
  | .bind x r k => mixCode (mixRhs (mixNat (mixU64 h 61) x) r) k
  | .jp j ps rec b k =>
    mixCode (mixCode (mixBool (mixList mixNat (mixNat (mixU64 h 62) j) ps) rec) b) k
  | .jmp j as => mixList mixArg (mixNat (mixU64 h 63) j) as
  | .case x alts d => mixOptCode (mixAlts (mixNat (mixU64 h 64) x) alts) d
  | .ret a => mixArg (mixU64 h 65) a
  | .tcall f as => mixList mixArg (mixNat (mixU64 h 66) f) as
  | .trap => mixU64 h 67

private def mixAlts (h : UInt64) : List Alt → UInt64
  | [] => mixU64 h 70
  | .mk _ b :: rest => mixAlts (mixCode (mixU64 h 71) b) rest

private def mixOptCode (h : UInt64) : Option Code → UInt64
  | none => mixU64 h 72
  | some c => mixCode (mixU64 h 73) c

end

private def mixFun (h : UInt64) (fd : Fun) : UInt64 :=
  let h := mixList (fun acc p => mixRep (mixNat acc p.1) p.2) (mixString h fd.key.render) fd.params
  let h := mixCode h fd.body
  let h := mixResultMode h fd.result
  let h := mixList mixBinderMode h fd.contracts
  mixNat (mixNat h fd.vars) fd.joins

private def mixImportSpec (h : UInt64) (imp : ImportSpec) : UInt64 :=
  let h := mixNat (mixString (mixString h imp.fromUnit) imp.symbol) imp.localId
  mixList mixBinderMode (mixResultMode (mixList mixRep h imp.paramReps) imp.resultMode) imp.contracts

private def mixExportSig (h : UInt64) (exp : ExportSig) : UInt64 :=
  let h := mixString (mixNat (mixString h exp.symbol) exp.localId) exp.key.render
  mixList mixBinderMode (mixResultMode (mixList mixRep h exp.paramReps) exp.resultMode) exp.contracts

/-- Pure structural 64-bit FNV-1a fingerprint of a `UnitKey`. Used only as a
bucket index; cache lookups verify exact `DecidableEq` on `UnitKey`. -/
def UnitKey.fingerprint (k : UnitKey) : UInt64 :=
  let h := mixString fnvOffset k.id
  let h := mixList mixImportSpec h k.imports
  let h := mixList mixExportSig h k.exports
  let h := mixNat h k.size
  let h := mixList (fun acc ofd => match ofd with | none => mixU64 acc 0 | some fd => mixFun (mixU64 acc 1) fd) h k.localFuns
  mixList (fun acc ci => mixNat (mixNat acc ci.tag) ci.arity) h k.ctors

/-! ## Alpha-renaming / `FunId` relocation -/

def renameRhs (reloc : FunId → FunId) : Rhs → Rhs
  | .call f as => .call (reloc f) as
  | r => r

mutual

def renameCode (reloc : FunId → FunId) : Code → Code
  | .bind x r k => .bind x (renameRhs reloc r) (renameCode reloc k)
  | .jp j ps rec b k => .jp j ps rec (renameCode reloc b) (renameCode reloc k)
  | .jmp j as => .jmp j as
  | .case x alts d => .case x (renameAlts reloc alts) (renameOpt reloc d)
  | .ret a => .ret a
  | .tcall f as => .tcall (reloc f) as
  | .trap => .trap

def renameAlts (reloc : FunId → FunId) : List Alt → List Alt
  | [] => []
  | .mk k b :: rest => .mk k (renameCode reloc b) :: renameAlts reloc rest

def renameOpt (reloc : FunId → FunId) : Option Code → Option Code
  | none => none
  | some c => some (renameCode reloc c)

end

def renameFun (reloc : FunId → FunId) (fd : Fun) : Fun :=
  { fd with body := renameCode reloc fd.body }

def renameJEntry (reloc : FunId → FunId) (e : JEntry) : JEntry :=
  { e with body := renameCode reloc e.body }

/-! ## Closedness of calls inside a unit -/

/-- Check that a call target `f` with `n` arguments is either a valid local
function (`f < localSize`) with matching arity or a declared import with
matching arity. -/
def callTargetValid (u : FirUnit) (f : FunId) (n : Nat) : Bool :=
  if f < u.prog.size then
    match u.prog.fun? f with
    | some fd => fd.arity == n
    | none => false
  else
    match u.imports.find? (·.localId == f) with
    | some imp => imp.arity == n
    | none => false

mutual

def codeCallsValid (u : FirUnit) : Code → Bool
  | .bind _ (.call f as) k => callTargetValid u f as.length && codeCallsValid u k
  | .bind _ _ k => codeCallsValid u k
  | .jp _ _ _ b k => codeCallsValid u b && codeCallsValid u k
  | .jmp _ _ => true
  | .case _ alts d => altsCallsValid u alts && optCallsValid u d
  | .ret _ => true
  | .tcall f as => callTargetValid u f as.length
  | .trap => true

def altsCallsValid (u : FirUnit) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => codeCallsValid u b && altsCallsValid u rest

def optCallsValid (u : FirUnit) : Option Code → Bool
  | none => true
  | some c => codeCallsValid u c

end

/-! ## Link errors & acyclic import DAG (`UnitGraph`) -/

inductive LinkError where
  | emptyUnits
  | duplicateUnit (id : UnitId)
  | duplicateExport (symbol : String)
  | duplicateGlobalKey (key : Key.GKey)
  | missingUnit (fromUnit : UnitId) (neededBy : UnitId)
  | missingImport (fromUnit : UnitId) (symbol : String) (neededBy : UnitId)
  | cyclicImport (remaining : List UnitId)
  | signatureMismatch (fromUnit : UnitId) (symbol : String) (neededBy : UnitId) (detail : String)
  | malformedUnit (id : UnitId) (detail : String)
  | ctorMismatch (key : Key.CtorKey)
  | knownMismatch (id : UnitId)
  | pinnedCtorMismatch (id : UnitId)
  deriving DecidableEq, Repr, Inhabited

/-- Validated acyclic import DAG in topological order (every dependency appears
strictly before every dependent). -/
structure UnitGraph where
  order : List FirUnit
  edges : List (UnitId × UnitId)
  deriving Inhabited

/-- Check for duplicate elements in a list, returning the first duplicate if any. -/
def firstDup {α : Type} [DecidableEq α] : List α → Option α
  | [] => none
  | x :: xs => if xs.contains x then some x else firstDup xs

/-- Kahn-style deterministic topological sort: pulls all remaining units whose
imported `UnitId`s have already been placed, preserving input order within each
wave. Any cycle (including self-imports) leaves a non-empty remaining set with
no ready nodes and fails with `LinkError.cyclicImport`. -/
def topoSortAux (placed : List FirUnit) (placedIds : List UnitId) :
    Nat → List FirUnit → Except LinkError (List FirUnit)
  | _, [] => .ok placed
  | 0, rem => .error (.cyclicImport (rem.map (·.id)))
  | fuel + 1, rem =>
    let isReady (u : FirUnit) : Bool :=
      u.imports.all fun imp => placedIds.contains imp.fromUnit
    let ready := rem.filter isReady
    let rest := rem.filter fun u => !isReady u
    if ready.isEmpty then
      .error (.cyclicImport (rem.map (·.id)))
    else
      topoSortAux (placed ++ ready) (placedIds ++ ready.map (·.id)) fuel rest

def checkUniqueUnits (units : List FirUnit) : Except LinkError Unit :=
  match firstDup (units.map (·.id)) with
  | some id => .error (.duplicateUnit id)
  | none => .ok ()

def checkImportTargetsExist (units : List FirUnit) : Except LinkError Unit :=
  let allIds := units.map (·.id)
  let rec goUnits : List FirUnit → Except LinkError Unit
    | [] => .ok ()
    | u :: rest =>
      let rec goImps : List ImportSpec → Except LinkError Unit
        | [] => goUnits rest
        | imp :: imps =>
          if allIds.contains imp.fromUnit then goImps imps
          else .error (.missingUnit imp.fromUnit u.id)
      goImps u.imports
  goUnits units

/-- Build the validated acyclic `UnitGraph` from a list of `FirUnit`s. -/
def UnitGraph.build (units : List FirUnit) : Except LinkError UnitGraph := do
  if units.isEmpty then throw .emptyUnits
  checkUniqueUnits units
  checkImportTargetsExist units
  let sorted ← topoSortAux [] [] units.length units
  let edges := sorted.flatMap fun u => u.imports.map fun imp => (u.id, imp.fromUnit)
  pure { order := sorted, edges }

/-! ## Per-unit & cross-unit validation -/

def checkUnitLocalFuns (u : FirUnit) : Except LinkError Unit :=
  let rec go : List FunId → Except LinkError Unit
    | [] => .ok ()
    | f :: rest =>
      match u.prog.fun? f with
      | none => .error (.malformedUnit u.id s!"missing local function f{f}")
      | some fd =>
        if codeCallsValid u fd.body then go rest
        else .error (.malformedUnit u.id s!"invalid or wrong-arity call in f{f}")
  go (List.range u.prog.size)

def checkUnitExports (u : FirUnit) : Except LinkError Unit :=
  let rec go : List ExportSig → Except LinkError Unit
    | [] => .ok ()
    | exp :: rest =>
      if !(exp.localId < u.prog.size) then
        .error (.malformedUnit u.id s!"export '{exp.symbol}' localId {exp.localId} >= size {u.prog.size}")
      else
        match u.prog.fun? exp.localId with
        | none => .error (.malformedUnit u.id s!"export '{exp.symbol}' missing local fun {exp.localId}")
        | some fd =>
          if fd.key != exp.key then
            .error (.malformedUnit u.id s!"export '{exp.symbol}' key mismatch")
          else if fd.params.map (·.2) != exp.paramReps then
            .error (.malformedUnit u.id s!"export '{exp.symbol}' paramReps mismatch")
          else if fd.result != exp.resultMode then
            .error (.malformedUnit u.id s!"export '{exp.symbol}' resultMode mismatch")
          else if fd.contracts != exp.contracts then
            .error (.malformedUnit u.id s!"export '{exp.symbol}' contracts mismatch")
          else go rest
  go u.exports

def checkUnitImports (u : FirUnit) : Except LinkError Unit :=
  match firstDup (u.imports.map (·.localId)) with
  | some fid => .error (.malformedUnit u.id s!"duplicate import localId {fid}")
  | none =>
    let rec go : List ImportSpec → Except LinkError Unit
      | [] => .ok ()
      | imp :: rest =>
        if imp.localId < u.prog.size then
          .error (.malformedUnit u.id s!"import '{imp.symbol}' localId {imp.localId} collides with local range [0, {u.prog.size})")
        else go rest
    go u.imports

def checkUnitInternals (u : FirUnit) : Except LinkError Unit := do
  checkUnitImports u
  checkUnitLocalFuns u
  checkUnitExports u

def checkAllUnitsInternals : List FirUnit → Except LinkError Unit
  | [] => .ok ()
  | u :: rest => do
    checkUnitInternals u
    checkAllUnitsInternals rest

def checkUniqueExportSymbols (units : List FirUnit) : Except LinkError Unit :=
  let allSyms := units.flatMap fun u => u.exports.map (·.symbol)
  match firstDup allSyms with
  | some sym => .error (.duplicateExport sym)
  | none => .ok ()

def checkUniqueGlobalKeys (units : List FirUnit) : Except LinkError Unit :=
  let allKeys := units.flatMap fun u => u.prog.funList.map (·.2.key)
  match firstDup allKeys with
  | some k => .error (.duplicateGlobalKey k)
  | none => .ok ()

/-- Merge constructor tables across units, rejecting conflicting definitions
for the same `Key.CtorKey`. -/
def mergeCtorList (acc : List Lam.CtorInfo) : List Lam.CtorInfo → Except LinkError (List Lam.CtorInfo)
  | [] => .ok acc
  | ci :: rest =>
    match acc.find? (·.key == ci.key) with
    | none => mergeCtorList (acc ++ [ci]) rest
    | some existing =>
      if existing == ci then mergeCtorList acc rest
      else .error (.ctorMismatch ci.key)

def mergeAllCtors (acc : List Lam.CtorInfo) : List FirUnit → Except LinkError (List Lam.CtorInfo)
  | [] => .ok acc
  | u :: rest => do
    let acc' ← mergeCtorList acc u.prog.ctors
    mergeAllCtors acc' rest

def checkAllKnown (base : Lam.Known) : List FirUnit → Except LinkError Unit
  | [] => .ok ()
  | u :: rest =>
    if knownBeq u.prog.known base then checkAllKnown base rest
    else .error (.knownMismatch u.id)

/-- Verify that every pinned `Bool`/`List` constructor resolves identically in
`u.prog` and in the merged constructor table `ctors`. -/
def pinnedCtorsAgree (ctors : List Lam.CtorInfo) (known : Lam.Known) (u : FirUnit) : Bool :=
  let checkOpt (o : Option Key.CtorKey) : Bool :=
    match o with
    | none => true
    | some k => CtorInfo.ofKey ctors k == CtorInfo.ofKey u.prog.ctors k
  checkOpt known.boolFalse &&
  checkOpt known.boolTrue &&
  checkOpt known.listNil &&
  checkOpt known.listCons

def checkAllPinnedCtors (ctors : List Lam.CtorInfo) (known : Lam.Known) :
    List FirUnit → Except LinkError Unit
  | [] => .ok ()
  | u :: rest =>
    if pinnedCtorsAgree ctors known u then checkAllPinnedCtors ctors known rest
    else .error (.pinnedCtorMismatch u.id)

/-! ## Deterministic symbol-table linking -/

/-- A placed compilation unit in the linked `Fir.Program`. -/
structure PlacedUnit where
  unit : FirUnit
  base : FunId
  importMap : List (FunId × FunId)
  deriving Inhabited

/-- Relocation map for a placed unit: local `FunId`s shift by `base`; imported
`FunId`s resolve via `importMap`. -/
def PlacedUnit.reloc (p : PlacedUnit) (f : FunId) : FunId :=
  if f < p.unit.prog.size then p.base + f
  else (p.importMap.lookup f).getD f

/-- Symbol-table entry recorded during topological placement: `(unitId, symbol)`
mapped to its `ExportSig` and linked `FunId`. -/
structure SymEntry where
  unitId : UnitId
  sig : ExportSig
  linkedId : FunId
  deriving DecidableEq, Repr, Inhabited

def lookupSym (table : List SymEntry) (uid : UnitId) (sym : String) : Option SymEntry :=
  table.find? fun e => e.unitId == uid && e.sig.symbol == sym

/-- Resolve all imports of unit `u` against the already-placed symbol table
(which contains every upstream unit because placement runs in topological order). -/
def resolveUnitImports (u : FirUnit) (table : List SymEntry) :
    List ImportSpec → Except LinkError (List (FunId × FunId))
  | [] => .ok []
  | imp :: rest => do
    match lookupSym table imp.fromUnit imp.symbol with
    | none => throw (.missingImport imp.fromUnit imp.symbol u.id)
    | some entry =>
      if !sigMatches imp entry.sig then
        throw (.signatureMismatch imp.fromUnit imp.symbol u.id
          s!"expected reps={repr imp.paramReps} mode={repr imp.resultMode}, got reps={repr entry.sig.paramReps} mode={repr entry.sig.resultMode}")
      else
        let tail ← resolveUnitImports u table rest
        pure ((imp.localId, entry.linkedId) :: tail)

/-- Insert all local functions of a placed unit (alpha-renamed by `p.reloc`)
into `funs` at `p.base + f` for `f ∈ 0 .. p.unit.prog.size - 1`. -/
def insertUnitFunsAux (p : PlacedUnit) : List FunId → Src.NatMap Fun → Src.NatMap Fun
  | [], m => m
  | f :: fs, m =>
    let m' := match p.unit.prog.fun? f with
      | some fd => m.insert (p.base + f) (renameFun p.reloc fd)
      | none => m
    insertUnitFunsAux p fs m'

def insertUnitFuns (p : PlacedUnit) (m : Src.NatMap Fun) : Src.NatMap Fun :=
  insertUnitFunsAux p (List.range p.unit.prog.size) m

/-- Place units sequentially in topological order, accumulating `PlacedUnit`s,
the global `SymEntry` table, the linked `Src.NatMap Fun`, and the next free
global `FunId`. -/
def placeUnitsAux :
    List FirUnit → FunId → List PlacedUnit → List SymEntry → Src.NatMap Fun →
    Except LinkError (FunId × List PlacedUnit × List SymEntry × Src.NatMap Fun)
  | [], nextId, placed, syms, funs => .ok (nextId, placed, syms, funs)
  | u :: rest, nextId, placed, syms, funs => do
    let impMap ← resolveUnitImports u syms u.imports
    let p : PlacedUnit := { unit := u, base := nextId, importMap := impMap }
    let funs' := insertUnitFuns p funs
    let newSyms := u.exports.map fun exp =>
      { unitId := u.id, sig := exp, linkedId := nextId + exp.localId }
    placeUnitsAux rest (nextId + u.prog.size) (placed ++ [p]) (syms ++ newSyms) funs'

/-- Full result of linking a multi-unit acyclic DAG into a whole-program
`Fir.Program`, preserving the topological `UnitGraph`, per-unit `PlacedUnit`
relocation tables, and global symbol table. -/
structure LinkedProgram where
  prog : Fir.Program
  graph : UnitGraph
  placed : List PlacedUnit
  symbols : List SymEntry
  deriving Inhabited

def LinkedProgram.exportId (L : LinkedProgram) (uid : UnitId) (sym : String) : Option FunId :=
  (lookupSym L.symbols uid sym).map (·.linkedId)

def LinkedProgram.placedOf (L : LinkedProgram) (uid : UnitId) : Option PlacedUnit :=
  L.placed.find? (·.unit.id == uid)

/-- Validate and link a list of `FirUnit`s into a `LinkedProgram` (topological
DAG sort, signature/arity checking, deterministic alpha-renaming, constructor
and pinned-key merging). -/
def linkUnitsDetailed (units : List FirUnit) : Except LinkError LinkedProgram := do
  let graph ← UnitGraph.build units
  checkAllUnitsInternals graph.order
  checkUniqueExportSymbols graph.order
  checkUniqueGlobalKeys graph.order
  let baseKnown := match graph.order with
    | u :: _ => u.prog.known
    | [] => {}
  checkAllKnown baseKnown graph.order
  let ctors ← mergeAllCtors [] graph.order
  checkAllPinnedCtors ctors baseKnown graph.order
  let (totalSize, placed, syms, funs) ← placeUnitsAux graph.order 0 [] [] .leaf
  let prog : Fir.Program :=
    { funs := funs
      size := totalSize
      exports := syms.map (·.linkedId)
      ctors := ctors
      known := baseKnown }
  pure { prog, graph, placed, symbols := syms }

/-- Link a list of `FirUnit`s directly into a whole-program `Fir.Program`. -/
def linkUnits (units : List FirUnit) : Except LinkError Fir.Program :=
  (linkUnitsDetailed units).map (·.prog)

/-- Replace a single unit matching `newUnit.id` in a unit list (for incremental
relinking after a 1-unit edit). -/
def replaceUnit (units : List FirUnit) (newUnit : FirUnit) : List FirUnit :=
  units.map fun u => if u.id == newUnit.id then newUnit else u

end IxCC.Fir.Unit
