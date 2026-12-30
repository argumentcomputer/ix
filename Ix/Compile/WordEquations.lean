/-
  Equations for fixed-width words (`ix compile --equations`).

  A consumer that evaluates `UInt8`, `UInt16`, `UInt32` and `UInt64` operations as primitives
  (IxCC, `IxCC/docs/data-and-roots-design.md`, DR2) gives each a meaning by a stored theorem: the
  operation applied to `UIntN.ofNat x` (and `UIntN.ofNat y`) equals `UIntN.ofNat` of a formula over
  `Nat`'s operations; `ofNat`'s own theorem, the *bridge*, says `UIntN.ofNat x` is the constructor
  tower of `x % size`, given a proof that `x % size` is below the size. Being theorems the kernel
  checks, they hold in every model of the environment; the consumer compares each statement with
  the one it expects, syntactically, so the statements below are fixed in that form: `Nat.add`,
  `Nat.mod`, … applied (no notation), sizes as raw literals (`nat_lit`), and the bridge's bound as
  `Nat.le (Nat.succ (Nat.mod x size)) size`.

  `close` adds the theorem of every word operation the closure reaches outside theorems
  (`reachedOutsideTheorems`, from the compile's roots), with the bridges its statement mentions
  (`neededFor`), by elaborating the statements in the environment being compiled (Lean's `Init` is
  all they need), so that they join the closure as seeds. The decisions (`decEq`, `decLt`, `decLe`)
  also have `.eqn` equations (`decEquations`) rewriting them via `@Decidable.intro` over
  `UIntN.toNat` and `Nat.beq`/`Nat.ble` so Lean 4.37+ closures do not unfold `BitVec`/`Fin` into
  `Nat.pow`; reaching any decision also triggers `UIntN.toNat` and its `ofNat` bridge.
-/
module
public import Lean.Elab.Frontend

public section

namespace Ix.Compile.WordEquations

open Lean Elab

/-- A width: the type's name and its number of bits. -/
structure Width where
  name : String
  bits : Nat
  deriving Inhabited, BEq

def widths : List Width := [⟨"UInt8", 8⟩, ⟨"UInt16", 16⟩, ⟨"UInt32", 32⟩, ⟨"UInt64", 64⟩]

def Width.size (w : Width) : Nat := 2 ^ w.bits

/-- The namespace of the theorems, which are named `UInt64_add`, … (not `UInt64.add`, which
would shadow the operations inside the statements). -/
def theoremNamespace : String := "IxWordEquations"

/-- One equation: the operation's constant (`UInt64.add`), the theorem's name and its text. -/
structure Equation where
  operation : Lean.Name
  theoremName : Lean.Name
  text : String
  deriving Inhabited

/-- The equations of width `w`, one per primitive operation (`ofNat`'s is the bridge). Every
statement is in the form IxCC's table check expects (`IxCC/Src/Table/Word.lean`). -/
def equations (w : Width) : List Equation :=
  let t := w.name
  let m := s!"(nat_lit {w.size})"
  let xm := s!"(Nat.mod x {m})"
  let ym := s!"(Nat.mod y {m})"
  let red := fun (e : String) => s!"(Nat.mod {e} {m})"
  let amount := s!"(Nat.mod {ym} (nat_lit {w.bits}))"
  let proof := s!"{t}.toNat_inj.mp (Nat.mod_eq_of_lt ({t}.toNat_lt _)).symm"
  let thm := fun (op : String) => (theoremNamespace ++ "." ++ t ++ "_" ++ op).toName
  let binary := fun (op rhs : String) =>
    { operation := s!"{t}.{op}".toName, theoremName := thm op
      text := s!"theorem {thm op} (x y : Nat) : {t}.{op} ({t}.ofNat x) ({t}.ofNat y) = \
        {t}.ofNat {rhs} :=\n  {proof}\n" : Equation }
  let unary := fun (op rhs : String) =>
    { operation := s!"{t}.{op}".toName, theoremName := thm op
      text := s!"theorem {thm op} (x : Nat) : {t}.{op} ({t}.ofNat x) = {t}.ofNat {rhs} :=\n  \
        {proof}\n" : Equation }
  let converts := (widths.filter (· != w)).map fun w' =>
    let rhs := if w.bits ≤ w'.bits then xm else s!"(Nat.mod {xm} (nat_lit {w'.size}))"
    let op := s!"to{w'.name}"
    { operation := s!"{t}.{op}".toName, theoremName := thm op
      text := s!"theorem {thm op} (x : Nat) : {t}.{op} ({t}.ofNat x) = {w'.name}.ofNat {rhs} :=\n  \
        {w'.name}.toNat_inj.mp (Nat.mod_eq_of_lt ({w'.name}.toNat_lt _)).symm\n" : Equation }
  [ binary "add" (red s!"(Nat.add {xm} {ym})"),
    binary "sub" (red s!"(Nat.add (Nat.sub {m} {ym}) {xm})"),
    binary "mul" (red s!"(Nat.mul {xm} {ym})"),
    binary "div" s!"(Nat.div {xm} {ym})",
    binary "mod" s!"(Nat.mod {xm} {ym})",
    binary "land" s!"(Nat.land {xm} {ym})",
    binary "lor" s!"(Nat.lor {xm} {ym})",
    binary "xor" s!"(Nat.xor {xm} {ym})",
    binary "shiftLeft" (red s!"(Nat.shiftLeft {xm} {amount})"),
    binary "shiftRight" s!"(Nat.shiftRight {xm} {amount})",
    unary "complement" s!"(Nat.xor (nat_lit {w.size - 1}) {xm})",
    unary "neg" (red s!"(Nat.sub {m} {xm})"),
    { operation := s!"{t}.toNat".toName, theoremName := thm "toNat"
      text := s!"theorem {thm "toNat"} (x : Nat) : {t}.toNat ({t}.ofNat x) = {xm} := rfl\n" },
    { operation := s!"{t}.ofNat".toName, theoremName := thm "ofNat"
      text := s!"theorem {thm "ofNat"} (x : Nat) (h : Nat.le (Nat.succ {xm}) {m}) : \
        {t}.ofNat x = {t}.ofBitVec (@BitVec.ofFin (nat_lit {w.bits}) (@Fin.mk {m} {xm} h)) :=\n  \
        rfl\n" } ] ++ converts

/-- Every equation of every width. -/
def all : List Equation := widths.flatMap equations

/-- The operations that have an equation. -/
def operations : Lean.NameSet := all.foldl (fun s e => s.insert e.operation) {}

/-- The decision equations of width `w` (`decEq`, `decLt`, `decLe`), rewriting each decision to
`@Decidable.intro` over `UIntN.toNat` and `Nat.beq`/`Nat.ble` (matching IxCC's
`Src.Table.Word.decWordEqnType` / `checkDecWord`). Emitted as `.eqn` associations (not `.word`
proposals) so `UIntN` comparisons avoid unfolding through `BitVec`/`Fin` into `Nat.pow`. -/
def decEquationsFor (w : Width) : List Equation :=
  let t := w.name
  let thm := fun (op : String) => (theoremNamespace ++ "." ++ t ++ "_" ++ op).toName
  let refl := fun (op : String) => (theoremNamespace ++ "." ++ t ++ "_" ++ op ++ "_reflects").toName
  [ { operation := s!"{t}.decEq".toName, theoremName := thm "decEq"
      text := s!"theorem {refl "decEq"} (a b : {t}) : \
        (Nat.beq ({t}.toNat a) ({t}.toNat b)).Reflects (a = b) := by\n  \
        cases h : Nat.beq ({t}.toNat a) ({t}.toNat b) with\n  \
        | true => exact {t}.toNat_inj.mp (Nat.eq_of_beq_eq_true h)\n  \
        | false => exact fun heq => by subst heq; exact Bool.noConfusion (h.symm.trans (Nat.beq_refl ({t}.toNat a)))\n\
        theorem {thm "decEq"} (a b : {t}) : {t}.decEq a b = \
        @Decidable.intro (a = b) (Nat.beq ({t}.toNat a) ({t}.toNat b)) ({refl "decEq"} a b) :=\n  \
        Subsingleton.elim _ _\n" },
    { operation := s!"{t}.decLt".toName, theoremName := thm "decLt"
      text := s!"theorem {refl "decLt"} (a b : {t}) : \
        (Nat.ble (Nat.succ ({t}.toNat a)) ({t}.toNat b)).Reflects (a < b) := by\n  \
        cases h : Nat.ble (Nat.succ ({t}.toNat a)) ({t}.toNat b) with\n  \
        | true => exact {t}.lt_iff_toNat_lt.mpr (Nat.ble_eq.mp h)\n  \
        | false => exact fun hlt => Bool.noConfusion (h.symm.trans (Nat.ble_eq.mpr ({t}.lt_iff_toNat_lt.mp hlt)))\n\
        theorem {thm "decLt"} (a b : {t}) : {t}.decLt a b = \
        @Decidable.intro (a < b) (Nat.ble (Nat.succ ({t}.toNat a)) ({t}.toNat b)) ({refl "decLt"} a b) :=\n  \
        Subsingleton.elim _ _\n" },
    { operation := s!"{t}.decLe".toName, theoremName := thm "decLe"
      text := s!"theorem {refl "decLe"} (a b : {t}) : \
        (Nat.ble ({t}.toNat a) ({t}.toNat b)).Reflects (a ≤ b) := by\n  \
        cases h : Nat.ble ({t}.toNat a) ({t}.toNat b) with\n  \
        | true => exact {t}.le_iff_toNat_le.mpr (Nat.ble_eq.mp h)\n  \
        | false => exact fun hle => Bool.noConfusion (h.symm.trans (Nat.ble_eq.mpr ({t}.le_iff_toNat_le.mp hle)))\n\
        theorem {thm "decLe"} (a b : {t}) : {t}.decLe a b = \
        @Decidable.intro (a ≤ b) (Nat.ble ({t}.toNat a) ({t}.toNat b)) ({refl "decLe"} a b) :=\n  \
        Subsingleton.elim _ _\n" } ]

/-- Every decision equation of every width (12 total). -/
def decEquations : List Equation := widths.flatMap decEquationsFor

/-- The decision operations that have an `.eqn` equation. -/
def decOperations : Lean.NameSet := decEquations.foldl (fun s e => s.insert e.operation) {}

/-- The decision equations to add for `ops` (`reachedOutsideTheorems`) not yet in `env`. -/
def neededDecFor (env : Lean.Environment) (ops : Lean.NameSet) : List Equation :=
  decEquations.filter fun e => ops.contains e.operation && !env.contains e.theoremName

/-- The (operation, theorem) pairs of the word decision equations a closed constant list holds,
in the order of `decEquations`: the sidecar's `equations` rows for them (`Ix.Compile.Equations.close`). -/
def decAssociations (closed : List Lean.Name) : List (Lean.Name × Lean.Name) :=
  let present : Lean.NameSet := closed.foldl (·.insert ·) {}
  (decEquations.filter (present.contains ·.theoremName)).map fun e => (e.operation, e.theoremName)

/-- **Limb components named by statement** (IxCC's `Src.Table.statementWordOps`, stages W-a and W-b): each a
function of IxMP's word layer with the theorem, proved in IxMP, stating its equation in the form
IxCC's table check expects (`IxCC/IxCC/Src/Table/Word.lean`, `statementWordEqnType`). These
theorems are not elaborated here: a closure that reaches the function at run time gets the theorem
as a seed and a `word` proposal, when the environment has the theorem. -/
def statementPinned : List (Lean.Name × Lean.Name) :=
  [(`IxMP.Word.mulWideHi, `IxMP.Word.mulWideHi_eqn),
   (`IxMP.Word.addCarryLo, `IxMP.Word.addCarryLo_eqn), (`IxMP.Word.addCarryOut, `IxMP.Word.addCarryOut_eqn),
   (`IxMP.Word.subBorrowLo, `IxMP.Word.subBorrowLo_eqn),
   (`IxMP.Word.subBorrowOut, `IxMP.Word.subBorrowOut_eqn)]

/-- Whether `n` is a function of `statementPinned` whose theorem `env` has. -/
def statementStop (env : Lean.Environment) (n : Lean.Name) : Bool :=
  (statementPinned.lookup n).any fun thm => env.contains thm

/-- The theorems of the `statementPinned` functions in `ops` that `env` has. -/
def statementTheoremsFor (env : Lean.Environment) (ops : Lean.NameSet) : List Lean.Name :=
  statementPinned.filterMap fun (f, thm) => if ops.contains f && env.contains thm then some thm else none

/-- Extract the runnable LHS definition head `f` from a theorem root whose statement is an
equality `∀ xs, @Eq T (f ...) rhs` (e.g. `IxCC.NatEntry.*_eqn`). Applied only to the explicit
root list so `reachedOutsideTheorems` walks the runnable entry functions named by equation-theorem
roots without ever entering theorem proof bodies. -/
def rootEqnTarget? (env : Lean.Environment) (n : Lean.Name) : Option Lean.Name :=
  match env.find? n with
  | some (.thmInfo v) =>
    let rec peel : Lean.Expr → Lean.Expr
      | .forallE _ _ b _ => peel b
      | .mdata _ b => peel b
      | e => e
    let body := peel v.type
    if body.isAppOfArity ``Eq 3 then
      match body.appFn!.appArg!.consumeMData.getAppFn.consumeMData with
      | .const f _ =>
        match env.find? f with
        | some (.defnInfo _) | some (.opaqueInfo _) => some f
        | _ => none
      | _ => none
    else none
  | _ => none

/-- Expand an explicit root list with the runnable LHS definition targets of any equality-theorem
roots (`rootEqnTarget?`), preserving order and avoiding duplicates. -/
def expandEqnRoots (env : Lean.Environment) (roots : List Lean.Name) : List Lean.Name :=
  let seen : Std.HashSet Lean.Name := roots.foldl (·.insert ·) {}
  let (_, extraRev) := roots.foldl (init := (seen, ([] : List Lean.Name))) fun (s, acc) r =>
    match rootEqnTarget? env r with
    | some f => if s.contains f then (s, acc) else (s.insert f, f :: acc)
    | none => (s, acc)
  roots ++ extraRev.reverse

/-- **The word operations reached outside theorems**: a dependency walk from `roots` over the
values of definitions and opaques and the rules of recursors, the terms that can run, that enters
no theorem (a theorem's statement and proof never run, and Lean puts the proofs nested in a
definition, an `omega` termination proof among them, in auxiliary theorems), no declaration's type
(a type never runs; through `autoParam`'s, every `for` loop would reach `String` and `Char`) and no
word operation (a consumer that takes the operation as a primitive does not run its body). It is a
dependency walk, not a consumer's relevance analysis: it can hold an operation that occurs only in
a binder's type or an irrelevant argument of a value (an equation too many, harmless), and it misses
one that runs only through a theorem (the target of a `csimp` redirect), for which IxCC's hint
names the operation. Equality-theorem roots (such as `IxCC.NatEntry.*_eqn`) expand to their
runnable LHS definitions via `expandEqnRoots` so `IxWordEquations.UInt64_*` and `IxMP.Word.*_eqn`
are always discovered when freezing closures seeded by `*_eqn` theorems alone. -/
partial def reachedOutsideTheorems (env : Lean.Environment) (roots : List Lean.Name) :
    Lean.NameSet := Id.run do
  let mut seen : Std.HashSet Lean.Name := Std.HashSet.emptyWithCapacity 1024
  let mut found : Lean.NameSet := {}
  let mut stack : Array Lean.Name := (expandEqnRoots env roots).toArray.reverse
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if operations.contains n || decOperations.contains n || statementStop env n then
      found := found.insert n
      continue
    let pushExpr (e : Lean.Expr) (stk : Array Lean.Name) : Array Lean.Name :=
      e.getUsedConstantsAsSet.foldl (init := stk) fun acc r =>
        if seen.contains r then acc else acc.push r
    match env.find? n with
    | some (.defnInfo v) => stack := pushExpr v.value stack
    | some (.opaqueInfo v) => stack := pushExpr v.value stack
    | some (.recInfo v) =>
      for r in v.rules do
        stack := pushExpr r.rhs stack
    | _ => pure ()
  return found

/-- The equations to add for the word operations `ops` (`reachedOutsideTheorems`): each
operation's, and the bridges its statement mentions (its width's `ofNat`, and a conversion's
target width's), unless already in the environment; in the order of `all`. -/
def neededFor (env : Lean.Environment) (ops : Lean.NameSet) : List Equation :=
  let ofNat := fun (w : Width) => s!"{w.name}.ofNat".toName
  -- Any reached `{T}.dec{Eq,Lt,Le}` rewrites through `{T}.toNat`, so trigger `{T}.toNat`
  -- (and its `{T}.ofNat` bridge below) as well.
  let ops : Lean.NameSet := widths.foldl (init := ops) fun s w =>
    if (decEquationsFor w).any (fun e => ops.contains e.operation) then
      s.insert s!"{w.name}.toNat".toName
    else s
  let bridges : Lean.NameSet := widths.foldl (init := {}) fun s w =>
    (equations w).foldl (init := s) fun s e =>
      if !ops.contains e.operation then s
      else
        let s := s.insert (ofNat w)
        match widths.find? fun w' => e.operation == s!"{w.name}.to{w'.name}".toName with
        | some w' => s.insert (ofNat w')
        | none => s
  -- a `statementPinned` function's statement mentions `UInt64.ofNat`
  let bridges := if statementPinned.any (ops.contains ·.1) then bridges.insert `UInt64.ofNat
    else bridges
  all.filter fun e =>
    (ops.contains e.operation || bridges.contains e.operation) && !env.contains e.theoremName

/-- Elaborate `eqs` in `env` (every statement checked by Lean's kernel as any theorem is). -/
def add (env : Lean.Environment) (eqs : List Equation) : IO Lean.Environment := do
  if eqs.isEmpty then return env
  let text := String.join (eqs.map (·.text))
  let inputCtx := Parser.mkInputContext text "<ix-word-equations>"
  let s ← IO.processCommands inputCtx {} (Command.mkState env {} {})
  let msgs := s.commandState.messages
  if msgs.hasErrors then
    throw <| IO.userError <| "word equations:\n" ++ "\n".intercalate
      (← msgs.toList.mapM (·.toString))
  return s.commandState.env

/-- Equations for the five 64-bit hardware limb primitives (`IxCC.Nat.LimbOps`), matching
`IxCC.Src.Table.limbEqnType`. -/
def limbEquations : List Equation :=
  let m := s!"(nat_lit {2 ^ 64})"
  let xm := s!"(Nat.mod x {m})"
  let ym := s!"(Nat.mod y {m})"
  let him := s!"(Nat.mod hi {m})"
  let lom := s!"(Nat.mod lo {m})"
  let dm := s!"(Nat.mod d {m})"
  let thm := fun (op : String) => (theoremNamespace ++ ".BigNat_" ++ op).toName
  [ { operation := `IxCC.NatLib.clz64, theoremName := thm "clz64"
      text := s!"theorem {thm "clz64"} (x : Nat) : IxCC.NatLib.clz64 (UInt64.ofNat x) = \
        UInt64.ofNat (cond (Nat.beq {xm} (nat_lit 0)) (nat_lit 64) \
          (Nat.sub (nat_lit 63) (Nat.log2 {xm}))) := by\n  \
        unfold IxCC.NatLib.clz64\n  \
        by_cases h : x % {2 ^ 64} = 0\n  \
        · have h1 : UInt64.ofNat x = 0 := UInt64.toNat_inj.mp (by rw [UInt64.toNat_ofNat']; exact h)\n    \
          have h2 : Nat.beq {xm} (nat_lit 0) = true := Nat.beq_eq.mpr h\n    \
          rw [h2]; simp [h1]\n  \
        · have h1 : UInt64.ofNat x ≠ 0 := fun e => h (by simpa [UInt64.toNat_ofNat'] using congrArg UInt64.toNat e)\n    \
          have h2 : Nat.beq {xm} (nat_lit 0) = false := by\n      \
            cases hb : Nat.beq {xm} (nat_lit 0)\n      \
            · rfl\n      \
            · exact absurd (Nat.beq_eq.mp hb) h\n    \
          rw [h2]; simp [h1, UInt64.toNat_ofNat']; rfl\n" },
    { operation := `IxCC.NatLib.mulWide64, theoremName := thm "mulWide64"
      text := s!"theorem {thm "mulWide64"} (x y : Nat) : \
        IxCC.NatLib.mulWide64 (UInt64.ofNat x) (UInt64.ofNat y) = \
        Prod.mk (UInt64.ofNat (Nat.mod (Nat.mul {xm} {ym}) {m})) \
          (UInt64.ofNat (Nat.div (Nat.mul {xm} {ym}) {m})) :=\n  rfl\n" },
    { operation := `IxCC.NatLib.divWide64, theoremName := thm "divWide64"
      text := s!"theorem {thm "divWide64"} (hi lo d : Nat) \
        (h : Nat.le (Nat.succ {him}) {dm}) : \
        IxCC.NatLib.divWide64 (UInt64.ofNat hi) (UInt64.ofNat lo) (UInt64.ofNat d) h = \
        Prod.mk (UInt64.ofNat (Nat.div (Nat.add (Nat.mul {him} {m}) {lom}) {dm})) \
          (UInt64.ofNat (Nat.mod (Nat.add (Nat.mul {him} {m}) {lom}) {dm})) :=\n  rfl\n" },
    { operation := `IxCC.NatLib.addCarry64, theoremName := thm "addCarry64"
      text := s!"theorem {thm "addCarry64"} (x y : Nat) (c : Bool) : \
        IxCC.NatLib.addCarry64 (UInt64.ofNat x) (UInt64.ofNat y) c = \
        Prod.mk (UInt64.ofNat (Nat.add (Nat.add {xm} {ym}) (Bool.toNat c))) \
          (Nat.ble {m} (Nat.add (Nat.add {xm} {ym}) (Bool.toNat c))) := by\n  \
        unfold IxCC.NatLib.addCarry64\n  \
        apply Prod.ext\n  \
        · rfl\n  \
        · simp only [UInt64.toNat_ofNat']\n    \
          by_cases h : {2 ^ 64} ≤ x % {2 ^ 64} + y % {2 ^ 64} + c.toNat\n    \
          · have hb : Nat.ble {m} (Nat.add (Nat.add {xm} {ym}) (Bool.toNat c)) = true := Nat.ble_eq.mpr h\n      \
            rw [hb]; simp [h]\n    \
          · have hb : Nat.ble {m} (Nat.add (Nat.add {xm} {ym}) (Bool.toNat c)) = false := by\n        \
              cases hq : Nat.ble {m} (Nat.add (Nat.add {xm} {ym}) (Bool.toNat c))\n        \
              · rfl\n        \
              · exact absurd (Nat.ble_eq.mp hq) h\n      \
            rw [hb]; simp [h]\n" },
    { operation := `IxCC.NatLib.subBorrow64, theoremName := thm "subBorrow64"
      text := s!"theorem {thm "subBorrow64"} (x y : Nat) (b : Bool) : \
        IxCC.NatLib.subBorrow64 (UInt64.ofNat x) (UInt64.ofNat y) b = \
        Prod.mk (UInt64.ofNat (cond (Nat.ble (Nat.succ {xm}) (Nat.add {ym} (Bool.toNat b))) \
          (Nat.sub (Nat.add {m} {xm}) (Nat.add {ym} (Bool.toNat b))) \
          (Nat.sub {xm} (Nat.add {ym} (Bool.toNat b))))) \
          (Nat.ble (Nat.succ {xm}) (Nat.add {ym} (Bool.toNat b))) := by\n  \
        unfold IxCC.NatLib.subBorrow64\n  \
        by_cases h : x % {2 ^ 64} < y % {2 ^ 64} + b.toNat\n  \
        · have hb : Nat.ble (Nat.succ {xm}) (Nat.add {ym} (Bool.toNat b)) = true := Nat.ble_eq.mpr h\n    \
          rw [hb]; simp [UInt64.toNat_ofNat', h]; rfl\n  \
        · have hb : Nat.ble (Nat.succ {xm}) (Nat.add {ym} (Bool.toNat b)) = false := by\n      \
            cases hq : Nat.ble (Nat.succ {xm}) (Nat.add {ym} (Bool.toNat b))\n      \
            · rfl\n      \
            · exact absurd (Nat.ble_eq.mp hq) h\n    \
          rw [hb]; simp [UInt64.toNat_ofNat', h]; rfl\n" } ]

/-- The five 64-bit limb primitive operations that have equations. -/
def limbOperations : Lean.NameSet :=
  limbEquations.foldl (fun s e => s.insert e.operation) {}

/-- The limb equations to add for operations present in `ops` (and not already in `env`). -/
def neededLimbFor (env : Lean.Environment) (ops : Lean.NameSet) : List Equation :=
  limbEquations.filter fun e => ops.contains e.operation && !env.contains e.theoremName

end Ix.Compile.WordEquations

end
