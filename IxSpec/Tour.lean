import IxSpec
import IxCK.Kernel.TypeChecker
import IxCK.Kernel.Checker
import Aiur.Modules.Link
import Aiur.Generic.Runtime
import Aiur.Circuit.Compile
import IxCC.Fir.Semantics

/-!
# A tour of IxSpec

Four results, each resting on the ones before.

```
   IxCK (§1–5) ─────────┐
   a proof checker      ├──► IxCC → Aiur (§7) ────────► IxVM (§8)
   Aiur (§6) ───────────┘    Lean → Aiur circuits       IxCK, as a circuit
   a circuit compiler
```

1. **IxCK is sound.** It checks Lean declarations, and whatever it accepts is
   consistent: it never accepts a proof of `False`.
2. **Aiur is sound.** Any execution trace accepted by its grouped circuit
   checker comes from a genuine evaluation of the Aiur source program.
3. **IxCC → Aiur does not change what a program means.** Compiling a checked
   Lean constant down to an Aiur circuit preserves its set-theoretic meaning.
4. **So the IxVM is sound and consistent.** The IxVM is IxCK itself, compiled
   by IxCC into an Aiur circuit.

**How to read.** Top to bottom. Each `#check` is a theorem: ctrl+click its name
to open its statement, then ctrl+click any name in the statement to reach that
definition. The names in the examples are links in the same way. Every `#guard`
runs the real definitions and fails the build if it is false.

Theorems are stated without their proofs (`sorry`).
-/

namespace Tour
open Ix.Kernel

/-! ## 1. Terms

Lean's core language is small. A **term** (`Expr`) is a variable, a constant, a function
`fun x : A => b`, a function type `∀ x : A, B`, an application `f a`, a `let`,
a literal, a structure field, or a universe `Sort u`. `Sort 0` is `Prop`, the
type of propositions; `Sort 1` is `Type`.

Bound variables are numbers, not names: `bvar 0` is the nearest enclosing
binder, `bvar 1` the next one out. -/

/-- Terms whose constants are named as in Lean. From §5 on they are named by the
hash of their bytes (`Expr .anon`). -/
abbrev Term := Expr .source

/-- The note every binder carries; the checker fills it in (§3). -/
def note : BinderMeta := default

/-- `Prop` -/
def prop : Term := .sort .zero
/-- `Type` -/
def type : Term := .sort (.succ .zero)
/-- `∀ p : Prop, p → p` -/
def idTy : Term := .forallE prop (.forallE (.bvar 0) (.bvar 1) note) note
/-- `fun (p : Prop) (h : p) => h`, a proof of `idTy` -/
def idVal : Term := .lam prop (.lam (.bvar 0) (.bvar 0) note) note

/-! ## 2. Declarations and the environment

A **declaration** (`Declaration`) is what a user submits: a name, a type and,
unless it is an axiom, a value. The **environment** (`Env`) is the list of
constants accepted so far.
Checking a batch is a loop: start from the empty environment, check each
declaration against it, add the declaration, continue. -/

def decl (name : String) (ty : Term) : ConstantVal .source :=
  { name := .id (.str .anonymous name), levelParams := [], type := ty }

/-! ## 3. The checker

It answers three questions about terms:
* what is the type of `e`? (`inferTypeCore`)
* what does `e` compute to? (`whnf`: run until the outermost form is settled)
* are `a` and `b` equal by computation? (`isDefEqCore`)

Each takes a step budget (`fuel`), so each is an ordinary terminating function.
Running out of budget is an error, never an accept. Each also takes a setting:
`.verified` is the checker the theorems are about, `.trusted` skips some checks
for speed.

Before a term is typed, a first pass (`annotateCore`) writes on each binder
whether its result is a proposition, and replaces each `let` by its value. -/

/-- Run one of the functions above in the empty environment, with a budget of
1000 steps and no variables in scope. -/
def run (f : Env .source → Nat → Nat → α) : α := f .empty 1000 0

-- `Prop : Type`
#guard (run (inferTypeCore .verified) prop).toOption == some type
-- `(fun x : Type => x) Prop` computes to `Prop`
#guard (run (whnf .verified) (.app (.lam type (.bvar 0) note) prop)).toOption == some prop
-- the type inferred for `idVal` is `idTy`
#guard (do let v ← run (annotateCore .verified) idVal
           let t ← run (annotateCore .verified) idTy
           run (isDefEqCore .verified) (← run (inferTypeCore .verified) v) t).toOption == some true

/-! A declaration is accepted when its type is a type and its value has that
type. There are two versions of the loop. `checkDeclsPure` is the plain one.
`Cached.checkDecls` is the one that runs: it remembers answers and checks
values in parallel.

The `[]` argument below is optional extra evidence for built-in arithmetic;
soundness never depends on it. -/

def accepts (ds : Array (Declaration .source)) : Bool :=
  (Cached.checkDecls .verified [] ds).isOk

-- a definition and a theorem whose values have their stated type
#guard accepts #[.defnDecl (decl "id" idTy) idVal .opaque, .thmDecl (decl "t" idTy) idVal]
-- `fun p : Prop => p` does not have type `∀ p : Prop, p → p`
#guard !accepts #[.defnDecl (decl "bad" idTy) (.lam prop (.bvar 0) note) .opaque]
-- an axiom could assert anything, here `∀ p : Prop, p`. Only Lean's three standard axioms are admitted
#guard !accepts #[.axiomDecl (decl "anything" (.forallE prop (.bvar 0) note))]

/-! ## 4. What an accept guarantees

To show the checker cannot be led to `False`, every term is given a meaning as
a **set** (`Denotes`). A type means the set of its elements. A function type means a set of
function graphs. A proposition means a one-element set if it is true and the
empty set if it is false. `Sort u` means a *universe*: a set large enough to
contain all of these constructions one level down. What is assumed of sets is
spelled out in `SetTheory`: the usual axioms and a tower of universes.

A **model** (`Model`) of an environment assigns a set to every constant so that each
constant is an element of the set its type means, `False` means the empty set,
`Eq` means equality, and computation steps preserve meaning. If an environment
has a model, no constant in it has type `False`: it would have to be an element
of the empty set. -/

#check model_exists            -- THE theorem: an accepted environment has a model, in every set theory
#check consistent_of_model     -- a model rules out a proof of `False` (proved here, eight lines)
#check checkDecls_consistent   -- together: an accepted environment has no proof of `False`

/-! ## 5. From bytes

```
  bytes ───────► records ───────► declarations ───────► environment
       sizes, hashes     read            the loop of §3
       decode
```

Declarations arrive as bytes, in a format called **Ixon**: one **record**
(`Ixon.Constant`) per constant (or per group of mutually recursive ones). A record's **address** is
the hash of its bytes, and a record refers to other constants by their address.
So an address pins down a constant together with everything it depends on. -/

/-! Some constants are built in: `Nat`, `Eq`, `False`, … The checker knows them
by **role**, and a **role table** says which address plays which role. The
built-in declarations themselves are the **prelude**, checked first.

The entry point is `checkBytes`. Its stages, in order:
1. `preflight`: the batch is within the size limits
2. `uniqueKeys`: no address appears twice
3. `authenticate`: every address is the hash of the bytes under it
4. `admitBinding`: the role table is authentic and well formed
5. `decodeRecords`: bytes → records
6. `readStream`: records → declarations
7. `Cached.checkDecls`: the loop of §3, after the prelude -/

open Ix.Kernel.Admission

/-! The hash function is a parameter: every theorem holds for any `hash`. Real
use takes a cryptographic hash. This project ships none, so the examples use a
stand-in. -/

/-- A stand-in hash. Not collision resistant. -/
def toyHash (bs : ByteArray) : Address :=
  ⟨⟨(Array.range 32).map fun i => bs.foldl (fun (acc : UInt8) b => acc * 31 + b + i.toUInt8) 7⟩⟩

def limits : Limits :=
  { maxRecords := 100, maxBlobs := 100, maxTotalBytes := 100000,
    maxRecordBytes := 10000, maxRecordUnivNodes := 1000 }

/-- The record of `def _ : ∀ p : Prop, p → p := value`. `sort 0` is entry 0 of
`univs`; `binders` holds one note per binder ("the result is a proposition"). -/
def idRecord (value : Ixon.Expr) : Ixon.Constant where
  info := .defn { kind := .defn, safety := .safe, lvls := 0, value,
                  typ := .all (.sort 0) (.all (.var 0) (.var 1)) }
  sharing := #[]
  refs := #[]
  univs := #[.zero]
  binders := #[⟨false, 0, 0, #[.zero {}, .zero {}]⟩, ⟨false, 1, 0, #[.zero {}, .zero {}]⟩]

def good : ByteArray := Ixon.ser (idRecord (.lam (.sort 0) (.lam (.var 0) (.var 0))))
def bad : ByteArray := Ixon.ser (idRecord (.lam (.sort 0) (.var 0)))

-- the whole declaration is 28 bytes, and they decode back to the same record
#guard good.size == 28
#guard (Ixon.Canonical.deConstant 1000 100 good).toOption.map Ixon.ser == some good
-- one extra byte and it is no longer a record
#guard !(Ixon.Canonical.deConstant 1000 100 (good.push 0)).isOk

/-- `checkBytes` on `records` under the default role table: the number of
constants in the accepted environment. -/
def admit (records : Records) : Option Nat := do
  let table ← Reader.defaultTableBytes.toOption
  let env ← (checkBytes toyHash ⟨toyHash table, table⟩ limits records []).toOption
  pure env.consts.length

-- an empty batch is accepted: the environment is the prelude, 27 constants
#guard admit [] == some 27
-- a well-typed record under its own hash: one more constant
#guard admit [(toyHash good, good)] == some 28
-- the same record twice (stage 2)
#guard admit [(toyHash good, good), (toyHash good, good)] == none
-- an address that is not the hash of the bytes (stage 3)
#guard admit [(toyHash bad, good)] == none
-- authentic bytes of an ill-typed definition (stage 7)
#guard admit [(toyHash bad, bad)] == none

#check checkBytes_has_model           -- §4's theorem at the entry point: accepted bytes have a model
#check checkBytes_no_proof_of_False   -- so no accepted constant is a proof of `False`

/-! ## 6. Aiur: circuits and their compiler

Aiur is the circuit language and compiler. A modular Aiur program
(`Aiur.Modules.Program F`) over a finite field `F` — in practice the 64-bit
Goldilocks field (`Aiur.Library.U32.Goldilocks.F`, modulus `2^64 - 2^32 + 1`) —
is linked and prepared (`Modules.Prepared`), specialized, inlined, compiled to
polynomial constraints (`Circuit.System`), laid out as physical chips
(`Physical.Prepared`), extended with a certified call-depth pass
(`DepthCertified`), and packed into a grouped, activated plan (`Grouping.Plan`).

At the bottom sits `plan.checkMemo`: a plain, executable check on execution
rows and lookup multiplicities over a valid ROM. The headline theorems say that
any trace of at most `2^39` rows accepted by `plan.checkMemo` yields a genuine
source evaluation (`Prepared.EvalFn`, or its call-depth-bounded version
`Prepared.EvalFnBounded`) whose result represents the decoded circuit output. -/

open Aiur.Library.U32.Goldilocks in
#guard modulus == 2 ^ 64 - 2 ^ 32 + 1

/-- A one-function Aiur module written in Aiur's embedded syntax: `square(x) = x * x`. -/
def demoAiur : Aiur.Modules.Program Nat :=
  aiur⟦
    module Demo {
      fn square(x: Field) -> Field {
        x * x
      }
    }
  ⟧

-- Prepare and run `Demo::square(7)` over the Goldilocks field
#guard (do
  let p ← Aiur.Modules.prepare (demoAiur.toField Aiur.Library.U32.Goldilocks.F) ["Demo::square"]
  let (v, _) ← p.environment.source.run "Demo::square" [.field 7]
  pure v) == .ok (.field 49)

/-- The same function in core Aiur, ready to compile into polynomial constraints. -/
def squareCore : Aiur.Program Aiur.Library.U32.Goldilocks.F where
  functions := [{ name := "square", params := [("x", .field)], result := .field,
                  body := .binary .mul (.var "x") (.var "x") }]

-- Core Aiur compiles `squareCore` to a `Circuit.System` of polynomial constraints
#guard (Aiur.Circuit.compile squareCore).isOk

open Aiur.Modules in
#check Prepared.depth_grouped_activated_heap_sound                  -- arbitrary field `F`
open Aiur.Modules in
#check Prepared.depth_grouped_activated_heap_sound_goldilocks       -- Goldilocks (`cfg.bits ≤ 24`)
open Aiur.Modules in
#check Prepared.depth_grouped_activated_heap_sound_bounded_goldilocks -- with explicit call-depth bound

/-! ## 7. IxCC → Aiur: compiling Lean without changing meaning

IxCC is a compiler for Lean programs. It takes a constant from an environment
IxCK has checked and compiles it down to an Aiur circuit (or native code).

A compiler is correct when its output computes what its input *means*. For a
Lean constant, §4 says what that is: the set its term denotes. IxCC → Aiur gets
there in two verified steps, then composes them end to end.

**Step 1 (Kernel ↔ `IxCC.Src`).** IxCC reads the program into a small language
of its own (`IxCC.Src`) and gives it a plain evaluator, `Src.run`. The theorem
below says the evaluator is faithful: if the program is `Grounded` (tying its
reading to the kernel's environment) and `Src.run` returns a result, then in
every model the constant applied to its arguments and the result denote the
same set. -/

open IxCC.Correct in
#check Grounded.same   -- what `Src.run` returns is what the kernel means

/-- A one-constant program: `fun (a b : Nat) => a`. `Src.run` never looks at
types, so `Sort 0` stands in for them. -/
def first : IxCC.Src.Program :=
  .ofConsts [⟨default, default,
    .defn .defn .safe 0 (.sort .zero) (.lam {} (.sort .zero) (.lam {} (.sort .zero) (.var 1)))⟩]

-- constant 0 on the arguments 3 and 5, with a budget of 100 steps
#guard (match IxCC.Src.run first 100 0 [.lit 3, .lit 5] with | .ok (.lit n) => n | _ => 0) == 3

/-! **Step 2 (`IxCC.Src` ↔ Aiur circuit).** IxCC rechecks its front-end passes
down to first-order IR (`Recheck.runFir`), lowers Fir to a Formal Aiur module
(`Lower.lowerProgram`), and checks that the prepared Aiur source matches
(`World.checkWorld`). Whenever the Aiur circuit checker (§6) accepts a claim
(`Claim.Accepted`) for `Prog::main<i>`, `IxCC.Src` evaluates to that exact
`Nat` or enumeration constructor. -/

/-- The same `fun (a b : Nat) => a` at Fir, the handoff IR into Aiur lowering. -/
def firstFir : IxCC.Fir.Program where
  funs := IxCC.Src.NatMap.empty.insert 0
    { key := default, params := [(0, .tobj), (1, .tobj)], body := .ret (.var 0), vars := 2 }
  size := 1
  exports := [0]
  ctors := []
  known := default

-- Fir evaluates `firstFir` on 3 and 5 to 3
#guard (match IxCC.Fir.run firstFir 100 0 [.lit (.nat 3), .lit (.nat 5)] with | .ok (.lit (.nat n)) => n | _ => 0) == 3

-- `Lower.lowerProgram` lowers `firstFir` to Aiur functions `main0` (2 field params) and `f0`
#guard (match IxCC.AiurBackend.Lower.lowerProgram firstFir with
  | .ok prog =>
      prog.functions.any (fun f => f.name == "main0" && f.params.length == 2) &&
      prog.functions.any (fun f => f.name == "f0" && f.body == .var "l0")
  | .error _ => false)

open IxCC.AiurBackend.Claim in
#check accepted_nat_sound    -- accepted Aiur `Nat` claim → `IxCC.Src` returns `y.val`
open IxCC.AiurBackend.Claim in
#check accepted_enum_sound   -- accepted Aiur enum claim → `IxCC.Src` returns constructor `cid`

/-! **End-to-end (Kernel ↔ Aiur circuit).** Combining Steps 1 and 2 via
`Correct.groundCheck` and `Progress.checkShapeCanonNat`: if the compiled Aiur
circuit accepts `Prog::main0(as) = y`, then in every set-theoretic model of the
kernel environment the Lean constant applied to `as` and the literal `y.val`
denote the same set (`SameDenotation`). -/

open IxCC.AiurBackend.GroundCompose in
#check grounded_accepted_nat_sameDenotation

/-! ## 8. The IxVM: IxCK as a circuit

A circuit lets someone show, with a short proof, that a computation accepted,
to a reader who does not redo it. The IxVM is the circuit for "IxCK accepts
this claim". Nobody writes it by hand: it is IxCK, as the Lean program `verify`,
compiled by IxCC into an Aiur circuit.

`verify p d₀ … d₇` takes the eight words of the BLAKE3 digest of a claim (public)
and `p`, the data backing it: the records and the role table, supplied by the
prover. It returns `1` to accept.

The theorem: if `verify` accepts a claim that a constant type-checks, then there
is a kernel environment that has a model, is consistent, and holds every
constant the claim names. It covers claims that carry no assumptions. -/

open IxCCAiur.IxVM IxCCAiur.IxVM.Wire

open IxCCAiur.IxVM.VerifySemantics in
#check verify_check_seeds_inhabited   -- an accepted claim is about a consistent environment

/-- A list of bytes as the IxVM reads it, with its real BLAKE3 digest. -/
def sealed (bs : ByteList) : DigestWords × ByteList := (blake3PureWords bs, bs)

/-- The empty role table: these records use no built-in. -/
def noRoles : ByteList := byteListOfNatList [0xE8, 0x03, 4, 0, 0]

/-- The claim "the record with these bytes type-checks", under the empty role table. -/
def checkClaim (record : ByteList) : ByteList :=
  byteListAppend (byteListOfNatList [228, 4, 4])
    (byteListAppend
      (prependDigestWords specDigestWords (byteListAppend (blake3PureBytes noRoles) (.cons 0 .nil)))
      (byteListAppend (blake3PureBytes record) (.cons 0 .nil)))

/-- Run the IxVM on that claim, at the claim's own digest. -/
def ixvm (record : ByteArray) : Nat :=
  let record := byteListOfByteArray record
  let p : VerifyParams :=
    { claim := checkClaim record, consts := [sealed record], roles := [sealed noRoles] }
  let d := blake3PureWords p.claim
  verify p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7

-- In IxSpec, the internal IxVM verifier and fast-checker plumbing bodies are
-- stubbed (`sorry`) so the build stays light while keeping every type,
-- inductive, structure, and function signature intact (`ixvm good == 1` and
-- `ixvm bad == 0` run in the full repository).
#check ixvm

/-! **From `verify` to the proved STARK.** By §6–7, if the compiled Aiur circuit
accepts, then `Src.run` on IxCC's reading of `verify` returned `1`. The full
development additionally connects `plan.checkMemo` to a MultiSTARK / FRI
cryptographic proof (`CertiFri`, `Ix.Cert`, left out here to keep IxSpec
dependency-free) and states the compiled IxVM circuit theorem with two links
taken as hypotheses for the shipped circuit:

* IxCC's reading of `verify` computes `verify` (for every input, `Src.run` on
  the reading returns what `verify` returns);
* size bounds on the big-number arithmetic of 31 compiled functions.

So today: `verify` is sound and consistent, by the theorem above; `Aiur` and
`IxCC → Aiur` are sound, by §6–7; and the compiled IxVM circuit is sound and
consistent given those two links. -/

end Tour
