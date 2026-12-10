import IxCCCorrect.GroundRoot
import IxCCCorrect.Tiers
import IxCC.Ground.Pipeline
import IxCCAiur.Claim
import IxCCAiur.Progress

/-!
# IxCC → Aiur does not change what a program means

IxCC compiles Lean programs to Aiur circuits in two verified steps:

1. **Kernel ↔ `IxCC.Src`** (`Grounded.same`): IxCC reads a Lean program into its
   source language (`IxCC.Src`) and gives it a plain evaluator, `IxCC.Src.run`.
   If the program is `Grounded` in a kernel environment and `Src.run` returns a
   canonical result, then in every model of that environment the Lean constant
   applied to its arguments and the result denote the same set.
2. **`IxCC.Src` ↔ Aiur circuit** (`accepted_nat_sound`, `accepted_enum_sound`):
   IxCC rechecks the front-end passes down to Fir (`Recheck.runFir`), lowers Fir
   to Aiur (`Lower.lowerProgram`), and checks that the prepared Aiur source
   matches (`World.checkWorld`). Whenever the Aiur circuit checker accepts a
   claim (`Claim.Accepted`), `IxCC.Src` evaluates to that exact result.
3. **End-to-end Kernel ↔ Aiur circuit** (`grounded_accepted_nat_sameDenotation`):
   combining Steps 1 and 2, if the compiled Aiur circuit accepts a `Nat` claim
   for a grounded program passing shape checks, then in every set-theoretic
   model of the kernel environment the Lean constant applied to the inputs and
   the circuit's output denote the same set.

Proofs are omitted (`sorry`).
-/

namespace IxCC.Correct

open Ix.Kernel
open IxCC.Src (Value CId Program Levels)
open IxCC.Grounding

universe w

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}
  {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
  {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {Inst : List (CId × Levels)} {root : CId}
  {res : FoTy}

/-- **Step 1: What `Src.run` returns is what the kernel means.** Let `p` be
grounded in `env` at `root`, a function of `ns.length` numbers. If `Src.run`
returns the finished result `v` on the arguments `ns`, then in every model `M`
of `env` the kernel constant of `root` applied to the numbers `ns`, and the
kernel term of `v`, both have a meaning and it is the same set. -/
theorem Grounded.same {ns : List Nat}
    (h : Grounded p env κ lpsOf ann Sl Inst root (List.replicate ns.length FoTy.nat) res)
    (M : Model V env) {k : Nat} {v : Value}
    (hrun : IxCC.Src.run p k root (ns.map Value.lit) = .ok v) (hcan : CanonAt p res v)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    ∃ X, Denotes M.cval env φ ρ
        (Expr.mkAppN (.const (κ root) []) (ns.map fun n => (litE n : KExpr))) X ∧
      Denotes M.cval env φ ρ (canonTerm κ v) X :=
  sorry

end IxCC.Correct

namespace IxCC.AiurBackend.Claim

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.AiurBackend.Lower IxCC.AiurBackend.Compose

/-- **Step 2 (`IxCC → Aiur`, `Nat` result)**: an accepted Aiur circuit claim
returning `Prog::Obj::N(y)` on inputs `as` implies that `IxCC.Src` (on
`as.map ZMod.val`) evaluates to a value whose observation is `y.val`. -/
theorem accepted_nat_sound {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {prog : Aiur.Generic.Program Nat} (hlow : lowerProgram f.fir = .ok prog)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : World.checkWorld prepared.environment.source prog = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {as : List G} {y : G}
    (acc : Accepted prepared i (as.map Value.field) (.construct objQName "N" [.field y]))
    (hcov : f.Covered c (i, as.map ZMod.val))
    (hp : NeverStuck ⟨f.src, f.checked⟩ (i, as.map ZMod.val)) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat y.val) :=
  sorry

/-- **Step 2 (`IxCC → Aiur`, enumeration result)**: an accepted Aiur circuit
claim returning the nullary constructor at row `idx` of the constructor table
implies that `IxCC.Src` evaluates to a value observing that constructor `cid`. -/
theorem accepted_enum_sound {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {prog : Aiur.Generic.Program Nat} (hlow : lowerProgram f.fir = .ok prog)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : World.checkWorld prepared.environment.source prog = true)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {as : List G} {idx : Nat} {entry : Lam.CtorInfo} {cid : Src.CId}
    (hget : f.fir.ctors[idx]? = some entry) (hkey : entry.key = .src cid)
    (acc : Accepted prepared i (as.map Value.field)
      (.construct objQName (ctorNameOf idx entry.key) []))
    (hcov : f.Covered c (i, as.map ZMod.val))
    (hp : NeverStuck ⟨f.src, f.checked⟩ (i, as.map ZMod.val)) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.ctor cid []) :=
  sorry

end IxCC.AiurBackend.Claim

namespace IxCC.AiurBackend.GroundCompose

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower IxCC.AiurBackend.Claim IxCC.AiurBackend.Progress

universe w

/-- **End-to-end Kernel ↔ Aiur circuit soundness**: combining Step 1 and Step 2,
if a grounded program passing shape checks compiles via `Recheck.runFir` and
`Lower.lowerProgram` and the Aiur circuit checker accepts `Prog::main0(as) = y`,
then in every set-theoretic model of the kernel environment the Lean constant
applied to `as` and the circuit's output `y.val` denote the same set. -/
theorem grounded_accepted_nat_sameDenotation {k : Src.KernelFront.Kernel}
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {prog : Aiur.Generic.Program Nat} (hlow : Lower.lowerProgram f.fir = .ok prog)
    {moduleProg : Aiur.Modules.Program G} (prepared : Aiur.Modules.Prepared moduleProg)
    (hw : World.checkWorld prepared.environment.source prog = true)
    {g : Fir.FunId} (hexp : f.fir.exports[0]? = some g)
    {view : Correct.View} {target : Ixon.Address} {root : Src.CId} {abi : Correct.Abi}
    (hg : Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hroot : f.src.roots.head? = some (target, root))
    {as : List G} {y : G} (hlen : as.length = abi.arity)
    (acc : Accepted prepared 0 (as.map Value.field) (.construct objQName "N" [.field y]))
    {shapes : SrcShape.Cert} (hshape : checkShapeCanonNat f.src shapes 0 as.length = true) :
    Correct.SameDenotation.{w} k.acc.env
      (Ix.Kernel.Expr.mkAppN (.const (Correct.keyMap k.rd root) [])
        ((as.map ZMod.val).map fun n => (Grounding.litE n : Grounding.KExpr)))
      (Grounding.litE y.val) :=
  sorry

end IxCC.AiurBackend.GroundCompose
