import IxCCGrounding.Model
import IxCC.Ground.StrictLets

/-!
# The relation between SrcEval values and model elements (`IxCCGrounding.Relation`)

**The relation is by provenance** (`RelV`): a literal relates to what the literal denotes; a
constructor value and a partial application to their head's denotation applied to related
arguments that fit the head's stored type (`Fits`); a closure to what its λ denotes in a kernel
environment satisfying the λ's context, the λ running there, the environments related whenever the
λ's domain has a member (since step C's closure-capture shape: the only reader of a closure's
environment is its application, at a member of the domain); `irr t` to what its kept term
denotes; a by-name slot to what its suspended term denotes, the term running there. It is
inductive on the value and mentions no clock.

**Environments are related through a substitution** (`RelEnv φ ρ σ ρk`, since step C): the Src
variable `i` stands for the kernel term `σ[i]` (a λ-bound one for its kernel variable, a `let`-bound
one for its value's copy in the stored ζ-reduct: no `Denotes` rule reads a `let`), and its slot is
related to that term's denotation in `ρk`; a dead `let`'s variable stands for nothing, and its slot
is related to nothing.

**Typing is consumed in one form only** (`SiteOk`): at an application site SrcEval evaluates, the
function denotes a member of a graph-regime product whose domain holds the argument. `Runs`
records it at every such site of a term SrcEval runs, at the levels it runs it; the per-constant
`Runs` facts are derived in `IxCCGrounding.Runs` from the checks and `SitesOk`.
-/

namespace IxCC.Grounding

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Slot Term CId Program Levels)

universe w

section Sem

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}

/-- A kernel environment `ρ` satisfies a context `Γ` (innermost first). -/
inductive CtxSat (M : Model V env) (φ : LevelParam → Nat) : List KExpr → (BVarIdx → V) → Prop
  | nil {ρ : BVarIdx → V} : CtxSat M φ [] ρ
  | cons {A : KExpr} {Γ : List KExpr} {ρ : BVarIdx → V} {X : V} :
      CtxSat M φ Γ (fun i => ρ (i + 1)) → Denotes M.cval env φ (fun i => ρ (i + 1)) A X →
      ρ 0 ∈ˢ X → CtxSat M φ (A :: Γ) ρ

/-- `e` denotes in every environment satisfying `Γ`. -/
def DenotesIn (M : Model V env) (φ : LevelParam → Nat) (Γ : List KExpr) (e : KExpr) : Prop :=
  ∀ ρ, CtxSat M φ Γ ρ → ∃ X, Denotes M.cval env φ ρ e X

/-- **An application site in the graph regime**: in every environment satisfying `Γ`, the
function denotes a member of a graph-regime product whose domain holds the argument's
denotation. The one form in which typing is consumed. -/
def SiteOk (M : Model V env) (φ : LevelParam → Nat) (Γ : List KExpr) (f a : KExpr) : Prop :=
  ∀ ρ, CtxSat M φ Γ ρ → ∃ (F Xa : V) (v : Nat) (A : V) (B : V → V),
    Denotes M.cval env φ ρ f F ∧ Denotes M.cval env φ ρ a Xa ∧ v ≠ 0 ∧ F ∈ˢ piR v A B ∧ Xa ∈ˢ A

/-- `A` has a member in every environment satisfying `Γ`. -/
@[reducible] def InhabitedIn (M : Model V env) (φ : LevelParam → Nat) (Γ : List KExpr) (A : KExpr) : Prop :=
  ∀ ρ, CtxSat M φ Γ ρ → ∃ XA x, Denotes M.cval env φ ρ A XA ∧ x ∈ˢ XA

/-- **What SrcEval runs**: the Src term `t` at levels `ls` corresponds to the kernel term `e` at `φ`
in context `Γ`, through the substitution `σ` (a Src variable stands for the kernel term `σ` gives it:
a λ-bound one for its kernel variable, a `let`-bound one for its value's copy in the stored ζ-reduct;
a dead `let`'s for nothing); every application site SrcEval may evaluate is `SiteOk`, every skipped
position and type denotes, every constant SrcEval may unfold is at an instance `Ok` admits, and
every relevant `let`'s value runs against its copy. G1 derives it (`runs_of_corr`); it is no longer
a hypothesis of any landed theorem. -/
inductive RunsS (strict : Bool) (M : Model V env) (κ : CId → KKey) (Ok : CId → Levels → Prop)
    (lps : List Nat) (ls : Levels) (φ : LevelParam → Nat) : Sig → List KExpr → Term → KExpr → Prop
  | var {σ : Sig} {Γ : List KExpr} {i : Nat} {e : KExpr} :
      σ[i]? = some (some e) → RunsS strict M κ Ok lps ls φ σ Γ (.var i) e
  | sort {σ : Sig} {Γ : List KExpr} {u : IxCC.Ixon.Univ} {l : Level} : UnivCorr lps u l →
      RunsS strict M κ Ok lps ls φ σ Γ (.sort u) (.sort l)
  | const {σ : Sig} {Γ : List KExpr} {c : CId} {us : List IxCC.Ixon.Univ} {ls' : List Level} :
      TermCorr κ lps (.const c us) (.const (κ c) ls') → Ok c (us.map (IxCC.Src.evalUniv ls)) →
      DenotesIn M φ Γ (.const (κ c) ls') → RunsS strict M κ Ok lps ls φ σ Γ (.const c us) (.const (κ c) ls')
  | natLit {σ : Sig} {Γ : List KExpr} {n : Nat} : DenotesIn M φ Γ (.lit (.natVal n)) →
      RunsS strict M κ Ok lps ls φ σ Γ (.natLit n) (.lit (.natVal n))
  | strLit {σ : Sig} {Γ : List KExpr} {s : String} : DenotesIn M φ Γ (.lit (.strVal s)) →
      RunsS strict M κ Ok lps ls φ σ Γ (.strLit s) (.lit (.strVal s))
  | app {σ : Sig} {Γ : List KExpr} {f a : Term} {m : IxCC.Src.Mode} {r : IxCC.Src.Rel}
      {f' a' : KExpr} :
      RunsS strict M κ Ok lps ls φ σ Γ f f' →
      (r.irrAt ls = false → RunsS strict M κ Ok lps ls φ σ Γ a a') →
      (r.irrAt ls = true → TermCorrS κ lps σ a a' ∧ DenotesIn M φ Γ a') →
      SiteOk M φ Γ f' a' → RunsS strict M κ Ok lps ls φ σ Γ (.app f a m r) (.app f' a')
  | lam {σ : Sig} {Γ : List KExpr} {b : IxCC.Src.Binder} {d body : Term} {d' body' : KExpr}
      {mb : BinderMeta} :
      TermCorrS κ lps σ d d' → RunsS strict M κ Ok lps ls φ (liftσ σ) (d' :: Γ) body body' →
      DenotesIn M φ Γ (.lam d' body' mb) →
      RunsS strict M κ Ok lps ls φ σ Γ (.lam b d body) (.lam d' body' mb)
  | pi {σ : Sig} {Γ : List KExpr} {b : IxCC.Src.Binder}
      {d c : Term} {d' c' : KExpr} {mb : BinderMeta} :
      TermCorrS κ lps σ (.pi b d c) (.forallE d' c' mb) → DenotesIn M φ Γ (.forallE d' c' mb) →
      RunsS strict M κ Ok lps ls φ σ Γ (.pi b d c) (.forallE d' c' mb)
  | proj {σ : Sig} {Γ : List KExpr} {s : CId} {i : Nat} {e : Term} {e' : KExpr} :
      RunsS strict M κ Ok lps ls φ σ Γ e e' → DenotesIn M φ Γ (.proj (κ s) i e') →
      RunsS strict M κ Ok lps ls φ σ Γ (.proj s i e) (.proj (κ s) i e')
  /-- a `let` relevant at `ls`: its value runs against its copy, the body with the variable
  standing for the copy -/
  | letRel {σ : Sig} {Γ : List KExpr} {nonDep : Bool} {m : IxCC.Ixon.V3.LetMode} {r : IxCC.Src.Rel}
      {ty v b : Term} {e v' : KExpr} :
      r.irrAt ls = false → zcopy b e = some v' → RunsS strict M κ Ok lps ls φ σ Γ v v' →
      RunsS strict M κ Ok lps ls φ (some v' :: σ) Γ b e →
      RunsS strict M κ Ok lps ls φ σ Γ (.letE nonDep m r ty v b) e
  /-- a `let` irrelevant at `ls` (SrcEval binds `irr`): its value corresponds to its copy, which
  denotes -/
  | letIrr {σ : Sig} {Γ : List KExpr} {nonDep : Bool} {m : IxCC.Ixon.V3.LetMode} {r : IxCC.Src.Rel}
      {ty v b : Term} {e v' : KExpr} :
      r.irrAt ls = true → zcopy b e = some v' → TermCorrS κ lps σ v v' → DenotesIn M φ Γ v' →
      RunsS strict M κ Ok lps ls φ (some v' :: σ) Γ b e →
      RunsS strict M κ Ok lps ls φ σ Γ (.letE nonDep m r ty v b) e
  /-- a dead `let`: its slot stands for nothing; nothing is asked of its value unless `strict`, where
  a relevant one's value is inert (`deadInertB`) -/
  | letDead {σ : Sig} {Γ : List KExpr} {nonDep : Bool} {m : IxCC.Ixon.V3.LetMode} {r : IxCC.Src.Rel}
      {ty v b : Term} {e : KExpr} :
      zcopy b e = none → RunsS strict M κ Ok lps ls φ (none :: σ) Γ b e →
      (strict = true → r.irrAt ls = false → deadInertB v = true) →
      RunsS strict M κ Ok lps ls φ σ Γ (.letE nonDep m r ty v b) e
  /-- a dead `let` whose relevant value runs against a kernel term `v'` in the `let`'s own context
  (ensuring non-trapping evaluation under `strict`, while its result slot still stands for nothing) -/
  | letDeadRun {σ : Sig} {Γ : List KExpr} {nonDep : Bool} {m : IxCC.Ixon.V3.LetMode}
      {r : IxCC.Src.Rel} {ty v b : Term} {e v' : KExpr} :
      zcopy b e = none →
      (r.irrAt ls = false → RunsS strict M κ Ok lps ls φ σ Γ v v') →
      RunsS strict M κ Ok lps ls φ (none :: σ) Γ b e →
      RunsS strict M κ Ok lps ls φ σ Γ (.letE nonDep m r ty v b) e
  /-- a `let` whose body is a λ and whose copy `v'` (in the `let`'s context) occurs, lifted, in the
  λ's body with no binder between (the closure-capture shape, step C): where relevant at `ls`, its
  value runs in the λ's context against the lifted copy (the copy need not denote in the `let`'s
  context: the λ's domain may be empty); where irrelevant, it corresponds there to the lifted copy;
  the λ runs with the variable standing for the copy; where relevant and `strict`, the λ's domain is
  inhabited in every environment satisfying `Γ` -/
  | letClo {σ : Sig} {Γ : List KExpr} {nonDep : Bool} {m : IxCC.Ixon.V3.LetMode} {r : IxCC.Src.Rel}
      {ty v : Term} {bz : IxCC.Src.Binder} {d body : Term} {A b' v' : KExpr} {mb : BinderMeta} :
      SubAt0 (v'.liftLooseBVars 1 0) b' →
      (r.irrAt ls = false →
        RunsS strict M κ Ok lps ls φ (σ.map (·.map (Expr.liftLooseBVars 1 0))) (A :: Γ) v
          (v'.liftLooseBVars 1 0)) →
      (r.irrAt ls = true →
        TermCorrS κ lps (σ.map (·.map (Expr.liftLooseBVars 1 0))) v (v'.liftLooseBVars 1 0)) →
      RunsS strict M κ Ok lps ls φ (some v' :: σ) Γ (.lam bz d body) (.lam A b' mb) →
      (strict = true → r.irrAt ls = false → InhabitedIn M φ Γ A) →
      RunsS strict M κ Ok lps ls φ σ Γ (.letE nonDep m r ty v (.lam bz d body)) (.lam A b' mb)
  /-- a `let` of the witness shape (the minor-premise shape of a deep `let`): its copy `v'` occurs,
  lifted, under λs whose domains `Δ` are inhabited, so every environment satisfying `Γ` extends to
  one satisfying the λs' context; where relevant at `ls`, its value runs in that context against the
  lifted copy; where irrelevant, it corresponds there to the lifted copy, which denotes there; the
  body runs with the variable standing for the copy -/
  | letWit {σ : Sig} {Γ : List KExpr} {nonDep : Bool} {m : IxCC.Ixon.V3.LetMode} {r : IxCC.Src.Rel}
      {ty v b : Term} {e v' : KExpr} {Δ : List KExpr} :
      zcopy b e = some v' →
      (∀ ρ, CtxSat M φ Γ ρ →
        ∃ ρ', CtxSat M φ (Δ.reverse ++ Γ) ρ' ∧ ∀ i, ρ' (i + Δ.length) = ρ i) →
      (r.irrAt ls = false →
        RunsS strict M κ Ok lps ls φ (σ.map (·.map (Expr.liftLooseBVars Δ.length 0))) (Δ.reverse ++ Γ) v
          (v'.liftLooseBVars Δ.length 0)) →
      (r.irrAt ls = true →
        TermCorrS κ lps (σ.map (·.map (Expr.liftLooseBVars Δ.length 0))) v
          (v'.liftLooseBVars Δ.length 0) ∧
        DenotesIn M φ (Δ.reverse ++ Γ) (v'.liftLooseBVars Δ.length 0)) →
      RunsS strict M κ Ok lps ls φ (some v' :: σ) Γ b e →
      RunsS strict M κ Ok lps ls φ σ Γ (.letE nonDep m r ty v b) e
  /-- Denotation-only variants (Route M / `LetTyped`): identical to `app`, `lam`, `pi`, `letIrr`,
  `letClo`, `letWit`, omitting the unused `TermCorrS` witness on skipped/irrelevant subterms. -/
  | appDen {σ : Sig} {Γ : List KExpr} {f a : Term} {m : IxCC.Src.Mode} {r : IxCC.Src.Rel}
      {f' a' : KExpr} :
      RunsS strict M κ Ok lps ls φ σ Γ f f' →
      (r.irrAt ls = false → RunsS strict M κ Ok lps ls φ σ Γ a a') →
      (r.irrAt ls = true → DenotesIn M φ Γ a') →
      SiteOk M φ Γ f' a' → RunsS strict M κ Ok lps ls φ σ Γ (.app f a m r) (.app f' a')
  | lamDen {σ : Sig} {Γ : List KExpr} {b : IxCC.Src.Binder} {d body : Term} {d' body' : KExpr}
      {mb : BinderMeta} :
      RunsS strict M κ Ok lps ls φ (liftσ σ) (d' :: Γ) body body' →
      DenotesIn M φ Γ (.lam d' body' mb) →
      RunsS strict M κ Ok lps ls φ σ Γ (.lam b d body) (.lam d' body' mb)
  | piDen {σ : Sig} {Γ : List KExpr} {b : IxCC.Src.Binder}
      {d c : Term} {d' c' : KExpr} {mb : BinderMeta} :
      DenotesIn M φ Γ (.forallE d' c' mb) →
      RunsS strict M κ Ok lps ls φ σ Γ (.pi b d c) (.forallE d' c' mb)
  | letIrrDen {σ : Sig} {Γ : List KExpr} {nonDep : Bool} {m : IxCC.Ixon.V3.LetMode} {r : IxCC.Src.Rel}
      {ty v b : Term} {e v' : KExpr} :
      r.irrAt ls = true → zcopy b e = some v' → DenotesIn M φ Γ v' →
      RunsS strict M κ Ok lps ls φ (some v' :: σ) Γ b e →
      RunsS strict M κ Ok lps ls φ σ Γ (.letE nonDep m r ty v b) e
  | letCloDen {σ : Sig} {Γ : List KExpr} {nonDep : Bool} {m : IxCC.Ixon.V3.LetMode} {r : IxCC.Src.Rel}
      {ty v : Term} {bz : IxCC.Src.Binder} {d body : Term} {A b' v' : KExpr} {mb : BinderMeta} :
      SubAt0 (v'.liftLooseBVars 1 0) b' →
      (r.irrAt ls = false →
        RunsS strict M κ Ok lps ls φ (σ.map (·.map (Expr.liftLooseBVars 1 0))) (A :: Γ) v
          (v'.liftLooseBVars 1 0)) →
      RunsS strict M κ Ok lps ls φ (some v' :: σ) Γ (.lam bz d body) (.lam A b' mb) →
      (strict = true → r.irrAt ls = false → InhabitedIn M φ Γ A) →
      RunsS strict M κ Ok lps ls φ σ Γ (.letE nonDep m r ty v (.lam bz d body)) (.lam A b' mb)
  | letWitDen {σ : Sig} {Γ : List KExpr} {nonDep : Bool} {m : IxCC.Ixon.V3.LetMode} {r : IxCC.Src.Rel}
      {ty v b : Term} {e v' : KExpr} {Δ : List KExpr} :
      zcopy b e = some v' →
      (∀ ρ, CtxSat M φ Γ ρ →
        ∃ ρ', CtxSat M φ (Δ.reverse ++ Γ) ρ' ∧ ∀ i, ρ' (i + Δ.length) = ρ i) →
      (r.irrAt ls = false →
        RunsS strict M κ Ok lps ls φ (σ.map (·.map (Expr.liftLooseBVars Δ.length 0))) (Δ.reverse ++ Γ) v
          (v'.liftLooseBVars Δ.length 0)) →
      (r.irrAt ls = true →
        DenotesIn M φ (Δ.reverse ++ Γ) (v'.liftLooseBVars Δ.length 0)) →
      RunsS strict M κ Ok lps ls φ (some v' :: σ) Γ b e →
      RunsS strict M κ Ok lps ls φ σ Γ (.letE nonDep m r ty v b) e

/-- `RunsS` asking nothing of a dead `let`'s value or of a closure-capture `let`'s domain. -/
abbrev Runs (M : Model V env) := RunsS false M

/-- **Strict to lax**: a derivation at either mode is a lax one. -/
theorem RunsS.lax {md : Bool} {M : Model V env} {κ : CId → KKey} {Ok : CId → Levels → Prop}
    {lps : List Nat} {ls : Levels} {φ : LevelParam → Nat} {σ : Sig} {Γ : List KExpr}
    {t : Term} {e : KExpr} (h : RunsS md M κ Ok lps ls φ σ Γ t e) : Runs M κ Ok lps ls φ σ Γ t e := by
  induction h with
  | var h => exact .var h
  | sort h => exact .sort h
  | const h1 h2 h3 => exact .const h1 h2 h3
  | natLit h => exact .natLit h
  | strLit h => exact .strLit h
  | app _ _ hi hs ihf iha => exact .app ihf iha hi hs
  | lam hd _ hden ihb => exact .lam hd ihb hden
  | pi h1 h2 => exact .pi h1 h2
  | proj _ hd ih => exact .proj ih hd
  | letRel hr hz _ _ ihv ihb => exact .letRel hr hz ihv ihb
  | letIrr hr hz hc hd _ ihb => exact .letIrr hr hz hc hd ihb
  | letDead hz _ _ ihb => exact .letDead hz ihb (fun h => nomatch h)
  | letDeadRun hz _ _ _ ihb => exact .letDead hz ihb (fun h => nomatch h)
  | letClo hsub _ hirr _ _ ihv ihlam => exact .letClo hsub ihv hirr ihlam (fun h => nomatch h)
  | letWit hz hext _ hirr _ ihv ihb => exact .letWit hz hext ihv hirr ihb
  | appDen _ _ hi hs ihf iha => exact .appDen ihf iha hi hs
  | lamDen _ hden ihb => exact .lamDen ihb hden
  | piDen h => exact .piDen h
  | letIrrDen hr hz hd _ ihb => exact .letIrrDen hr hz hd ihb
  | letCloDen hsub _ _ _ ihv ihlam => exact .letCloDen hsub ihv ihlam (fun h => nomatch h)
  | letWitDen hz hext _ hirr _ ihv ihb => exact .letWitDen hz hext ihv hirr ihb

/-- A special head's denotation (the spike's, with recursor heads since G3; no quotient head in
the first fragment): the key's set at the assignment, its stored type the telescope a partial
application's arguments fit. The head and the value relation take the program SrcEval runs
(`p`): a special head means what the program's table says (`.cases c` names its constant; a word
head `.word w op` names none, so its case, stage W, reads the table). -/
inductive HeadAt (M : Model V env) (p : Program) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (S : CId → Prop) (Ok : CId → Levels → Prop) :
    IxCC.Src.Head → Levels → (LevelParam → Nat) → KKey → KExpr → Prop
  | ctor {c : CId} {ls : Levels} {φ : LevelParam → Nat} {ci : ConstantInfo .anon} :
      S c → LvAt φ (lpsOf c) ls → env.find? (κ c) = some ci → Ok c ls →
      HeadAt M p κ lpsOf S Ok (.ctor c) ls φ (κ c) ci.toConstantVal.type
  | cases {c : CId} {ls : Levels} {φ : LevelParam → Nat} {ci : ConstantInfo .anon} :
      S c → LvAt φ (lpsOf c) ls → env.find? (κ c) = some ci → Ok c ls →
      HeadAt M p κ lpsOf S Ok (.cases c) ls φ (κ c) ci.toConstantVal.type
  | recr {r : CId} {ls : Levels} {φ : LevelParam → Nat} {ci : ConstantInfo .anon} :
      S r → LvAt φ (lpsOf r) ls → env.find? (κ r) = some ci → Ok r ls →
      HeadAt M p κ lpsOf S Ok (.recr r) ls φ (κ r) ci.toConstantVal.type
  | prim {op : IxCC.Src.PrimOp} {ls : Levels} {φ : LevelParam → Nat} {ci : ConstantInfo .anon} :
      env.find? (primKey op) = some ci → ci.toConstantVal.levelParams = [] →
      op.arity ≤ kPis ci.toConstantVal.type →
      HeadAt M p κ lpsOf S Ok (.prim op) ls φ (primKey op) ci.toConstantVal.type
  /-- a word head (stage W1): it names no constant, so the table says which constant `c` it is the
  head of; its key is `κ c` -/
  | word {c : CId} {w : IxCC.Src.Width} {op : IxCC.Src.WordOp} {thm : CId} {ls : Levels}
      {φ : LevelParam → Nat} {ci : ConstantInfo .anon} :
      S c → p.table.resolveOf c = some (.word w op thm) → env.find? (κ c) = some ci →
      ci.toConstantVal.levelParams = [] → op.srcArity w ≤ kPis ci.toConstantVal.type →
      HeadAt M p κ lpsOf S Ok (.word w op) ls φ (κ c) ci.toConstantVal.type
  /-- an `Array` primitive head (F6a): 1-level-polymorphic constant (level-monomorphic for the
  representation primitives) resolved via `Resolve.array`. -/
  | array {c : CId} {op : IxCC.Src.ArrayOp} {thm : CId} {ls : Levels}
      {φ : LevelParam → Nat} {ci : ConstantInfo .anon} :
      S c → LvAt φ (lpsOf c) ls → p.table.resolveOf c = some (.array op thm) →
      env.find? (κ c) = some ci → ci.toConstantVal.levelParams = lpsOf c →
      ci.toConstantVal.levelParams.length = (if op.isNatRep then 0 else 1) →
      op.srcArity ≤ kPis ci.toConstantVal.type →
      Ok c ls →
      HeadAt M p κ lpsOf S Ok (.array op) ls φ (κ c) ci.toConstantVal.type
  /-- a 64-bit hardware limb primitive head (F6l): level-monomorphic constant resolved via
  `Resolve.limb`. -/
  | limb {c : CId} {op : IxCC.Src.LimbOp} {thm : CId} {ls : Levels}
      {φ : LevelParam → Nat} {ci : ConstantInfo .anon} :
      S c → p.table.resolveOf c = some (.limb op thm) → env.find? (κ c) = some ci →
      ci.toConstantVal.levelParams = [] → op.srcArity ≤ kPis ci.toConstantVal.type →
      HeadAt M p κ lpsOf S Ok (.limb op) ls φ (κ c) ci.toConstantVal.type


mutual

/-- **The value relation**, by provenance (the spike's; since step C a closure's and an `irr`
value's environment is related through a substitution `σ`). -/
inductive RelVS (strict : Bool) (M : Model V env) (p : Program) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (S : CId → Prop) (Ok : CId → Levels → Prop) : Value → V → Prop
  | lit {n : Nat} {X : V} {φ : LevelParam → Nat} {ρ : BVarIdx → V} :
      Denotes M.cval env φ ρ (litE n) X → RelVS strict M p κ lpsOf S Ok (.lit n) X
  /-- a string literal: its constructor form (E9), where it has one, is related to the same element -/
  | str {s : String} {X : V} {φ : LevelParam → Nat} {ρ : BVarIdx → V} :
      Denotes M.cval env φ ρ (.lit (.strVal s)) X →
      (∀ e, p.strExpand? s = some e → RelVS strict M p κ lpsOf S Ok e X) →
      RelVS strict M p κ lpsOf S Ok (.str s) X
  | con {c : CId} {ls : Levels} {ps : List Slot} {fs : List Value} {φ : LevelParam → Nat}
      {cvC : ConstantVal .anon} {np nf : Nat} {Ps Fs : List V} {ρ σ : BVarIdx → V} {R : KExpr} :
      S c → LvAt φ (lpsOf c) ls → env.find? (κ c) = some (.ctorInfo cvC np nf) →
      Ps.length = np → Fs.length = nf →
      RelSlotsS strict M p κ lpsOf S Ok ps Ps → RelVsS strict M p κ lpsOf S Ok fs Fs →
      Fits M.cval env φ ρ cvC.type (Ps ++ Fs) σ R →
      (lpsOf c = [] ∨ Ok c ls) →
      RelVS strict M p κ lpsOf S Ok (.con c ls ps fs) ((Ps ++ Fs).foldl app (M.cval (κ c) φ))
  | clo {b : IxCC.Src.Binder} {dom body : Term} {ρ : IxCC.Src.Env} {ls : Levels}
      {φ : LevelParam → Nat} {lps : List Nat} {Γ : List KExpr} {σ : Sig} {ρk : BVarIdx → V}
      {A B : KExpr} {m : BinderMeta} {X : V} :
      LvAt φ lps ls →
      (∀ (XA x : V), Denotes M.cval env φ ρk A XA → x ∈ˢ XA → RelEnvS strict M p κ lpsOf S Ok φ ρ σ ρk) →
      CtxSat M φ Γ ρk →
      RunsS strict M κ Ok lps ls φ σ Γ (.lam b dom body) (.lam A B m) → TermIn p S (.lam b dom body) →
      Denotes M.cval env φ ρk (.lam A B m) X → RelVS strict M p κ lpsOf S Ok (.clo b dom body ρ ls) X
  | pap {h : IxCC.Src.Head} {ls : Levels} {args : List Slot} {φ : LevelParam → Nat} {k : KKey}
      {T : KExpr} {As : List V} {ρ σ : BVarIdx → V} {R : KExpr} :
      HeadAt M p κ lpsOf S Ok h ls φ k T → RelSlotsS strict M p κ lpsOf S Ok args As →
      Fits M.cval env φ ρ T As σ R →
      RelVS strict M p κ lpsOf S Ok (.pap h ls args) (As.foldl app (M.cval k φ))
  | irr {t : Term} {ρ : IxCC.Src.Env} {ls : Levels} {φ : LevelParam → Nat} {lps : List Nat}
      {σ : Sig} {ρk : BVarIdx → V} {e : KExpr} {X : V} :
      LvAt φ lps ls → RelEnvS strict M p κ lpsOf S Ok φ ρ σ ρk → TermCorrS κ lps σ t e →
      Denotes M.cval env φ ρk e X → RelVS strict M p κ lpsOf S Ok (.irr (some t) ρ ls) X
  | irrDen {t : Term} {ρ : IxCC.Src.Env} {ls : Levels} {φ : LevelParam → Nat}
      {ρk : BVarIdx → V} {e : KExpr} {X : V} :
      Denotes M.cval env φ ρk e X → RelVS strict M p κ lpsOf S Ok (.irr (some t) ρ ls) X
  | irrNone {ρ : IxCC.Src.Env} {ls : Levels} : RelVS strict M p κ lpsOf S Ok (.irr none ρ ls) (pt : V)

inductive RelSlotS (strict : Bool) (M : Model V env) (p : Program) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (S : CId → Prop) (Ok : CId → Levels → Prop) : Slot → V → Prop
  | val {v : Value} {X : V} : RelVS strict M p κ lpsOf S Ok v X → RelSlotS strict M p κ lpsOf S Ok (.val v) X
  | name {t : Term} {ρ : IxCC.Src.Env} {ls : Levels} {φ : LevelParam → Nat} {lps : List Nat}
      {Γ : List KExpr} {σ : Sig} {ρk : BVarIdx → V} {e : KExpr} {X : V} :
      LvAt φ lps ls → RelEnvS strict M p κ lpsOf S Ok φ ρ σ ρk → CtxSat M φ Γ ρk →
      RunsS strict M κ Ok lps ls φ σ Γ t e → TermIn p S t → Denotes M.cval env φ ρk e X →
      RelSlotS strict M p κ lpsOf S Ok (.name t ρ ls) X

/-- **The environment relation under a substitution**: a slot whose variable stands for a kernel
term is related to that term's denotation at `φ` in `ρk`; a slot whose variable stands for nothing
(a dead `let`'s) is related to nothing. With `σ = idσ n` it is slot `i` related to `ρk i`. -/
inductive RelEnvS (strict : Bool) (M : Model V env) (p : Program) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (S : CId → Prop) (Ok : CId → Levels → Prop) : (LevelParam → Nat) → IxCC.Src.Env → Sig → (BVarIdx → V) → Prop
  | nil {φ : LevelParam → Nat} {ρk : BVarIdx → V} : RelEnvS strict M p κ lpsOf S Ok φ [] [] ρk
  | some {φ : LevelParam → Nat} {s : Slot} {ss : IxCC.Src.Env} {e : KExpr} {σ : Sig}
      {ρk : BVarIdx → V} {X : V} :
      RelSlotS strict M p κ lpsOf S Ok s X → Denotes M.cval env φ ρk e X → RelEnvS strict M p κ lpsOf S Ok φ ss σ ρk →
      RelEnvS strict M p κ lpsOf S Ok φ (s :: ss) (some e :: σ) ρk
  | none {φ : LevelParam → Nat} {s : Slot} {ss : IxCC.Src.Env} {σ : Sig} {ρk : BVarIdx → V} :
      RelEnvS strict M p κ lpsOf S Ok φ ss σ ρk → RelEnvS strict M p κ lpsOf S Ok φ (s :: ss) (none :: σ) ρk

inductive RelSlotsS (strict : Bool) (M : Model V env) (p : Program) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (S : CId → Prop) (Ok : CId → Levels → Prop) : List Slot → List V → Prop
  | nil : RelSlotsS strict M p κ lpsOf S Ok [] []
  | cons {s : Slot} {ss : List Slot} {X : V} {Xs : List V} :
      RelSlotS strict M p κ lpsOf S Ok s X → RelSlotsS strict M p κ lpsOf S Ok ss Xs →
      RelSlotsS strict M p κ lpsOf S Ok (s :: ss) (X :: Xs)

inductive RelVsS (strict : Bool) (M : Model V env) (p : Program) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (S : CId → Prop) (Ok : CId → Levels → Prop) : List Value → List V → Prop
  | nil : RelVsS strict M p κ lpsOf S Ok [] []
  | cons {v : Value} {vs : List Value} {X : V} {Xs : List V} :
      RelVS strict M p κ lpsOf S Ok v X → RelVsS strict M p κ lpsOf S Ok vs Xs →
      RelVsS strict M p κ lpsOf S Ok (v :: vs) (X :: Xs)

end

/-- The value relation whose closures and by-name slots run lax (`Runs`). -/
abbrev RelV (M : Model V env) := RelVS false M
abbrev RelSlot (M : Model V env) := RelSlotS false M
abbrev RelEnv (M : Model V env) := RelEnvS false M
abbrev RelSlots (M : Model V env) := RelSlotsS false M
abbrev RelVs (M : Model V env) := RelVsS false M

/-- `RelVS.con` at `strict = false`. -/
abbrev RelV.con := @RelVS.con V _ env false

section Lax

variable {md : Bool} {M : Model V env} {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
  {S : CId → Prop} {Ok : CId → Levels → Prop}

mutual

/-- **Strict to lax** for the value relation: every closure and by-name slot inside runs lax. -/
theorem RelVS.lax {v : Value} {X : V} :
    RelVS md M p κ lpsOf S Ok v X → RelV M p κ lpsOf S Ok v X
  | .lit h => .lit h
  | .str h he => .str h (fun e hs => (he e hs).lax)
  | .con h1 h2 h3 h4 h5 hps hfs hf ho => .con h1 h2 h3 h4 h5 hps.lax hfs.lax hf ho
  | .clo hl he hc hr hcs hd => .clo hl (fun XA x hA hx => (he XA x hA hx).lax) hc hr.lax hcs hd
  | .pap hh hs hf => .pap hh hs.lax hf
  | .irr hl he hc hd => .irr hl he.lax hc hd
  | .irrDen hd => .irrDen hd
  | .irrNone => .irrNone

theorem RelSlotS.lax {s : Slot} {X : V} :
    RelSlotS md M p κ lpsOf S Ok s X → RelSlot M p κ lpsOf S Ok s X
  | .val h => .val h.lax
  | .name hl he hc hr hcs hd => .name hl he.lax hc hr.lax hcs hd

theorem RelEnvS.lax {φ : LevelParam → Nat} {ρ : IxCC.Src.Env} {σ : Sig} {ρk : BVarIdx → V} :
    RelEnvS md M p κ lpsOf S Ok φ ρ σ ρk → RelEnv M p κ lpsOf S Ok φ ρ σ ρk
  | .nil => .nil
  | .some hs hd he => .some hs.lax hd he.lax
  | .none he => .none he.lax

theorem RelSlotsS.lax {ss : List Slot} {Xs : List V} :
    RelSlotsS md M p κ lpsOf S Ok ss Xs → RelSlots M p κ lpsOf S Ok ss Xs
  | .nil => .nil
  | .cons h hs => .cons h.lax hs.lax

theorem RelVsS.lax {vs : List Value} {Xs : List V} :
    RelVsS md M p κ lpsOf S Ok vs Xs → RelVs M p κ lpsOf S Ok vs Xs
  | .nil => .nil
  | .cons h hs => .cons h.lax hs.lax

end

end Lax

/-- **E9's meaning at a literal**, at strictness `strict`: its constructor form, where it has
one, is related to what the literal denotes. -/
def StrFactS (strict : Bool) (M : Model V env) (p : Program) (κ : CId → KKey)
    (lpsOf : CId → List Nat) (S : CId → Prop) (Ok : CId → Levels → Prop) (s : String) : Prop :=
  ∀ φ ρ X, Denotes M.cval env φ ρ (.lit (.strVal s)) X → ∀ e, p.strExpand? s = some e →
    RelVS strict M p κ lpsOf S Ok e X

/-- `StrFactS` at `strict = false`. -/
abbrev StrFact (M : Model V env) := StrFactS false M

/-- A related value's constructor form (E9), as projections and recursors read it, is related to the
same element, at either strictness. -/
theorem relV_ctorForm {md : Bool} {M : Model V env} {p : Program} {κ : CId → KKey}
    {lpsOf : CId → List Nat} {S : CId → Prop} {Ok : CId → Levels → Prop} {v : Value} {X : V}
    (h : RelVS md M p κ lpsOf S Ok v X) : RelVS md M p κ lpsOf S Ok (p.ctorForm v) X := by
  cases v with
  | str s =>
    cases h with
    | str hd he =>
      simp only [Program.ctorForm]
      cases hs : p.strExpand? s with
      | none => exact .str hd he
      | some e => exact he e hs
  | _ => exact h

end Sem

end IxCC.Grounding
