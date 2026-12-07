import IxCC.Fir.Proof.Mono
import IxCC.Src.Proof.NatMap
import IxCCAiur.Schedule
import Std.Data.HashMap
import Std.Data.HashSet

/-! # Certified Fuel Erasure (`IxCCAiur.FuelErase`)

Zero-TCB certified FIR pass that eliminates termination-fuel parameters (`fuel : Nat`)
from recursive functions and forwarding wrappers so Formal Aiur's global trace
memoization deduplicates repeated sub-calls across distinct fuel levels (`whnf`,
`infer`, `defeq`, `annotate`, `Level.leqCore`, etc.).

## Architecture (Zero TCB)

1. **Certified syntactic checker & rewriter (`eraseProgram?`)**:
   Given any untrusted `FuelPlan` (mapping each fuel-erased `Fir.FunId` to its
   parameter index `slot : Nat` and `FuelMode.peel` / `FuelMode.pass`),
   `eraseProgram? P plan minFuel` verifies fail-closed that:
   * Every erased function has distinct parameter names and valid `slot < params.length`.
   * Its fuel parameter (and any decremented `proj pFuel natSucc 0` / `natSub pFuel 1`
     or variable copy) is **never** used as data — only scrutinized via `0` vs `n + 1`
     (`case` on `Nat.succ` or `natEq fuel 0`) in `.peel` mode and forwarded to fuel
     slots of functions in `plan`.
   * Every call into `plan` from a non-erased external caller supplies either a literal
     or `let`-bound constant `Nat ≥ minFuel` (in exact mode, `allowAnyExternal = false`).
   * The rewritten program strips the fuel parameter from every function in `plan`,
     drops the `0` branch, eliminates `proj`/`natSub` decrements, and strips the fuel
     argument at every call site into `plan`.

2. **Machine-checked backward & forward soundness theorems** (strictly total, zero `sorry`,
   standard axioms `[propext, Classical.choice, Quot.sound]` only):
   * `evalCall_fuelErase_erased`: backward soundness for any fuel-erased `f ∈ plan` and
     any clock `k ≤ minFuel` (with `allowAnyExternal = false`): if `P'` evaluates `f vs`
     to `.ok v` at clock `k`, then for **every** `F ≥ k`, the original program `P`
     evaluates `f (insertAt slot (.lit (.nat F)) vs)` to `.ok v` at clock `k`.
   * `evalCall_fuelErase_exact`: backward soundness for any non-erased entrypoint
     `f ∉ plan` and any clock `k ≤ minFuel` (with `allowAnyExternal = false`): if `P'`
     evaluates `f vs` to `.ok v`, then the **unmodified** original program `P` evaluates
     `f vs` to `.ok v` at clock `k` (for `minFuel = 2^39`, discharged unconditionally by
     Formal Aiur's `rows.length ≤ 2^39` bound with **zero** extra constraints).
   * `evalCall_fuelErase_exact_fwd` / `evalCall_fuelErase_erased_fwd`: conditional forward
     soundness for `k ≤ minFuel` (with `allowAnyExternal = false` and domain bound
     `∀ f fd, P.fun? f = some fd → f < P.size`): if `P` evaluates `f vs` to `.ok v` at
     clock `k ≤ minFuel`, then `P'` evaluates `f vs` to `.ok v` at clock `k`.
   * `evalCall_fuelErase_fwd_unbounded` / `evalCall_fuelErase_erased_fwd_unbounded`:
     unbounded forward soundness for **arbitrary** clocks `k : Nat` (no `k ≤ minFuel`
     bound) when certified by `eraseProgramTrapOnly? P plan minFuel = some P'` (i.e.
     `allZeroArmsTrap P plan = true`, every dropped `0`-fuel arm of every `.peel`
     function is absent or syntactically `.trap`) together with the domain bound.
   * `evalCall_fuelErase_rebound` / `evalCall_fuelErase_erased_rebound`: existential-fuel
     backward soundness for `allowAnyExternal = true`: `eraseProgram? P plan minFuel true = some P'`
     and `Fir.evalCall P' k f vs = .ok v` imply
     `∀ F ≥ k, Fir.evalCall (rebindExternalFuel P plan F) k f vs = .ok v`.
     (Note: `allowAnyExternal = true` does **not** certify unmodified `P`; production
     pipelines always use `allowAnyExternal = false`.)

3. **Untrusted auto-detection + `@[circuit_fuel]` / `@[circuit_nofuel]` planner
   (`planFuelErase`, `runFuelErase`)**:
   Discovers recursive SCCs whose `0` arm is a failure/empty leaf, closes over
   fuel-forwarding wrappers, honors `@[circuit_fuel]` / `@[circuit_nofuel]` schedule
   directives, and prunes to a fixed point validated fail-closed by `eraseProgram?`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.FuelErase

open IxCC.Fir
open IxCC.Sem (Result later)

/-! ## 1. Fuel Plan Types & List Primitives -/

/-- Whether a fuel-erased function scrutinizes its fuel parameter (`0` vs `n + 1`)
or merely forwards it verbatim to other fuel-erased functions. -/
inductive FuelMode where
  | peel
  | pass
  deriving DecidableEq, Repr, Inhabited

/-- Per-function fuel-erasure directive. -/
structure FuelSpec where
  slot : Nat
  mode : FuelMode
  deriving DecidableEq, Repr, Inhabited

/-- Map from `Fir.FunId` to its fuel-erasure specification. -/
abbrev FuelPlan := Src.NatMap FuelSpec

/-- Remove the element at 0-based index `i` from a list. -/
def removeAt {α : Type} : Nat → List α → List α
  | _, [] => []
  | 0, _ :: xs => xs
  | i + 1, x :: xs => x :: removeAt i xs

/-- Insert element `a` at 0-based index `i` in a list. -/
def insertAt {α : Type} : Nat → α → List α → List α
  | 0, a, xs => a :: xs
  | _ + 1, a, [] => [a]
  | i + 1, a, x :: xs => x :: insertAt i a xs

theorem removeAt_length {α : Type} : ∀ {i : Nat} {xs : List α},
    i < xs.length → (removeAt i xs).length + 1 = xs.length
  | _, [], h => by simp at h
  | 0, _ :: _, _ => by simp [removeAt]
  | i + 1, _ :: xs, h => by
    simp only [removeAt, List.length_cons]
    have ih := removeAt_length (i := i) (xs := xs) (by simp at h; omega)
    omega

theorem insertAt_length {α : Type} : ∀ {i : Nat} {a : α} {xs : List α},
    i ≤ xs.length → (insertAt i a xs).length = xs.length + 1
  | 0, _, _, _ => by simp [insertAt]
  | i + 1, _, [], h => by simp at h
  | i + 1, a, _ :: xs, h => by
    simp only [insertAt, List.length_cons]
    have ih := insertAt_length (i := i) (a := a) (xs := xs) (by simp at h; omega)
    omega

theorem insertAt_length_eq {α : Type} : ∀ {i : Nat} {a : α} {xs : List α},
    (insertAt i a xs).length = xs.length + 1
  | 0, _, _ => by simp [insertAt]
  | _ + 1, _, [] => by simp [insertAt]
  | i + 1, a, _ :: xs => by
    simp only [insertAt, List.length_cons]
    have ih := insertAt_length_eq (i := i) (a := a) (xs := xs)
    omega

theorem removeAt_map {α β : Type} (f : α → β) : ∀ (i : Nat) (xs : List α),
    removeAt i (xs.map f) = (removeAt i xs).map f
  | i, [] => by cases i <;> rfl
  | 0, _ :: _ => rfl
  | i + 1, _ :: xs => by simp [removeAt, removeAt_map f i xs]

theorem evalArgs_removeAt_insertAt {ρ : Env} :
    ∀ {i : Nat} {as : List Arg} {aFuel : Arg} {vFuel : Val} {vs' : List Val},
      i < as.length →
      as[i]? = some aFuel →
      aFuel.eval ρ = some vFuel →
      evalArgs ρ (removeAt i as) = some vs' →
      evalArgs ρ as = some (insertAt i vFuel vs')
  | _, [], _, _, _, hlt, _, _, _ => by simp at hlt
  | 0, a :: as, aFuel, vFuel, vs', _, hget, ha, hrest => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    simp only [removeAt] at hrest
    simp only [insertAt, evalArgs_cons, ha, hrest, Option.bind_some, Option.map_some]
  | i + 1, a :: as, aFuel, vFuel, vs', hlt, hget, ha, hrest => by
    simp only [List.getElem?_cons_succ] at hget
    simp only [removeAt, evalArgs_cons] at hrest
    cases ha0 : a.eval ρ with
    | none => simp [ha0] at hrest
    | some v0 =>
      simp only [ha0, Option.bind_some] at hrest
      cases hws : evalArgs ρ (removeAt i as) with
      | none => simp [hws] at hrest
      | some ws =>
        simp only [hws, Option.map_some, Option.some.injEq] at hrest
        subst hrest
        have ih := evalArgs_removeAt_insertAt (i := i) (as := as) (by simp at hlt; omega) hget ha hws
        simp only [insertAt, evalArgs_cons, ha0, ih, Option.bind_some, Option.map_some]

theorem evalArgs_split_at {ρ : Env} :
    ∀ {i : Nat} {as : List Arg} {aFuel : Arg} {vFuel : Val} {vs : List Val},
      as[i]? = some aFuel →
      aFuel.eval ρ = some vFuel →
      evalArgs ρ as = some vs →
      evalArgs ρ (removeAt i as) = some (removeAt i vs) ∧
      vs = insertAt i vFuel (removeAt i vs)
  | _, [], _, _, _, hget, _, _ => by simp at hget
  | 0, a :: as, aFuel, vFuel, vs, hget, ha, hvs => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    simp only [evalArgs_cons, ha, Option.bind_some] at hvs
    cases hws : evalArgs ρ as with
    | none => simp [hws] at hvs
    | some ws =>
      simp only [hws, Option.map_some, Option.some.injEq] at hvs
      subst hvs
      exact ⟨by simpa [removeAt] using hws, rfl⟩
  | i + 1, a :: as, aFuel, vFuel, vs, hget, ha, hvs => by
    simp only [List.getElem?_cons_succ] at hget
    simp only [evalArgs_cons] at hvs
    cases ha0 : a.eval ρ with
    | none => simp [ha0] at hvs
    | some v0 =>
      simp only [ha0, Option.bind_some] at hvs
      cases hws : evalArgs ρ as with
      | none => simp [hws] at hvs
      | some ws =>
        simp only [hws, Option.map_some, Option.some.injEq] at hvs
        subst hvs
        obtain ⟨hrem, hins⟩ := evalArgs_split_at (i := i) hget ha hws
        refine ⟨?_, ?_⟩
        · simp only [removeAt, evalArgs_cons, ha0, hrem, Option.bind_some, Option.map_some]
        · simp only [removeAt, insertAt, List.cons.injEq, true_and]
          exact hins

/-- Select the branch `evalAlts` takes for constructor key `key`. -/
def selectAlt (key : Key.CtorKey) : List Alt → Option Code → Option Code
  | [], d => d
  | .mk k b :: rest, d => if k == key then some b else selectAlt key rest d

theorem selectAlt_size_le {key : Key.CtorKey} :
    ∀ {alts : List Alt} {d : Option Code} {b : Code},
      selectAlt key alts d = some b →
      b.size ≤ Code.altsSize alts + Code.optSize d
  | [], none, _, h => by cases h
  | [], some c, b, h => by
    simp only [selectAlt, Option.some.injEq] at h
    subst h
    simp [Code.altsSize, Code.optSize]
  | .mk k body :: rest, d, b, h => by
    simp only [selectAlt] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      simp only [Code.altsSize]
      omega
    · have ih := selectAlt_size_le h
      simp only [Code.altsSize]
      omega

theorem evalAlts_of_selectAlt {P : Program} {k : Nat} {ρ : Env} {J : List JEntry}
    {key : Key.CtorKey} :
    ∀ {alts : List Alt} {d : Option Code} {b : Code},
      selectAlt key alts d = some b →
      evalAlts P k ρ J key alts d = eval P k ρ J b
  | [], none, _, h => by cases h
  | [], some c, b, h => by
    simp only [selectAlt, Option.some.injEq] at h
    subst h
    exact evalAlts_nil P k ρ J key (some c)
  | .mk k' body :: rest, d, b, h => by
    rw [evalAlts_cons]
    simp only [selectAlt] at h
    by_cases heq : k' = key
    · simp only [heq, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h ⊢
      subst h; rfl
    · have hbeq : (k' == key) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
      simp only [heq, ↓reduceIte]
      exact evalAlts_of_selectAlt h

theorem evalAlts_of_selectAlt_none {P : Program} {k : Nat} {ρ : Env} {J : List JEntry}
    {key : Key.CtorKey} :
    ∀ {alts : List Alt} {d : Option Code},
      selectAlt key alts d = none →
      evalAlts P k ρ J key alts d = .stuck
  | [], none, _ => evalAlts_nil P k ρ J key none
  | [], some _, h => by cases h
  | .mk k' body :: rest, d, h => by
    rw [evalAlts_cons]
    simp only [selectAlt] at h
    by_cases heq : k' = key
    · simp [heq] at h
    · have hbeq : (k' == key) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
      simp only [heq, ↓reduceIte]
      exact evalAlts_of_selectAlt_none h

/-! ## 2. Variable-List Helpers & Syntactic Predicates -/

def eraseVar (x : Var) (vs : List Var) : List Var :=
  vs.filter (· != x)

def eraseVars (xs : List Var) (vs : List Var) : List Var :=
  vs.filter fun v => !xs.contains v

def eraseAssoc (x : Var) (cs : List (Var × Nat)) : List (Var × Nat) :=
  cs.filter (·.1 != x)

def eraseAssocs (xs : List Var) (cs : List (Var × Nat)) : List (Var × Nat) :=
  cs.filter fun p => !xs.contains p.1

def lookupAssoc (x : Var) : List (Var × Nat) → Option Nat
  | [] => none
  | (k, v) :: rest => if k == x then some v else lookupAssoc x rest

theorem mem_eraseVar {x y : Var} {vs : List Var} :
    y ∈ eraseVar x vs ↔ y ∈ vs ∧ y ≠ x := by
  simp [eraseVar, bne_iff_ne]

theorem mem_eraseVars {xs : List Var} {y : Var} {vs : List Var} :
    y ∈ eraseVars xs vs ↔ y ∈ vs ∧ y ∉ xs := by
  simp [eraseVars]

theorem lookupAssoc_eraseAssoc_ne {x y : Var} {cs : List (Var × Nat)} (hne : y ≠ x) :
    lookupAssoc y (eraseAssoc x cs) = lookupAssoc y cs := by
  induction cs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [eraseAssoc, List.filter_cons]
    by_cases hkx : k = x
    · subst hkx
      have hky : (k == y) = false := beq_false_of_ne hne.symm
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, lookupAssoc, hky]
      exact ih
    · have hneB : (k != x) = true := bne_iff_ne.mpr hkx
      simp only [hneB, ↓reduceIte, lookupAssoc]
      split
      · rfl
      · exact ih

theorem lookupAssoc_eraseAssoc_self {x : Var} {cs : List (Var × Nat)} :
    lookupAssoc x (eraseAssoc x cs) = none := by
  induction cs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [eraseAssoc, List.filter_cons]
    by_cases hkx : k = x
    · subst hkx
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact ih
    · have hneB : (k != x) = true := bne_iff_ne.mpr hkx
      have hbeqF : (k == x) = false := beq_false_of_ne hkx
      simp only [hneB, ↓reduceIte, lookupAssoc, hbeqF, Bool.false_eq_true]
      exact ih

theorem lookupAssoc_eraseAssocs_not_mem {xs : List Var} {y : Var} {cs : List (Var × Nat)}
    (hnot : y ∉ xs) :
    lookupAssoc y (eraseAssocs xs cs) = lookupAssoc y cs := by
  induction cs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [eraseAssocs, List.filter_cons]
    by_cases hkx : k ∈ xs
    · have hmem : xs.contains k = true := List.contains_iff_mem.mpr hkx
      have hky : (k == y) = false := beq_false_of_ne (fun h => hnot (h ▸ hkx))
      simp only [hmem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, lookupAssoc, hky]
      exact ih
    · have hmem : xs.contains k = false :=
        Bool.eq_false_iff.mpr (by simpa [List.contains_iff_mem] using hkx)
      simp only [hmem, Bool.not_false, ↓reduceIte, lookupAssoc]
      split
      · rfl
      · exact ih

/-- True iff argument `a` does not mention any variable in `fuelVars`. -/
def argFreeOf (fuelVars : List Var) : Arg → Bool
  | .var x => !fuelVars.contains x
  | .lit _ | .erased => true

/-- True iff non-call RHS `r` does not mention any variable in `fuelVars`. -/
def rhsFreeOf (fuelVars : List Var) : Rhs → Bool
  | .arg a => argFreeOf fuelVars a
  | .ctor _ as | .prim _ as | .call _ as => as.all (argFreeOf fuelVars)
  | .proj x _ _ => !fuelVars.contains x

/-- Extract variable `x` from a zero-equality comparison `[.var x, .lit (.nat 0)]`
or `[.lit (.nat 0), .var x]`. -/
def natEqZeroVar? : List Arg → Option Var
  | [.var x, .lit (.nat 0)] => some x
  | [.lit (.nat 0), .var x] => some x
  | _ => none

/-- True iff `aFuel` is a valid fuel argument at a call into `plan`:
either a tracked `fuelVars` variable (`≥ k`), a literal `Nat ≥ minFuel`,
a tracked `constNats` variable (`≥ minFuel`), or (only when `allowAnyExternal = true`)
any non-fuel argument (for `rebindExternalFuel` existential soundness). -/
def isValidFuelArg (fuelVars : List Var) (constNats : List (Var × Nat))
    (minFuel : Nat) (allowAnyExternal : Bool) : Arg → Bool
  | .var x =>
    fuelVars.contains x ||
    (match lookupAssoc x constNats with
      | some c => decide (minFuel ≤ c)
      | none => false) ||
    allowAnyExternal
  | .lit (.nat c) => decide (minFuel ≤ c) || allowAnyExternal
  | _ => allowAnyExternal

/-- Look up the zero-arity `Bool.false` `CtorInfo` in `P`, if pinned. -/
def boolFalseCtor? (P : Program) : Option CtorInfo := do
  let kFalse ← P.known.boolFalse
  let ci ← P.ctorInfo? kFalse
  if ci.arity == 0 then some ci else none

theorem ctorInfo?_key {P : Program} {k : Key.CtorKey} {info : CtorInfo}
    (hi : P.ctorInfo? k = some info) : info.key = k := by
  unfold Program.ctorInfo? CtorInfo.ofKey at hi
  cases hf : P.ctors.find? (·.key == k) with
  | none => simp [hf] at hi
  | some _ =>
    simp only [hf, Option.map_some, Option.some.injEq] at hi
    subst hi
    rfl

theorem boolFalseCtor?_spec {P : Program} {ci : CtorInfo} (h : boolFalseCtor? P = some ci) :
    P.known.boolFalse = some ci.key ∧ boolVal P false = some (.ctor ci []) ∧ ci.arity = 0 := by
  unfold boolFalseCtor? at h
  cases hk : P.known.boolFalse with
  | none => simp [hk, bind, Option.bind] at h
  | some k =>
    simp only [hk, bind, Option.bind] at h
    cases hi : P.ctorInfo? k with
    | none => simp [hi] at h
    | some info =>
      simp only [hi] at h
      split at h
      · rename_i har
        simp only [Option.some.injEq] at h
        subst h
        have hkey : info.key = k := ctorInfo?_key hi
        refine ⟨congrArg some hkey.symm, ?_, beq_iff_eq.mp har⟩
        simp [boolVal, hk, hi]
      · cases h

/-- True iff `(.prim op as)` is a tracked fuel-decrement `natSub x 1` or `natPred x` on `x ∈ succVars`. -/
def isDropFuelSub (succVars : List Var) : Lam.Prim → List Arg → Bool
  | .natSub, [.var x, .lit (.nat 1)] => succVars.contains x
  | .natPred, [.var x] => succVars.contains x
  | _, _ => false

/-- Extract a constant `Nat` value from a zero-argument constant function in `P`
(e.g. `claimKernelFuel := 1099511627776` if not inlined by ANF). -/
def constNatFunVal? (P : Program) (g : FunId) : Option Nat :=
  match P.fun? g with
  | some fd =>
    if fd.params.isEmpty then
      match fd.body with
      | .ret (.lit (.nat c)) => some c
      | .bind y (.arg (.lit (.nat c))) (.ret (.var y')) => if y == y' then some c else none
      | _ => none
    else none
  | none => none

theorem evalCall_constNatFunVal {P : Program} {g : FunId} {c k : Nat} {val : Val}
    (hconst : constNatFunVal? P g = some c)
    (heval : evalCall P k g [] = .ok val) :
    val = .lit (.nat c) := by
  cases k with
  | zero =>
    simp only [evalCall] at heval
    cases hPg : P.fun? g with
    | none => simp [hPg] at heval
    | some fd =>
      simp only [hPg] at heval
      split at heval <;> cases heval
  | succ k' =>
    unfold constNatFunVal? at hconst
    cases hPg : P.fun? g with
    | none => simp [hPg] at hconst
    | some fd =>
      simp only [hPg] at hconst
      cases hps : fd.params with
      | cons _ _ => simp [hps] at hconst
      | nil =>
        simp only [hps, List.isEmpty_nil, ↓reduceIte] at hconst
        simp only [evalCall, hPg, hps, List.length_nil, ↓reduceIte, List.map_nil, bindAll] at heval
        cases hbody : fd.body with
        | ret a =>
          rw [hbody] at hconst heval
          cases a with
          | lit l =>
            cases l with
            | nat n =>
              simp only [Option.some.injEq] at hconst
              subst hconst
              simp only [eval, Arg.eval, Result.ofOption, Result.ok.injEq] at heval
              exact heval.symm
            | str _ => cases hconst
          | var _ | erased => cases hconst
        | bind y r rest =>
          rw [hbody] at hconst heval
          cases r with
          | arg a =>
            cases a with
            | lit l =>
              cases l with
              | nat n =>
                cases rest with
                | ret a' =>
                  cases a' with
                  | var y' =>
                    dsimp only at hconst
                    split at hconst
                    · rename_i heq
                      simp only [beq_iff_eq] at heq
                      subst heq
                      simp only [Option.some.injEq] at hconst
                      subst hconst
                      simp only [eval, evalRhs, Arg.eval, Result.ofOption,
                        Src.NatMap.get?_insert_self, Result.ok.injEq] at heval
                      exact heval.symm
                    · cases hconst
                  | lit _ | erased => cases hconst
                | _ => cases hconst
              | str _ => cases hconst
            | var _ | erased => cases hconst
          | _ => cases hconst
        | _ => rw [hbody] at hconst; cases hconst

/-- True iff `as` checks `x == 0` (or `0 == x`) for a tracked `x ∈ succVars`. -/
def isSuccEqZero (succVars : List Var) (as : List Arg) : Bool :=
  match natEqZeroVar? as with
  | some x => succVars.contains x
  | none => false

/-! ## 3. Certified Fuel-Erasure Checker & Rewriter -/

mutual

/-- Certified single-pass syntactic checker and rewriter for `Fir.Code`.
Returns `some c'` iff `c` satisfies every fuel-erasure safety condition under
`(fuelVars, succVars, constNats)` and rewrites cleanly to `c'`. -/
def eraseCode? (P : Program) (plan : FuelPlan) (minFuel : Nat) (allowAnyExternal : Bool)
    (fuelVars succVars : List Var) (constNats : List (Var × Nat)) : Code → Option Code
  | .bind y r rest =>
    match r with
    | .call g as =>
      match plan.get? g with
      | some spec =>
        match as[spec.slot]? with
        | none => none
        | some aFuel =>
          let as' := removeAt spec.slot as
          if isValidFuelArg fuelVars constNats minFuel allowAnyExternal aFuel &&
              as'.all (argFreeOf fuelVars) then
            (eraseCode? P plan minFuel allowAnyExternal
              (eraseVar y fuelVars) (eraseVar y succVars) (eraseAssoc y constNats) rest).map
              (.bind y (.call g as'))
          else none
      | none =>
        if as.all (argFreeOf fuelVars) then
          let constNats' :=
            if as.isEmpty then
              match constNatFunVal? P g with
              | some c =>
                if minFuel ≤ c then (y, c) :: eraseAssoc y constNats else eraseAssoc y constNats
              | none => eraseAssoc y constNats
            else eraseAssoc y constNats
          (eraseCode? P plan minFuel allowAnyExternal
            (eraseVar y fuelVars) (eraseVar y succVars) constNats' rest).map
            (.bind y (.call g as))
        else none
    | .arg (.var z) =>
      if fuelVars.contains z then
        let succVars' := if succVars.contains z then y :: succVars else eraseVar y succVars
        eraseCode? P plan minFuel allowAnyExternal
          (y :: fuelVars) succVars' (eraseAssoc y constNats) rest
      else
        let constNats' := match lookupAssoc z constNats with
          | some c => (y, c) :: eraseAssoc y constNats
          | none => eraseAssoc y constNats
        (eraseCode? P plan minFuel allowAnyExternal
          (eraseVar y fuelVars) (eraseVar y succVars) constNats' rest).map
          (.bind y (.arg (.var z)))
    | .arg (.lit (.nat c)) =>
      let constNats' :=
        if minFuel ≤ c then (y, c) :: eraseAssoc y constNats
        else eraseAssoc y constNats
      (eraseCode? P plan minFuel allowAnyExternal
        (eraseVar y fuelVars) (eraseVar y succVars) constNats' rest).map
        (.bind y (.arg (.lit (.nat c))))
    | .arg (.lit (.str s)) =>
      (eraseCode? P plan minFuel allowAnyExternal
        (eraseVar y fuelVars) (eraseVar y succVars) (eraseAssoc y constNats) rest).map
        (.bind y (.arg (.lit (.str s))))
    | .arg .erased =>
      (eraseCode? P plan minFuel allowAnyExternal
        (eraseVar y fuelVars) (eraseVar y succVars) (eraseAssoc y constNats) rest).map
        (.bind y (.arg .erased))
    | .ctor ci as =>
      if as.all (argFreeOf fuelVars) then
        (eraseCode? P plan minFuel allowAnyExternal
          (eraseVar y fuelVars) (eraseVar y succVars) (eraseAssoc y constNats) rest).map
          (.bind y (.ctor ci as))
      else none
    | .proj x kC i =>
      if i == 0 && succVars.contains x && P.known.natSucc == some kC then
        eraseCode? P plan minFuel allowAnyExternal
          (y :: fuelVars) (eraseVar y succVars) (eraseAssoc y constNats) rest
      else if !fuelVars.contains x then
        (eraseCode? P plan minFuel allowAnyExternal
          (eraseVar y fuelVars) (eraseVar y succVars) (eraseAssoc y constNats) rest).map
          (.bind y (.proj x kC i))
      else none
    | .prim op as =>
      if isDropFuelSub succVars op as then
        eraseCode? P plan minFuel allowAnyExternal
          (y :: fuelVars) (eraseVar y succVars) (eraseAssoc y constNats) rest
      else
        match op with
        | .natBeq =>
          match rest with
          | .case b' alts d =>
            if y == b' && isSuccEqZero succVars as then
              match boolFalseCtor? P with
              | none => none
              | some ci =>
                match _hsel : selectAlt ci.key alts d with
                | none => none
                | some falseBody =>
                  (eraseCode? P plan minFuel allowAnyExternal
                    (eraseVar y fuelVars) (eraseVar y succVars) (eraseAssoc y constNats) falseBody).map
                    (.bind y (.ctor ci []))
            else if as.all (argFreeOf fuelVars) then
              (eraseCode? P plan minFuel allowAnyExternal
                (eraseVar y fuelVars) (eraseVar y succVars) (eraseAssoc y constNats) (.case b' alts d)).map
                (.bind y (.prim .natBeq as))
            else none
          | rest' =>
            if as.all (argFreeOf fuelVars) then
              (eraseCode? P plan minFuel allowAnyExternal
                (eraseVar y fuelVars) (eraseVar y succVars) (eraseAssoc y constNats) rest').map
                (.bind y (.prim .natBeq as))
            else none
        | op' =>
          if as.all (argFreeOf fuelVars) then
            (eraseCode? P plan minFuel allowAnyExternal
              (eraseVar y fuelVars) (eraseVar y succVars) (eraseAssoc y constNats) rest).map
              (.bind y (.prim op' as))
          else none
  | .jp j ps isRec b c' =>
    match eraseCode? P plan minFuel allowAnyExternal
            (eraseVars ps fuelVars) (eraseVars ps succVars) (eraseAssocs ps constNats) b,
          eraseCode? P plan minFuel allowAnyExternal fuelVars succVars constNats c' with
    | some b', some c'' => some (.jp j ps isRec b' c'')
    | _, _ => none
  | .jmp j as =>
    if as.all (argFreeOf fuelVars) then some (.jmp j as) else none
  | .case x alts d =>
    if succVars.contains x then
      match P.known.natSucc with
      | none => none
      | some kSucc =>
        match _hsel : selectAlt kSucc alts d with
        | none => none
        | some succBody =>
          eraseCode? P plan minFuel allowAnyExternal fuelVars succVars constNats succBody
    else if !fuelVars.contains x then
      match eraseAlts? P plan minFuel allowAnyExternal fuelVars succVars constNats alts,
            eraseOpt? P plan minFuel allowAnyExternal fuelVars succVars constNats d with
      | some alts', some d' => some (.case x alts' d')
      | _, _ => none
    else none
  | .ret a =>
    if argFreeOf fuelVars a then some (.ret a) else none
  | .tcall g as =>
    match plan.get? g with
    | some spec =>
      match as[spec.slot]? with
      | none => none
      | some aFuel =>
        let as' := removeAt spec.slot as
        if isValidFuelArg fuelVars constNats minFuel allowAnyExternal aFuel &&
            as'.all (argFreeOf fuelVars) then
          some (.tcall g as')
        else none
    | none =>
      if as.all (argFreeOf fuelVars) then some (.tcall g as) else none
  | .trap => some .trap
termination_by c => c.size
decreasing_by
  all_goals first
    | (simp only [Code.size]; omega)
    | (have := selectAlt_size_le _hsel; simp only [Code.size]; omega)

def eraseAlts? (P : Program) (plan : FuelPlan) (minFuel : Nat) (allowAnyExternal : Bool)
    (fuelVars succVars : List Var) (constNats : List (Var × Nat)) : List Alt → Option (List Alt)
  | [] => some []
  | .mk k b :: rest =>
    match eraseCode? P plan minFuel allowAnyExternal fuelVars succVars constNats b,
          eraseAlts? P plan minFuel allowAnyExternal fuelVars succVars constNats rest with
    | some b', some rest' => some (.mk k b' :: rest')
    | _, _ => none
termination_by alts => Code.altsSize alts + 1
decreasing_by
  all_goals simp_wf
  all_goals simp only [Code.altsSize]
  all_goals first | omega | (have := Code.size_pos b; omega)

def eraseOpt? (P : Program) (plan : FuelPlan) (minFuel : Nat) (allowAnyExternal : Bool)
    (fuelVars succVars : List Var) (constNats : List (Var × Nat)) :
    Option Code → Option (Option Code)
  | none => some none
  | some c =>
    (eraseCode? P plan minFuel allowAnyExternal fuelVars succVars constNats c).map some
termination_by d => Code.optSize d + 1
decreasing_by
  simp only [Code.optSize]
  omega

end

/-- Check whether `xs` has no duplicate variables (total executable check). -/
def varsNodup : List Var → Bool
  | [] => true
  | x :: xs => !xs.contains x && varsNodup xs

theorem varsNodup_iff : ∀ {xs : List Var}, varsNodup xs = true ↔ xs.Nodup
  | [] => by simp [varsNodup]
  | x :: xs => by
    simp only [varsNodup, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      List.contains_iff_mem, List.nodup_cons, varsNodup_iff]

/-- Certified per-function checker & rewriter. -/
def eraseFun? (P : Program) (plan : FuelPlan) (minFuel : Nat) (allowAnyExternal : Bool)
    (f : FunId) (fd : Fun) : Option Fun :=
  match plan.get? f with
  | none =>
    (eraseCode? P plan minFuel allowAnyExternal [] [] [] fd.body).map fun body' =>
      { fd with body := body' }
  | some spec =>
    if !varsNodup (fd.params.map (·.1)) then none
    else
      match fd.params[spec.slot]? with
      | none => none
      | some (pFuel, _) =>
        let succVars := match spec.mode with
          | .peel => [pFuel]
          | .pass => []
        (eraseCode? P plan minFuel allowAnyExternal [pFuel] succVars [] fd.body).map fun body' =>
          { fd with
            params := removeAt spec.slot fd.params
            contracts := removeAt spec.slot fd.contracts
            body := body' }

def eraseFunsAux (P : Program) (plan : FuelPlan) (minFuel : Nat) (allowAnyExternal : Bool) :
    List FunId → Src.NatMap Fun → Option (Src.NatMap Fun)
  | [], acc => some acc
  | f :: fs, acc =>
    match P.fun? f with
    | none => eraseFunsAux P plan minFuel allowAnyExternal fs acc
    | some fd =>
      match eraseFun? P plan minFuel allowAnyExternal f fd with
      | none => none
      | some fd' => eraseFunsAux P plan minFuel allowAnyExternal fs (acc.insert f fd')

/-- Certified whole-program fuel-erasure pass.
Returns `some P'` iff every function in `0 .. P.size - 1` passes all syntactic
fuel-safety checks and rewrites cleanly. -/
def eraseProgram? (P : Program) (plan : FuelPlan) (minFuel : Nat)
    (allowAnyExternal : Bool := false) : Option Program :=
  (eraseFunsAux P plan minFuel allowAnyExternal (List.range P.size) .leaf).map fun funs' =>
    { P with funs := funs' }

theorem eraseFunsAux_get? {P : Program} {plan : FuelPlan} {minFuel : Nat}
    {allowAnyExternal : Bool} :
    ∀ {fs : List FunId} {acc res : Src.NatMap Fun},
      (∀ f fd', acc.get? f = some fd' →
        ∃ fd, P.fun? f = some fd ∧ eraseFun? P plan minFuel allowAnyExternal f fd = some fd') →
      eraseFunsAux P plan minFuel allowAnyExternal fs acc = some res →
      ∀ f fd', res.get? f = some fd' →
        ∃ fd, P.fun? f = some fd ∧ eraseFun? P plan minFuel allowAnyExternal f fd = some fd'
  | [], acc, res, hacc, hrun => by
    simp only [eraseFunsAux, Option.some.injEq] at hrun
    subst hrun; exact hacc
  | g :: gs, acc, res, hacc, hrun => by
    simp only [eraseFunsAux] at hrun
    cases hPg : P.fun? g with
    | none =>
      simp only [hPg] at hrun
      exact eraseFunsAux_get? hacc hrun
    | some fd =>
      simp only [hPg] at hrun
      cases hEf : eraseFun? P plan minFuel allowAnyExternal g fd with
      | none => simp [hEf] at hrun
      | some fd' =>
        simp only [hEf] at hrun
        refine eraseFunsAux_get? ?_ hrun
        intro f fd'' hget
        rw [Src.NatMap.get?_insert] at hget
        by_cases hfg : f = g
        · subst hfg
          simp only [↓reduceIte, Option.some.injEq] at hget
          subst hget
          exact ⟨fd, hPg, hEf⟩
        · simp only [hfg, ↓reduceIte] at hget
          exact hacc f fd'' hget

theorem eraseProgram?_spec {P P' : Program} {plan : FuelPlan} {minFuel : Nat}
    {allowAnyExternal : Bool}
    (h : eraseProgram? P plan minFuel allowAnyExternal = some P') :
    P'.known = P.known ∧ P'.ctors = P.ctors ∧ P'.exports = P.exports ∧ P'.size = P.size ∧
    ∀ f fd', P'.fun? f = some fd' →
      ∃ fd, P.fun? f = some fd ∧ eraseFun? P plan minFuel allowAnyExternal f fd = some fd' := by
  unfold eraseProgram? at h
  cases haux : eraseFunsAux P plan minFuel allowAnyExternal (List.range P.size) .leaf with
  | none => simp [haux] at h
  | some funs' =>
    simp only [haux, Option.map_some, Option.some.injEq] at h
    subst h
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    exact eraseFunsAux_get? (fun _ _ hleaf => by cases hleaf) haux

theorem eraseFunsAux_get?_fwd {P : Program} {plan : FuelPlan} {minFuel : Nat}
    {allowAnyExternal : Bool} {f : FunId} {fd : Fun} (hPf : P.fun? f = some fd) :
    ∀ {fs : List FunId} {acc res : Src.NatMap Fun},
      (f ∈ fs ∨ ∃ fd', acc.get? f = some fd' ∧
        eraseFun? P plan minFuel allowAnyExternal f fd = some fd') →
      eraseFunsAux P plan minFuel allowAnyExternal fs acc = some res →
      ∃ fd', res.get? f = some fd' ∧
        eraseFun? P plan minFuel allowAnyExternal f fd = some fd'
  | [], acc, res, hinv, hrun => by
    simp only [eraseFunsAux, Option.some.injEq] at hrun
    subst hrun
    rcases hinv with hmem | hacc
    · cases hmem
    · exact hacc
  | g :: gs, acc, res, hinv, hrun => by
    simp only [eraseFunsAux] at hrun
    cases hPg : P.fun? g with
    | none =>
      simp only [hPg] at hrun
      refine eraseFunsAux_get?_fwd hPf ?_ hrun
      rcases hinv with hmem | hacc
      · rcases List.mem_cons.mp hmem with rfl | hgs
        · rw [hPf] at hPg; cases hPg
        · exact Or.inl hgs
      · exact Or.inr hacc
    | some fdg =>
      simp only [hPg] at hrun
      cases hEf : eraseFun? P plan minFuel allowAnyExternal g fdg with
      | none => simp [hEf] at hrun
      | some fdg' =>
        simp only [hEf] at hrun
        refine eraseFunsAux_get?_fwd hPf ?_ hrun
        by_cases hfg : f = g
        · subst hfg
          rw [hPf] at hPg
          simp only [Option.some.injEq] at hPg
          subst hPg
          exact Or.inr ⟨fdg', Src.NatMap.get?_insert_self _ _ _, hEf⟩
        · rcases hinv with hmem | hacc
          · rcases List.mem_cons.mp hmem with rfl | hgs
            · exact (hfg rfl).elim
            · exact Or.inl hgs
          · obtain ⟨fd', hget, hEfF⟩ := hacc
            exact Or.inr ⟨fd', by rw [Src.NatMap.get?_insert_ne _ _ hfg]; exact hget, hEfF⟩

theorem eraseProgram?_spec_fwd {P P' : Program} {plan : FuelPlan} {minFuel : Nat}
    {allowAnyExternal : Bool}
    (h : eraseProgram? P plan minFuel allowAnyExternal = some P')
    (hdom : ∀ f fd, P.fun? f = some fd → f < P.size)
    {f : FunId} {fd : Fun} (hPf : P.fun? f = some fd) :
    ∃ fd', P'.fun? f = some fd' ∧ eraseFun? P plan minFuel allowAnyExternal f fd = some fd' := by
  unfold eraseProgram? at h
  cases haux : eraseFunsAux P plan minFuel allowAnyExternal (List.range P.size) .leaf with
  | none => simp [haux] at h
  | some funs' =>
    simp only [haux, Option.map_some, Option.some.injEq] at h
    subst h
    exact eraseFunsAux_get?_fwd hPf (Or.inl (List.mem_range.mpr (hdom f fd hPf))) haux

/-! ## 4. Machine-Checked Backward Soundness Proofs -/

section Soundness

/-- Environment agreement between original execution `ρ` (in `P`) and fuel-erased
execution `ρ'` (in `P'`) at clock `k`:
* Every non-fuel variable agrees identically (`ρ.get? x = ρ'.get? x`).
* Every `x ∈ fuelVars` holds a `Nat` literal `≥ k` in `ρ`.
* Every `x ∈ succVars` holds a `Nat` literal `F + 1` with `k ≤ F` in `ρ`.
* Every `(x, c)` in `constNats` holds `.lit (.nat c)` with `minFuel ≤ c` in `ρ`. -/
def EnvRel (k minFuel : Nat) (fuelVars succVars : List Var) (constNats : List (Var × Nat))
    (ρ ρ' : Env) : Prop :=
  (∀ x, x ∉ fuelVars → ρ.get? x = ρ'.get? x) ∧
  (∀ x, x ∈ fuelVars → ∃ F, ρ.get? x = some (.lit (.nat F)) ∧ k ≤ F) ∧
  (∀ x, x ∈ succVars → ∃ F, ρ.get? x = some (.lit (.nat (F + 1))) ∧ k ≤ F) ∧
  (∀ x c, lookupAssoc x constNats = some c → ρ.get? x = some (.lit (.nat c)) ∧ minFuel ≤ c)

theorem EnvRel.mono_k {k k' minFuel : Nat} {fuelVars succVars : List Var}
    {constNats : List (Var × Nat)} {ρ ρ' : Env}
    (hle : k' ≤ k) (h : EnvRel k minFuel fuelVars succVars constNats ρ ρ') :
    EnvRel k' minFuel fuelVars succVars constNats ρ ρ' := by
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, fun x hx => ?_, fun x hx => ?_, h4⟩
  · obtain ⟨F, hget, hk⟩ := h2 x hx
    exact ⟨F, hget, Nat.le_trans hle hk⟩
  · obtain ⟨F, hget, hk⟩ := h3 x hx
    exact ⟨F, hget, Nat.le_trans hle hk⟩

theorem EnvRel.insert_data {k minFuel : Nat} {fuelVars succVars : List Var}
    {constNats : List (Var × Nat)} {ρ ρ' : Env} (y : Var) (v : Val)
    (h : EnvRel k minFuel fuelVars succVars constNats ρ ρ') :
    EnvRel k minFuel (eraseVar y fuelVars) (eraseVar y succVars) (eraseAssoc y constNats)
      (ρ.insert y v) (ρ'.insert y v) := by
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x c hc => ?_⟩
  · rw [Src.NatMap.get?_insert, Src.NatMap.get?_insert]
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [hxy, ↓reduceIte]
      exact h1 x (fun hmem => hx (mem_eraseVar.mpr ⟨hmem, hxy⟩))
  · obtain ⟨hmem, hne⟩ := mem_eraseVar.mp hx
    rw [Src.NatMap.get?_insert_ne _ _ hne]
    exact h2 x hmem
  · obtain ⟨hmem, hne⟩ := mem_eraseVar.mp hx
    rw [Src.NatMap.get?_insert_ne _ _ hne]
    exact h3 x hmem
  · by_cases hxy : x = y
    · subst hxy; rw [lookupAssoc_eraseAssoc_self] at hc; cases hc
    · rw [lookupAssoc_eraseAssoc_ne hxy] at hc
      rw [Src.NatMap.get?_insert_ne _ _ hxy]
      exact h4 x c hc

theorem EnvRel.insert_constNat {k minFuel : Nat} {fuelVars succVars : List Var}
    {constNats : List (Var × Nat)} {ρ ρ' : Env} (y : Var) (c : Nat) (hcMin : minFuel ≤ c)
    (h : EnvRel k minFuel fuelVars succVars constNats ρ ρ') :
    EnvRel k minFuel (eraseVar y fuelVars) (eraseVar y succVars) ((y, c) :: eraseAssoc y constNats)
      (ρ.insert y (.lit (.nat c))) (ρ'.insert y (.lit (.nat c))) := by
  have base := h.insert_data y (.lit (.nat c))
  refine ⟨base.1, base.2.1, base.2.2.1, fun x c' hc' => ?_⟩
  simp only [lookupAssoc] at hc'
  by_cases hxy : y = x
  · subst hxy
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hc'
    subst hc'
    exact ⟨Src.NatMap.get?_insert_self _ _ _, hcMin⟩
  · have hbeq : (y == x) = false := beq_false_of_ne hxy
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hc'
    exact base.2.2.2 x c' hc'

theorem EnvRel.insert_fuel {k minFuel : Nat} {fuelVars succVars : List Var}
    {constNats : List (Var × Nat)} {ρ ρ' : Env} (y : Var) (F : Nat) (hF : k ≤ F)
    (h : EnvRel k minFuel fuelVars succVars constNats ρ ρ') :
    EnvRel k minFuel (y :: fuelVars) (eraseVar y succVars) (eraseAssoc y constNats)
      (ρ.insert y (.lit (.nat F))) ρ' := by
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x c hc => ?_⟩
  · simp only [List.mem_cons, not_or] at hx
    rw [Src.NatMap.get?_insert_ne _ _ hx.1]
    exact h1 x hx.2
  · rcases List.mem_cons.mp hx with rfl | hmem
    · exact ⟨F, Src.NatMap.get?_insert_self _ _ _, hF⟩
    · by_cases hxy : x = y
      · subst hxy; exact ⟨F, Src.NatMap.get?_insert_self _ _ _, hF⟩
      · rw [Src.NatMap.get?_insert_ne _ _ hxy]
        exact h2 x hmem
  · obtain ⟨hmem, hne⟩ := mem_eraseVar.mp hx
    rw [Src.NatMap.get?_insert_ne _ _ hne]
    exact h3 x hmem
  · by_cases hxy : x = y
    · subst hxy; rw [lookupAssoc_eraseAssoc_self] at hc; cases hc
    · rw [lookupAssoc_eraseAssoc_ne hxy] at hc
      rw [Src.NatMap.get?_insert_ne _ _ hxy]
      exact h4 x c hc

theorem EnvRel.insert_succ {k minFuel : Nat} {fuelVars succVars : List Var}
    {constNats : List (Var × Nat)} {ρ ρ' : Env} (y : Var) (F : Nat) (hF : k ≤ F)
    (h : EnvRel k minFuel fuelVars succVars constNats ρ ρ') :
    EnvRel k minFuel (y :: fuelVars) (y :: succVars) (eraseAssoc y constNats)
      (ρ.insert y (.lit (.nat (F + 1)))) ρ' := by
  have base := h.insert_fuel y (F + 1) (by omega)
  refine ⟨base.1, base.2.1, fun x hx => ?_, base.2.2.2⟩
  rcases List.mem_cons.mp hx with rfl | hmem
  · exact ⟨F, Src.NatMap.get?_insert_self _ _ _, hF⟩
  · by_cases hxy : x = y
    · subst hxy; exact ⟨F, Src.NatMap.get?_insert_self _ _ _, hF⟩
    · rw [Src.NatMap.get?_insert_ne _ _ hxy]
      exact h.2.2.1 x hmem

theorem EnvRel.bindAll_data {k minFuel : Nat} :
    ∀ {ps : List Var} {vs : List Val} {fuelVars succVars : List Var}
      {constNats : List (Var × Nat)} {ρ ρ' : Env},
      ps.length = vs.length →
      EnvRel k minFuel fuelVars succVars constNats ρ ρ' →
      EnvRel k minFuel (eraseVars ps fuelVars) (eraseVars ps succVars) (eraseAssocs ps constNats)
        (bindAll ρ ps vs) (bindAll ρ' ps vs)
  | [], [], fuelVars, succVars, constNats, ρ, ρ', _, h => by
    simpa [bindAll, eraseVars, eraseAssocs] using h
  | [], _ :: _, _, _, _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, _, hlen, _ => by simp at hlen
  | p :: ps, v :: vs, fuelVars, succVars, constNats, ρ, ρ', hlen, h => by
    simp only [bindAll]
    have h1 := h.insert_data p v
    have ih := EnvRel.bindAll_data (ps := ps) (vs := vs) (by simp at hlen; exact hlen) h1
    have hfv : eraseVars (p :: ps) fuelVars = eraseVars ps (eraseVar p fuelVars) := by
      simp only [eraseVars, eraseVar, List.filter_filter]
      congr 1; funext x
      by_cases hxp : x = p
      · subst hxp; simp
      · simp [hxp]
    have hsv : eraseVars (p :: ps) succVars = eraseVars ps (eraseVar p succVars) := by
      simp only [eraseVars, eraseVar, List.filter_filter]
      congr 1; funext x
      by_cases hxp : x = p
      · subst hxp; simp
      · simp [hxp]
    have hcn : eraseAssocs (p :: ps) constNats = eraseAssocs ps (eraseAssoc p constNats) := by
      simp only [eraseAssocs, eraseAssoc, List.filter_filter]
      congr 1; funext x
      by_cases hxp : x.1 = p
      · rw [hxp]; simp
      · simp [hxp]
    rw [hfv, hsv, hcn]
    exact ih

theorem arg_eval_of_envRel {k minFuel : Nat} {fuelVars succVars : List Var}
    {constNats : List (Var × Nat)} {ρ ρ' : Env}
    (h : EnvRel k minFuel fuelVars succVars constNats ρ ρ')
    {a : Arg} (hfree : argFreeOf fuelVars a = true) :
    a.eval ρ = a.eval ρ' := by
  cases a with
  | var x =>
    have hnot : x ∉ fuelVars := by
      simpa [argFreeOf, Bool.not_eq_true', Bool.eq_false_iff, List.contains_iff_mem] using hfree
    exact h.1 x hnot
  | lit _ | erased => rfl

theorem evalArgs_of_envRel {k minFuel : Nat} {fuelVars succVars : List Var}
    {constNats : List (Var × Nat)} {ρ ρ' : Env}
    (h : EnvRel k minFuel fuelVars succVars constNats ρ ρ') :
    ∀ {as : List Arg}, as.all (argFreeOf fuelVars) = true →
      evalArgs ρ as = evalArgs ρ' as
  | [], _ => rfl
  | a :: as, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    rw [evalArgs_cons, evalArgs_cons, arg_eval_of_envRel h hall.1, evalArgs_of_envRel h hall.2]

theorem evalRhs_of_envRel {P P' : Program} {k minFuel : Nat}
    {fuelVars succVars : List Var} {constNats : List (Var × Nat)} {ρ ρ' : Env}
    (hknown : P'.known = P.known) (hctors : P'.ctors = P.ctors)
    (h : EnvRel k minFuel fuelVars succVars constNats ρ ρ')
    {r : Rhs} (hfree : rhsFreeOf fuelVars r = true) :
    evalRhs P ρ r = evalRhs P' ρ' r := by
  cases r with
  | arg a =>
    simp only [rhsFreeOf] at hfree
    simp only [evalRhs_arg, arg_eval_of_envRel h hfree]
  | ctor ci as =>
    simp only [rhsFreeOf] at hfree
    simp only [evalRhs_ctor, evalArgs_of_envRel h hfree]
  | proj x ci i =>
    have hnot : x ∉ fuelVars := by
      simpa [rhsFreeOf, Bool.not_eq_true', Bool.eq_false_iff, List.contains_iff_mem] using hfree
    rw [evalRhs_proj, evalRhs_proj, h.1 x hnot]
    congr 1; funext v
    simp only [projVal, hknown]
  | prim op as =>
    simp only [rhsFreeOf] at hfree
    simp only [evalRhs_prim, evalArgs_of_envRel h hfree]
    congr 1; funext vs
    simp only [primResult, boolVal, Program.ctorInfo?, hknown, hctors]
  | call _ _ => rfl

theorem validFuelArg_eval {k minFuel : Nat} {fuelVars succVars : List Var}
    {constNats : List (Var × Nat)} {ρ ρ' : Env}
    (hk : k ≤ minFuel)
    (h : EnvRel k minFuel fuelVars succVars constNats ρ ρ')
    {aFuel : Arg} (hv : isValidFuelArg fuelVars constNats minFuel false aFuel = true) :
    ∃ F, aFuel.eval ρ = some (.lit (.nat F)) ∧ k ≤ F := by
  cases aFuel with
  | var x =>
    simp only [isValidFuelArg, Bool.or_false, Bool.or_eq_true, List.contains_iff_mem] at hv
    rcases hv with hx | hc
    · exact h.2.1 x hx
    · cases hlu : lookupAssoc x constNats with
      | none => simp [hlu] at hc
      | some c =>
        simp only [hlu, decide_eq_true_eq] at hc
        obtain ⟨hget, _⟩ := h.2.2.2 x c hlu
        exact ⟨c, hget, Nat.le_trans hk hc⟩
  | lit l =>
    cases l with
    | nat c =>
      simp only [isValidFuelArg, Bool.or_false, decide_eq_true_eq] at hv
      exact ⟨c, rfl, Nat.le_trans hk hv⟩
    | str _ => simp [isValidFuelArg] at hv
  | erased => simp [isValidFuelArg] at hv

/-- `bindAll` helper lemmas for parameter stripping at function entry. -/
theorem bindAll_get?_of_not_mem : ∀ {m : Env} {ps : List Var} {vs : List Val} {x : Var},
    x ∉ ps → (bindAll m ps vs).get? x = m.get? x
  | _, [], _, _, _ => rfl
  | _, _ :: _, [], _, _ => rfl
  | m, p :: ps, v :: vs, x, hnot => by
    simp only [List.mem_cons, not_or] at hnot
    simp only [bindAll]
    rw [bindAll_get?_of_not_mem hnot.2, Src.NatMap.get?_insert_ne _ _ hnot.1]

theorem bindAll_agree_except {pFuel : Var} :
    ∀ {ps : List Var} {vs : List Val} {m m' : Env},
      (∀ x, x ≠ pFuel → m.get? x = m'.get? x) →
      ∀ x, x ≠ pFuel → (bindAll m ps vs).get? x = (bindAll m' ps vs).get? x
  | [], _, _, _, h, x, hx => h x hx
  | _ :: _, [], _, _, h, x, hx => h x hx
  | p :: ps, v :: vs, m, m', h, x, hx => by
    simp only [bindAll]
    refine bindAll_agree_except (fun y hy => ?_) x hx
    rw [Src.NatMap.get?_insert, Src.NatMap.get?_insert]
    by_cases hyp : y = p
    · simp [hyp]
    · simp only [hyp, ↓reduceIte]; exact h y hy

theorem bindAll_insertAt_rel :
    ∀ {idx : Nat} {ps : List Var} {vs' : List Val} {pFuel : Var} {vFuel : Val} {m m' : Env},
      ps.Nodup →
      idx < ps.length →
      ps[idx]? = some pFuel →
      vs'.length = (removeAt idx ps).length →
      (∀ x, x ≠ pFuel → m.get? x = m'.get? x) →
      (bindAll m ps (insertAt idx vFuel vs')).get? pFuel = some vFuel ∧
      (∀ x, x ≠ pFuel →
        (bindAll m ps (insertAt idx vFuel vs')).get? x =
          (bindAll m' (removeAt idx ps) vs').get? x)
  | _, [], _, _, _, _, _, _, hlt, _, _, _ => by simp at hlt
  | 0, p :: ps, vs', pFuel, vFuel, m, m', hnodup, _, hp, _, hagree => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
    subst hp
    rw [List.nodup_cons] at hnodup
    simp only [insertAt, removeAt, bindAll]
    refine ⟨?_, ?_⟩
    · rw [bindAll_get?_of_not_mem hnodup.1, Src.NatMap.get?_insert_self]
    · refine bindAll_agree_except fun x hx => ?_
      rw [Src.NatMap.get?_insert_ne _ _ hx]
      exact hagree x hx
  | i + 1, p :: ps, vs', pFuel, vFuel, m, m', hnodup, hlt, hp, hlen, hagree => by
    simp only [List.getElem?_cons_succ] at hp
    simp only [removeAt, List.length_cons] at hlen
    cases vs' with
    | nil => simp at hlen
    | cons v ws =>
      rw [List.nodup_cons] at hnodup
      have hpMem : pFuel ∈ ps := List.mem_of_getElem? hp
      have hpNe : p ≠ pFuel := fun heq => hnodup.1 (heq ▸ hpMem)
      simp only [insertAt, removeAt, bindAll]
      refine bindAll_insertAt_rel (idx := i) hnodup.2 (by simp at hlt; omega) hp
        (by simp at hlen; exact hlen) fun x hx => ?_
      rw [Src.NatMap.get?_insert, Src.NatMap.get?_insert]
      by_cases hxp : x = p
      · simp [hxp]
      · simp only [hxp, ↓reduceIte]; exact hagree x hx

/-- Join-point stack relation between `P` (`J`) and `P'` (`J'`) at clock `k`. -/
def JEntryRel (P : Program) (plan : FuelPlan) (minFuel : Nat) (k : Nat)
    (e e' : JEntry) : Prop :=
  e.id = e'.id ∧ e.charged = e'.charged ∧ e.params = e'.params ∧ e.isRec = e'.isRec ∧
  ∃ fuelVars succVars constNats,
    eraseCode? P plan minFuel false
      (eraseVars e.params fuelVars) (eraseVars e.params succVars) (eraseAssocs e.params constNats)
      e.body = some e'.body ∧
    EnvRel k minFuel fuelVars succVars constNats e.env e'.env

abbrev JStackRel (P : Program) (plan : FuelPlan) (minFuel : Nat) (k : Nat)
    (J J' : List JEntry) : Prop :=
  List.Forall₂ (JEntryRel P plan minFuel k) J J'

theorem JEntryRel.mono_k {P : Program} {plan : FuelPlan} {minFuel k k' : Nat} {e e' : JEntry}
    (hle : k' ≤ k) (h : JEntryRel P plan minFuel k e e') :
    JEntryRel P plan minFuel k' e e' := by
  rcases h with ⟨h1, h2, h3, h4, fv, sv, cn, her, henv⟩
  exact ⟨h1, h2, h3, h4, fv, sv, cn, her, henv.mono_k hle⟩

theorem JStackRel.mono_k {P : Program} {plan : FuelPlan} {minFuel k k' : Nat}
    {J J' : List JEntry} (hle : k' ≤ k) (h : JStackRel P plan minFuel k J J') :
    JStackRel P plan minFuel k' J J' :=
  h.imp fun _ _ he => he.mono_k hle

theorem lookupJ_of_JStackRel {P : Program} {plan : FuelPlan} {minFuel k : Nat} {j : JoinId} :
    ∀ {J J' : List JEntry} {e' : JEntry} {rest' : List JEntry},
      JStackRel P plan minFuel k J J' →
      lookupJ j J' = some (e', rest') →
      ∃ e rest, lookupJ j J = some (e, rest) ∧
        JEntryRel P plan minFuel k e e' ∧ JStackRel P plan minFuel k rest rest'
  | [], [], _, _, _, h => by simp [lookupJ] at h
  | e :: J, e' :: J', t', rest', hrel, h => by
    cases hrel with
    | cons he hrest =>
      simp only [lookupJ] at h ⊢
      by_cases hid : e'.id = j
      · have hid' : e.id = j := he.1.trans hid
        simp only [hid, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨e, J, by simp [hid'], he, hrest⟩
      · have hid' : e.id ≠ j := fun h' => hid (he.1.symm.trans h')
        simp only [hid, ↓reduceIte] at h
        simp only [hid', ↓reduceIte]
        exact lookupJ_of_JStackRel hrest h

theorem JStackRel.after {P : Program} {plan : FuelPlan} {minFuel k : Nat}
    {e e' : JEntry} {rest rest' : List JEntry}
    (he : JEntryRel P plan minFuel k e e') (hrest : JStackRel P plan minFuel k rest rest') :
    JStackRel P plan minFuel k (e.after rest) (e'.after rest') := by
  unfold JEntry.after
  by_cases hrec : e.isRec = true
  · have hrec' : e'.isRec = true := he.2.2.2.1 ▸ hrec
    simp only [hrec, hrec', ↓reduceIte]
    refine List.Forall₂.cons ?_ hrest
    rcases he with ⟨h1, _, h3, _, fv, sv, cn, her, henv⟩
    exact ⟨h1, rfl, h3, rfl, fv, sv, cn, her, henv⟩
  · have hrecF : e.isRec = false := Bool.eq_false_iff.mpr hrec
    have hrec' : e'.isRec = false := by rw [← he.2.2.2.1]; exact hrecF
    simp only [hrecF, hrec', Bool.false_eq_true, ↓reduceIte]
    exact hrest

section InnerInduction

set_option linter.unusedSectionVars false

variable {P P' : Program} {plan : FuelPlan} {minFuel : Nat}

/-- Outer strong-induction hypothesis on clocks strictly below `k`. -/
abbrev ClockIH (P P' : Program) (plan : FuelPlan) (minFuel : Nat) (k : Nat) : Prop :=
  ∀ j < k, j ≤ minFuel →
    (∀ f vs v, plan.get? f = none → evalCall P' j f vs = .ok v → evalCall P j f vs = .ok v) ∧
    (∀ f spec vs v, plan.get? f = some spec → evalCall P' j f vs = .ok v →
      ∀ F, j ≤ F → evalCall P j f (insertAt spec.slot (.lit (.nat F)) vs) = .ok v) ∧
    (∀ ρ ρ' J J' c c' fv sv cn v,
      eraseCode? P plan minFuel false fv sv cn c = some c' →
      EnvRel j minFuel fv sv cn ρ ρ' →
      JStackRel P plan minFuel j J J' →
      eval P' j ρ' J' c' = .ok v →
      eval P j ρ J c = .ok v)

theorem evalCall_step_none (hProg : eraseProgram? P plan minFuel false = some P')
    {k : Nat} (ih : ClockIH P P' plan minFuel k) (hk : k ≤ minFuel)
    {f : FunId} {vs : List Val} {v : Val}
    (hnone : plan.get? f = none) (heval : evalCall P' k f vs = .ok v) :
    evalCall P k f vs = .ok v := by
  rw [evalCall_eq] at heval
  cases hPf' : P'.fun? f with
  | none => rw [hPf'] at heval; cases heval
  | some fd' =>
    rw [hPf'] at heval
    simp only [Result.ofOption, Result.bind_ok, callFun] at heval
    obtain ⟨_, _, _, _, hfunSpec⟩ := eraseProgram?_spec hProg
    obtain ⟨fd, hPf, hEf⟩ := hfunSpec f fd' hPf'
    unfold eraseFun? at hEf
    rw [hnone] at hEf
    cases hbody : eraseCode? P plan minFuel false [] [] [] fd.body with
    | none => simp [hbody] at hEf
    | some body' =>
      simp only [hbody, Option.map_some, Option.some.injEq] at hEf
      subst hEf
      rw [evalCall_of P k hPf]
      unfold callFun
      split at heval
      · rename_i hlen
        simp only [hlen, ↓reduceIte]
        cases k with
        | zero => simp [later] at heval
        | succ j =>
          simp only [later] at heval ⊢
          have env0 : EnvRel j minFuel [] [] []
              (bindAll .leaf (fd.params.map (·.1)) vs) (bindAll .leaf (fd.params.map (·.1)) vs) := by
            refine ⟨fun _ _ => rfl, fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
          exact (ih j (by omega) (by omega)).2.2 _ _ [] [] fd.body body' [] [] [] v
            hbody env0 .nil heval
      · cases heval

theorem evalCall_step_some (hProg : eraseProgram? P plan minFuel false = some P')
    {k : Nat} (ih : ClockIH P P' plan minFuel k) (hk : k ≤ minFuel)
    {f : FunId} {spec : FuelSpec} {vs : List Val} {v : Val}
    (hsome : plan.get? f = some spec) (heval : evalCall P' k f vs = .ok v)
    {F : Nat} (hFk : k ≤ F) :
    evalCall P k f (insertAt spec.slot (.lit (.nat F)) vs) = .ok v := by
  rw [evalCall_eq] at heval
  cases hPf' : P'.fun? f with
  | none => rw [hPf'] at heval; cases heval
  | some fd' =>
    rw [hPf'] at heval
    simp only [Result.ofOption, Result.bind_ok, callFun] at heval
    obtain ⟨_, _, _, _, hfunSpec⟩ := eraseProgram?_spec hProg
    obtain ⟨fd, hPf, hEf⟩ := hfunSpec f fd' hPf'
    unfold eraseFun? at hEf
    rw [hsome] at hEf
    cases hnd : varsNodup (fd.params.map (·.1)) with
    | false => simp [hnd] at hEf
    | true =>
      simp only [hnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEf
      cases hparam : fd.params[spec.slot]? with
      | none => simp [hparam] at hEf
      | some p =>
        rcases p with ⟨pFuel, pRep⟩
        simp only [hparam] at hEf
        cases hbody : eraseCode? P plan minFuel false [pFuel]
            (match spec.mode with | .peel => [pFuel] | .pass => []) [] fd.body with
        | none => simp [hbody] at hEf
        | some body' =>
          simp only [hbody, Option.map_some, Option.some.injEq] at hEf
          subst hEf
          rw [evalCall_of P k hPf]
          unfold callFun
          split at heval
          · rename_i hlen
            dsimp only at hlen
            have hslotLt : spec.slot < fd.params.length :=
              (List.getElem?_eq_some_iff.mp hparam).1
            have hremLen : (removeAt spec.slot fd.params).length + 1 = fd.params.length :=
              removeAt_length hslotLt
            have hslotLe : spec.slot ≤ vs.length := by omega
            have hinsLen : (insertAt spec.slot (.lit (.nat F)) vs).length = fd.params.length := by
              rw [insertAt_length hslotLe]; omega
            simp only [hinsLen, ↓reduceIte]
            cases k with
            | zero => simp [later] at heval
            | succ j =>
              simp only [later] at heval ⊢
              obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
              have hnodup : (fd.params.map (·.1)).Nodup := varsNodup_iff.mp hnd
              have hslotLtM : spec.slot < (fd.params.map (·.1)).length := by
                simpa using hslotLt
              have hpM : (fd.params.map (·.1))[spec.slot]? = some pFuel := by
                simp [List.getElem?_map, hparam]
              have hlenM : vs.length = (removeAt spec.slot (fd.params.map (·.1))).length := by
                rw [removeAt_map, List.length_map]; exact hlen
              obtain ⟨hgetFuel, hagree⟩ := bindAll_insertAt_rel hnodup hslotLtM hpM hlenM
                (m := .leaf) (m' := .leaf) (fun _ _ => rfl)
              rw [removeAt_map] at hagree
              have henv : EnvRel j minFuel [pFuel]
                  (match spec.mode with | .peel => [pFuel] | .pass => []) []
                  (bindAll .leaf (fd.params.map (·.1)) (insertAt spec.slot (.lit (.nat (F' + 1))) vs))
                  (bindAll .leaf ((removeAt spec.slot fd.params).map (·.1)) vs) := by
                refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun _ _ hc => by cases hc⟩
                · exact hagree x (by simpa using hx)
                · simp only [List.mem_singleton] at hx; subst hx
                  exact ⟨F' + 1, hgetFuel, by omega⟩
                · cases hmode : spec.mode with
                  | pass => simp [hmode] at hx
                  | peel =>
                    simp only [hmode, List.mem_singleton] at hx; subst hx
                    exact ⟨F', hgetFuel, by omega⟩
              exact (ih j (by omega) (by omega)).2.2 _ _ [] [] fd.body body' [pFuel]
                (match spec.mode with | .peel => [pFuel] | .pass => []) [] v
                hbody henv .nil heval
          · cases heval

private theorem result_bind_ok_inv {α β : Type} {r : Result α} {f : α → Result β} {v : β}
    (h : r.bind f = .ok v) : ∃ a, r = .ok a ∧ f a = .ok v := by
  cases r with
  | ok a => exact ⟨a, rfl, h⟩
  | timeout | resource _ | trap | stuck => cases h

private theorem result_ofOption_ok_inv {α : Type} {o : Option α} {a : α}
    (h : Result.ofOption o = .ok a) : o = some a := by
  cases o with
  | none => cases h
  | some x => simp only [Result.ofOption, Result.ok.injEq] at h; subst h; rfl

mutual

theorem eval_step (hProg : eraseProgram? P plan minFuel false = some P')
    {k : Nat} (ih : ClockIH P P' plan minFuel k) (hk : k ≤ minFuel)
    (ρ ρ' : Env) (J J' : List JEntry) (c c' : Code)
    (fv sv : List Var) (cn : List (Var × Nat)) (v : Val)
    (her : eraseCode? P plan minFuel false fv sv cn c = some c')
    (henv : EnvRel k minFuel fv sv cn ρ ρ')
    (hJ : JStackRel P plan minFuel k J J')
    (heval : eval P' k ρ' J' c' = .ok v) :
    eval P k ρ J c = .ok v := by
  obtain ⟨hknown, hctors, _, _, _⟩ := eraseProgram?_spec hProg
  match c with
  | .bind y r rest =>
    cases r with
    | call g as =>
      unfold eraseCode? at her
      cases hpl : plan.get? g with
      | none =>
        simp only [hpl] at her
        split at her
        · rename_i hfree
          set cn' :=
            if as.isEmpty then
              match constNatFunVal? P g with
              | some c =>
                if minFuel ≤ c then (y, c) :: eraseAssoc y cn else eraseAssoc y cn
              | none => eraseAssoc y cn
            else eraseAssoc y cn
          cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) cn' rest with
          | none => simp [hrest] at her
          | some rest' =>
            simp only [hrest, Option.map_some, Option.some.injEq] at her
            subst her
            rw [eval_bindCall] at heval ⊢
            obtain ⟨vs, hvsO, hcallCont⟩ := result_bind_ok_inv heval
            have hvs := result_ofOption_ok_inv hvsO
            obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv hcallCont
            rw [evalArgs_of_envRel henv hfree, hvs]
            simp only [Result.ofOption, Result.bind_ok]
            have hcallP : evalCall P k g vs = .ok val :=
              evalCall_step_none hProg ih hk hpl hval
            rw [hcallP]
            simp only [Result.bind_ok]
            have henv' : EnvRel k minFuel (eraseVar y fv) (eraseVar y sv) cn'
                (ρ.insert y val) (ρ'.insert y val) := by
              dsimp only [cn']
              cases has : as with
              | cons _ _ =>
                simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
                exact henv.insert_data y val
              | nil =>
                simp only [List.isEmpty_nil, ↓reduceIte]
                cases hcf : constNatFunVal? P g with
                | none => exact henv.insert_data y val
                | some c =>
                  by_cases hcMin : minFuel ≤ c
                  · simp only [hcMin, ↓reduceIte]
                    rw [has] at hvs
                    simp only [evalArgs, Option.some.injEq] at hvs
                    subst hvs
                    have hvalEq : val = .lit (.nat c) := evalCall_constNatFunVal hcf hcallP
                    subst hvalEq
                    exact henv.insert_constNat y c hcMin
                  · simp only [hcMin, ↓reduceIte]
                    exact henv.insert_data y val
            exact eval_step hProg ih hk (ρ.insert y val) (ρ'.insert y val) J J' rest rest'
              (eraseVar y fv) (eraseVar y sv) cn' v hrest henv' hJ hcont
        · cases her
      | some spec =>
        simp only [hpl] at her
        cases hget : as[spec.slot]? with
        | none => simp [hget] at her
        | some aFuel =>
          simp only [hget] at her
          split at her
          · rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            obtain ⟨hFuelOk, hRestFree⟩ := hcond
            cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest with
            | none => simp [hrest] at her
            | some rest' =>
              simp only [hrest, Option.map_some, Option.some.injEq] at her
              subst her
              rw [eval_bindCall] at heval ⊢
              obtain ⟨vs', hvs'O, hcallCont⟩ := result_bind_ok_inv heval
              have hvs' := result_ofOption_ok_inv hvs'O
              obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv hcallCont
              obtain ⟨F, haEval, hFk⟩ := validFuelArg_eval hk henv hFuelOk
              have hvsRem : evalArgs ρ (removeAt spec.slot as) = some vs' := by
                rw [evalArgs_of_envRel henv hRestFree]; exact hvs'
              have hvsFull : evalArgs ρ as = some (insertAt spec.slot (.lit (.nat F)) vs') :=
                evalArgs_removeAt_insertAt (List.getElem?_eq_some_iff.mp hget).1 hget haEval hvsRem
              rw [hvsFull]
              simp only [Result.ofOption, Result.bind_ok]
              rw [evalCall_step_some hProg ih hk hpl hval hFk]
              simp only [Result.bind_ok]
              exact eval_step hProg ih hk (ρ.insert y val) (ρ'.insert y val) J J' rest rest'
                (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) v hrest (henv.insert_data y val) hJ hcont
          · cases her
    | arg a =>
      cases a with
      | var z =>
        unfold eraseCode? at her
        dsimp only at her
        split at her
        · rename_i hzFv
          simp only [List.contains_iff_mem] at hzFv
          rw [eval_bind_arg]
          by_cases hzSv : sv.contains z = true
          · simp only [hzSv, ↓reduceIte] at her
            obtain ⟨F, hgetZ, hFk⟩ := henv.2.2.1 z (List.contains_iff_mem.mp hzSv)
            have harg : evalRhs P ρ (.arg (.var z)) = .ok (.lit (.nat (F + 1))) := by
              simp [evalRhs_arg, Arg.eval, hgetZ, Result.ofOption]
            rw [harg]
            simp only [Result.bind_ok]
            exact eval_step hProg ih hk (ρ.insert y (.lit (.nat (F + 1)))) ρ' J J' rest c'
              (y :: fv) (y :: sv) (eraseAssoc y cn) v her (henv.insert_succ y F hFk) hJ heval
          · simp only [hzSv, Bool.false_eq_true, ↓reduceIte] at her
            obtain ⟨F, hgetZ, hFk⟩ := henv.2.1 z hzFv
            have harg : evalRhs P ρ (.arg (.var z)) = .ok (.lit (.nat F)) := by
              simp [evalRhs_arg, Arg.eval, hgetZ, Result.ofOption]
            rw [harg]
            simp only [Result.bind_ok]
            exact eval_step hProg ih hk (ρ.insert y (.lit (.nat F))) ρ' J J' rest c'
              (y :: fv) (eraseVar y sv) (eraseAssoc y cn) v her (henv.insert_fuel y F hFk) hJ heval
        · rename_i hzNotFv
          have hzNot : z ∉ fv := by simpa [List.contains_iff_mem] using hzNotFv
          cases hlu : lookupAssoc z cn with
          | none =>
            rw [hlu] at her; dsimp only at her
            cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest with
            | none => rw [hrest] at her; simp at her
            | some rest' =>
              rw [hrest] at her; simp only [Option.map_some, Option.some.injEq] at her
              subst her
              rw [eval_bind_arg] at heval ⊢
              obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv heval
              have hrhs : evalRhs P ρ (.arg (.var z)) = evalRhs P' ρ' (.arg (.var z)) :=
                evalRhs_of_envRel hknown hctors henv (by simp [rhsFreeOf, argFreeOf, hzNot])
              rw [hrhs, hval]
              simp only [Result.bind_ok]
              exact eval_step hProg ih hk (ρ.insert y val) (ρ'.insert y val) J J' rest rest'
                (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) v hrest (henv.insert_data y val) hJ hcont
          | some cVal =>
            rw [hlu] at her; dsimp only at her
            cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) ((y, cVal) :: eraseAssoc y cn) rest with
            | none => rw [hrest] at her; simp at her
            | some rest' =>
              rw [hrest] at her; simp only [Option.map_some, Option.some.injEq] at her
              subst her
              obtain ⟨hgetZ, hcMin⟩ := henv.2.2.2 z cVal hlu
              rw [eval_bind_arg] at heval ⊢
              have hrhs : evalRhs P ρ (.arg (.var z)) = evalRhs P' ρ' (.arg (.var z)) :=
                evalRhs_of_envRel hknown hctors henv (by simp [rhsFreeOf, argFreeOf, hzNot])
              have hvalEq : evalRhs P ρ (.arg (.var z)) = .ok (.lit (.nat cVal)) := by
                simp [evalRhs_arg, Arg.eval, hgetZ, Result.ofOption]
              rw [← hrhs, hvalEq] at heval
              rw [hvalEq]
              simp only [Result.bind_ok] at heval ⊢
              exact eval_step hProg ih hk (ρ.insert y (.lit (.nat cVal))) (ρ'.insert y (.lit (.nat cVal))) J J' rest rest'
                (eraseVar y fv) (eraseVar y sv) ((y, cVal) :: eraseAssoc y cn) v hrest
                (henv.insert_constNat y cVal hcMin) hJ heval
      | lit l =>
        cases l with
        | nat cVal =>
          unfold eraseCode? at her
          dsimp only at her
          by_cases hcMin : minFuel ≤ cVal
          · simp only [hcMin, ↓reduceIte] at her
            cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) ((y, cVal) :: eraseAssoc y cn) rest with
            | none => rw [hrest] at her; simp at her
            | some rest' =>
              rw [hrest] at her; simp only [Option.map_some, Option.some.injEq] at her
              subst her
              rw [eval_bind_arg] at heval ⊢
              simp only [evalRhs_arg, Arg.eval, Result.ofOption, Result.bind_ok] at heval ⊢
              exact eval_step hProg ih hk (ρ.insert y (.lit (.nat cVal))) (ρ'.insert y (.lit (.nat cVal))) J J' rest rest'
                (eraseVar y fv) (eraseVar y sv) ((y, cVal) :: eraseAssoc y cn) v hrest
                (henv.insert_constNat y cVal hcMin) hJ heval
          · simp only [hcMin, ↓reduceIte] at her
            cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest with
            | none => rw [hrest] at her; simp at her
            | some rest' =>
              rw [hrest] at her; simp only [Option.map_some, Option.some.injEq] at her
              subst her
              rw [eval_bind_arg] at heval ⊢
              simp only [evalRhs_arg, Arg.eval, Result.ofOption, Result.bind_ok] at heval ⊢
              exact eval_step hProg ih hk (ρ.insert y (.lit (.nat cVal))) (ρ'.insert y (.lit (.nat cVal))) J J' rest rest'
                (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) v hrest
                (henv.insert_data y (.lit (.nat cVal))) hJ heval
        | str s =>
          unfold eraseCode? at her
          dsimp only at her
          cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest with
          | none => rw [hrest] at her; simp at her
          | some rest' =>
            rw [hrest] at her; simp only [Option.map_some, Option.some.injEq] at her
            subst her
            rw [eval_bind_arg] at heval ⊢
            simp only [evalRhs_arg, Arg.eval, Result.ofOption, Result.bind_ok] at heval ⊢
            exact eval_step hProg ih hk (ρ.insert y (.lit (.str s))) (ρ'.insert y (.lit (.str s))) J J' rest rest'
              (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) v hrest
              (henv.insert_data y (.lit (.str s))) hJ heval
      | erased =>
        unfold eraseCode? at her
        dsimp only at her
        cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest with
        | none => rw [hrest] at her; simp at her
        | some rest' =>
          rw [hrest] at her; simp only [Option.map_some, Option.some.injEq] at her
          subst her
          rw [eval_bind_arg] at heval ⊢
          simp only [evalRhs_arg, Arg.eval, Result.ofOption, Result.bind_ok] at heval ⊢
          exact eval_step hProg ih hk (ρ.insert y .erased) (ρ'.insert y .erased) J J' rest rest'
            (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) v hrest
            (henv.insert_data y .erased) hJ heval
    | ctor ci as =>
      unfold eraseCode? at her
      dsimp only at her
      split at her
      · rename_i hfree
        cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest with
        | none => rw [hrest] at her; simp at her
        | some rest' =>
          rw [hrest] at her; simp only [Option.map_some, Option.some.injEq] at her
          subst her
          rw [eval_bind_ctor] at heval ⊢
          obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv heval
          have hrhs : evalRhs P ρ (.ctor ci as) = evalRhs P' ρ' (.ctor ci as) :=
            evalRhs_of_envRel hknown hctors henv (by simpa [rhsFreeOf] using hfree)
          rw [hrhs, hval]
          simp only [Result.bind_ok]
          exact eval_step hProg ih hk (ρ.insert y val) (ρ'.insert y val) J J' rest rest'
            (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) v hrest (henv.insert_data y val) hJ hcont
      · cases her
    | proj x kC i =>
      unfold eraseCode? at her
      dsimp only at her
      split at her
      · rename_i hcond
        simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hcond
        obtain ⟨⟨hi0, hxSv⟩, hkSucc⟩ := hcond
        subst hi0
        obtain ⟨F, hgetX, hFk⟩ := henv.2.2.1 x hxSv
        rw [eval_bind_proj]
        have hproj : evalRhs P ρ (.proj x kC 0) = .ok (.lit (.nat F)) := by
          simp [evalRhs_proj, hgetX, Result.ofOption, projVal, Val.asCtor, hkSucc]
        rw [hproj]
        simp only [Result.bind_ok]
        exact eval_step hProg ih hk (ρ.insert y (.lit (.nat F))) ρ' J J' rest c'
          (y :: fv) (eraseVar y sv) (eraseAssoc y cn) v her (henv.insert_fuel y F hFk) hJ heval
      · split at her
        · rename_i hfree
          cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest with
          | none => rw [hrest] at her; simp at her
          | some rest' =>
            rw [hrest] at her; simp only [Option.map_some, Option.some.injEq] at her
            subst her
            rw [eval_bind_proj] at heval ⊢
            obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv heval
            have hrhs : evalRhs P ρ (.proj x kC i) = evalRhs P' ρ' (.proj x kC i) :=
              evalRhs_of_envRel hknown hctors henv (by simpa [rhsFreeOf] using hfree)
            rw [hrhs, hval]
            simp only [Result.bind_ok]
            exact eval_step hProg ih hk (ρ.insert y val) (ρ'.insert y val) J J' rest rest'
              (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) v hrest (henv.insert_data y val) hJ hcont
        · cases her
    | prim op as =>
      unfold eraseCode? at her
      dsimp only at her
      by_cases hdrop : isDropFuelSub sv op as = true
      · simp only [hdrop, ↓reduceIte] at her
        cases op with
        | natSub =>
          cases as with
          | nil => simp [isDropFuelSub] at hdrop
          | cons a1 t1 =>
            cases a1 with
            | var x =>
              cases t1 with
              | nil => simp [isDropFuelSub] at hdrop
              | cons a2 t2 =>
                cases a2 with
                | lit l2 =>
                  cases l2 with
                  | nat n2 =>
                    cases n2 with
                    | zero => simp [isDropFuelSub] at hdrop
                    | succ m2 =>
                      cases m2 with
                      | zero =>
                        cases t2 with
                        | nil =>
                          have hxSv : x ∈ sv :=
                            List.contains_iff_mem.mp (by simpa [isDropFuelSub] using hdrop)
                          obtain ⟨F, hgetX, hFk⟩ := henv.2.2.1 x hxSv
                          rw [eval_bind_prim]
                          have hsub : evalRhs P ρ (.prim .natSub [.var x, .lit (.nat 1)]) = .ok (.lit (.nat F)) := by
                            have hsem : Lam.Prim.sem .natSub [F + 1, 1] = some (Src.PrimResult.nat F) := rfl
                            simp [evalRhs_prim, evalArgs, Arg.eval, hgetX, Result.ofOption, primResult,
                              natArgs, hsem]
                          rw [hsub]
                          simp only [Result.bind_ok]
                          exact eval_step hProg ih hk (ρ.insert y (.lit (.nat F))) ρ' J J' rest c'
                            (y :: fv) (eraseVar y sv) (eraseAssoc y cn) v her (henv.insert_fuel y F hFk) hJ heval
                        | cons _ _ => simp [isDropFuelSub] at hdrop
                      | succ _ => simp [isDropFuelSub] at hdrop
                  | str _ => simp [isDropFuelSub] at hdrop
                | var _ | erased => simp [isDropFuelSub] at hdrop
            | lit _ | erased => simp [isDropFuelSub] at hdrop
        | natPred =>
          cases as with
          | nil => simp [isDropFuelSub] at hdrop
          | cons a1 t1 =>
            cases a1 with
            | var x =>
              cases t1 with
              | nil =>
                have hxSv : x ∈ sv :=
                  List.contains_iff_mem.mp (by simpa [isDropFuelSub] using hdrop)
                obtain ⟨F, hgetX, hFk⟩ := henv.2.2.1 x hxSv
                rw [eval_bind_prim]
                have hpred : evalRhs P ρ (.prim .natPred [.var x]) = .ok (.lit (.nat F)) := by
                  have hsem : Lam.Prim.sem .natPred [F + 1] = some (Src.PrimResult.nat F) := rfl
                  simp [evalRhs_prim, evalArgs, Arg.eval, hgetX, Result.ofOption, primResult,
                    natArgs, hsem]
                rw [hpred]
                simp only [Result.bind_ok]
                exact eval_step hProg ih hk (ρ.insert y (.lit (.nat F))) ρ' J J' rest c'
                  (y :: fv) (eraseVar y sv) (eraseAssoc y cn) v her (henv.insert_fuel y F hFk) hJ heval
              | cons _ _ => simp [isDropFuelSub] at hdrop
            | lit _ | erased => simp [isDropFuelSub] at hdrop
        | _ => simp [isDropFuelSub] at hdrop
      · simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at her
        have hFallback : ∀ (op' : Lam.Prim) (rest0 : Code),
            (if as.all (argFreeOf fv) then
              (eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest0).map
                (.bind y (.prim op' as))
            else none) = some c' →
            rest0.size ≤ rest.size →
            eval P k ρ J (.bind y (.prim op' as) rest0) = .ok v := by
          intro op' rest0 hfbE hsz
          split at hfbE
          · rename_i hfree
            cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest0 with
            | none => rw [hrest] at hfbE; simp at hfbE
            | some rest' =>
              rw [hrest] at hfbE; simp only [Option.map_some, Option.some.injEq] at hfbE
              subst hfbE
              rw [eval_bind_prim] at heval ⊢
              obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv heval
              have hrhs : evalRhs P ρ (.prim op' as) = evalRhs P' ρ' (.prim op' as) :=
                evalRhs_of_envRel hknown hctors henv (by simpa [rhsFreeOf] using hfree)
              rw [hrhs, hval]
              simp only [Result.bind_ok]
              exact eval_step hProg ih hk (ρ.insert y val) (ρ'.insert y val) J J' rest0 rest'
                (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) v hrest (henv.insert_data y val) hJ hcont
          · cases hfbE
        cases op with
        | natBeq =>
          generalize hrestEq : rest = restVal
          cases restVal with
          | case b' alts d =>
            rw [hrestEq] at her
            dsimp only at her
            by_cases hcond : (y == b' && isSuccEqZero sv as) = true
            · simp only [hcond, ↓reduceIte] at her
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              obtain ⟨rfl, hvar⟩ := hcond
              cases hci : boolFalseCtor? P with
              | none => rw [hci] at her; simp at her
              | some ci =>
                rw [hci] at her; dsimp only at her
                split at her
                · cases her
                · rename_i falseBody hsel
                  cases hfb : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) falseBody with
                  | none => rw [hfb] at her; simp at her
                  | some fb' =>
                    rw [hfb] at her; simp only [Option.map_some, Option.some.injEq] at her
                    subst her
                    obtain ⟨_, hboolVal, har⟩ := boolFalseCtor?_spec hci
                    have hneq : evalRhs P ρ (.prim .natBeq as) = .ok (.ctor ci []) := by
                      unfold isSuccEqZero at hvar
                      cases hnv : natEqZeroVar? as with
                      | none => rw [hnv] at hvar; simp at hvar
                      | some x =>
                        rw [hnv] at hvar; dsimp only at hvar
                        simp only [List.contains_iff_mem] at hvar
                        obtain ⟨F, hgetX, _⟩ := henv.2.2.1 x hvar
                        unfold natEqZeroVar? at hnv
                        split at hnv
                        · simp only [Option.some.injEq] at hnv; subst hnv
                          have hsem : Lam.Prim.sem .natBeq [F + 1, 0] = some (Src.PrimResult.bool false) := rfl
                          simp [evalRhs_prim, evalArgs, Arg.eval, hgetX, Result.ofOption, primResult,
                            natArgs, hsem, hboolVal]
                        · simp only [Option.some.injEq] at hnv; subst hnv
                          have hsem : Lam.Prim.sem .natBeq [0, F + 1] = some (Src.PrimResult.bool false) := rfl
                          simp [evalRhs_prim, evalArgs, Arg.eval, hgetX, Result.ofOption, primResult,
                            natArgs, hsem, hboolVal]
                        · cases hnv
                    rw [eval_bind_ctor] at heval
                    have hctor : evalRhs P' ρ' (.ctor ci []) = .ok (.ctor ci []) := by
                      simp [evalRhs_ctor, evalArgs, Result.ofOption, har]
                    rw [hctor] at heval
                    simp only [Result.bind_ok] at heval
                    rw [eval_bind_prim, hneq]
                    simp only [Result.bind_ok]
                    rw [eval_case, Src.NatMap.get?_insert_self]
                    simp only [Result.ofOption, Result.bind_ok, Val.asCtor]
                    rw [evalAlts_of_selectAlt hsel]
                    have hlt : falseBody.size < rest.size := by
                      have hs := selectAlt_size_le hsel
                      rw [hrestEq]; simp only [Code.size]; omega
                    exact eval_step hProg ih hk (ρ.insert y (.ctor ci [])) (ρ'.insert y (.ctor ci [])) J J'
                      falseBody fb' (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) v hfb
                      (henv.insert_data y (.ctor ci [])) hJ heval
            · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at her
              exact hFallback .natBeq (.case b' alts d) her (by simp [hrestEq])
          | _ =>
            rw [hrestEq] at her
            dsimp only at her
            exact hFallback .natBeq _ her (by simp [hrestEq])
        | _ =>
          dsimp only at her
          exact hFallback _ rest her (Nat.le_refl _)
  | .jp j ps isRec b rest =>
    unfold eraseCode? at her
    cases hb : eraseCode? P plan minFuel false (eraseVars ps fv) (eraseVars ps sv) (eraseAssocs ps cn) b with
    | none => simp [hb] at her
    | some b' =>
      cases hrest : eraseCode? P plan minFuel false fv sv cn rest with
      | none => simp [hb, hrest] at her
      | some rest' =>
        simp only [hb, hrest, Option.some.injEq] at her
        subst her
        rw [eval_jp] at heval ⊢
        have heRel : JEntryRel P plan minFuel k
            { id := j, charged := false, env := ρ, params := ps, body := b, isRec := isRec }
            { id := j, charged := false, env := ρ', params := ps, body := b', isRec := isRec } :=
          ⟨rfl, rfl, rfl, rfl, fv, sv, cn, hb, henv⟩
        exact eval_step hProg ih hk ρ ρ' _ _ rest rest' fv sv cn v hrest henv (.cons heRel hJ) heval
  | .jmp j as =>
    unfold eraseCode? at her
    split at her
    · rename_i hfree
      simp only [Option.some.injEq] at her
      subst her
      rw [eval_jmp] at heval ⊢
      obtain ⟨p', hp'O, hrestEval⟩ := result_bind_ok_inv heval
      have hp' := result_ofOption_ok_inv hp'O
      rcases p' with ⟨e', rest'⟩
      obtain ⟨vs, hvsO, hjump⟩ := result_bind_ok_inv hrestEval
      have hvs := result_ofOption_ok_inv hvsO
      obtain ⟨e, rest, hlu, heRel, hrestRel⟩ := lookupJ_of_JStackRel hJ hp'
      rw [hlu, evalArgs_of_envRel henv hfree, hvs]
      simp only [Result.ofOption, Result.bind_ok]
      unfold jumpTo at hjump ⊢
      rw [heRel.2.2.1, heRel.2.1]
      split at hjump
      · rename_i hlen
        simp only [hlen, ↓reduceIte]
        rcases heRel with ⟨h1, h2, h3, h4, fvJ, svJ, cnJ, hbJ, henvJ⟩
        have hlenE : e.params.length = vs.length := by rw [h3]; exact hlen.symm
        by_cases hch : e'.charged = true
        · simp only [hch, ↓reduceIte] at hjump ⊢
          cases k with
          | zero => simp [later] at hjump
          | succ k0 =>
            simp only [later] at hjump ⊢
            have henvJ0 := (henvJ.mono_k (k' := k0) (by omega)).bindAll_data hlenE
            have hJ0 := (JStackRel.after ⟨h1, h2, h3, h4, fvJ, svJ, cnJ, hbJ, henvJ⟩ hrestRel).mono_k
              (k' := k0) (by omega)
            rw [← h3] at hjump ⊢
            exact (ih k0 (by omega) (by omega)).2.2 _ _ _ _ e.body e'.body
              (eraseVars e.params fvJ) (eraseVars e.params svJ) (eraseAssocs e.params cnJ) v
              hbJ henvJ0 hJ0 hjump
        · simp only [hch, Bool.false_eq_true, ↓reduceIte] at hjump ⊢
          have heChFalse : e.charged = false := by rw [h2]; exact Bool.eq_false_iff.mpr hch
          have hlt : e.body.size + jweight (e.after rest) < (Code.jmp j as).size + jweight J := by
            have := jump_measure hlu heChFalse
            simp only [Code.size] at this ⊢
            exact this
          have henvJ0 := henvJ.bindAll_data hlenE
          have hJ0 := JStackRel.after ⟨h1, h2, h3, h4, fvJ, svJ, cnJ, hbJ, henvJ⟩ hrestRel
          rw [← h3] at hjump ⊢
          exact eval_step hProg ih hk _ _ _ _ e.body e'.body
            (eraseVars e.params fvJ) (eraseVars e.params svJ) (eraseAssocs e.params cnJ) v
            hbJ henvJ0 hJ0 hjump
      · cases hjump
    · cases her
  | .case x alts d =>
    unfold eraseCode? at her
    split at her
    · rename_i hxSv
      simp only [List.contains_iff_mem] at hxSv
      cases hkSucc : P.known.natSucc with
      | none => rw [hkSucc] at her; simp at her
      | some kSucc =>
        rw [hkSucc] at her; dsimp only at her
        split at her
        · cases her
        · rename_i succBody hsel
          obtain ⟨F, hgetX, _⟩ := henv.2.2.1 x hxSv
          rw [eval_case, hgetX]
          simp only [Result.ofOption, Result.bind_ok, Val.asCtor, hkSucc, Option.map_some]
          rw [evalAlts_of_selectAlt hsel]
          have hlt : succBody.size ≤ Code.altsSize alts + Code.optSize d :=
            selectAlt_size_le hsel
          exact eval_step hProg ih hk ρ ρ' J J' succBody c' fv sv cn v her henv hJ heval
    · split at her
      · rename_i hxFree
        cases ha : eraseAlts? P plan minFuel false fv sv cn alts with
        | none => simp [ha] at her
        | some alts' =>
          cases hd : eraseOpt? P plan minFuel false fv sv cn d with
          | none => simp [ha, hd] at her
          | some d' =>
            simp only [ha, hd, Option.some.injEq] at her
            subst her
            rw [eval_case] at heval ⊢
            have hxNot : x ∉ fv := by simpa using hxFree
            rw [henv.1 x hxNot]
            obtain ⟨val, hvalO, hmatch⟩ := result_bind_ok_inv heval
            have hval := result_ofOption_ok_inv hvalO
            rw [hval]
            simp only [Result.ofOption, Result.bind_ok]
            rw [hknown] at hmatch
            cases hasC : val.asCtor P.known with
            | none => rw [hasC] at hmatch; cases hmatch
            | some kf =>
              rw [hasC] at hmatch
              exact evalAlts_step hProg ih hk ρ ρ' J J' kf.1 alts alts' d d' fv sv cn v ha hd henv hJ hmatch
      · cases her
  | .ret a =>
    unfold eraseCode? at her
    split at her
    · rename_i hfree
      simp only [Option.some.injEq] at her
      subst her
      rw [eval_ret] at heval ⊢
      rw [arg_eval_of_envRel henv hfree]
      exact heval
    · cases her
  | .tcall g as =>
    unfold eraseCode? at her
    cases hpl : plan.get? g with
    | none =>
      simp only [hpl] at her
      split at her
      · rename_i hfree
        simp only [Option.some.injEq] at her
        subst her
        rw [eval_tcall] at heval ⊢
        obtain ⟨vs, hvsO, hcall⟩ := result_bind_ok_inv heval
        have hvs := result_ofOption_ok_inv hvsO
        rw [evalArgs_of_envRel henv hfree, hvs]
        simp only [Result.ofOption, Result.bind_ok]
        exact evalCall_step_none hProg ih hk hpl hcall
      · cases her
    | some spec =>
      simp only [hpl] at her
      cases hget : as[spec.slot]? with
      | none => simp [hget] at her
      | some aFuel =>
        simp only [hget] at her
        split at her
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          obtain ⟨hFuelOk, hRestFree⟩ := hcond
          simp only [Option.some.injEq] at her
          subst her
          rw [eval_tcall] at heval ⊢
          obtain ⟨vs', hvs'O, hcall⟩ := result_bind_ok_inv heval
          have hvs' := result_ofOption_ok_inv hvs'O
          obtain ⟨F, haEval, hFk⟩ := validFuelArg_eval hk henv hFuelOk
          have hvsRem : evalArgs ρ (removeAt spec.slot as) = some vs' := by
            rw [evalArgs_of_envRel henv hRestFree]; exact hvs'
          have hvsFull : evalArgs ρ as = some (insertAt spec.slot (.lit (.nat F)) vs') :=
            evalArgs_removeAt_insertAt (List.getElem?_eq_some_iff.mp hget).1 hget haEval hvsRem
          rw [hvsFull]
          simp only [Result.ofOption, Result.bind_ok]
          exact evalCall_step_some hProg ih hk hpl hcall hFk
        · cases her
  | .trap =>
    unfold eraseCode? at her
    simp only [Option.some.injEq] at her
    subst her
    rw [eval_trap] at heval
    cases heval
termination_by c.size + jweight J
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (simp only [Code.size]; omega)
    | (simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega)

theorem evalAlts_step (hProg : eraseProgram? P plan minFuel false = some P')
    {k : Nat} (ih : ClockIH P P' plan minFuel k) (hk : k ≤ minFuel)
    (ρ ρ' : Env) (J J' : List JEntry) (key : Key.CtorKey)
    (alts alts' : List Alt) (d d' : Option Code)
    (fv sv : List Var) (cn : List (Var × Nat)) (v : Val)
    (ha : eraseAlts? P plan minFuel false fv sv cn alts = some alts')
    (hd : eraseOpt? P plan minFuel false fv sv cn d = some d')
    (henv : EnvRel k minFuel fv sv cn ρ ρ')
    (hJ : JStackRel P plan minFuel k J J')
    (heval : evalAlts P' k ρ' J' key alts' d' = .ok v) :
    evalAlts P k ρ J key alts d = .ok v := by
  match alts with
  | [] =>
    simp only [eraseAlts?, Option.some.injEq] at ha
    subst ha
    generalize hdEq : d = dVal
    cases dVal with
    | none =>
      rw [hdEq] at hd
      simp only [eraseOpt?, Option.some.injEq] at hd
      subst hd
      rw [evalAlts_nil] at heval
      cases heval
    | some dc =>
      rw [hdEq] at hd
      unfold eraseOpt? at hd
      cases hdc : eraseCode? P plan minFuel false fv sv cn dc with
      | none => simp [hdc] at hd
      | some dc' =>
        simp only [hdc, Option.map_some, Option.some.injEq] at hd
        subst hd
        rw [evalAlts_nil] at heval ⊢
        have hdcSize : dc.size = Code.optSize d := by rw [hdEq]; rfl
        exact eval_step hProg ih hk ρ ρ' J J' dc dc' fv sv cn v hdc henv hJ heval
  | .mk key' body :: rest =>
    unfold eraseAlts? at ha
    cases hb : eraseCode? P plan minFuel false fv sv cn body with
    | none => simp [hb] at ha
    | some body' =>
      cases hr : eraseAlts? P plan minFuel false fv sv cn rest with
      | none => simp [hb, hr] at ha
      | some rest' =>
        simp only [hb, hr, Option.some.injEq] at ha
        subst ha
        rw [evalAlts_cons] at heval ⊢
        split at heval
        · rename_i hkeq
          simp only [hkeq, ↓reduceIte]
          exact eval_step hProg ih hk ρ ρ' J J' body body' fv sv cn v hb henv hJ heval
        · rename_i hkne
          simp only [hkne, ↓reduceIte]
          have hbodyPos : 0 < body.size := Code.size_pos body
          exact evalAlts_step hProg ih hk ρ ρ' J J' key rest rest' d d' fv sv cn v hr hd henv hJ heval
termination_by Code.altsSize alts + Code.optSize d + jweight J + 1
decreasing_by
  all_goals simp_wf
  all_goals try simp only [Code.altsSize]
  all_goals omega

end

/-- Master strong-induction theorem over all clocks `k ≤ minFuel`. -/
theorem fuelErase_master (hProg : eraseProgram? P plan minFuel false = some P')
    (k : Nat) : ClockIH P P' plan minFuel k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro j hj hjMin
    have ihJ : ClockIH P P' plan minFuel j := ih j hj
    refine ⟨?_, ?_, ?_⟩
    · intro f vs v hnone heval
      exact evalCall_step_none hProg ihJ hjMin hnone heval
    · intro f spec vs v hsome heval F hFj
      exact evalCall_step_some hProg ihJ hjMin hsome heval hFj
    · intro ρ ρ' J J' c c' fv sv cn v her henv hJ heval
      exact eval_step hProg ihJ hjMin ρ ρ' J J' c c' fv sv cn v her henv hJ heval

end InnerInduction

/-- **Headline Theorem 1 (Exact Unconditional Backward Soundness)**:
For any certified fuel-erased program `eraseProgram? P plan minFuel false = some P'`,
any non-erased entrypoint `f` (`plan.get? f = none`), and any clock `k ≤ minFuel`
(e.g. `minFuel = 2^39`, discharged by Formal Aiur's `rows.length ≤ 2^39` bound):
evaluating `P'` to `.ok v` implies the **unmodified** original program `P` evaluates
to `.ok v` with the exact same arguments and clock. -/
theorem evalCall_fuelErase_exact {P P' : Program} {plan : FuelPlan} {minFuel : Nat}
    (hProg : eraseProgram? P plan minFuel false = some P')
    {k : Nat} (hk : k ≤ minFuel)
    {f : FunId} (hnotErased : plan.get? f = none)
    {vs : List Val} {v : Val}
    (heval : evalCall P' k f vs = .ok v) :
    evalCall P k f vs = .ok v :=
  (fuelErase_master hProg (k + 1) k (Nat.lt_succ_self k) hk).1
    f vs v hnotErased heval

/-- **Headline Theorem 2 (Per-SCC Universal Fuel-Monotonicity Soundness)**:
For any fuel-erased function `f` (`plan.get? f = some spec`) and any clock `k ≤ minFuel`,
evaluating `P'` on stripped arguments `vs` to `.ok v` implies that for **every**
`F ≥ k`, the original program `P` evaluates `f` on `insertAt spec.slot (.lit (.nat F)) vs`
to `.ok v`. -/
theorem evalCall_fuelErase_erased {P P' : Program} {plan : FuelPlan} {minFuel : Nat}
    (hProg : eraseProgram? P plan minFuel false = some P')
    {k : Nat} (hk : k ≤ minFuel)
    {f : FunId} {spec : FuelSpec} (hsome : plan.get? f = some spec)
    {vs : List Val} {v : Val}
    (heval : evalCall P' k f vs = .ok v) :
    ∀ F : Nat, k ≤ F → evalCall P k f (insertAt spec.slot (.lit (.nat F)) vs) = .ok v :=
  (fuelErase_master hProg (k + 1) k (Nat.lt_succ_self k) hk).2.1
    f spec vs v hsome heval

/-! ### 4b. Conditional Forward Soundness (`k ≤ minFuel`) -/

theorem lookupJ_of_JStackRel_fwd {P : Program} {plan : FuelPlan} {minFuel k : Nat} {j : JoinId} :
    ∀ {J J' : List JEntry} {e : JEntry} {rest : List JEntry},
      JStackRel P plan minFuel k J J' →
      lookupJ j J = some (e, rest) →
      ∃ e' rest', lookupJ j J' = some (e', rest') ∧
        JEntryRel P plan minFuel k e e' ∧ JStackRel P plan minFuel k rest rest'
  | [], [], _, _, _, h => by simp [lookupJ] at h
  | e :: J, e' :: J', _, _, hrel, h => by
    cases hrel with
    | cons he hrest =>
      simp only [lookupJ] at h ⊢
      by_cases hid : e.id = j
      · have hid' : e'.id = j := he.1.symm.trans hid
        simp only [hid, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨e', J', by simp [hid'], he, hrest⟩
      · have hid' : e'.id ≠ j := fun h' => hid (he.1.trans h')
        simp only [hid, ↓reduceIte] at h
        simp only [hid', ↓reduceIte]
        exact lookupJ_of_JStackRel_fwd hrest h

section ForwardInduction

set_option linter.unusedSectionVars false

variable {P P' : Program} {plan : FuelPlan} {minFuel : Nat}

/-- Outer strong-induction hypothesis for conditional forward simulation on clocks strictly below `k`. -/
abbrev ClockIHFwd (P P' : Program) (plan : FuelPlan) (minFuel : Nat) (k : Nat) : Prop :=
  ∀ j < k, j ≤ minFuel →
    (∀ f vs v, plan.get? f = none → evalCall P j f vs = .ok v → evalCall P' j f vs = .ok v) ∧
    (∀ f spec vs v, plan.get? f = some spec →
      ∀ F, j ≤ F → evalCall P j f (insertAt spec.slot (.lit (.nat F)) vs) = .ok v →
      evalCall P' j f vs = .ok v) ∧
    (∀ ρ ρ' J J' c c' fv sv cn v,
      eraseCode? P plan minFuel false fv sv cn c = some c' →
      EnvRel j minFuel fv sv cn ρ ρ' →
      JStackRel P plan minFuel j J J' →
      eval P j ρ J c = .ok v →
      eval P' j ρ' J' c' = .ok v)

theorem evalCall_step_none_fwd (hProg : eraseProgram? P plan minFuel false = some P')
    (hdom : ∀ f fd, P.fun? f = some fd → f < P.size)
    {k : Nat} (ih : ClockIHFwd P P' plan minFuel k) (hk : k ≤ minFuel)
    {f : FunId} {vs : List Val} {v : Val}
    (hnone : plan.get? f = none) (heval : evalCall P k f vs = .ok v) :
    evalCall P' k f vs = .ok v := by
  rw [evalCall_eq] at heval
  cases hPf : P.fun? f with
  | none => rw [hPf] at heval; cases heval
  | some fd =>
    rw [hPf] at heval
    simp only [Result.ofOption, Result.bind_ok, callFun] at heval
    obtain ⟨fd', hPf', hEf⟩ := eraseProgram?_spec_fwd hProg hdom hPf
    unfold eraseFun? at hEf
    rw [hnone] at hEf
    cases hbody : eraseCode? P plan minFuel false [] [] [] fd.body with
    | none => simp [hbody] at hEf
    | some body' =>
      simp only [hbody, Option.map_some, Option.some.injEq] at hEf
      subst hEf
      rw [evalCall_of P' k hPf']
      unfold callFun
      split at heval
      · rename_i hlen
        simp only [hlen, ↓reduceIte]
        cases k with
        | zero => simp [later] at heval
        | succ j =>
          simp only [later] at heval ⊢
          have env0 : EnvRel j minFuel [] [] []
              (bindAll .leaf (fd.params.map (·.1)) vs) (bindAll .leaf (fd.params.map (·.1)) vs) := by
            refine ⟨fun _ _ => rfl, fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
          exact (ih j (by omega) (by omega)).2.2 _ _ [] [] fd.body body' [] [] [] v
            hbody env0 .nil heval
      · cases heval

theorem evalCall_step_some_fwd (hProg : eraseProgram? P plan minFuel false = some P')
    (hdom : ∀ f fd, P.fun? f = some fd → f < P.size)
    {k : Nat} (ih : ClockIHFwd P P' plan minFuel k) (hk : k ≤ minFuel)
    {f : FunId} {spec : FuelSpec} {vs : List Val} {v : Val}
    (hsome : plan.get? f = some spec) {F : Nat} (hFk : k ≤ F)
    (heval : evalCall P k f (insertAt spec.slot (.lit (.nat F)) vs) = .ok v) :
    evalCall P' k f vs = .ok v := by
  rw [evalCall_eq] at heval
  cases hPf : P.fun? f with
  | none => rw [hPf] at heval; cases heval
  | some fd =>
    rw [hPf] at heval
    simp only [Result.ofOption, Result.bind_ok, callFun] at heval
    obtain ⟨fd', hPf', hEf⟩ := eraseProgram?_spec_fwd hProg hdom hPf
    unfold eraseFun? at hEf
    rw [hsome] at hEf
    cases hnd : varsNodup (fd.params.map (·.1)) with
    | false => simp [hnd] at hEf
    | true =>
      simp only [hnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEf
      cases hparam : fd.params[spec.slot]? with
      | none => simp [hparam] at hEf
      | some p =>
        rcases p with ⟨pFuel, pRep⟩
        simp only [hparam] at hEf
        cases hbody : eraseCode? P plan minFuel false [pFuel]
            (match spec.mode with | .peel => [pFuel] | .pass => []) [] fd.body with
        | none => simp [hbody] at hEf
        | some body' =>
          simp only [hbody, Option.map_some, Option.some.injEq] at hEf
          subst hEf
          rw [evalCall_of P' k hPf']
          unfold callFun
          split at heval
          · rename_i hlenIns
            have hslotLt : spec.slot < fd.params.length :=
              (List.getElem?_eq_some_iff.mp hparam).1
            have hremLen : (removeAt spec.slot fd.params).length + 1 = fd.params.length :=
              removeAt_length hslotLt
            have hinsLen : (insertAt spec.slot (.lit (.nat F)) vs).length = vs.length + 1 :=
              insertAt_length_eq
            have hlen : vs.length = (removeAt spec.slot fd.params).length := by omega
            simp only [hlen, ↓reduceIte]
            cases k with
            | zero => simp [later] at heval
            | succ j =>
              simp only [later] at heval ⊢
              obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
              have hnodup : (fd.params.map (·.1)).Nodup := varsNodup_iff.mp hnd
              have hslotLtM : spec.slot < (fd.params.map (·.1)).length := by
                simpa using hslotLt
              have hpM : (fd.params.map (·.1))[spec.slot]? = some pFuel := by
                simp [List.getElem?_map, hparam]
              have hlenM : vs.length = (removeAt spec.slot (fd.params.map (·.1))).length := by
                rw [removeAt_map, List.length_map]; exact hlen
              obtain ⟨hgetFuel, hagree⟩ := bindAll_insertAt_rel hnodup hslotLtM hpM hlenM
                (m := .leaf) (m' := .leaf) (fun _ _ => rfl)
              rw [removeAt_map] at hagree
              have henv : EnvRel j minFuel [pFuel]
                  (match spec.mode with | .peel => [pFuel] | .pass => []) []
                  (bindAll .leaf (fd.params.map (·.1)) (insertAt spec.slot (.lit (.nat (F' + 1))) vs))
                  (bindAll .leaf ((removeAt spec.slot fd.params).map (·.1)) vs) := by
                refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun _ _ hc => by cases hc⟩
                · exact hagree x (by simpa using hx)
                · simp only [List.mem_singleton] at hx; subst hx
                  exact ⟨F' + 1, hgetFuel, by omega⟩
                · cases hmode : spec.mode with
                  | pass => simp [hmode] at hx
                  | peel =>
                    simp only [hmode, List.mem_singleton] at hx; subst hx
                    exact ⟨F', hgetFuel, by omega⟩
              exact (ih j (by omega) (by omega)).2.2 _ _ [] [] fd.body body' [pFuel]
                (match spec.mode with | .peel => [pFuel] | .pass => []) [] v
                hbody henv .nil heval
          · cases heval

mutual

theorem eval_step_fwd (hProg : eraseProgram? P plan minFuel false = some P')
    (hdom : ∀ f fd, P.fun? f = some fd → f < P.size)
    {k : Nat} (ih : ClockIHFwd P P' plan minFuel k) (hk : k ≤ minFuel)
    (ρ ρ' : Env) (J J' : List JEntry) (c c' : Code)
    (fv sv : List Var) (cn : List (Var × Nat)) (v : Val)
    (her : eraseCode? P plan minFuel false fv sv cn c = some c')
    (henv : EnvRel k minFuel fv sv cn ρ ρ')
    (hJ : JStackRel P plan minFuel k J J')
    (heval : eval P k ρ J c = .ok v) :
    eval P' k ρ' J' c' = .ok v := by
  obtain ⟨hknown, hctors, _, _, _⟩ := eraseProgram?_spec hProg
  match c with
  | .bind y r rest =>
    cases r with
    | call g as =>
      unfold eraseCode? at her
      cases hpl : plan.get? g with
      | none =>
        simp only [hpl] at her
        split at her
        · rename_i hfree
          set cn' :=
            if as.isEmpty then
              match constNatFunVal? P g with
              | some c =>
                if minFuel ≤ c then (y, c) :: eraseAssoc y cn else eraseAssoc y cn
              | none => eraseAssoc y cn
            else eraseAssoc y cn
          cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) cn' rest with
          | none => simp [hrest] at her
          | some rest' =>
            simp only [hrest, Option.map_some, Option.some.injEq] at her
            subst her
            rw [eval_bindCall] at heval ⊢
            obtain ⟨vs, hvsO, hcallCont⟩ := result_bind_ok_inv heval
            have hvs := result_ofOption_ok_inv hvsO
            obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv hcallCont
            rw [← evalArgs_of_envRel henv hfree, hvs]
            simp only [Result.ofOption, Result.bind_ok]
            have hcallP' : evalCall P' k g vs = .ok val :=
              evalCall_step_none_fwd hProg hdom ih hk hpl hval
            rw [hcallP']
            simp only [Result.bind_ok]
            have henv' : EnvRel k minFuel (eraseVar y fv) (eraseVar y sv) cn'
                (ρ.insert y val) (ρ'.insert y val) := by
              dsimp only [cn']
              cases has : as with
              | cons _ _ =>
                simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
                exact henv.insert_data y val
              | nil =>
                simp only [List.isEmpty_nil, ↓reduceIte]
                cases hcf : constNatFunVal? P g with
                | none => exact henv.insert_data y val
                | some c =>
                  by_cases hcMin : minFuel ≤ c
                  · simp only [hcMin, ↓reduceIte]
                    rw [has] at hvs
                    simp only [evalArgs, Option.some.injEq] at hvs
                    subst hvs
                    have hvalEq : val = .lit (.nat c) := evalCall_constNatFunVal hcf hval
                    subst hvalEq
                    exact henv.insert_constNat y c hcMin
                  · simp only [hcMin, ↓reduceIte]
                    exact henv.insert_data y val
            exact eval_step_fwd hProg hdom ih hk (ρ.insert y val) (ρ'.insert y val) J J' rest rest'
              (eraseVar y fv) (eraseVar y sv) cn' v hrest henv' hJ hcont
        · cases her
      | some spec =>
        simp only [hpl] at her
        cases hget : as[spec.slot]? with
        | none => simp [hget] at her
        | some aFuel =>
          simp only [hget] at her
          split at her
          · rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            obtain ⟨hFuelOk, hRestFree⟩ := hcond
            cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest with
            | none => simp [hrest] at her
            | some rest' =>
              simp only [hrest, Option.map_some, Option.some.injEq] at her
              subst her
              rw [eval_bindCall] at heval ⊢
              obtain ⟨vsFull, hvsO, hcallCont⟩ := result_bind_ok_inv heval
              have hvsFull := result_ofOption_ok_inv hvsO
              obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv hcallCont
              obtain ⟨F, haEval, hFk⟩ := validFuelArg_eval hk henv hFuelOk
              obtain ⟨hvsRem, hvsEq⟩ := evalArgs_split_at hget haEval hvsFull
              rw [← evalArgs_of_envRel henv hRestFree, hvsRem]
              simp only [Result.ofOption, Result.bind_ok]
              rw [hvsEq] at hval
              rw [evalCall_step_some_fwd hProg hdom ih hk hpl hFk hval]
              simp only [Result.bind_ok]
              exact eval_step_fwd hProg hdom ih hk (ρ.insert y val) (ρ'.insert y val) J J' rest rest'
                (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) v hrest (henv.insert_data y val) hJ hcont
          · cases her
    | arg a =>
      cases a with
      | var z =>
        unfold eraseCode? at her
        dsimp only at her
        split at her
        · rename_i hzFv
          simp only [List.contains_iff_mem] at hzFv
          rw [eval_bind_arg] at heval
          by_cases hzSv : sv.contains z = true
          · simp only [hzSv, ↓reduceIte] at her
            obtain ⟨F, hgetZ, hFk⟩ := henv.2.2.1 z (List.contains_iff_mem.mp hzSv)
            have harg : evalRhs P ρ (.arg (.var z)) = .ok (.lit (.nat (F + 1))) := by
              simp [evalRhs_arg, Arg.eval, hgetZ, Result.ofOption]
            rw [harg] at heval
            simp only [Result.bind_ok] at heval
            exact eval_step_fwd hProg hdom ih hk (ρ.insert y (.lit (.nat (F + 1)))) ρ' J J' rest c'
              (y :: fv) (y :: sv) (eraseAssoc y cn) v her (henv.insert_succ y F hFk) hJ heval
          · simp only [hzSv, Bool.false_eq_true, ↓reduceIte] at her
            obtain ⟨F, hgetZ, hFk⟩ := henv.2.1 z hzFv
            have harg : evalRhs P ρ (.arg (.var z)) = .ok (.lit (.nat F)) := by
              simp [evalRhs_arg, Arg.eval, hgetZ, Result.ofOption]
            rw [harg] at heval
            simp only [Result.bind_ok] at heval
            exact eval_step_fwd hProg hdom ih hk (ρ.insert y (.lit (.nat F))) ρ' J J' rest c'
              (y :: fv) (eraseVar y sv) (eraseAssoc y cn) v her (henv.insert_fuel y F hFk) hJ heval
        · rename_i hzNotFv
          have hzNot : z ∉ fv := by simpa [List.contains_iff_mem] using hzNotFv
          cases hlu : lookupAssoc z cn with
          | none =>
            rw [hlu] at her; dsimp only at her
            cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest with
            | none => rw [hrest] at her; simp at her
            | some rest' =>
              rw [hrest] at her; simp only [Option.map_some, Option.some.injEq] at her
              subst her
              rw [eval_bind_arg] at heval ⊢
              obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv heval
              have hrhs : evalRhs P ρ (.arg (.var z)) = evalRhs P' ρ' (.arg (.var z)) :=
                evalRhs_of_envRel hknown hctors henv (by simp [rhsFreeOf, argFreeOf, hzNot])
              rw [← hrhs, hval]
              simp only [Result.bind_ok]
              exact eval_step_fwd hProg hdom ih hk (ρ.insert y val) (ρ'.insert y val) J J' rest rest'
                (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) v hrest (henv.insert_data y val) hJ hcont
          | some cVal =>
            rw [hlu] at her; dsimp only at her
            cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) ((y, cVal) :: eraseAssoc y cn) rest with
            | none => rw [hrest] at her; simp at her
            | some rest' =>
              rw [hrest] at her; simp only [Option.map_some, Option.some.injEq] at her
              subst her
              obtain ⟨hgetZ, hcMin⟩ := henv.2.2.2 z cVal hlu
              rw [eval_bind_arg] at heval ⊢
              have hrhs : evalRhs P ρ (.arg (.var z)) = evalRhs P' ρ' (.arg (.var z)) :=
                evalRhs_of_envRel hknown hctors henv (by simp [rhsFreeOf, argFreeOf, hzNot])
              have hvalEq : evalRhs P ρ (.arg (.var z)) = .ok (.lit (.nat cVal)) := by
                simp [evalRhs_arg, Arg.eval, hgetZ, Result.ofOption]
              rw [hvalEq] at heval
              rw [← hrhs, hvalEq]
              simp only [Result.bind_ok] at heval ⊢
              exact eval_step_fwd hProg hdom ih hk (ρ.insert y (.lit (.nat cVal))) (ρ'.insert y (.lit (.nat cVal))) J J' rest rest'
                (eraseVar y fv) (eraseVar y sv) ((y, cVal) :: eraseAssoc y cn) v hrest
                (henv.insert_constNat y cVal hcMin) hJ heval
      | lit l =>
        cases l with
        | nat cVal =>
          unfold eraseCode? at her
          dsimp only at her
          by_cases hcMin : minFuel ≤ cVal
          · simp only [hcMin, ↓reduceIte] at her
            cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) ((y, cVal) :: eraseAssoc y cn) rest with
            | none => rw [hrest] at her; simp at her
            | some rest' =>
              rw [hrest] at her; simp only [Option.map_some, Option.some.injEq] at her
              subst her
              rw [eval_bind_arg] at heval ⊢
              simp only [evalRhs_arg, Arg.eval, Result.ofOption, Result.bind_ok] at heval ⊢
              exact eval_step_fwd hProg hdom ih hk (ρ.insert y (.lit (.nat cVal))) (ρ'.insert y (.lit (.nat cVal))) J J' rest rest'
                (eraseVar y fv) (eraseVar y sv) ((y, cVal) :: eraseAssoc y cn) v hrest
                (henv.insert_constNat y cVal hcMin) hJ heval
          · simp only [hcMin, ↓reduceIte] at her
            cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest with
            | none => rw [hrest] at her; simp at her
            | some rest' =>
              rw [hrest] at her; simp only [Option.map_some, Option.some.injEq] at her
              subst her
              rw [eval_bind_arg] at heval ⊢
              simp only [evalRhs_arg, Arg.eval, Result.ofOption, Result.bind_ok] at heval ⊢
              exact eval_step_fwd hProg hdom ih hk (ρ.insert y (.lit (.nat cVal))) (ρ'.insert y (.lit (.nat cVal))) J J' rest rest'
                (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) v hrest
                (henv.insert_data y (.lit (.nat cVal))) hJ heval
        | str s =>
          unfold eraseCode? at her
          dsimp only at her
          cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest with
          | none => rw [hrest] at her; simp at her
          | some rest' =>
            rw [hrest] at her; simp only [Option.map_some, Option.some.injEq] at her
            subst her
            rw [eval_bind_arg] at heval ⊢
            simp only [evalRhs_arg, Arg.eval, Result.ofOption, Result.bind_ok] at heval ⊢
            exact eval_step_fwd hProg hdom ih hk (ρ.insert y (.lit (.str s))) (ρ'.insert y (.lit (.str s))) J J' rest rest'
              (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) v hrest
              (henv.insert_data y (.lit (.str s))) hJ heval
      | erased =>
        unfold eraseCode? at her
        dsimp only at her
        cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest with
        | none => rw [hrest] at her; simp at her
        | some rest' =>
          rw [hrest] at her; simp only [Option.map_some, Option.some.injEq] at her
          subst her
          rw [eval_bind_arg] at heval ⊢
          simp only [evalRhs_arg, Arg.eval, Result.ofOption, Result.bind_ok] at heval ⊢
          exact eval_step_fwd hProg hdom ih hk (ρ.insert y .erased) (ρ'.insert y .erased) J J' rest rest'
            (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) v hrest
            (henv.insert_data y .erased) hJ heval
    | ctor ci as =>
      unfold eraseCode? at her
      dsimp only at her
      split at her
      · rename_i hfree
        cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest with
        | none => rw [hrest] at her; simp at her
        | some rest' =>
          rw [hrest] at her; simp only [Option.map_some, Option.some.injEq] at her
          subst her
          rw [eval_bind_ctor] at heval ⊢
          obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv heval
          have hrhs : evalRhs P ρ (.ctor ci as) = evalRhs P' ρ' (.ctor ci as) :=
            evalRhs_of_envRel hknown hctors henv (by simpa [rhsFreeOf] using hfree)
          rw [← hrhs, hval]
          simp only [Result.bind_ok]
          exact eval_step_fwd hProg hdom ih hk (ρ.insert y val) (ρ'.insert y val) J J' rest rest'
            (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) v hrest (henv.insert_data y val) hJ hcont
      · cases her
    | proj x kC i =>
      unfold eraseCode? at her
      dsimp only at her
      split at her
      · rename_i hcond
        simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hcond
        obtain ⟨⟨hi0, hxSv⟩, hkSucc⟩ := hcond
        subst hi0
        obtain ⟨F, hgetX, hFk⟩ := henv.2.2.1 x hxSv
        rw [eval_bind_proj] at heval
        have hproj : evalRhs P ρ (.proj x kC 0) = .ok (.lit (.nat F)) := by
          simp [evalRhs_proj, hgetX, Result.ofOption, projVal, Val.asCtor, hkSucc]
        rw [hproj] at heval
        simp only [Result.bind_ok] at heval
        exact eval_step_fwd hProg hdom ih hk (ρ.insert y (.lit (.nat F))) ρ' J J' rest c'
          (y :: fv) (eraseVar y sv) (eraseAssoc y cn) v her (henv.insert_fuel y F hFk) hJ heval
      · split at her
        · rename_i hfree
          cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest with
          | none => rw [hrest] at her; simp at her
          | some rest' =>
            rw [hrest] at her; simp only [Option.map_some, Option.some.injEq] at her
            subst her
            rw [eval_bind_proj] at heval ⊢
            obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv heval
            have hrhs : evalRhs P ρ (.proj x kC i) = evalRhs P' ρ' (.proj x kC i) :=
              evalRhs_of_envRel hknown hctors henv (by simpa [rhsFreeOf] using hfree)
            rw [← hrhs, hval]
            simp only [Result.bind_ok]
            exact eval_step_fwd hProg hdom ih hk (ρ.insert y val) (ρ'.insert y val) J J' rest rest'
              (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) v hrest (henv.insert_data y val) hJ hcont
        · cases her
    | prim op as =>
      unfold eraseCode? at her
      dsimp only at her
      by_cases hdrop : isDropFuelSub sv op as = true
      · simp only [hdrop, ↓reduceIte] at her
        cases op with
        | natSub =>
          cases as with
          | nil => simp [isDropFuelSub] at hdrop
          | cons a1 t1 =>
            cases a1 with
            | var x =>
              cases t1 with
              | nil => simp [isDropFuelSub] at hdrop
              | cons a2 t2 =>
                cases a2 with
                | lit l2 =>
                  cases l2 with
                  | nat n2 =>
                    cases n2 with
                    | zero => simp [isDropFuelSub] at hdrop
                    | succ m2 =>
                      cases m2 with
                      | zero =>
                        cases t2 with
                        | nil =>
                          have hxSv : x ∈ sv :=
                            List.contains_iff_mem.mp (by simpa [isDropFuelSub] using hdrop)
                          obtain ⟨F, hgetX, hFk⟩ := henv.2.2.1 x hxSv
                          rw [eval_bind_prim] at heval
                          have hsub : evalRhs P ρ (.prim .natSub [.var x, .lit (.nat 1)]) = .ok (.lit (.nat F)) := by
                            have hsem : Lam.Prim.sem .natSub [F + 1, 1] = some (Src.PrimResult.nat F) := rfl
                            simp [evalRhs_prim, evalArgs, Arg.eval, hgetX, Result.ofOption, primResult,
                              natArgs, hsem]
                          rw [hsub] at heval
                          simp only [Result.bind_ok] at heval
                          exact eval_step_fwd hProg hdom ih hk (ρ.insert y (.lit (.nat F))) ρ' J J' rest c'
                            (y :: fv) (eraseVar y sv) (eraseAssoc y cn) v her (henv.insert_fuel y F hFk) hJ heval
                        | cons _ _ => simp [isDropFuelSub] at hdrop
                      | succ _ => simp [isDropFuelSub] at hdrop
                  | str _ => simp [isDropFuelSub] at hdrop
                | var _ | erased => simp [isDropFuelSub] at hdrop
            | lit _ | erased => simp [isDropFuelSub] at hdrop
        | natPred =>
          cases as with
          | nil => simp [isDropFuelSub] at hdrop
          | cons a1 t1 =>
            cases a1 with
            | var x =>
              cases t1 with
              | nil =>
                have hxSv : x ∈ sv :=
                  List.contains_iff_mem.mp (by simpa [isDropFuelSub] using hdrop)
                obtain ⟨F, hgetX, hFk⟩ := henv.2.2.1 x hxSv
                rw [eval_bind_prim] at heval
                have hpred : evalRhs P ρ (.prim .natPred [.var x]) = .ok (.lit (.nat F)) := by
                  have hsem : Lam.Prim.sem .natPred [F + 1] = some (Src.PrimResult.nat F) := rfl
                  simp [evalRhs_prim, evalArgs, Arg.eval, hgetX, Result.ofOption, primResult,
                    natArgs, hsem]
                rw [hpred] at heval
                simp only [Result.bind_ok] at heval
                exact eval_step_fwd hProg hdom ih hk (ρ.insert y (.lit (.nat F))) ρ' J J' rest c'
                  (y :: fv) (eraseVar y sv) (eraseAssoc y cn) v her (henv.insert_fuel y F hFk) hJ heval
              | cons _ _ => simp [isDropFuelSub] at hdrop
            | lit _ | erased => simp [isDropFuelSub] at hdrop
        | _ => simp [isDropFuelSub] at hdrop
      · simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at her
        have hFallback : ∀ (op' : Lam.Prim) (rest0 : Code),
            (if as.all (argFreeOf fv) then
              (eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest0).map
                (.bind y (.prim op' as))
            else none) = some c' →
            rest0.size ≤ rest.size →
            eval P k ρ J (.bind y (.prim op' as) rest0) = .ok v →
            eval P' k ρ' J' c' = .ok v := by
          intro op' rest0 hfbE hsz heval0
          split at hfbE
          · rename_i hfree
            cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest0 with
            | none => rw [hrest] at hfbE; simp at hfbE
            | some rest' =>
              rw [hrest] at hfbE; simp only [Option.map_some, Option.some.injEq] at hfbE
              subst hfbE
              rw [eval_bind_prim] at heval0 ⊢
              obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv heval0
              have hrhs : evalRhs P ρ (.prim op' as) = evalRhs P' ρ' (.prim op' as) :=
                evalRhs_of_envRel hknown hctors henv (by simpa [rhsFreeOf] using hfree)
              rw [← hrhs, hval]
              simp only [Result.bind_ok]
              exact eval_step_fwd hProg hdom ih hk (ρ.insert y val) (ρ'.insert y val) J J' rest0 rest'
                (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) v hrest (henv.insert_data y val) hJ hcont
          · cases hfbE
        cases op with
        | natBeq =>
          generalize hrestEq : rest = restVal
          cases restVal with
          | case b' alts d =>
            rw [hrestEq] at her
            dsimp only at her
            by_cases hcond : (y == b' && isSuccEqZero sv as) = true
            · simp only [hcond, ↓reduceIte] at her
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              obtain ⟨rfl, hvar⟩ := hcond
              cases hci : boolFalseCtor? P with
              | none => rw [hci] at her; simp at her
              | some ci =>
                rw [hci] at her; dsimp only at her
                split at her
                · cases her
                · rename_i falseBody hsel
                  cases hfb : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) falseBody with
                  | none => rw [hfb] at her; simp at her
                  | some fb' =>
                    rw [hfb] at her; simp only [Option.map_some, Option.some.injEq] at her
                    subst her
                    obtain ⟨_, hboolVal, har⟩ := boolFalseCtor?_spec hci
                    have hneq : evalRhs P ρ (.prim .natBeq as) = .ok (.ctor ci []) := by
                      unfold isSuccEqZero at hvar
                      cases hnv : natEqZeroVar? as with
                      | none => rw [hnv] at hvar; simp at hvar
                      | some x =>
                        rw [hnv] at hvar; dsimp only at hvar
                        simp only [List.contains_iff_mem] at hvar
                        obtain ⟨F, hgetX, _⟩ := henv.2.2.1 x hvar
                        unfold natEqZeroVar? at hnv
                        split at hnv
                        · simp only [Option.some.injEq] at hnv; subst hnv
                          have hsem : Lam.Prim.sem .natBeq [F + 1, 0] = some (Src.PrimResult.bool false) := rfl
                          simp [evalRhs_prim, evalArgs, Arg.eval, hgetX, Result.ofOption, primResult,
                            natArgs, hsem, hboolVal]
                        · simp only [Option.some.injEq] at hnv; subst hnv
                          have hsem : Lam.Prim.sem .natBeq [0, F + 1] = some (Src.PrimResult.bool false) := rfl
                          simp [evalRhs_prim, evalArgs, Arg.eval, hgetX, Result.ofOption, primResult,
                            natArgs, hsem, hboolVal]
                        · cases hnv
                    rw [hrestEq] at heval
                    rw [eval_bind_prim, hneq] at heval
                    simp only [Result.bind_ok] at heval
                    rw [eval_case, Src.NatMap.get?_insert_self] at heval
                    simp only [Result.ofOption, Result.bind_ok, Val.asCtor] at heval
                    rw [evalAlts_of_selectAlt hsel] at heval
                    rw [eval_bind_ctor]
                    have hctor : evalRhs P' ρ' (.ctor ci []) = .ok (.ctor ci []) := by
                      simp [evalRhs_ctor, evalArgs, Result.ofOption, har]
                    rw [hctor]
                    simp only [Result.bind_ok]
                    have hlt : falseBody.size < rest.size := by
                      have hs := selectAlt_size_le hsel
                      rw [hrestEq]; simp only [Code.size]; omega
                    exact eval_step_fwd hProg hdom ih hk (ρ.insert y (.ctor ci [])) (ρ'.insert y (.ctor ci [])) J J'
                      falseBody fb' (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) v hfb
                      (henv.insert_data y (.ctor ci [])) hJ heval
            · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at her
              exact hFallback .natBeq (.case b' alts d) her (by simp [hrestEq]) (by rw [← hrestEq]; exact heval)
          | _ =>
            rw [hrestEq] at her
            dsimp only at her
            exact hFallback .natBeq _ her (by simp [hrestEq]) (by rw [← hrestEq]; exact heval)
        | _ =>
          dsimp only at her
          exact hFallback _ rest her (Nat.le_refl _) heval
  | .jp j ps isRec b rest =>
    unfold eraseCode? at her
    cases hb : eraseCode? P plan minFuel false (eraseVars ps fv) (eraseVars ps sv) (eraseAssocs ps cn) b with
    | none => simp [hb] at her
    | some b' =>
      cases hrest : eraseCode? P plan minFuel false fv sv cn rest with
      | none => simp [hb, hrest] at her
      | some rest' =>
        simp only [hb, hrest, Option.some.injEq] at her
        subst her
        rw [eval_jp] at heval ⊢
        have heRel : JEntryRel P plan minFuel k
            { id := j, charged := false, env := ρ, params := ps, body := b, isRec := isRec }
            { id := j, charged := false, env := ρ', params := ps, body := b', isRec := isRec } :=
          ⟨rfl, rfl, rfl, rfl, fv, sv, cn, hb, henv⟩
        exact eval_step_fwd hProg hdom ih hk ρ ρ' _ _ rest rest' fv sv cn v hrest henv (.cons heRel hJ) heval
  | .jmp j as =>
    unfold eraseCode? at her
    split at her
    · rename_i hfree
      simp only [Option.some.injEq] at her
      subst her
      rw [eval_jmp] at heval ⊢
      obtain ⟨p, hpO, hrestEval⟩ := result_bind_ok_inv heval
      have hp := result_ofOption_ok_inv hpO
      rcases p with ⟨e, rest⟩
      obtain ⟨vs, hvsO, hjump⟩ := result_bind_ok_inv hrestEval
      have hvs := result_ofOption_ok_inv hvsO
      obtain ⟨e', rest', hlu', heRel, hrestRel⟩ := lookupJ_of_JStackRel_fwd hJ hp
      rw [hlu', ← evalArgs_of_envRel henv hfree, hvs]
      simp only [Result.ofOption, Result.bind_ok]
      unfold jumpTo at hjump ⊢
      rw [← heRel.2.2.1, ← heRel.2.1]
      split at hjump
      · rename_i hlen
        simp only [hlen, ↓reduceIte]
        rcases heRel with ⟨h1, h2, h3, h4, fvJ, svJ, cnJ, hbJ, henvJ⟩
        have hlenE : e.params.length = vs.length := hlen.symm
        by_cases hch : e.charged = true
        · simp only [hch, ↓reduceIte] at hjump ⊢
          cases k with
          | zero => simp [later] at hjump
          | succ k0 =>
            simp only [later] at hjump ⊢
            have henvJ0 := (henvJ.mono_k (k' := k0) (by omega)).bindAll_data hlenE
            have hJ0 := (JStackRel.after ⟨h1, h2, h3, h4, fvJ, svJ, cnJ, hbJ, henvJ⟩ hrestRel).mono_k
              (k' := k0) (by omega)
            exact (ih k0 (by omega) (by omega)).2.2 _ _ _ _ e.body e'.body
              (eraseVars e.params fvJ) (eraseVars e.params svJ) (eraseAssocs e.params cnJ) v
              hbJ henvJ0 hJ0 hjump
        · simp only [hch, Bool.false_eq_true, ↓reduceIte] at hjump ⊢
          have heChFalse : e.charged = false := Bool.eq_false_iff.mpr hch
          have hlt : e.body.size + jweight (e.after rest) < (Code.jmp j as).size + jweight J := by
            have := jump_measure hp heChFalse
            simp only [Code.size] at this ⊢
            exact this
          have henvJ0 := henvJ.bindAll_data hlenE
          have hJ0 := JStackRel.after ⟨h1, h2, h3, h4, fvJ, svJ, cnJ, hbJ, henvJ⟩ hrestRel
          exact eval_step_fwd hProg hdom ih hk _ _ _ _ e.body e'.body
            (eraseVars e.params fvJ) (eraseVars e.params svJ) (eraseAssocs e.params cnJ) v
            hbJ henvJ0 hJ0 hjump
      · cases hjump
    · cases her
  | .case x alts d =>
    unfold eraseCode? at her
    split at her
    · rename_i hxSv
      simp only [List.contains_iff_mem] at hxSv
      cases hkSucc : P.known.natSucc with
      | none => rw [hkSucc] at her; simp at her
      | some kSucc =>
        rw [hkSucc] at her; dsimp only at her
        split at her
        · cases her
        · rename_i succBody hsel
          obtain ⟨F, hgetX, _⟩ := henv.2.2.1 x hxSv
          rw [eval_case, hgetX] at heval
          simp only [Result.ofOption, Result.bind_ok, Val.asCtor, hkSucc, Option.map_some] at heval
          rw [evalAlts_of_selectAlt hsel] at heval
          have hlt : succBody.size ≤ Code.altsSize alts + Code.optSize d :=
            selectAlt_size_le hsel
          exact eval_step_fwd hProg hdom ih hk ρ ρ' J J' succBody c' fv sv cn v her henv hJ heval
    · split at her
      · rename_i hxFree
        cases ha : eraseAlts? P plan minFuel false fv sv cn alts with
        | none => simp [ha] at her
        | some alts' =>
          cases hd : eraseOpt? P plan minFuel false fv sv cn d with
          | none => simp [ha, hd] at her
          | some d' =>
            simp only [ha, hd, Option.some.injEq] at her
            subst her
            rw [eval_case] at heval ⊢
            have hxNot : x ∉ fv := by simpa using hxFree
            rw [← henv.1 x hxNot]
            obtain ⟨val, hvalO, hmatch⟩ := result_bind_ok_inv heval
            have hval := result_ofOption_ok_inv hvalO
            rw [hval]
            simp only [Result.ofOption, Result.bind_ok]
            rw [hknown]
            cases hasC : val.asCtor P.known with
            | none => rw [hasC] at hmatch; cases hmatch
            | some kf =>
              rw [hasC] at hmatch
              exact evalAlts_step_fwd hProg hdom ih hk ρ ρ' J J' kf.1 alts alts' d d' fv sv cn v ha hd henv hJ hmatch
      · cases her
  | .ret a =>
    unfold eraseCode? at her
    split at her
    · rename_i hfree
      simp only [Option.some.injEq] at her
      subst her
      rw [eval_ret] at heval ⊢
      rw [← arg_eval_of_envRel henv hfree]
      exact heval
    · cases her
  | .tcall g as =>
    unfold eraseCode? at her
    cases hpl : plan.get? g with
    | none =>
      simp only [hpl] at her
      split at her
      · rename_i hfree
        simp only [Option.some.injEq] at her
        subst her
        rw [eval_tcall] at heval ⊢
        obtain ⟨vs, hvsO, hcall⟩ := result_bind_ok_inv heval
        have hvs := result_ofOption_ok_inv hvsO
        rw [← evalArgs_of_envRel henv hfree, hvs]
        simp only [Result.ofOption, Result.bind_ok]
        exact evalCall_step_none_fwd hProg hdom ih hk hpl hcall
      · cases her
    | some spec =>
      simp only [hpl] at her
      cases hget : as[spec.slot]? with
      | none => simp [hget] at her
      | some aFuel =>
        simp only [hget] at her
        split at her
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          obtain ⟨hFuelOk, hRestFree⟩ := hcond
          simp only [Option.some.injEq] at her
          subst her
          rw [eval_tcall] at heval ⊢
          obtain ⟨vsFull, hvsO, hcall⟩ := result_bind_ok_inv heval
          have hvsFull := result_ofOption_ok_inv hvsO
          obtain ⟨F, haEval, hFk⟩ := validFuelArg_eval hk henv hFuelOk
          obtain ⟨hvsRem, hvsEq⟩ := evalArgs_split_at hget haEval hvsFull
          rw [← evalArgs_of_envRel henv hRestFree, hvsRem]
          simp only [Result.ofOption, Result.bind_ok]
          rw [hvsEq] at hcall
          exact evalCall_step_some_fwd hProg hdom ih hk hpl hFk hcall
        · cases her
  | .trap =>
    unfold eraseCode? at her
    simp only [Option.some.injEq] at her
    subst her
    rw [eval_trap] at heval
    cases heval
termination_by c.size + jweight J
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (simp only [Code.size]; omega)
    | (simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega)

theorem evalAlts_step_fwd (hProg : eraseProgram? P plan minFuel false = some P')
    (hdom : ∀ f fd, P.fun? f = some fd → f < P.size)
    {k : Nat} (ih : ClockIHFwd P P' plan minFuel k) (hk : k ≤ minFuel)
    (ρ ρ' : Env) (J J' : List JEntry) (key : Key.CtorKey)
    (alts alts' : List Alt) (d d' : Option Code)
    (fv sv : List Var) (cn : List (Var × Nat)) (v : Val)
    (ha : eraseAlts? P plan minFuel false fv sv cn alts = some alts')
    (hd : eraseOpt? P plan minFuel false fv sv cn d = some d')
    (henv : EnvRel k minFuel fv sv cn ρ ρ')
    (hJ : JStackRel P plan minFuel k J J')
    (heval : evalAlts P k ρ J key alts d = .ok v) :
    evalAlts P' k ρ' J' key alts' d' = .ok v := by
  match alts with
  | [] =>
    simp only [eraseAlts?, Option.some.injEq] at ha
    subst ha
    generalize hdEq : d = dVal
    cases dVal with
    | none =>
      rw [hdEq] at hd heval
      simp only [eraseOpt?, Option.some.injEq] at hd
      subst hd
      rw [evalAlts_nil] at heval
      cases heval
    | some dc =>
      rw [hdEq] at hd heval
      unfold eraseOpt? at hd
      cases hdc : eraseCode? P plan minFuel false fv sv cn dc with
      | none => simp [hdc] at hd
      | some dc' =>
        simp only [hdc, Option.map_some, Option.some.injEq] at hd
        subst hd
        rw [evalAlts_nil] at heval ⊢
        have hdcSize : dc.size = Code.optSize d := by rw [hdEq]; rfl
        exact eval_step_fwd hProg hdom ih hk ρ ρ' J J' dc dc' fv sv cn v hdc henv hJ heval
  | .mk key' body :: rest =>
    unfold eraseAlts? at ha
    cases hb : eraseCode? P plan minFuel false fv sv cn body with
    | none => simp [hb] at ha
    | some body' =>
      cases hr : eraseAlts? P plan minFuel false fv sv cn rest with
      | none => simp [hb, hr] at ha
      | some rest' =>
        simp only [hb, hr, Option.some.injEq] at ha
        subst ha
        rw [evalAlts_cons] at heval ⊢
        split at heval
        · rename_i hkeq
          simp only [hkeq, ↓reduceIte]
          exact eval_step_fwd hProg hdom ih hk ρ ρ' J J' body body' fv sv cn v hb henv hJ heval
        · rename_i hkne
          simp only [hkne, ↓reduceIte]
          have hbodyPos : 0 < body.size := Code.size_pos body
          exact evalAlts_step_fwd hProg hdom ih hk ρ ρ' J J' key rest rest' d d' fv sv cn v hr hd henv hJ heval
termination_by Code.altsSize alts + Code.optSize d + jweight J + 1
decreasing_by
  all_goals simp_wf
  all_goals try simp only [Code.altsSize]
  all_goals omega

end

/-- Master strong-induction theorem for conditional forward simulation over all clocks `k ≤ minFuel`. -/
theorem fuelErase_master_fwd (hProg : eraseProgram? P plan minFuel false = some P')
    (hdom : ∀ f fd, P.fun? f = some fd → f < P.size)
    (k : Nat) : ClockIHFwd P P' plan minFuel k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro j hj hjMin
    have ihJ : ClockIHFwd P P' plan minFuel j := ih j hj
    refine ⟨?_, ?_, ?_⟩
    · intro f vs v hnone heval
      exact evalCall_step_none_fwd hProg hdom ihJ hjMin hnone heval
    · intro f spec vs v hsome F hFj heval
      exact evalCall_step_some_fwd hProg hdom ihJ hjMin hsome hFj heval
    · intro ρ ρ' J J' c c' fv sv cn v her henv hJ heval
      exact eval_step_fwd hProg hdom ihJ hjMin ρ ρ' J J' c c' fv sv cn v her henv hJ heval

end ForwardInduction

/-- **Headline Theorem 3 (Conditional Exact Forward Soundness, `k ≤ minFuel`)**:
For any certified fuel-erased program `eraseProgram? P plan minFuel false = some P'`
whose original function domain lies below `P.size`, any non-erased entrypoint `f`
(`plan.get? f = none`), and any clock `k ≤ minFuel`:
if the original program `P` evaluates `f vs` to `.ok v` at clock `k`, then the
fuel-erased program `P'` also evaluates `f vs` to `.ok v` at clock `k`. -/
theorem evalCall_fuelErase_exact_fwd {P P' : Program} {plan : FuelPlan} {minFuel : Nat}
    (hProg : eraseProgram? P plan minFuel false = some P')
    (hdom : ∀ f fd, P.fun? f = some fd → f < P.size)
    {k : Nat} (hk : k ≤ minFuel)
    {f : FunId} (hnotErased : plan.get? f = none)
    {vs : List Val} {v : Val}
    (heval : evalCall P k f vs = .ok v) :
    evalCall P' k f vs = .ok v :=
  (fuelErase_master_fwd hProg hdom (k + 1) k (Nat.lt_succ_self k) hk).1
    f vs v hnotErased heval

/-- **Headline Theorem 4 (Per-SCC Conditional Forward Soundness, `k ≤ minFuel`)**:
For any fuel-erased function `f` (`plan.get? f = some spec`), any clock `k ≤ minFuel`,
and any fuel value `F ≥ k`: if the original program `P` evaluates `f` on
`insertAt spec.slot (.lit (.nat F)) vs` to `.ok v`, then `P'` evaluates `f` on the
stripped arguments `vs` to `.ok v`. -/
theorem evalCall_fuelErase_erased_fwd {P P' : Program} {plan : FuelPlan} {minFuel : Nat}
    (hProg : eraseProgram? P plan minFuel false = some P')
    (hdom : ∀ f fd, P.fun? f = some fd → f < P.size)
    {k : Nat} (hk : k ≤ minFuel)
    {f : FunId} {spec : FuelSpec} (hsome : plan.get? f = some spec)
    {vs : List Val} {v : Val} {F : Nat} (hFk : k ≤ F)
    (heval : evalCall P k f (insertAt spec.slot (.lit (.nat F)) vs) = .ok v) :
    evalCall P' k f vs = .ok v :=
  (fuelErase_master_fwd hProg hdom (k + 1) k (Nat.lt_succ_self k) hk).2.1
    f spec vs v hsome F hFk heval

/-! ### 4c. Unbounded Forward Soundness (Trap-Only 0-Fuel Arms) -/

/-- True iff a dropped 0-fuel branch is absent (`.stuck`) or syntactically `.trap`,
so it can never evaluate to `.ok v`. -/
def isTrapBranch : Option Code → Bool
  | none => true
  | some .trap => true
  | some _ => false

theorem evalAlts_ne_ok_of_isTrapBranch {P : Program} {k : Nat} {ρ : Env} {J : List JEntry}
    {key : Key.CtorKey} {alts : List Alt} {d : Option Code} {v : Val}
    (htrap : isTrapBranch (selectAlt key alts d) = true)
    (heval : evalAlts P k ρ J key alts d = .ok v) : False := by
  cases hsel : selectAlt key alts d with
  | none =>
    rw [evalAlts_of_selectAlt_none hsel] at heval
    cases heval
  | some body =>
    rw [hsel] at htrap
    cases body with
    | trap =>
      rw [evalAlts_of_selectAlt hsel, eval_trap] at heval
      cases heval
    | _ => simp [isTrapBranch] at htrap

mutual

/-- Certified syntactic checker verifying that every dropped 0-fuel arm reachable
along the fuel-erased path is absent or syntactically `.trap`. -/
def codeZeroArmsTrap (P : Program) (fuelVars succVars : List Var) : Code → Bool
  | .bind y r rest =>
    match r with
    | .arg (.var z) =>
      if fuelVars.contains z then
        let succVars' := if succVars.contains z then y :: succVars else eraseVar y succVars
        codeZeroArmsTrap P (y :: fuelVars) succVars' rest
      else
        codeZeroArmsTrap P (eraseVar y fuelVars) (eraseVar y succVars) rest
    | .proj x kC i =>
      if i == 0 && succVars.contains x && P.known.natSucc == some kC then
        codeZeroArmsTrap P (y :: fuelVars) (eraseVar y succVars) rest
      else
        codeZeroArmsTrap P (eraseVar y fuelVars) (eraseVar y succVars) rest
    | .prim op as =>
      if isDropFuelSub succVars op as then
        codeZeroArmsTrap P (y :: fuelVars) (eraseVar y succVars) rest
      else
        match op with
        | .natBeq =>
          match rest with
          | .case b' alts d =>
            if y == b' && isSuccEqZero succVars as then
              let trueArmOk := match P.known.boolTrue with
                | none => true
                | some kTrue => isTrapBranch (selectAlt kTrue alts d)
              match boolFalseCtor? P with
              | none => false
              | some ci =>
                match _hsel : selectAlt ci.key alts d with
                | none => false
                | some falseBody =>
                  trueArmOk &&
                    codeZeroArmsTrap P (eraseVar y fuelVars) (eraseVar y succVars) falseBody
            else
              codeZeroArmsTrap P (eraseVar y fuelVars) (eraseVar y succVars) (.case b' alts d)
          | rest' =>
            codeZeroArmsTrap P (eraseVar y fuelVars) (eraseVar y succVars) rest'
        | _ =>
          codeZeroArmsTrap P (eraseVar y fuelVars) (eraseVar y succVars) rest
    | _ =>
      codeZeroArmsTrap P (eraseVar y fuelVars) (eraseVar y succVars) rest
  | .jp _ ps _ b c' =>
    codeZeroArmsTrap P (eraseVars ps fuelVars) (eraseVars ps succVars) b &&
      codeZeroArmsTrap P fuelVars succVars c'
  | .case x alts d =>
    if succVars.contains x then
      let zeroArmOk := match P.known.natZero with
        | none => true
        | some kZero => isTrapBranch (selectAlt kZero alts d)
      match P.known.natSucc with
      | none => false
      | some kSucc =>
        match _hsel : selectAlt kSucc alts d with
        | none => false
        | some succBody =>
          zeroArmOk && codeZeroArmsTrap P fuelVars succVars succBody
    else
      altsZeroArmsTrap P fuelVars succVars alts && optZeroArmsTrap P fuelVars succVars d
  | .jmp _ _ | .ret _ | .tcall _ _ | .trap => true
termination_by c => c.size
decreasing_by
  all_goals first
    | (simp only [Code.size]; omega)
    | (have := selectAlt_size_le _hsel; simp only [Code.size]; omega)

def altsZeroArmsTrap (P : Program) (fuelVars succVars : List Var) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest =>
    codeZeroArmsTrap P fuelVars succVars b && altsZeroArmsTrap P fuelVars succVars rest
termination_by alts => Code.altsSize alts + 1
decreasing_by
  all_goals simp_wf
  all_goals simp only [Code.altsSize]
  all_goals first | omega | (have := Code.size_pos b; omega)

def optZeroArmsTrap (P : Program) (fuelVars succVars : List Var) : Option Code → Bool
  | none => true
  | some c => codeZeroArmsTrap P fuelVars succVars c
termination_by d => Code.optSize d + 1
decreasing_by
  simp only [Code.optSize]
  omega

end

private theorem isDropFuelSub_nil (op : Lam.Prim) (as : List Arg) :
    isDropFuelSub [] op as = false := by
  cases op <;> cases as with
  | nil => rfl
  | cons a1 t1 =>
    cases a1 <;> cases t1 with
    | nil => simp [isDropFuelSub]
    | cons a2 t2 =>
      cases a2 with
      | lit l2 =>
        cases l2 with
        | nat n2 =>
          cases n2 with
          | zero => simp [isDropFuelSub]
          | succ m2 =>
            cases m2 with
            | zero => cases t2 <;> simp [isDropFuelSub]
            | succ _ => simp [isDropFuelSub]
        | str _ => simp [isDropFuelSub]
      | var _ | erased => simp [isDropFuelSub]

private theorem isSuccEqZero_nil (as : List Arg) :
    isSuccEqZero [] as = false := by
  unfold isSuccEqZero
  cases natEqZeroVar? as <;> rfl

mutual

theorem codeZeroArmsTrap_nil_sv (P : Program) (fv : List Var) :
    ∀ c : Code, codeZeroArmsTrap P fv [] c = true
  | .bind y r rest => by
    unfold codeZeroArmsTrap
    cases r with
    | arg a =>
      cases a with
      | var z =>
        dsimp only
        split
        · simpa [eraseVar] using codeZeroArmsTrap_nil_sv P (y :: fv) rest
        · simpa [eraseVar] using codeZeroArmsTrap_nil_sv P (eraseVar y fv) rest
      | lit _ | erased =>
        simpa [eraseVar] using codeZeroArmsTrap_nil_sv P (eraseVar y fv) rest
    | proj x kC i =>
      dsimp only
      simp only [List.contains_nil, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      simpa [eraseVar] using codeZeroArmsTrap_nil_sv P (eraseVar y fv) rest
    | prim op as =>
      dsimp only
      rw [isDropFuelSub_nil]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases op with
      | natBeq =>
        cases rest with
        | case b' alts d =>
          dsimp only
          rw [isSuccEqZero_nil]
          simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          simpa [eraseVar] using codeZeroArmsTrap_nil_sv P (eraseVar y fv) (.case b' alts d)
        | _ =>
          simpa [eraseVar] using codeZeroArmsTrap_nil_sv P (eraseVar y fv) _
      | _ =>
        simpa [eraseVar] using codeZeroArmsTrap_nil_sv P (eraseVar y fv) rest
    | call _ _ | ctor _ _ =>
      simpa [eraseVar] using codeZeroArmsTrap_nil_sv P (eraseVar y fv) rest
  | .jp _ ps _ b c' => by
    unfold codeZeroArmsTrap
    simp only [Bool.and_eq_true]
    exact ⟨by simpa [eraseVars] using codeZeroArmsTrap_nil_sv P (eraseVars ps fv) b,
      codeZeroArmsTrap_nil_sv P fv c'⟩
  | .case x alts d => by
    unfold codeZeroArmsTrap
    simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
    exact ⟨altsZeroArmsTrap_nil_sv P fv alts, optZeroArmsTrap_nil_sv P fv d⟩
  | .jmp _ _ | .ret _ | .tcall _ _ | .trap => by unfold codeZeroArmsTrap; rfl
termination_by c => c.size
decreasing_by
  all_goals simp only [Code.size]
  all_goals omega

theorem altsZeroArmsTrap_nil_sv (P : Program) (fv : List Var) :
    ∀ alts : List Alt, altsZeroArmsTrap P fv [] alts = true
  | [] => by unfold altsZeroArmsTrap; rfl
  | .mk _ b :: rest => by
    unfold altsZeroArmsTrap
    simp only [Bool.and_eq_true]
    exact ⟨codeZeroArmsTrap_nil_sv P fv b, altsZeroArmsTrap_nil_sv P fv rest⟩
termination_by alts => Code.altsSize alts + 1
decreasing_by
  all_goals simp_wf
  all_goals simp only [Code.altsSize]
  all_goals first | omega | (have := Code.size_pos b; omega)

theorem optZeroArmsTrap_nil_sv (P : Program) (fv : List Var) :
    ∀ d : Option Code, optZeroArmsTrap P fv [] d = true
  | none => by unfold optZeroArmsTrap; rfl
  | some c => by unfold optZeroArmsTrap; exact codeZeroArmsTrap_nil_sv P fv c
termination_by d => Code.optSize d + 1
decreasing_by
  simp only [Code.optSize]
  omega

end

/-- Per-function check that every dropped 0-fuel arm of a `.peel` function in `plan`
is absent or syntactically `.trap`. -/
def funZeroArmsTrap (P : Program) (plan : FuelPlan) (f : FunId) (fd : Fun) : Bool :=
  match plan.get? f with
  | none => true
  | some spec =>
    match spec.mode with
    | .pass => true
    | .peel =>
      match fd.params[spec.slot]? with
      | none => false
      | some (pFuel, _) => codeZeroArmsTrap P [pFuel] [pFuel] fd.body

/-- Whole-program decidable checker verifying that every dropped 0-fuel arm of every
`.peel` function in `plan` (within `0 .. P.size - 1`) is absent or syntactically `.trap`. -/
def allZeroArmsTrap (P : Program) (plan : FuelPlan) : Bool :=
  (List.range P.size).all fun f =>
    match P.fun? f with
    | none => true
    | some fd => funZeroArmsTrap P plan f fd

/-- Certified whole-program fuel-erasure pass in trap-only mode (`requireTrapZeroArm`):
succeeds iff `allZeroArmsTrap P plan = true` and `eraseProgram? P plan minFuel false = some P'`.
Programs certified by `eraseProgramTrapOnly?` enjoy **unbounded** forward simulation
for arbitrary clocks `k : Nat` (without requiring `k ≤ minFuel`). -/
def eraseProgramTrapOnly? (P : Program) (plan : FuelPlan) (minFuel : Nat) : Option Program :=
  if allZeroArmsTrap P plan then
    eraseProgram? P plan minFuel false
  else none

theorem eraseProgramTrapOnly?_spec {P P' : Program} {plan : FuelPlan} {minFuel : Nat}
    (h : eraseProgramTrapOnly? P plan minFuel = some P') :
    allZeroArmsTrap P plan = true ∧ eraseProgram? P plan minFuel false = some P' := by
  unfold eraseProgramTrapOnly? at h
  cases ht : allZeroArmsTrap P plan with
  | false => simp [ht] at h
  | true => simp only [ht, ↓reduceIte] at h; exact ⟨rfl, h⟩

theorem allZeroArmsTrap_fun {P : Program} {plan : FuelPlan}
    (ht : allZeroArmsTrap P plan = true)
    (hdom : ∀ f fd, P.fun? f = some fd → f < P.size)
    {f : FunId} {fd : Fun} (hPf : P.fun? f = some fd) :
    funZeroArmsTrap P plan f fd = true := by
  unfold allZeroArmsTrap at ht
  rw [List.all_eq_true] at ht
  have hmem : f ∈ List.range P.size := List.mem_range.mpr (hdom f fd hPf)
  have hf := ht f hmem
  rw [hPf] at hf
  exact hf

/-- Clock-independent environment agreement for unbounded forward simulation:
fuel variables (`fuelVars` and `succVars`) hold arbitrary `Nat` literals (including `0`)
in `ρ`, and non-fuel variables agree identically between `ρ` and `ρ'`. -/
def EnvRelUnbounded (fuelVars succVars : List Var) (constNats : List (Var × Nat))
    (ρ ρ' : Env) : Prop :=
  (∀ x, x ∉ fuelVars → ρ.get? x = ρ'.get? x) ∧
  (∀ x, x ∈ fuelVars → ∃ F : Nat, ρ.get? x = some (.lit (.nat F))) ∧
  (∀ x, x ∈ succVars → ∃ F : Nat, ρ.get? x = some (.lit (.nat F))) ∧
  (∀ x c, lookupAssoc x constNats = some c → ρ.get? x = some (.lit (.nat c)))

theorem EnvRelUnbounded.insert_data {fuelVars succVars : List Var}
    {constNats : List (Var × Nat)} {ρ ρ' : Env} (y : Var) (v : Val)
    (h : EnvRelUnbounded fuelVars succVars constNats ρ ρ') :
    EnvRelUnbounded (eraseVar y fuelVars) (eraseVar y succVars) (eraseAssoc y constNats)
      (ρ.insert y v) (ρ'.insert y v) := by
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x c hc => ?_⟩
  · rw [Src.NatMap.get?_insert, Src.NatMap.get?_insert]
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [hxy, ↓reduceIte]
      exact h1 x (fun hmem => hx (mem_eraseVar.mpr ⟨hmem, hxy⟩))
  · obtain ⟨hmem, hne⟩ := mem_eraseVar.mp hx
    rw [Src.NatMap.get?_insert_ne _ _ hne]
    exact h2 x hmem
  · obtain ⟨hmem, hne⟩ := mem_eraseVar.mp hx
    rw [Src.NatMap.get?_insert_ne _ _ hne]
    exact h3 x hmem
  · by_cases hxy : x = y
    · subst hxy; rw [lookupAssoc_eraseAssoc_self] at hc; cases hc
    · rw [lookupAssoc_eraseAssoc_ne hxy] at hc
      rw [Src.NatMap.get?_insert_ne _ _ hxy]
      exact h4 x c hc

theorem EnvRelUnbounded.insert_constNat {fuelVars succVars : List Var}
    {constNats : List (Var × Nat)} {ρ ρ' : Env} (y : Var) (c : Nat)
    (h : EnvRelUnbounded fuelVars succVars constNats ρ ρ') :
    EnvRelUnbounded (eraseVar y fuelVars) (eraseVar y succVars) ((y, c) :: eraseAssoc y constNats)
      (ρ.insert y (.lit (.nat c))) (ρ'.insert y (.lit (.nat c))) := by
  have base := h.insert_data y (.lit (.nat c))
  refine ⟨base.1, base.2.1, base.2.2.1, fun x c' hc' => ?_⟩
  simp only [lookupAssoc] at hc'
  by_cases hxy : y = x
  · subst hxy
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hc'
    subst hc'
    exact Src.NatMap.get?_insert_self _ _ _
  · have hbeq : (y == x) = false := beq_false_of_ne hxy
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hc'
    exact base.2.2.2 x c' hc'

theorem EnvRelUnbounded.insert_fuel {fuelVars succVars : List Var}
    {constNats : List (Var × Nat)} {ρ ρ' : Env} (y : Var) (F : Nat)
    (h : EnvRelUnbounded fuelVars succVars constNats ρ ρ') :
    EnvRelUnbounded (y :: fuelVars) (eraseVar y succVars) (eraseAssoc y constNats)
      (ρ.insert y (.lit (.nat F))) ρ' := by
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x c hc => ?_⟩
  · simp only [List.mem_cons, not_or] at hx
    rw [Src.NatMap.get?_insert_ne _ _ hx.1]
    exact h1 x hx.2
  · rcases List.mem_cons.mp hx with rfl | hmem
    · exact ⟨F, Src.NatMap.get?_insert_self _ _ _⟩
    · by_cases hxy : x = y
      · subst hxy; exact ⟨F, Src.NatMap.get?_insert_self _ _ _⟩
      · rw [Src.NatMap.get?_insert_ne _ _ hxy]
        exact h2 x hmem
  · obtain ⟨hmem, hne⟩ := mem_eraseVar.mp hx
    rw [Src.NatMap.get?_insert_ne _ _ hne]
    exact h3 x hmem
  · by_cases hxy : x = y
    · subst hxy; rw [lookupAssoc_eraseAssoc_self] at hc; cases hc
    · rw [lookupAssoc_eraseAssoc_ne hxy] at hc
      rw [Src.NatMap.get?_insert_ne _ _ hxy]
      exact h4 x c hc

theorem EnvRelUnbounded.insert_succ {fuelVars succVars : List Var}
    {constNats : List (Var × Nat)} {ρ ρ' : Env} (y : Var) (F : Nat)
    (h : EnvRelUnbounded fuelVars succVars constNats ρ ρ') :
    EnvRelUnbounded (y :: fuelVars) (y :: succVars) (eraseAssoc y constNats)
      (ρ.insert y (.lit (.nat F))) ρ' := by
  have base := h.insert_fuel y F
  refine ⟨base.1, base.2.1, fun x hx => ?_, base.2.2.2⟩
  rcases List.mem_cons.mp hx with rfl | hmem
  · exact ⟨F, Src.NatMap.get?_insert_self _ _ _⟩
  · by_cases hxy : x = y
    · subst hxy; exact ⟨F, Src.NatMap.get?_insert_self _ _ _⟩
    · rw [Src.NatMap.get?_insert_ne _ _ hxy]
      exact h.2.2.1 x hmem

theorem EnvRelUnbounded.bindAll_data :
    ∀ {ps : List Var} {vs : List Val} {fuelVars succVars : List Var}
      {constNats : List (Var × Nat)} {ρ ρ' : Env},
      ps.length = vs.length →
      EnvRelUnbounded fuelVars succVars constNats ρ ρ' →
      EnvRelUnbounded (eraseVars ps fuelVars) (eraseVars ps succVars) (eraseAssocs ps constNats)
        (bindAll ρ ps vs) (bindAll ρ' ps vs)
  | [], [], fuelVars, succVars, constNats, ρ, ρ', _, h => by
    simpa [bindAll, eraseVars, eraseAssocs] using h
  | [], _ :: _, _, _, _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, _, hlen, _ => by simp at hlen
  | p :: ps, v :: vs, fuelVars, succVars, constNats, ρ, ρ', hlen, h => by
    simp only [bindAll]
    have h1 := h.insert_data p v
    have ih := EnvRelUnbounded.bindAll_data (ps := ps) (vs := vs) (by simp at hlen; exact hlen) h1
    have hfv : eraseVars (p :: ps) fuelVars = eraseVars ps (eraseVar p fuelVars) := by
      simp only [eraseVars, eraseVar, List.filter_filter]
      congr 1; funext x
      by_cases hxp : x = p
      · subst hxp; simp
      · simp [hxp]
    have hsv : eraseVars (p :: ps) succVars = eraseVars ps (eraseVar p succVars) := by
      simp only [eraseVars, eraseVar, List.filter_filter]
      congr 1; funext x
      by_cases hxp : x = p
      · subst hxp; simp
      · simp [hxp]
    have hcn : eraseAssocs (p :: ps) constNats = eraseAssocs ps (eraseAssoc p constNats) := by
      simp only [eraseAssocs, eraseAssoc, List.filter_filter]
      congr 1; funext x
      by_cases hxp : x.1 = p
      · rw [hxp]; simp
      · simp [hxp]
    rw [hfv, hsv, hcn]
    exact ih

theorem arg_eval_of_envRelUnbounded {fuelVars succVars : List Var}
    {constNats : List (Var × Nat)} {ρ ρ' : Env}
    (h : EnvRelUnbounded fuelVars succVars constNats ρ ρ')
    {a : Arg} (hfree : argFreeOf fuelVars a = true) :
    a.eval ρ = a.eval ρ' := by
  cases a with
  | var x =>
    have hnot : x ∉ fuelVars := by
      simpa [argFreeOf, Bool.not_eq_true', Bool.eq_false_iff, List.contains_iff_mem] using hfree
    exact h.1 x hnot
  | lit _ | erased => rfl

theorem evalArgs_of_envRelUnbounded {fuelVars succVars : List Var}
    {constNats : List (Var × Nat)} {ρ ρ' : Env}
    (h : EnvRelUnbounded fuelVars succVars constNats ρ ρ') :
    ∀ {as : List Arg}, as.all (argFreeOf fuelVars) = true →
      evalArgs ρ as = evalArgs ρ' as
  | [], _ => rfl
  | a :: as, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    rw [evalArgs_cons, evalArgs_cons, arg_eval_of_envRelUnbounded h hall.1,
      evalArgs_of_envRelUnbounded h hall.2]

theorem evalRhs_of_envRelUnbounded {P P' : Program}
    {fuelVars succVars : List Var} {constNats : List (Var × Nat)} {ρ ρ' : Env}
    (hknown : P'.known = P.known) (hctors : P'.ctors = P.ctors)
    (h : EnvRelUnbounded fuelVars succVars constNats ρ ρ')
    {r : Rhs} (hfree : rhsFreeOf fuelVars r = true) :
    evalRhs P ρ r = evalRhs P' ρ' r := by
  cases r with
  | arg a =>
    simp only [rhsFreeOf] at hfree
    simp only [evalRhs_arg, arg_eval_of_envRelUnbounded h hfree]
  | ctor ci as =>
    simp only [rhsFreeOf] at hfree
    simp only [evalRhs_ctor, evalArgs_of_envRelUnbounded h hfree]
  | proj x ci i =>
    have hnot : x ∉ fuelVars := by
      simpa [rhsFreeOf, Bool.not_eq_true', Bool.eq_false_iff, List.contains_iff_mem] using hfree
    rw [evalRhs_proj, evalRhs_proj, h.1 x hnot]
    congr 1; funext v
    simp only [projVal, hknown]
  | prim op as =>
    simp only [rhsFreeOf] at hfree
    simp only [evalRhs_prim, evalArgs_of_envRelUnbounded h hfree]
    congr 1; funext vs
    simp only [primResult, boolVal, Program.ctorInfo?, hknown, hctors]
  | call _ _ => rfl

theorem validFuelArg_eval_unbounded {minFuel : Nat} {fuelVars succVars : List Var}
    {constNats : List (Var × Nat)} {ρ ρ' : Env}
    (h : EnvRelUnbounded fuelVars succVars constNats ρ ρ')
    {aFuel : Arg} (hv : isValidFuelArg fuelVars constNats minFuel false aFuel = true) :
    ∃ F : Nat, aFuel.eval ρ = some (.lit (.nat F)) := by
  cases aFuel with
  | var x =>
    simp only [isValidFuelArg, Bool.or_false, Bool.or_eq_true, List.contains_iff_mem] at hv
    rcases hv with hx | hc
    · exact h.2.1 x hx
    · cases hlu : lookupAssoc x constNats with
      | none => simp [hlu] at hc
      | some c => exact ⟨c, h.2.2.2 x c hlu⟩
  | lit l =>
    cases l with
    | nat c => exact ⟨c, rfl⟩
    | str _ => simp [isValidFuelArg] at hv
  | erased => simp [isValidFuelArg] at hv

/-- Join-point stack relation for unbounded forward simulation (clock-independent). -/
def JEntryRelUnbounded (P : Program) (plan : FuelPlan) (minFuel : Nat)
    (e e' : JEntry) : Prop :=
  e.id = e'.id ∧ e.charged = e'.charged ∧ e.params = e'.params ∧ e.isRec = e'.isRec ∧
  ∃ fuelVars succVars constNats,
    eraseCode? P plan minFuel false
      (eraseVars e.params fuelVars) (eraseVars e.params succVars) (eraseAssocs e.params constNats)
      e.body = some e'.body ∧
    codeZeroArmsTrap P (eraseVars e.params fuelVars) (eraseVars e.params succVars) e.body = true ∧
    EnvRelUnbounded fuelVars succVars constNats e.env e'.env

abbrev JStackRelUnbounded (P : Program) (plan : FuelPlan) (minFuel : Nat)
    (J J' : List JEntry) : Prop :=
  List.Forall₂ (JEntryRelUnbounded P plan minFuel) J J'

theorem lookupJ_of_JStackRelUnbounded_fwd {P : Program} {plan : FuelPlan} {minFuel : Nat}
    {j : JoinId} :
    ∀ {J J' : List JEntry} {e : JEntry} {rest : List JEntry},
      JStackRelUnbounded P plan minFuel J J' →
      lookupJ j J = some (e, rest) →
      ∃ e' rest', lookupJ j J' = some (e', rest') ∧
        JEntryRelUnbounded P plan minFuel e e' ∧ JStackRelUnbounded P plan minFuel rest rest'
  | [], [], _, _, _, h => by simp [lookupJ] at h
  | e :: J, e' :: J', _, _, hrel, h => by
    cases hrel with
    | cons he hrest =>
      simp only [lookupJ] at h ⊢
      by_cases hid : e.id = j
      · have hid' : e'.id = j := he.1.symm.trans hid
        simp only [hid, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨e', J', by simp [hid'], he, hrest⟩
      · have hid' : e'.id ≠ j := fun h' => hid (he.1.trans h')
        simp only [hid, ↓reduceIte] at h
        simp only [hid', ↓reduceIte]
        exact lookupJ_of_JStackRelUnbounded_fwd hrest h

theorem JStackRelUnbounded.after {P : Program} {plan : FuelPlan} {minFuel : Nat}
    {e e' : JEntry} {rest rest' : List JEntry}
    (he : JEntryRelUnbounded P plan minFuel e e')
    (hrest : JStackRelUnbounded P plan minFuel rest rest') :
    JStackRelUnbounded P plan minFuel (e.after rest) (e'.after rest') := by
  unfold JEntry.after
  by_cases hrec : e.isRec = true
  · have hrec' : e'.isRec = true := he.2.2.2.1 ▸ hrec
    simp only [hrec, hrec', ↓reduceIte]
    refine List.Forall₂.cons ?_ hrest
    rcases he with ⟨h1, _, h3, _, fv, sv, cn, her, htr, henv⟩
    exact ⟨h1, rfl, h3, rfl, fv, sv, cn, her, htr, henv⟩
  · have hrecF : e.isRec = false := Bool.eq_false_iff.mpr hrec
    have hrec' : e'.isRec = false := by rw [← he.2.2.2.1]; exact hrecF
    simp only [hrecF, hrec', Bool.false_eq_true, ↓reduceIte]
    exact hrest

section UnboundedForwardInduction

set_option linter.unusedSectionVars false

variable {P P' : Program} {plan : FuelPlan} {minFuel : Nat}

/-- Outer strong-induction hypothesis for unbounded forward simulation over ALL clocks `j < k`
(with no `j ≤ minFuel` and no `j ≤ F` restriction). -/
abbrev ClockIHFwdUnbounded (P P' : Program) (plan : FuelPlan) (minFuel : Nat) (k : Nat) : Prop :=
  ∀ j < k,
    (∀ f vs v, plan.get? f = none → evalCall P j f vs = .ok v → evalCall P' j f vs = .ok v) ∧
    (∀ f spec vs v, plan.get? f = some spec →
      ∀ F : Nat, evalCall P j f (insertAt spec.slot (.lit (.nat F)) vs) = .ok v →
      evalCall P' j f vs = .ok v) ∧
    (∀ ρ ρ' J J' c c' fv sv cn v,
      eraseCode? P plan minFuel false fv sv cn c = some c' →
      codeZeroArmsTrap P fv sv c = true →
      EnvRelUnbounded fv sv cn ρ ρ' →
      JStackRelUnbounded P plan minFuel J J' →
      eval P j ρ J c = .ok v →
      eval P' j ρ' J' c' = .ok v)

theorem evalCall_step_none_fwd_unbounded (hProg : eraseProgramTrapOnly? P plan minFuel = some P')
    (hdom : ∀ f fd, P.fun? f = some fd → f < P.size)
    {k : Nat} (ih : ClockIHFwdUnbounded P P' plan minFuel k)
    {f : FunId} {vs : List Val} {v : Val}
    (hnone : plan.get? f = none) (heval : evalCall P k f vs = .ok v) :
    evalCall P' k f vs = .ok v := by
  obtain ⟨_, hEr⟩ := eraseProgramTrapOnly?_spec hProg
  rw [evalCall_eq] at heval
  cases hPf : P.fun? f with
  | none => rw [hPf] at heval; cases heval
  | some fd =>
    rw [hPf] at heval
    simp only [Result.ofOption, Result.bind_ok, callFun] at heval
    obtain ⟨fd', hPf', hEf⟩ := eraseProgram?_spec_fwd hEr hdom hPf
    unfold eraseFun? at hEf
    rw [hnone] at hEf
    cases hbody : eraseCode? P plan minFuel false [] [] [] fd.body with
    | none => simp [hbody] at hEf
    | some body' =>
      simp only [hbody, Option.map_some, Option.some.injEq] at hEf
      subst hEf
      rw [evalCall_of P' k hPf']
      unfold callFun
      split at heval
      · rename_i hlen
        simp only [hlen, ↓reduceIte]
        cases k with
        | zero => simp [later] at heval
        | succ j =>
          simp only [later] at heval ⊢
          have env0 : EnvRelUnbounded [] [] []
              (bindAll .leaf (fd.params.map (·.1)) vs) (bindAll .leaf (fd.params.map (·.1)) vs) := by
            refine ⟨fun _ _ => rfl, fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
          exact (ih j (by omega)).2.2 _ _ [] [] fd.body body' [] [] [] v
            hbody (codeZeroArmsTrap_nil_sv P [] fd.body) env0 .nil heval
      · cases heval

theorem evalCall_step_some_fwd_unbounded (hProg : eraseProgramTrapOnly? P plan minFuel = some P')
    (hdom : ∀ f fd, P.fun? f = some fd → f < P.size)
    {k : Nat} (ih : ClockIHFwdUnbounded P P' plan minFuel k)
    {f : FunId} {spec : FuelSpec} {vs : List Val} {v : Val}
    (hsome : plan.get? f = some spec) {F : Nat}
    (heval : evalCall P k f (insertAt spec.slot (.lit (.nat F)) vs) = .ok v) :
    evalCall P' k f vs = .ok v := by
  obtain ⟨hAllTrap, hEr⟩ := eraseProgramTrapOnly?_spec hProg
  rw [evalCall_eq] at heval
  cases hPf : P.fun? f with
  | none => rw [hPf] at heval; cases heval
  | some fd =>
    rw [hPf] at heval
    simp only [Result.ofOption, Result.bind_ok, callFun] at heval
    obtain ⟨fd', hPf', hEf⟩ := eraseProgram?_spec_fwd hEr hdom hPf
    have hFunTrap := allZeroArmsTrap_fun hAllTrap hdom hPf
    unfold eraseFun? at hEf
    rw [hsome] at hEf
    cases hnd : varsNodup (fd.params.map (·.1)) with
    | false => simp [hnd] at hEf
    | true =>
      simp only [hnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEf
      cases hparam : fd.params[spec.slot]? with
      | none => simp [hparam] at hEf
      | some p =>
        rcases p with ⟨pFuel, pRep⟩
        simp only [hparam] at hEf
        cases hbody : eraseCode? P plan minFuel false [pFuel]
            (match spec.mode with | .peel => [pFuel] | .pass => []) [] fd.body with
        | none => simp [hbody] at hEf
        | some body' =>
          simp only [hbody, Option.map_some, Option.some.injEq] at hEf
          subst hEf
          rw [evalCall_of P' k hPf']
          unfold callFun
          split at heval
          · rename_i hlenIns
            have hslotLt : spec.slot < fd.params.length :=
              (List.getElem?_eq_some_iff.mp hparam).1
            have hremLen : (removeAt spec.slot fd.params).length + 1 = fd.params.length :=
              removeAt_length hslotLt
            have hinsLen : (insertAt spec.slot (.lit (.nat F)) vs).length = vs.length + 1 :=
              insertAt_length_eq
            have hlen : vs.length = (removeAt spec.slot fd.params).length := by omega
            simp only [hlen, ↓reduceIte]
            cases k with
            | zero => simp [later] at heval
            | succ j =>
              simp only [later] at heval ⊢
              have hnodup : (fd.params.map (·.1)).Nodup := varsNodup_iff.mp hnd
              have hslotLtM : spec.slot < (fd.params.map (·.1)).length := by
                simpa using hslotLt
              have hpM : (fd.params.map (·.1))[spec.slot]? = some pFuel := by
                simp [List.getElem?_map, hparam]
              have hlenM : vs.length = (removeAt spec.slot (fd.params.map (·.1))).length := by
                rw [removeAt_map, List.length_map]; exact hlen
              obtain ⟨hgetFuel, hagree⟩ := bindAll_insertAt_rel hnodup hslotLtM hpM hlenM
                (m := .leaf) (m' := .leaf) (fun _ _ => rfl)
              rw [removeAt_map] at hagree
              have henv : EnvRelUnbounded [pFuel]
                  (match spec.mode with | .peel => [pFuel] | .pass => []) []
                  (bindAll .leaf (fd.params.map (·.1)) (insertAt spec.slot (.lit (.nat F)) vs))
                  (bindAll .leaf ((removeAt spec.slot fd.params).map (·.1)) vs) := by
                refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun _ _ hc => by cases hc⟩
                · exact hagree x (by simpa using hx)
                · simp only [List.mem_singleton] at hx; subst hx
                  exact ⟨F, hgetFuel⟩
                · cases hmode : spec.mode with
                  | pass => simp [hmode] at hx
                  | peel =>
                    simp only [hmode, List.mem_singleton] at hx; subst hx
                    exact ⟨F, hgetFuel⟩
              have hBodyTrap : codeZeroArmsTrap P [pFuel]
                  (match spec.mode with | .peel => [pFuel] | .pass => []) fd.body = true := by
                cases hmode : spec.mode with
                | pass => exact codeZeroArmsTrap_nil_sv P [pFuel] fd.body
                | peel =>
                  unfold funZeroArmsTrap at hFunTrap
                  rw [hsome] at hFunTrap
                  dsimp only at hFunTrap
                  rw [hmode, hparam] at hFunTrap
                  exact hFunTrap
              exact (ih j (by omega)).2.2 _ _ [] [] fd.body body' [pFuel]
                (match spec.mode with | .peel => [pFuel] | .pass => []) [] v
                hbody hBodyTrap henv .nil heval
          · cases heval

mutual

theorem eval_step_fwd_unbounded (hProg : eraseProgramTrapOnly? P plan minFuel = some P')
    (hdom : ∀ f fd, P.fun? f = some fd → f < P.size)
    {k : Nat} (ih : ClockIHFwdUnbounded P P' plan minFuel k)
    (ρ ρ' : Env) (J J' : List JEntry) (c c' : Code)
    (fv sv : List Var) (cn : List (Var × Nat)) (v : Val)
    (her : eraseCode? P plan minFuel false fv sv cn c = some c')
    (htrap : codeZeroArmsTrap P fv sv c = true)
    (henv : EnvRelUnbounded fv sv cn ρ ρ')
    (hJ : JStackRelUnbounded P plan minFuel J J')
    (heval : eval P k ρ J c = .ok v) :
    eval P' k ρ' J' c' = .ok v := by
  obtain ⟨_, hEr⟩ := eraseProgramTrapOnly?_spec hProg
  obtain ⟨hknown, hctors, _, _, _⟩ := eraseProgram?_spec hEr
  match c with
  | .bind y r rest =>
    cases r with
    | call g as =>
      unfold eraseCode? at her
      unfold codeZeroArmsTrap at htrap
      dsimp only at htrap
      cases hpl : plan.get? g with
      | none =>
        simp only [hpl] at her
        split at her
        · rename_i hfree
          set cn' :=
            if as.isEmpty then
              match constNatFunVal? P g with
              | some c =>
                if minFuel ≤ c then (y, c) :: eraseAssoc y cn else eraseAssoc y cn
              | none => eraseAssoc y cn
            else eraseAssoc y cn
          cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) cn' rest with
          | none => simp [hrest] at her
          | some rest' =>
            simp only [hrest, Option.map_some, Option.some.injEq] at her
            subst her
            rw [eval_bindCall] at heval ⊢
            obtain ⟨vs, hvsO, hcallCont⟩ := result_bind_ok_inv heval
            have hvs := result_ofOption_ok_inv hvsO
            obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv hcallCont
            rw [← evalArgs_of_envRelUnbounded henv hfree, hvs]
            simp only [Result.ofOption, Result.bind_ok]
            have hcallP' : evalCall P' k g vs = .ok val :=
              evalCall_step_none_fwd_unbounded hProg hdom ih hpl hval
            rw [hcallP']
            simp only [Result.bind_ok]
            have henv' : EnvRelUnbounded (eraseVar y fv) (eraseVar y sv) cn'
                (ρ.insert y val) (ρ'.insert y val) := by
              dsimp only [cn']
              cases has : as with
              | cons _ _ =>
                simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
                exact henv.insert_data y val
              | nil =>
                simp only [List.isEmpty_nil, ↓reduceIte]
                cases hcf : constNatFunVal? P g with
                | none => exact henv.insert_data y val
                | some c =>
                  by_cases hcMin : minFuel ≤ c
                  · simp only [hcMin, ↓reduceIte]
                    rw [has] at hvs
                    simp only [evalArgs, Option.some.injEq] at hvs
                    subst hvs
                    have hvalEq : val = .lit (.nat c) := evalCall_constNatFunVal hcf hval
                    subst hvalEq
                    exact henv.insert_constNat y c
                  · simp only [hcMin, ↓reduceIte]
                    exact henv.insert_data y val
            exact eval_step_fwd_unbounded hProg hdom ih (ρ.insert y val) (ρ'.insert y val) J J' rest rest'
              (eraseVar y fv) (eraseVar y sv) cn' v hrest htrap henv' hJ hcont
        · cases her
      | some spec =>
        simp only [hpl] at her
        cases hget : as[spec.slot]? with
        | none => simp [hget] at her
        | some aFuel =>
          simp only [hget] at her
          split at her
          · rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            obtain ⟨hFuelOk, hRestFree⟩ := hcond
            cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest with
            | none => simp [hrest] at her
            | some rest' =>
              simp only [hrest, Option.map_some, Option.some.injEq] at her
              subst her
              rw [eval_bindCall] at heval ⊢
              obtain ⟨vsFull, hvsO, hcallCont⟩ := result_bind_ok_inv heval
              have hvsFull := result_ofOption_ok_inv hvsO
              obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv hcallCont
              obtain ⟨F, haEval⟩ := validFuelArg_eval_unbounded henv hFuelOk
              obtain ⟨hvsRem, hvsEq⟩ := evalArgs_split_at hget haEval hvsFull
              rw [← evalArgs_of_envRelUnbounded henv hRestFree, hvsRem]
              simp only [Result.ofOption, Result.bind_ok]
              rw [hvsEq] at hval
              rw [evalCall_step_some_fwd_unbounded hProg hdom ih hpl hval]
              simp only [Result.bind_ok]
              exact eval_step_fwd_unbounded hProg hdom ih (ρ.insert y val) (ρ'.insert y val) J J' rest rest'
                (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) v hrest htrap (henv.insert_data y val) hJ hcont
          · cases her
    | arg a =>
      cases a with
      | var z =>
        unfold eraseCode? at her
        unfold codeZeroArmsTrap at htrap
        dsimp only at her htrap
        by_cases hzFv : fv.contains z = true
        · simp only [hzFv, ↓reduceIte] at her htrap
          have hzMem : z ∈ fv := List.contains_iff_mem.mp hzFv
          rw [eval_bind_arg] at heval
          by_cases hzSv : sv.contains z = true
          · simp only [hzSv, ↓reduceIte] at her htrap
            obtain ⟨F, hgetZ⟩ := henv.2.2.1 z (List.contains_iff_mem.mp hzSv)
            have harg : evalRhs P ρ (.arg (.var z)) = .ok (.lit (.nat F)) := by
              simp [evalRhs_arg, Arg.eval, hgetZ, Result.ofOption]
            rw [harg] at heval
            simp only [Result.bind_ok] at heval
            exact eval_step_fwd_unbounded hProg hdom ih (ρ.insert y (.lit (.nat F))) ρ' J J' rest c'
              (y :: fv) (y :: sv) (eraseAssoc y cn) v her htrap (henv.insert_succ y F) hJ heval
          · simp only [hzSv, Bool.false_eq_true, ↓reduceIte] at her htrap
            obtain ⟨F, hgetZ⟩ := henv.2.1 z hzMem
            have harg : evalRhs P ρ (.arg (.var z)) = .ok (.lit (.nat F)) := by
              simp [evalRhs_arg, Arg.eval, hgetZ, Result.ofOption]
            rw [harg] at heval
            simp only [Result.bind_ok] at heval
            exact eval_step_fwd_unbounded hProg hdom ih (ρ.insert y (.lit (.nat F))) ρ' J J' rest c'
              (y :: fv) (eraseVar y sv) (eraseAssoc y cn) v her htrap (henv.insert_fuel y F) hJ heval
        · simp only [hzFv, Bool.false_eq_true, ↓reduceIte] at her htrap
          have hzNot : z ∉ fv := by simpa [List.contains_iff_mem] using hzFv
          cases hlu : lookupAssoc z cn with
          | none =>
            rw [hlu] at her; dsimp only at her
            cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest with
            | none => rw [hrest] at her; simp at her
            | some rest' =>
              rw [hrest] at her; simp only [Option.map_some, Option.some.injEq] at her
              subst her
              rw [eval_bind_arg] at heval ⊢
              obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv heval
              have hrhs : evalRhs P ρ (.arg (.var z)) = evalRhs P' ρ' (.arg (.var z)) :=
                evalRhs_of_envRelUnbounded hknown hctors henv (by simp [rhsFreeOf, argFreeOf, hzNot])
              rw [← hrhs, hval]
              simp only [Result.bind_ok]
              exact eval_step_fwd_unbounded hProg hdom ih (ρ.insert y val) (ρ'.insert y val) J J' rest rest'
                (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) v hrest htrap (henv.insert_data y val) hJ hcont
          | some cVal =>
            rw [hlu] at her; dsimp only at her
            cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) ((y, cVal) :: eraseAssoc y cn) rest with
            | none => rw [hrest] at her; simp at her
            | some rest' =>
              rw [hrest] at her; simp only [Option.map_some, Option.some.injEq] at her
              subst her
              have hgetZ := henv.2.2.2 z cVal hlu
              rw [eval_bind_arg] at heval ⊢
              have hrhs : evalRhs P ρ (.arg (.var z)) = evalRhs P' ρ' (.arg (.var z)) :=
                evalRhs_of_envRelUnbounded hknown hctors henv (by simp [rhsFreeOf, argFreeOf, hzNot])
              have hvalEq : evalRhs P ρ (.arg (.var z)) = .ok (.lit (.nat cVal)) := by
                simp [evalRhs_arg, Arg.eval, hgetZ, Result.ofOption]
              rw [hvalEq] at heval
              rw [← hrhs, hvalEq]
              simp only [Result.bind_ok] at heval ⊢
              exact eval_step_fwd_unbounded hProg hdom ih (ρ.insert y (.lit (.nat cVal))) (ρ'.insert y (.lit (.nat cVal))) J J' rest rest'
                (eraseVar y fv) (eraseVar y sv) ((y, cVal) :: eraseAssoc y cn) v hrest htrap
                (henv.insert_constNat y cVal) hJ heval
      | lit l =>
        unfold codeZeroArmsTrap at htrap
        dsimp only at htrap
        cases l with
        | nat cVal =>
          unfold eraseCode? at her
          dsimp only at her
          by_cases hcMin : minFuel ≤ cVal
          · simp only [hcMin, ↓reduceIte] at her
            cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) ((y, cVal) :: eraseAssoc y cn) rest with
            | none => rw [hrest] at her; simp at her
            | some rest' =>
              rw [hrest] at her; simp only [Option.map_some, Option.some.injEq] at her
              subst her
              rw [eval_bind_arg] at heval ⊢
              simp only [evalRhs_arg, Arg.eval, Result.ofOption, Result.bind_ok] at heval ⊢
              exact eval_step_fwd_unbounded hProg hdom ih (ρ.insert y (.lit (.nat cVal))) (ρ'.insert y (.lit (.nat cVal))) J J' rest rest'
                (eraseVar y fv) (eraseVar y sv) ((y, cVal) :: eraseAssoc y cn) v hrest htrap
                (henv.insert_constNat y cVal) hJ heval
          · simp only [hcMin, ↓reduceIte] at her
            cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest with
            | none => rw [hrest] at her; simp at her
            | some rest' =>
              rw [hrest] at her; simp only [Option.map_some, Option.some.injEq] at her
              subst her
              rw [eval_bind_arg] at heval ⊢
              simp only [evalRhs_arg, Arg.eval, Result.ofOption, Result.bind_ok] at heval ⊢
              exact eval_step_fwd_unbounded hProg hdom ih (ρ.insert y (.lit (.nat cVal))) (ρ'.insert y (.lit (.nat cVal))) J J' rest rest'
                (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) v hrest htrap
                (henv.insert_data y (.lit (.nat cVal))) hJ heval
        | str s =>
          unfold eraseCode? at her
          dsimp only at her
          cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest with
          | none => rw [hrest] at her; simp at her
          | some rest' =>
            rw [hrest] at her; simp only [Option.map_some, Option.some.injEq] at her
            subst her
            rw [eval_bind_arg] at heval ⊢
            simp only [evalRhs_arg, Arg.eval, Result.ofOption, Result.bind_ok] at heval ⊢
            exact eval_step_fwd_unbounded hProg hdom ih (ρ.insert y (.lit (.str s))) (ρ'.insert y (.lit (.str s))) J J' rest rest'
              (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) v hrest htrap
              (henv.insert_data y (.lit (.str s))) hJ heval
      | erased =>
        unfold eraseCode? at her
        unfold codeZeroArmsTrap at htrap
        dsimp only at her htrap
        cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest with
        | none => rw [hrest] at her; simp at her
        | some rest' =>
          rw [hrest] at her; simp only [Option.map_some, Option.some.injEq] at her
          subst her
          rw [eval_bind_arg] at heval ⊢
          simp only [evalRhs_arg, Arg.eval, Result.ofOption, Result.bind_ok] at heval ⊢
          exact eval_step_fwd_unbounded hProg hdom ih (ρ.insert y .erased) (ρ'.insert y .erased) J J' rest rest'
            (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) v hrest htrap
            (henv.insert_data y .erased) hJ heval
    | ctor ci as =>
      unfold eraseCode? at her
      unfold codeZeroArmsTrap at htrap
      dsimp only at her htrap
      split at her
      · rename_i hfree
        cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest with
        | none => rw [hrest] at her; simp at her
        | some rest' =>
          rw [hrest] at her; simp only [Option.map_some, Option.some.injEq] at her
          subst her
          rw [eval_bind_ctor] at heval ⊢
          obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv heval
          have hrhs : evalRhs P ρ (.ctor ci as) = evalRhs P' ρ' (.ctor ci as) :=
            evalRhs_of_envRelUnbounded hknown hctors henv (by simpa [rhsFreeOf] using hfree)
          rw [← hrhs, hval]
          simp only [Result.bind_ok]
          exact eval_step_fwd_unbounded hProg hdom ih (ρ.insert y val) (ρ'.insert y val) J J' rest rest'
            (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) v hrest htrap (henv.insert_data y val) hJ hcont
      · cases her
    | proj x kC i =>
      unfold eraseCode? at her
      unfold codeZeroArmsTrap at htrap
      dsimp only at her htrap
      by_cases hcond : (i == 0 && sv.contains x && P.known.natSucc == some kC) = true
      · simp only [hcond, ↓reduceIte] at her htrap
        simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hcond
        obtain ⟨⟨hi0, hxSv⟩, hkSucc⟩ := hcond
        subst hi0
        obtain ⟨F, hgetX⟩ := henv.2.2.1 x hxSv
        rw [eval_bind_proj] at heval
        cases F with
        | zero =>
          have hstuck : evalRhs P ρ (.proj x kC 0) = .stuck := by
            simp only [evalRhs_proj, hgetX, Result.ofOption, Result.bind_ok, projVal, Val.asCtor]
            cases P.known.natZero with
            | none => rfl
            | some kZ =>
              simp only [Option.map_some]
              split <;> rfl
          rw [hstuck] at heval
          cases heval
        | succ F' =>
          have hproj : evalRhs P ρ (.proj x kC 0) = .ok (.lit (.nat F')) := by
            simp [evalRhs_proj, hgetX, Result.ofOption, projVal, Val.asCtor, hkSucc]
          rw [hproj] at heval
          simp only [Result.bind_ok] at heval
          exact eval_step_fwd_unbounded hProg hdom ih (ρ.insert y (.lit (.nat F'))) ρ' J J' rest c'
            (y :: fv) (eraseVar y sv) (eraseAssoc y cn) v her htrap (henv.insert_fuel y F') hJ heval
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at her htrap
        split at her
        · rename_i hfree
          cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest with
          | none => rw [hrest] at her; simp at her
          | some rest' =>
            rw [hrest] at her; simp only [Option.map_some, Option.some.injEq] at her
            subst her
            rw [eval_bind_proj] at heval ⊢
            obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv heval
            have hrhs : evalRhs P ρ (.proj x kC i) = evalRhs P' ρ' (.proj x kC i) :=
              evalRhs_of_envRelUnbounded hknown hctors henv (by simpa [rhsFreeOf] using hfree)
            rw [← hrhs, hval]
            simp only [Result.bind_ok]
            exact eval_step_fwd_unbounded hProg hdom ih (ρ.insert y val) (ρ'.insert y val) J J' rest rest'
              (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) v hrest htrap (henv.insert_data y val) hJ hcont
        · cases her
    | prim op as =>
      unfold eraseCode? at her
      unfold codeZeroArmsTrap at htrap
      dsimp only at her htrap
      by_cases hdrop : isDropFuelSub sv op as = true
      · simp only [hdrop, ↓reduceIte] at her htrap
        cases op with
        | natSub =>
          cases as with
          | nil => simp [isDropFuelSub] at hdrop
          | cons a1 t1 =>
            cases a1 with
            | var x =>
              cases t1 with
              | nil => simp [isDropFuelSub] at hdrop
              | cons a2 t2 =>
                cases a2 with
                | lit l2 =>
                  cases l2 with
                  | nat n2 =>
                    cases n2 with
                    | zero => simp [isDropFuelSub] at hdrop
                    | succ m2 =>
                      cases m2 with
                      | zero =>
                        cases t2 with
                        | nil =>
                          have hxSv : x ∈ sv :=
                            List.contains_iff_mem.mp (by simpa [isDropFuelSub] using hdrop)
                          obtain ⟨F, hgetX⟩ := henv.2.2.1 x hxSv
                          rw [eval_bind_prim] at heval
                          have hsub : evalRhs P ρ (.prim .natSub [.var x, .lit (.nat 1)]) = .ok (.lit (.nat (F - 1))) := by
                            have hsem : Lam.Prim.sem .natSub [F, 1] = some (Src.PrimResult.nat (F - 1)) := rfl
                            simp [evalRhs_prim, evalArgs, Arg.eval, hgetX, Result.ofOption, primResult,
                              natArgs, hsem]
                          rw [hsub] at heval
                          simp only [Result.bind_ok] at heval
                          exact eval_step_fwd_unbounded hProg hdom ih (ρ.insert y (.lit (.nat (F - 1)))) ρ' J J' rest c'
                            (y :: fv) (eraseVar y sv) (eraseAssoc y cn) v her htrap (henv.insert_fuel y (F - 1)) hJ heval
                        | cons _ _ => simp [isDropFuelSub] at hdrop
                      | succ _ => simp [isDropFuelSub] at hdrop
                  | str _ => simp [isDropFuelSub] at hdrop
                | var _ | erased => simp [isDropFuelSub] at hdrop
            | lit _ | erased => simp [isDropFuelSub] at hdrop
        | natPred =>
          cases as with
          | nil => simp [isDropFuelSub] at hdrop
          | cons a1 t1 =>
            cases a1 with
            | var x =>
              cases t1 with
              | nil =>
                have hxSv : x ∈ sv :=
                  List.contains_iff_mem.mp (by simpa [isDropFuelSub] using hdrop)
                obtain ⟨F, hgetX⟩ := henv.2.2.1 x hxSv
                rw [eval_bind_prim] at heval
                have hpred : evalRhs P ρ (.prim .natPred [.var x]) = .ok (.lit (.nat (F - 1))) := by
                  have hsem : Lam.Prim.sem .natPred [F] = some (Src.PrimResult.nat (F - 1)) := rfl
                  simp [evalRhs_prim, evalArgs, Arg.eval, hgetX, Result.ofOption, primResult,
                    natArgs, hsem]
                rw [hpred] at heval
                simp only [Result.bind_ok] at heval
                exact eval_step_fwd_unbounded hProg hdom ih (ρ.insert y (.lit (.nat (F - 1)))) ρ' J J' rest c'
                  (y :: fv) (eraseVar y sv) (eraseAssoc y cn) v her htrap (henv.insert_fuel y (F - 1)) hJ heval
              | cons _ _ => simp [isDropFuelSub] at hdrop
            | lit _ | erased => simp [isDropFuelSub] at hdrop
        | _ => simp [isDropFuelSub] at hdrop
      · simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at her htrap
        have hFallback : ∀ (op' : Lam.Prim) (rest0 : Code),
            (if as.all (argFreeOf fv) then
              (eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest0).map
                (.bind y (.prim op' as))
            else none) = some c' →
            codeZeroArmsTrap P (eraseVar y fv) (eraseVar y sv) rest0 = true →
            rest0.size ≤ rest.size →
            eval P k ρ J (.bind y (.prim op' as) rest0) = .ok v →
            eval P' k ρ' J' c' = .ok v := by
          intro op' rest0 hfbE htr0 hsz heval0
          split at hfbE
          · rename_i hfree
            cases hrest : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest0 with
            | none => rw [hrest] at hfbE; simp at hfbE
            | some rest' =>
              rw [hrest] at hfbE; simp only [Option.map_some, Option.some.injEq] at hfbE
              subst hfbE
              rw [eval_bind_prim] at heval0 ⊢
              obtain ⟨val, hval, hcont⟩ := result_bind_ok_inv heval0
              have hrhs : evalRhs P ρ (.prim op' as) = evalRhs P' ρ' (.prim op' as) :=
                evalRhs_of_envRelUnbounded hknown hctors henv (by simpa [rhsFreeOf] using hfree)
              rw [← hrhs, hval]
              simp only [Result.bind_ok]
              exact eval_step_fwd_unbounded hProg hdom ih (ρ.insert y val) (ρ'.insert y val) J J' rest0 rest'
                (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) v hrest htr0 (henv.insert_data y val) hJ hcont
          · cases hfbE
        cases op with
        | natBeq =>
          generalize hrestEq : rest = restVal
          cases restVal with
          | case b' alts d =>
            rw [hrestEq] at her htrap
            dsimp only at her htrap
            by_cases hcond : (y == b' && isSuccEqZero sv as) = true
            · simp only [hcond, ↓reduceIte] at her htrap
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              obtain ⟨rfl, hvar⟩ := hcond
              cases hci : boolFalseCtor? P with
              | none => rw [hci] at her; simp at her
              | some ci =>
                rw [hci] at her htrap; dsimp only at her htrap
                split at her
                · cases her
                · rename_i falseBody hsel
                  rw [hsel] at htrap
                  simp only [Bool.and_eq_true] at htrap
                  obtain ⟨htrueOk, hfbTrap⟩ := htrap
                  cases hfb : eraseCode? P plan minFuel false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) falseBody with
                  | none => rw [hfb] at her; simp at her
                  | some fb' =>
                    rw [hfb] at her; simp only [Option.map_some, Option.some.injEq] at her
                    subst her
                    obtain ⟨_, hboolVal, har⟩ := boolFalseCtor?_spec hci
                    unfold isSuccEqZero at hvar
                    cases hnv : natEqZeroVar? as with
                    | none => rw [hnv] at hvar; simp at hvar
                    | some x =>
                      rw [hnv] at hvar; dsimp only at hvar
                      simp only [List.contains_iff_mem] at hvar
                      obtain ⟨F, hgetX⟩ := henv.2.2.1 x hvar
                      have hasCases : as = [.var x, .lit (.nat 0)] ∨ as = [.lit (.nat 0), .var x] := by
                        unfold natEqZeroVar? at hnv
                        split at hnv
                        · simp only [Option.some.injEq] at hnv; subst hnv; exact Or.inl rfl
                        · simp only [Option.some.injEq] at hnv; subst hnv; exact Or.inr rfl
                        · cases hnv
                      rw [hrestEq] at heval
                      cases F with
                      | zero =>
                        have hbeqTrue : evalRhs P ρ (.prim .natBeq as) = Result.ofOption (boolVal P true) := by
                          have hsem : Lam.Prim.sem .natBeq [0, 0] = some (Src.PrimResult.bool true) := rfl
                          rcases hasCases with rfl | rfl <;>
                            simp [evalRhs_prim, evalArgs, Arg.eval, hgetX, Result.ofOption,
                              primResult, natArgs, hsem]
                        rw [eval_bind_prim, hbeqTrue] at heval
                        cases hBT : P.known.boolTrue with
                        | none =>
                          simp only [boolVal, hBT, Result.ofOption] at heval
                          cases heval
                        | some kTrue =>
                          rw [hBT] at htrueOk
                          dsimp only at htrueOk
                          cases hCI : P.ctorInfo? kTrue with
                          | none =>
                            simp only [boolVal, ↓reduceIte, hBT, hCI, Option.map_none, Result.ofOption] at heval
                            cases heval
                          | some ciTrue =>
                            have hbv : boolVal P true = some (.ctor ciTrue []) := by
                              simp [boolVal, hBT, hCI]
                            rw [hbv] at heval
                            simp only [Result.ofOption, Result.bind_ok] at heval
                            rw [eval_case, Src.NatMap.get?_insert_self] at heval
                            simp only [Result.ofOption, Result.bind_ok, Val.asCtor] at heval
                            rw [ctorInfo?_key hCI] at heval
                            exact (evalAlts_ne_ok_of_isTrapBranch htrueOk heval).elim
                      | succ F' =>
                        have hneq : evalRhs P ρ (.prim .natBeq as) = .ok (.ctor ci []) := by
                          rcases hasCases with rfl | rfl
                          · have hsem : Lam.Prim.sem .natBeq [F' + 1, 0] = some (Src.PrimResult.bool false) := rfl
                            simp [evalRhs_prim, evalArgs, Arg.eval, hgetX, Result.ofOption, primResult,
                              natArgs, hsem, hboolVal]
                          · have hsem : Lam.Prim.sem .natBeq [0, F' + 1] = some (Src.PrimResult.bool false) := rfl
                            simp [evalRhs_prim, evalArgs, Arg.eval, hgetX, Result.ofOption, primResult,
                              natArgs, hsem, hboolVal]
                        rw [eval_bind_prim, hneq] at heval
                        simp only [Result.bind_ok] at heval
                        rw [eval_case, Src.NatMap.get?_insert_self] at heval
                        simp only [Result.ofOption, Result.bind_ok, Val.asCtor] at heval
                        rw [evalAlts_of_selectAlt hsel] at heval
                        rw [eval_bind_ctor]
                        have hctor : evalRhs P' ρ' (.ctor ci []) = .ok (.ctor ci []) := by
                          simp [evalRhs_ctor, evalArgs, Result.ofOption, har]
                        rw [hctor]
                        simp only [Result.bind_ok]
                        have hlt : falseBody.size < rest.size := by
                          have hs := selectAlt_size_le hsel
                          rw [hrestEq]; simp only [Code.size]; omega
                        exact eval_step_fwd_unbounded hProg hdom ih (ρ.insert y (.ctor ci [])) (ρ'.insert y (.ctor ci [])) J J'
                          falseBody fb' (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) v hfb hfbTrap
                          (henv.insert_data y (.ctor ci [])) hJ heval
            · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at her htrap
              exact hFallback .natBeq (.case b' alts d) her htrap (by simp [hrestEq]) (by rw [← hrestEq]; exact heval)
          | _ =>
            rw [hrestEq] at her htrap
            dsimp only at her htrap
            exact hFallback .natBeq _ her htrap (by simp [hrestEq]) (by rw [← hrestEq]; exact heval)
        | _ =>
          dsimp only at her htrap
          exact hFallback _ rest her htrap (Nat.le_refl _) heval
  | .jp j ps isRec b rest =>
    unfold eraseCode? at her
    unfold codeZeroArmsTrap at htrap
    simp only [Bool.and_eq_true] at htrap
    obtain ⟨hbTrap, hrestTrap⟩ := htrap
    cases hb : eraseCode? P plan minFuel false (eraseVars ps fv) (eraseVars ps sv) (eraseAssocs ps cn) b with
    | none => simp [hb] at her
    | some b' =>
      cases hrest : eraseCode? P plan minFuel false fv sv cn rest with
      | none => simp [hb, hrest] at her
      | some rest' =>
        simp only [hb, hrest, Option.some.injEq] at her
        subst her
        rw [eval_jp] at heval ⊢
        have heRel : JEntryRelUnbounded P plan minFuel
            { id := j, charged := false, env := ρ, params := ps, body := b, isRec := isRec }
            { id := j, charged := false, env := ρ', params := ps, body := b', isRec := isRec } :=
          ⟨rfl, rfl, rfl, rfl, fv, sv, cn, hb, hbTrap, henv⟩
        exact eval_step_fwd_unbounded hProg hdom ih ρ ρ' _ _ rest rest' fv sv cn v hrest hrestTrap henv (.cons heRel hJ) heval
  | .jmp j as =>
    unfold eraseCode? at her
    split at her
    · rename_i hfree
      simp only [Option.some.injEq] at her
      subst her
      rw [eval_jmp] at heval ⊢
      obtain ⟨p, hpO, hrestEval⟩ := result_bind_ok_inv heval
      have hp := result_ofOption_ok_inv hpO
      rcases p with ⟨e, rest⟩
      obtain ⟨vs, hvsO, hjump⟩ := result_bind_ok_inv hrestEval
      have hvs := result_ofOption_ok_inv hvsO
      obtain ⟨e', rest', hlu', heRel, hrestRel⟩ := lookupJ_of_JStackRelUnbounded_fwd hJ hp
      rw [hlu', ← evalArgs_of_envRelUnbounded henv hfree, hvs]
      simp only [Result.ofOption, Result.bind_ok]
      unfold jumpTo at hjump ⊢
      rw [← heRel.2.2.1, ← heRel.2.1]
      split at hjump
      · rename_i hlen
        simp only [hlen, ↓reduceIte]
        rcases heRel with ⟨h1, h2, h3, h4, fvJ, svJ, cnJ, hbJ, htrJ, henvJ⟩
        have hlenE : e.params.length = vs.length := hlen.symm
        by_cases hch : e.charged = true
        · simp only [hch, ↓reduceIte] at hjump ⊢
          cases k with
          | zero => simp [later] at hjump
          | succ k0 =>
            simp only [later] at hjump ⊢
            have henvJ0 := henvJ.bindAll_data hlenE
            have hJ0 := JStackRelUnbounded.after ⟨h1, h2, h3, h4, fvJ, svJ, cnJ, hbJ, htrJ, henvJ⟩ hrestRel
            exact (ih k0 (by omega)).2.2 _ _ _ _ e.body e'.body
              (eraseVars e.params fvJ) (eraseVars e.params svJ) (eraseAssocs e.params cnJ) v
              hbJ htrJ henvJ0 hJ0 hjump
        · simp only [hch, Bool.false_eq_true, ↓reduceIte] at hjump ⊢
          have heChFalse : e.charged = false := Bool.eq_false_iff.mpr hch
          have hlt : e.body.size + jweight (e.after rest) < (Code.jmp j as).size + jweight J := by
            have := jump_measure hp heChFalse
            simp only [Code.size] at this ⊢
            exact this
          have henvJ0 := henvJ.bindAll_data hlenE
          have hJ0 := JStackRelUnbounded.after ⟨h1, h2, h3, h4, fvJ, svJ, cnJ, hbJ, htrJ, henvJ⟩ hrestRel
          exact eval_step_fwd_unbounded hProg hdom ih _ _ _ _ e.body e'.body
            (eraseVars e.params fvJ) (eraseVars e.params svJ) (eraseAssocs e.params cnJ) v
            hbJ htrJ henvJ0 hJ0 hjump
      · cases hjump
    · cases her
  | .case x alts d =>
    unfold eraseCode? at her
    unfold codeZeroArmsTrap at htrap
    by_cases hxSvB : sv.contains x = true
    · simp only [hxSvB, ↓reduceIte] at her htrap
      have hxSv : x ∈ sv := List.contains_iff_mem.mp hxSvB
      cases hkSucc : P.known.natSucc with
      | none => rw [hkSucc] at her; simp at her
      | some kSucc =>
        rw [hkSucc] at her htrap; dsimp only at her htrap
        split at her
        · cases her
        · rename_i succBody hsel
          rw [hsel] at htrap
          simp only [Bool.and_eq_true] at htrap
          obtain ⟨hzeroOk, hsuccTrap⟩ := htrap
          obtain ⟨F, hgetX⟩ := henv.2.2.1 x hxSv
          rw [eval_case, hgetX] at heval
          cases F with
          | zero =>
            simp only [Result.ofOption, Result.bind_ok, Val.asCtor] at heval
            cases hZ : P.known.natZero with
            | none => simp [hZ] at heval
            | some kZero =>
              rw [hZ] at heval hzeroOk
              simp only [Option.map_some] at heval
              dsimp only at hzeroOk
              exact (evalAlts_ne_ok_of_isTrapBranch hzeroOk heval).elim
          | succ F' =>
            simp only [Result.ofOption, Result.bind_ok, Val.asCtor, hkSucc, Option.map_some] at heval
            rw [evalAlts_of_selectAlt hsel] at heval
            have hlt : succBody.size ≤ Code.altsSize alts + Code.optSize d :=
              selectAlt_size_le hsel
            exact eval_step_fwd_unbounded hProg hdom ih ρ ρ' J J' succBody c' fv sv cn v her hsuccTrap henv hJ heval
    · simp only [hxSvB, Bool.false_eq_true, ↓reduceIte] at her htrap
      simp only [Bool.and_eq_true] at htrap
      obtain ⟨haltsTrap, hdTrap⟩ := htrap
      split at her
      · rename_i hxFree
        cases ha : eraseAlts? P plan minFuel false fv sv cn alts with
        | none => simp [ha] at her
        | some alts' =>
          cases hd : eraseOpt? P plan minFuel false fv sv cn d with
          | none => simp [ha, hd] at her
          | some d' =>
            simp only [ha, hd, Option.some.injEq] at her
            subst her
            rw [eval_case] at heval ⊢
            have hxNot : x ∉ fv := by simpa using hxFree
            rw [← henv.1 x hxNot]
            obtain ⟨val, hvalO, hmatch⟩ := result_bind_ok_inv heval
            have hval := result_ofOption_ok_inv hvalO
            rw [hval]
            simp only [Result.ofOption, Result.bind_ok]
            rw [hknown]
            cases hasC : val.asCtor P.known with
            | none => rw [hasC] at hmatch; cases hmatch
            | some kf =>
              rw [hasC] at hmatch
              exact evalAlts_step_fwd_unbounded hProg hdom ih ρ ρ' J J' kf.1 alts alts' d d'
                fv sv cn v ha hd haltsTrap hdTrap henv hJ hmatch
      · cases her
  | .ret a =>
    unfold eraseCode? at her
    split at her
    · rename_i hfree
      simp only [Option.some.injEq] at her
      subst her
      rw [eval_ret] at heval ⊢
      rw [← arg_eval_of_envRelUnbounded henv hfree]
      exact heval
    · cases her
  | .tcall g as =>
    unfold eraseCode? at her
    cases hpl : plan.get? g with
    | none =>
      simp only [hpl] at her
      split at her
      · rename_i hfree
        simp only [Option.some.injEq] at her
        subst her
        rw [eval_tcall] at heval ⊢
        obtain ⟨vs, hvsO, hcall⟩ := result_bind_ok_inv heval
        have hvs := result_ofOption_ok_inv hvsO
        rw [← evalArgs_of_envRelUnbounded henv hfree, hvs]
        simp only [Result.ofOption, Result.bind_ok]
        exact evalCall_step_none_fwd_unbounded hProg hdom ih hpl hcall
      · cases her
    | some spec =>
      simp only [hpl] at her
      cases hget : as[spec.slot]? with
      | none => simp [hget] at her
      | some aFuel =>
        simp only [hget] at her
        split at her
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          obtain ⟨hFuelOk, hRestFree⟩ := hcond
          simp only [Option.some.injEq] at her
          subst her
          rw [eval_tcall] at heval ⊢
          obtain ⟨vsFull, hvsO, hcall⟩ := result_bind_ok_inv heval
          have hvsFull := result_ofOption_ok_inv hvsO
          obtain ⟨F, haEval⟩ := validFuelArg_eval_unbounded henv hFuelOk
          obtain ⟨hvsRem, hvsEq⟩ := evalArgs_split_at hget haEval hvsFull
          rw [← evalArgs_of_envRelUnbounded henv hRestFree, hvsRem]
          simp only [Result.ofOption, Result.bind_ok]
          rw [hvsEq] at hcall
          exact evalCall_step_some_fwd_unbounded hProg hdom ih hpl hcall
        · cases her
  | .trap =>
    unfold eraseCode? at her
    simp only [Option.some.injEq] at her
    subst her
    rw [eval_trap] at heval
    cases heval
termination_by c.size + jweight J
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (simp only [Code.size]; omega)
    | (simp only [Code.size, jweight, JEntry.weight, Bool.false_eq_true, ↓reduceIte]; omega)

theorem evalAlts_step_fwd_unbounded (hProg : eraseProgramTrapOnly? P plan minFuel = some P')
    (hdom : ∀ f fd, P.fun? f = some fd → f < P.size)
    {k : Nat} (ih : ClockIHFwdUnbounded P P' plan minFuel k)
    (ρ ρ' : Env) (J J' : List JEntry) (key : Key.CtorKey)
    (alts alts' : List Alt) (d d' : Option Code)
    (fv sv : List Var) (cn : List (Var × Nat)) (v : Val)
    (ha : eraseAlts? P plan minFuel false fv sv cn alts = some alts')
    (hd : eraseOpt? P plan minFuel false fv sv cn d = some d')
    (haTrap : altsZeroArmsTrap P fv sv alts = true)
    (hdTrap : optZeroArmsTrap P fv sv d = true)
    (henv : EnvRelUnbounded fv sv cn ρ ρ')
    (hJ : JStackRelUnbounded P plan minFuel J J')
    (heval : evalAlts P k ρ J key alts d = .ok v) :
    evalAlts P' k ρ' J' key alts' d' = .ok v := by
  match alts with
  | [] =>
    simp only [eraseAlts?, Option.some.injEq] at ha
    subst ha
    generalize hdEq : d = dVal
    cases dVal with
    | none =>
      rw [hdEq] at hd heval
      simp only [eraseOpt?, Option.some.injEq] at hd
      subst hd
      rw [evalAlts_nil] at heval
      cases heval
    | some dc =>
      rw [hdEq] at hd hdTrap heval
      unfold eraseOpt? at hd
      unfold optZeroArmsTrap at hdTrap
      cases hdc : eraseCode? P plan minFuel false fv sv cn dc with
      | none => simp [hdc] at hd
      | some dc' =>
        simp only [hdc, Option.map_some, Option.some.injEq] at hd
        subst hd
        rw [evalAlts_nil] at heval ⊢
        have hdcSize : dc.size = Code.optSize d := by rw [hdEq]; rfl
        exact eval_step_fwd_unbounded hProg hdom ih ρ ρ' J J' dc dc' fv sv cn v hdc hdTrap henv hJ heval
  | .mk key' body :: rest =>
    unfold eraseAlts? at ha
    unfold altsZeroArmsTrap at haTrap
    simp only [Bool.and_eq_true] at haTrap
    obtain ⟨hbTrap, hrTrap⟩ := haTrap
    cases hb : eraseCode? P plan minFuel false fv sv cn body with
    | none => simp [hb] at ha
    | some body' =>
      cases hr : eraseAlts? P plan minFuel false fv sv cn rest with
      | none => simp [hb, hr] at ha
      | some rest' =>
        simp only [hb, hr, Option.some.injEq] at ha
        subst ha
        rw [evalAlts_cons] at heval ⊢
        split at heval
        · rename_i hkeq
          simp only [hkeq, ↓reduceIte]
          exact eval_step_fwd_unbounded hProg hdom ih ρ ρ' J J' body body' fv sv cn v hb hbTrap henv hJ heval
        · rename_i hkne
          simp only [hkne, ↓reduceIte]
          have hbodyPos : 0 < body.size := Code.size_pos body
          exact evalAlts_step_fwd_unbounded hProg hdom ih ρ ρ' J J' key rest rest' d d' fv sv cn v hr hd hrTrap hdTrap henv hJ heval
termination_by Code.altsSize alts + Code.optSize d + jweight J + 1
decreasing_by
  all_goals simp_wf
  all_goals try simp only [Code.altsSize]
  all_goals omega

end

/-- Master strong-induction theorem for unbounded forward simulation over ALL clocks `k : Nat`. -/
theorem fuelErase_master_fwd_unbounded (hProg : eraseProgramTrapOnly? P plan minFuel = some P')
    (hdom : ∀ f fd, P.fun? f = some fd → f < P.size)
    (k : Nat) : ClockIHFwdUnbounded P P' plan minFuel k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro j hj
    have ihJ : ClockIHFwdUnbounded P P' plan minFuel j := ih j hj
    refine ⟨?_, ?_, ?_⟩
    · intro f vs v hnone heval
      exact evalCall_step_none_fwd_unbounded hProg hdom ihJ hnone heval
    · intro f spec vs v hsome F heval
      exact evalCall_step_some_fwd_unbounded hProg hdom ihJ hsome heval
    · intro ρ ρ' J J' c c' fv sv cn v her htr henv hJ heval
      exact eval_step_fwd_unbounded hProg hdom ihJ ρ ρ' J J' c c' fv sv cn v her htr henv hJ heval

end UnboundedForwardInduction

/-- **Headline Theorem 5 (Unbounded Forward Soundness, Trap-Only 0-Fuel Arms)**:
For any trap-only certified fuel-erased program `eraseProgramTrapOnly? P plan minFuel = some P'`
whose original function domain lies below `P.size`, any non-erased entrypoint `f`
(`plan.get? f = none`), and **ARBITRARY** clock `k : Nat` (no `k ≤ minFuel` bound!):
if `P` evaluates `f vs` to `.ok v` at clock `k`, then `P'` also evaluates `f vs` to `.ok v`
at clock `k`. -/
theorem evalCall_fuelErase_fwd_unbounded {P P' : Program} {plan : FuelPlan} {minFuel : Nat}
    (hProg : eraseProgramTrapOnly? P plan minFuel = some P')
    (hdom : ∀ f fd, P.fun? f = some fd → f < P.size)
    {k : Nat}
    {f : FunId} (hnotErased : plan.get? f = none)
    {vs : List Val} {v : Val}
    (heval : evalCall P k f vs = .ok v) :
    evalCall P' k f vs = .ok v :=
  (fuelErase_master_fwd_unbounded hProg hdom (k + 1) k (Nat.lt_succ_self k)).1
    f vs v hnotErased heval

/-- **Headline Theorem 6 (Per-SCC Unbounded Forward Soundness, Trap-Only 0-Fuel Arms)**:
For any trap-only certified program `eraseProgramTrapOnly? P plan minFuel = some P'`,
any fuel-erased function `f` (`plan.get? f = some spec`), **ARBITRARY** clock `k : Nat`,
and **ARBITRARY** fuel `F : Nat`: if `P` evaluates `f (insertAt spec.slot (.lit (.nat F)) vs)`
to `.ok v`, then `P'` evaluates `f vs` to `.ok v`. -/
theorem evalCall_fuelErase_erased_fwd_unbounded {P P' : Program} {plan : FuelPlan} {minFuel : Nat}
    (hProg : eraseProgramTrapOnly? P plan minFuel = some P')
    (hdom : ∀ f fd, P.fun? f = some fd → f < P.size)
    {k : Nat}
    {f : FunId} {spec : FuelSpec} (hsome : plan.get? f = some spec)
    {vs : List Val} {v : Val} {F : Nat}
    (heval : evalCall P k f (insertAt spec.slot (.lit (.nat F)) vs) = .ok v) :
    evalCall P' k f vs = .ok v :=
  (fuelErase_master_fwd_unbounded hProg hdom (k + 1) k (Nat.lt_succ_self k)).2.1
    f spec vs v hsome F heval

end Soundness

/-! ## 5. External Fuel Rebinding (Existential Fuel Soundness) -/

/-- Replace the `i`-th element of `xs` with `a`. -/
def setAt {α : Type} : Nat → α → List α → List α
  | _, _, [] => []
  | 0, a, _ :: xs => a :: xs
  | i + 1, a, x :: xs => x :: setAt i a xs

theorem removeAt_setAt {α : Type} : ∀ {i : Nat} {a : α} {xs : List α},
    removeAt i (setAt i a xs) = removeAt i xs
  | i, _, [] => by cases i <;> rfl
  | 0, _, _ :: _ => rfl
  | i + 1, a, _ :: xs => by simp [setAt, removeAt, removeAt_setAt]

theorem getElem?_setAt_self {α : Type} : ∀ {i : Nat} {a : α} {xs : List α},
    i < xs.length → (setAt i a xs)[i]? = some a
  | _, _, [], h => by simp at h
  | 0, _, _ :: _, _ => rfl
  | i + 1, a, _ :: xs, h => by
    simp only [setAt, List.getElem?_cons_succ]
    exact getElem?_setAt_self (Nat.lt_of_succ_lt_succ h)

mutual

/-- Rebind external (non-tracked) call sites into `plan` so their fuel argument is
`.lit (.nat F)`. Used to state existential-fuel soundness (`∀ F ≥ k, ...`) when an
external caller supplies dynamic or `< 2^39` fuel. -/
def rebindCode (P : Program) (plan : FuelPlan) (F : Nat) (fuelVars succVars : List Var) :
    Code → Code
  | .bind y (.proj x kSucc 0) c' =>
    if succVars.contains x && P.known.natSucc == some kSucc then
      .bind y (.proj x kSucc 0) (rebindCode P plan F (y :: fuelVars) (eraseVar y succVars) c')
    else
      .bind y (.proj x kSucc 0) (rebindCode P plan F (eraseVar y fuelVars) (eraseVar y succVars) c')
  | .bind y (.prim .natSub [.var x, .lit (.nat 1)]) c' =>
    if succVars.contains x then
      .bind y (.prim .natSub [.var x, .lit (.nat 1)])
        (rebindCode P plan F (y :: fuelVars) (eraseVar y succVars) c')
    else
      .bind y (.prim .natSub [.var x, .lit (.nat 1)])
        (rebindCode P plan F (eraseVar y fuelVars) (eraseVar y succVars) c')
  | .bind y (.prim .natPred [.var x]) c' =>
    if succVars.contains x then
      .bind y (.prim .natPred [.var x])
        (rebindCode P plan F (y :: fuelVars) (eraseVar y succVars) c')
    else
      .bind y (.prim .natPred [.var x])
        (rebindCode P plan F (eraseVar y fuelVars) (eraseVar y succVars) c')
  | .bind y (.arg (.var z)) c' =>
    if fuelVars.contains z then
      let sv' := if succVars.contains z then y :: succVars else eraseVar y succVars
      .bind y (.arg (.var z)) (rebindCode P plan F (y :: fuelVars) sv' c')
    else
      .bind y (.arg (.var z)) (rebindCode P plan F (eraseVar y fuelVars) (eraseVar y succVars) c')
  | .bind y (.call g as) c' =>
    let as' := match plan.get? g with
      | some spec =>
        match as[spec.slot]? with
        | some (.var z) => if fuelVars.contains z then as else setAt spec.slot (.lit (.nat F)) as
        | some _ => setAt spec.slot (.lit (.nat F)) as
        | none => as
      | none => as
    .bind y (.call g as') (rebindCode P plan F (eraseVar y fuelVars) (eraseVar y succVars) c')
  | .bind y r c' =>
    .bind y r (rebindCode P plan F (eraseVar y fuelVars) (eraseVar y succVars) c')
  | .jp j ps isRec b c' =>
    .jp j ps isRec
      (rebindCode P plan F (eraseVars ps fuelVars) (eraseVars ps succVars) b)
      (rebindCode P plan F fuelVars succVars c')
  | .case x alts d =>
    .case x (rebindAlts P plan F fuelVars succVars alts) (rebindOpt P plan F fuelVars succVars d)
  | .tcall g as =>
    let as' := match plan.get? g with
      | some spec =>
        match as[spec.slot]? with
        | some (.var z) => if fuelVars.contains z then as else setAt spec.slot (.lit (.nat F)) as
        | some _ => setAt spec.slot (.lit (.nat F)) as
        | none => as
      | none => as
    .tcall g as'
  | c => c

def rebindAlts (P : Program) (plan : FuelPlan) (F : Nat) (fuelVars succVars : List Var) :
    List Alt → List Alt
  | [] => []
  | .mk k b :: rest =>
    .mk k (rebindCode P plan F fuelVars succVars b) :: rebindAlts P plan F fuelVars succVars rest

def rebindOpt (P : Program) (plan : FuelPlan) (F : Nat) (fuelVars succVars : List Var) :
    Option Code → Option Code
  | none => none
  | some c => some (rebindCode P plan F fuelVars succVars c)

end

/-- Rebind all external fuel arguments into `plan` to `.lit (.nat F)`. -/
def rebindExternalFuel (P : Program) (plan : FuelPlan) (F : Nat) : Program :=
  let funs' := (List.range P.size).foldl (init := P.funs) fun acc f =>
    match P.fun? f with
    | none => acc
    | some fd =>
      let (fv, sv) := match plan.get? f with
        | none => ([], [])
        | some spec =>
          match fd.params[spec.slot]? with
          | none => ([], [])
          | some (pFuel, _) =>
            ([pFuel], match spec.mode with | .peel => [pFuel] | .pass => [])
      acc.insert f { fd with body := rebindCode P plan F fv sv fd.body }
  { P with funs := funs' }

section RebindSoundness

private theorem boolFalseCtor?_eq_of_known_ctors {P P2 : Program}
    (hknown : P2.known = P.known) (hctors : P2.ctors = P.ctors) :
    boolFalseCtor? P2 = boolFalseCtor? P := by
  simp only [boolFalseCtor?, Program.ctorInfo?, hknown, hctors]

private theorem selectAlt_rebindAlts (P : Program) (plan : FuelPlan) (F : Nat) (fv sv : List Var)
    (key : Key.CtorKey) :
    ∀ (alts : List Alt) (d : Option Code),
      selectAlt key (rebindAlts P plan F fv sv alts) (rebindOpt P plan F fv sv d) =
        (selectAlt key alts d).map (rebindCode P plan F fv sv)
  | [], none => rfl
  | [], some _ => rfl
  | .mk k b :: rest, d => by
    simp only [rebindAlts, selectAlt]
    split
    · rfl
    · exact selectAlt_rebindAlts P plan F fv sv key rest d

private theorem rebindCallArgs_spec {fv : List Var} {cn2 : List (Var × Nat)} {F slot : Nat}
    {as : List Arg} {aFuel : Arg}
    (hget : as[slot]? = some aFuel) :
    let as' := match as[slot]? with
      | some (.var z) => if fv.contains z then as else setAt slot (.lit (.nat F)) as
      | some _ => setAt slot (.lit (.nat F)) as
      | none => as
    ∃ aFuel', as'[slot]? = some aFuel' ∧
      isValidFuelArg fv cn2 F false aFuel' = true ∧
      removeAt slot as' = removeAt slot as := by
  have hlt : slot < as.length := (List.getElem?_eq_some_iff.mp hget).1
  dsimp only
  rw [hget]
  cases aFuel with
  | var z =>
    by_cases hz : fv.contains z = true
    · simp only [hz, ↓reduceIte]
      exact ⟨.var z, hget, by unfold isValidFuelArg; dsimp only; rw [hz]; rfl, trivial⟩
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      exact ⟨.lit (.nat F), getElem?_setAt_self hlt, by simp [isValidFuelArg], removeAt_setAt⟩
  | lit _ =>
    exact ⟨.lit (.nat F), getElem?_setAt_self hlt, by simp [isValidFuelArg], removeAt_setAt⟩
  | erased =>
    exact ⟨.lit (.nat F), getElem?_setAt_self hlt, by simp [isValidFuelArg], removeAt_setAt⟩

private theorem rebindCode_bind_proj_of_not_drop (P : Program) (plan : FuelPlan) (F : Nat)
    (fv sv : List Var) (y x : Var) (kC : Key.CtorKey) (i : Nat) (rest : Code)
    (hnot : (i == 0 && sv.contains x && P.known.natSucc == some kC) = false) :
    rebindCode P plan F fv sv (.bind y (.proj x kC i) rest) =
      .bind y (.proj x kC i) (rebindCode P plan F (eraseVar y fv) (eraseVar y sv) rest) := by
  cases i with
  | zero =>
    simp only [beq_self_eq_true, Bool.true_and] at hnot
    simp only [rebindCode, hnot, Bool.false_eq_true, ↓reduceIte]
  | succ _ => rfl

private theorem rebindCode_bind_prim_of_not_drop (P : Program) (plan : FuelPlan) (F : Nat)
    (fv sv : List Var) (y : Var) (op : Lam.Prim) (as : List Arg) (rest : Code)
    (hnot : isDropFuelSub sv op as = false) :
    rebindCode P plan F fv sv (.bind y (.prim op as) rest) =
      .bind y (.prim op as) (rebindCode P plan F (eraseVar y fv) (eraseVar y sv) rest) := by
  cases op with
  | natSub =>
    cases as with
    | nil => rfl
    | cons a1 t1 =>
      cases a1 with
      | var x =>
        cases t1 with
        | nil => rfl
        | cons a2 t2 =>
          cases a2 with
          | lit l2 =>
            cases l2 with
            | nat n2 =>
              cases n2 with
              | zero => rfl
              | succ m2 =>
                cases m2 with
                | zero =>
                  cases t2 with
                  | nil =>
                    have hx : sv.contains x = false := by simpa [isDropFuelSub] using hnot
                    rw [show (0 + 1 : Nat) = 1 from rfl]
                    simp only [rebindCode, hx, Bool.false_eq_true, ↓reduceIte]
                  | cons _ _ => rfl
                | succ _ => rfl
            | str _ => rfl
          | var _ | erased => rfl
      | lit _ | erased => rfl
  | natPred =>
    cases as with
    | nil => rfl
    | cons a1 t1 =>
      cases a1 with
      | var x =>
        cases t1 with
        | nil =>
          have hx : sv.contains x = false := by simpa [isDropFuelSub] using hnot
          simp only [rebindCode, hx, Bool.false_eq_true, ↓reduceIte]
        | cons _ _ => rfl
      | lit _ | erased => rfl
  | _ => rfl

private theorem rebindCode_not_case (P : Program) (plan : FuelPlan) (F : Nat)
    (fv sv : List Var) {c : Code}
    (hc : (match c with | .case _ _ _ => false | _ => true) = true) :
    (match rebindCode P plan F fv sv c with | .case _ _ _ => false | _ => true) = true := by
  cases c with
  | case _ _ _ => cases hc
  | jp _ _ _ _ _ | jmp _ _ | ret _ | tcall _ _ | trap => rfl
  | bind y r rest =>
    cases r with
    | call _ _ | ctor _ _ => rfl
    | arg a =>
      cases a with
      | var z =>
        by_cases hz : fv.contains z = true
        · simp only [rebindCode, hz, ↓reduceIte]
        · simp only [rebindCode, hz, Bool.false_eq_true, ↓reduceIte]
      | lit _ | erased => rfl
    | proj x kC i =>
      cases i with
      | zero =>
        by_cases hcond : (sv.contains x && P.known.natSucc == some kC) = true
        · simp only [rebindCode, hcond, ↓reduceIte]
        · simp only [rebindCode, hcond, Bool.false_eq_true, ↓reduceIte]
      | succ _ => rfl
    | prim op as =>
      cases op with
      | natSub =>
        cases as with
        | nil => rfl
        | cons a1 t1 =>
          cases a1 with
          | var x =>
            cases t1 with
            | nil => rfl
            | cons a2 t2 =>
              cases a2 with
              | lit l2 =>
                cases l2 with
                | nat n2 =>
                  cases n2 with
                  | zero => rfl
                  | succ m2 =>
                    cases m2 with
                    | zero =>
                      cases t2 with
                      | nil =>
                        rw [show (0 + 1 : Nat) = 1 from rfl]
                        by_cases hx : sv.contains x = true
                        · simp only [rebindCode, hx, ↓reduceIte]
                        · simp only [rebindCode, hx, Bool.false_eq_true, ↓reduceIte]
                      | cons _ _ => rfl
                    | succ _ => rfl
                | str _ => rfl
              | var _ | erased => rfl
          | lit _ | erased => rfl
      | natPred =>
        cases as with
        | nil => rfl
        | cons a1 t1 =>
          cases a1 with
          | var x =>
            cases t1 with
            | nil =>
              by_cases hx : sv.contains x = true
              · simp only [rebindCode, hx, ↓reduceIte]
              · simp only [rebindCode, hx, Bool.false_eq_true, ↓reduceIte]
            | cons _ _ => rfl
          | lit _ | erased => rfl
      | _ => rfl

mutual

theorem eraseCode?_rebindCode {P P2 : Program} {plan : FuelPlan} {minFuel F : Nat}
    (hknown : P2.known = P.known) (hctors : P2.ctors = P.ctors)
    (fv sv : List Var) (cn1 cn2 : List (Var × Nat)) (c c' : Code)
    (h : eraseCode? P plan minFuel true fv sv cn1 c = some c') :
    eraseCode? P2 plan F false fv sv cn2 (rebindCode P plan F fv sv c) = some c' := by
  match c with
  | .bind y r rest =>
    cases r with
    | call g as =>
      unfold eraseCode? at h
      simp only [rebindCode]
      cases hpl : plan.get? g with
      | none =>
        simp only [hpl] at h ⊢
        split at h
        · rename_i hfree
          set cn1' :=
            if as.isEmpty then
              match constNatFunVal? P g with
              | some c =>
                if minFuel ≤ c then (y, c) :: eraseAssoc y cn1 else eraseAssoc y cn1
              | none => eraseAssoc y cn1
            else eraseAssoc y cn1
          cases hrest : eraseCode? P plan minFuel true (eraseVar y fv) (eraseVar y sv) cn1' rest with
          | none => simp [hrest] at h
          | some rest' =>
            simp only [hrest, Option.map_some, Option.some.injEq] at h
            subst h
            unfold eraseCode?
            simp only [hpl, hfree, ↓reduceIte]
            set cn2' :=
              if as.isEmpty then
                match constNatFunVal? P2 g with
                | some c =>
                  if F ≤ c then (y, c) :: eraseAssoc y cn2 else eraseAssoc y cn2
                | none => eraseAssoc y cn2
              else eraseAssoc y cn2
            rw [eraseCode?_rebindCode hknown hctors (eraseVar y fv) (eraseVar y sv) cn1' cn2' rest rest' hrest]
            rfl
        · cases h
      | some spec =>
        simp only [hpl] at h ⊢
        cases hget : as[spec.slot]? with
        | none => simp [hget] at h
        | some aFuel =>
          simp only [hget] at h
          split at h
          · rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            obtain ⟨_, hRestFree⟩ := hcond
            cases hrest : eraseCode? P plan minFuel true (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn1) rest with
            | none => simp [hrest] at h
            | some rest' =>
              simp only [hrest, Option.map_some, Option.some.injEq] at h
              subst h
              obtain ⟨aFuel', hget', hval', hrem'⟩ :=
                rebindCallArgs_spec (fv := fv) (cn2 := cn2) (F := F) hget
              rw [hget] at hget' hrem'
              unfold eraseCode?
              simp only [hpl, hget', hrem', hval', hRestFree, Bool.and_self, ↓reduceIte]
              rw [eraseCode?_rebindCode hknown hctors (eraseVar y fv) (eraseVar y sv)
                (eraseAssoc y cn1) (eraseAssoc y cn2) rest rest' hrest]
              rfl
          · cases h
    | arg a =>
      cases a with
      | var z =>
        unfold eraseCode? at h
        dsimp only at h
        simp only [rebindCode]
        by_cases hzFv : fv.contains z = true
        · simp only [hzFv, ↓reduceIte] at h ⊢
          unfold eraseCode?
          simp only [hzFv, ↓reduceIte]
          exact eraseCode?_rebindCode hknown hctors (y :: fv)
            (if sv.contains z then y :: sv else eraseVar y sv)
            (eraseAssoc y cn1) (eraseAssoc y cn2) rest c' h
        · simp only [hzFv, Bool.false_eq_true, ↓reduceIte] at h ⊢
          set cn1' := match lookupAssoc z cn1 with
            | some c => (y, c) :: eraseAssoc y cn1
            | none => eraseAssoc y cn1
          cases hrest : eraseCode? P plan minFuel true (eraseVar y fv) (eraseVar y sv) cn1' rest with
          | none => simp [hrest] at h
          | some rest' =>
            simp only [hrest, Option.map_some, Option.some.injEq] at h
            subst h
            unfold eraseCode?
            simp only [hzFv, Bool.false_eq_true, ↓reduceIte]
            set cn2' := match lookupAssoc z cn2 with
              | some c => (y, c) :: eraseAssoc y cn2
              | none => eraseAssoc y cn2
            rw [eraseCode?_rebindCode hknown hctors (eraseVar y fv) (eraseVar y sv) cn1' cn2' rest rest' hrest]
            rfl
      | lit l =>
        cases l with
        | nat cVal =>
          unfold eraseCode? at h
          dsimp only at h
          simp only [rebindCode]
          set cn1' := if minFuel ≤ cVal then (y, cVal) :: eraseAssoc y cn1 else eraseAssoc y cn1
          cases hrest : eraseCode? P plan minFuel true (eraseVar y fv) (eraseVar y sv) cn1' rest with
          | none => simp [hrest] at h
          | some rest' =>
            simp only [hrest, Option.map_some, Option.some.injEq] at h
            subst h
            unfold eraseCode?
            dsimp only
            set cn2' := if F ≤ cVal then (y, cVal) :: eraseAssoc y cn2 else eraseAssoc y cn2
            rw [eraseCode?_rebindCode hknown hctors (eraseVar y fv) (eraseVar y sv) cn1' cn2' rest rest' hrest]
            rfl
        | str s =>
          unfold eraseCode? at h
          dsimp only at h
          simp only [rebindCode]
          cases hrest : eraseCode? P plan minFuel true (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn1) rest with
          | none => simp [hrest] at h
          | some rest' =>
            simp only [hrest, Option.map_some, Option.some.injEq] at h
            subst h
            unfold eraseCode?
            dsimp only
            rw [eraseCode?_rebindCode hknown hctors (eraseVar y fv) (eraseVar y sv)
              (eraseAssoc y cn1) (eraseAssoc y cn2) rest rest' hrest]
            rfl
      | erased =>
        unfold eraseCode? at h
        dsimp only at h
        simp only [rebindCode]
        cases hrest : eraseCode? P plan minFuel true (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn1) rest with
        | none => simp [hrest] at h
        | some rest' =>
          simp only [hrest, Option.map_some, Option.some.injEq] at h
          subst h
          unfold eraseCode?
          dsimp only
          rw [eraseCode?_rebindCode hknown hctors (eraseVar y fv) (eraseVar y sv)
            (eraseAssoc y cn1) (eraseAssoc y cn2) rest rest' hrest]
          rfl
    | ctor ci as =>
      unfold eraseCode? at h
      dsimp only at h
      simp only [rebindCode]
      split at h
      · rename_i hfree
        cases hrest : eraseCode? P plan minFuel true (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn1) rest with
        | none => simp [hrest] at h
        | some rest' =>
          simp only [hrest, Option.map_some, Option.some.injEq] at h
          subst h
          unfold eraseCode?
          simp only [hfree, ↓reduceIte]
          rw [eraseCode?_rebindCode hknown hctors (eraseVar y fv) (eraseVar y sv)
            (eraseAssoc y cn1) (eraseAssoc y cn2) rest rest' hrest]
          rfl
      · cases h
    | proj x kC i =>
      unfold eraseCode? at h
      dsimp only at h
      by_cases hcond : (i == 0 && sv.contains x && P.known.natSucc == some kC) = true
      · simp only [hcond, ↓reduceIte] at h
        have hcond' := hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond'
        obtain ⟨⟨hi0, hxSv⟩, hkSucc⟩ := hcond'
        subst hi0
        have hreb : rebindCode P plan F fv sv (.bind y (.proj x kC 0) rest) =
            .bind y (.proj x kC 0) (rebindCode P plan F (y :: fv) (eraseVar y sv) rest) := by
          simp only [rebindCode, hxSv, hkSucc, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        rw [hreb]
        unfold eraseCode?
        simp only [hknown, hcond, ↓reduceIte]
        exact eraseCode?_rebindCode hknown hctors (y :: fv) (eraseVar y sv)
          (eraseAssoc y cn1) (eraseAssoc y cn2) rest c' h
      · have hcondF : (i == 0 && sv.contains x && P.known.natSucc == some kC) = false :=
          Bool.eq_false_iff.mpr hcond
        simp only [hcondF, Bool.false_eq_true, ↓reduceIte] at h
        rw [rebindCode_bind_proj_of_not_drop P plan F fv sv y x kC i rest hcondF]
        split at h
        · rename_i hfree
          cases hrest : eraseCode? P plan minFuel true (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn1) rest with
          | none => simp [hrest] at h
          | some rest' =>
            simp only [hrest, Option.map_some, Option.some.injEq] at h
            subst h
            unfold eraseCode?
            simp only [hknown, hcondF, Bool.false_eq_true, ↓reduceIte, hfree]
            rw [eraseCode?_rebindCode hknown hctors (eraseVar y fv) (eraseVar y sv)
              (eraseAssoc y cn1) (eraseAssoc y cn2) rest rest' hrest]
            rfl
        · cases h
    | prim op as =>
      unfold eraseCode? at h
      dsimp only at h
      by_cases hdrop : isDropFuelSub sv op as = true
      · simp only [hdrop, ↓reduceIte] at h
        have hreb : rebindCode P plan F fv sv (.bind y (.prim op as) rest) =
            .bind y (.prim op as) (rebindCode P plan F (y :: fv) (eraseVar y sv) rest) := by
          cases op with
          | natSub =>
            cases as with
            | nil => simp [isDropFuelSub] at hdrop
            | cons a1 t1 =>
              cases a1 with
              | var x =>
                cases t1 with
                | nil => simp [isDropFuelSub] at hdrop
                | cons a2 t2 =>
                  cases a2 with
                  | lit l2 =>
                    cases l2 with
                    | nat n2 =>
                      cases n2 with
                      | zero => simp [isDropFuelSub] at hdrop
                      | succ m2 =>
                        cases m2 with
                        | zero =>
                          cases t2 with
                          | nil =>
                            have hx : sv.contains x = true := by simpa [isDropFuelSub] using hdrop
                            rw [show (0 + 1 : Nat) = 1 from rfl]
                            simp only [rebindCode, hx, ↓reduceIte]
                          | cons _ _ => simp [isDropFuelSub] at hdrop
                        | succ _ => simp [isDropFuelSub] at hdrop
                    | str _ => simp [isDropFuelSub] at hdrop
                  | var _ | erased => simp [isDropFuelSub] at hdrop
              | lit _ | erased => simp [isDropFuelSub] at hdrop
          | natPred =>
            cases as with
            | nil => simp [isDropFuelSub] at hdrop
            | cons a1 t1 =>
              cases a1 with
              | var x =>
                cases t1 with
                | nil =>
                  have hx : sv.contains x = true := by simpa [isDropFuelSub] using hdrop
                  simp only [rebindCode, hx, ↓reduceIte]
                | cons _ _ => simp [isDropFuelSub] at hdrop
              | lit _ | erased => simp [isDropFuelSub] at hdrop
          | _ => simp [isDropFuelSub] at hdrop
        rw [hreb]
        unfold eraseCode?
        simp only [hdrop, ↓reduceIte]
        exact eraseCode?_rebindCode hknown hctors (y :: fv) (eraseVar y sv)
          (eraseAssoc y cn1) (eraseAssoc y cn2) rest c' h
      · have hdropF : isDropFuelSub sv op as = false := Bool.eq_false_iff.mpr hdrop
        simp only [hdropF, Bool.false_eq_true, ↓reduceIte] at h
        rw [rebindCode_bind_prim_of_not_drop P plan F fv sv y op as rest hdropF]
        have hFallback : ∀ (op' : Lam.Prim) (rest0 : Code),
            (if as.all (argFreeOf fv) then
              (eraseCode? P plan minFuel true (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn1) rest0).map
                (.bind y (.prim op' as))
            else none) = some c' →
            rest0.size ≤ rest.size →
            (if as.all (argFreeOf fv) then
              (eraseCode? P2 plan F false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn2)
                (rebindCode P plan F (eraseVar y fv) (eraseVar y sv) rest0)).map
                (.bind y (.prim op' as))
            else none) = some c' := by
          intro op' rest0 hfb hsz
          split at hfb
          · rename_i hfree
            cases hrest : eraseCode? P plan minFuel true (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn1) rest0 with
            | none => rw [hrest] at hfb; simp at hfb
            | some rest' =>
              rw [hrest] at hfb; simp only [Option.map_some, Option.some.injEq] at hfb
              subst hfb
              simp only [hfree, ↓reduceIte]
              rw [eraseCode?_rebindCode hknown hctors (eraseVar y fv) (eraseVar y sv)
                (eraseAssoc y cn1) (eraseAssoc y cn2) rest0 rest' hrest]
              rfl
          · cases hfb
        cases op with
        | natBeq =>
          generalize hrestEq : rest = restVal
          cases restVal with
          | case b' alts d =>
            rw [hrestEq] at h
            dsimp only at h
            simp only [rebindCode]
            unfold eraseCode?
            simp only [hdropF, Bool.false_eq_true, ↓reduceIte]
            by_cases hcond : (y == b' && isSuccEqZero sv as) = true
            · simp only [hcond, ↓reduceIte] at h ⊢
              rw [boolFalseCtor?_eq_of_known_ctors hknown hctors]
              cases hci : boolFalseCtor? P with
              | none => rw [hci] at h; simp at h
              | some ci =>
                rw [hci] at h; dsimp only at h ⊢
                split at h
                · cases h
                · rename_i falseBody hsel
                  have hsel' : selectAlt ci.key
                      (rebindAlts P plan F (eraseVar y fv) (eraseVar y sv) alts)
                      (rebindOpt P plan F (eraseVar y fv) (eraseVar y sv) d) =
                      some (rebindCode P plan F (eraseVar y fv) (eraseVar y sv) falseBody) := by
                    rw [selectAlt_rebindAlts, hsel]; rfl
                  cases hfb : eraseCode? P plan minFuel true (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn1) falseBody with
                  | none => rw [hfb] at h; simp at h
                  | some fb' =>
                    rw [hfb] at h; simp only [Option.map_some, Option.some.injEq] at h
                    subst h
                    rw [hsel']
                    dsimp only
                    have hlt : falseBody.size < rest.size := by
                      have hs := selectAlt_size_le hsel
                      rw [hrestEq]; simp only [Code.size]; omega
                    rw [eraseCode?_rebindCode hknown hctors (eraseVar y fv) (eraseVar y sv)
                      (eraseAssoc y cn1) (eraseAssoc y cn2) falseBody fb' hfb]
                    rfl
            · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h ⊢
              exact hFallback .natBeq (.case b' alts d) h (by simp [hrestEq])
          | _ =>
            rw [hrestEq] at h
            dsimp only at h
            have hNotCase : ∀ (c0 : Code),
                (match c0 with | .case _ _ _ => false | _ => true) = true →
                eraseCode? P2 plan F false fv sv cn2 (.bind y (.prim .natBeq as) c0) =
                  (if as.all (argFreeOf fv) then
                    (eraseCode? P2 plan F false (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn2) c0).map
                      (.bind y (.prim .natBeq as))
                  else none) := by
              intro c0 hc0
              cases c0 with
              | case _ _ _ => cases hc0
              | _ =>
                conv_lhs => unfold eraseCode?
                simp only [hdropF, Bool.false_eq_true, ↓reduceIte]
            rw [hNotCase _ (rebindCode_not_case P plan F (eraseVar y fv) (eraseVar y sv) rfl)]
            exact hFallback .natBeq _ h (by simp [hrestEq])
        | _ =>
          dsimp only at h
          unfold eraseCode?
          simp only [hdropF, Bool.false_eq_true, ↓reduceIte]
          exact hFallback _ rest h (Nat.le_refl _)
  | .jp j ps isRec b rest =>
    unfold eraseCode? at h
    cases hb : eraseCode? P plan minFuel true (eraseVars ps fv) (eraseVars ps sv) (eraseAssocs ps cn1) b with
    | none => simp [hb] at h
    | some b' =>
      cases hrest : eraseCode? P plan minFuel true fv sv cn1 rest with
      | none => simp [hb, hrest] at h
      | some rest' =>
        simp only [hb, hrest, Option.some.injEq] at h
        subst h
        simp only [rebindCode]
        unfold eraseCode?
        rw [eraseCode?_rebindCode hknown hctors (eraseVars ps fv) (eraseVars ps sv)
          (eraseAssocs ps cn1) (eraseAssocs ps cn2) b b' hb]
        rw [eraseCode?_rebindCode hknown hctors fv sv cn1 cn2 rest rest' hrest]
  | .jmp j as =>
    unfold eraseCode? at h
    simp only [rebindCode]
    unfold eraseCode?
    exact h
  | .case x alts d =>
    unfold eraseCode? at h
    simp only [rebindCode]
    unfold eraseCode?
    by_cases hxSv : sv.contains x = true
    · simp only [hxSv, ↓reduceIte] at h ⊢
      rw [hknown]
      cases hkSucc : P.known.natSucc with
      | none => rw [hkSucc] at h; simp at h
      | some kSucc =>
        rw [hkSucc] at h; dsimp only at h ⊢
        split at h
        · cases h
        · rename_i succBody hsel
          have hsel' : selectAlt kSucc (rebindAlts P plan F fv sv alts) (rebindOpt P plan F fv sv d) =
              some (rebindCode P plan F fv sv succBody) := by
            rw [selectAlt_rebindAlts, hsel]; rfl
          rw [hsel']
          dsimp only
          have hlt : succBody.size ≤ Code.altsSize alts + Code.optSize d := selectAlt_size_le hsel
          exact eraseCode?_rebindCode hknown hctors fv sv cn1 cn2 succBody c' h
    · simp only [hxSv, Bool.false_eq_true, ↓reduceIte] at h ⊢
      split at h
      · rename_i hxFree
        cases ha : eraseAlts? P plan minFuel true fv sv cn1 alts with
        | none => simp [ha] at h
        | some alts' =>
          cases hd : eraseOpt? P plan minFuel true fv sv cn1 d with
          | none => simp [ha, hd] at h
          | some d' =>
            simp only [ha, hd, Option.some.injEq] at h
            subst h
            simp only [hxFree, ↓reduceIte]
            rw [eraseAlts?_rebindAlts hknown hctors fv sv cn1 cn2 alts alts' ha]
            rw [eraseOpt?_rebindOpt hknown hctors fv sv cn1 cn2 d d' hd]
      · cases h
  | .ret a =>
    unfold eraseCode? at h
    simp only [rebindCode]
    unfold eraseCode?
    exact h
  | .tcall g as =>
    unfold eraseCode? at h
    simp only [rebindCode]
    cases hpl : plan.get? g with
    | none =>
      simp only [hpl] at h ⊢
      unfold eraseCode?
      simp only [hpl]
      exact h
    | some spec =>
      simp only [hpl] at h ⊢
      cases hget : as[spec.slot]? with
      | none => simp [hget] at h
      | some aFuel =>
        simp only [hget] at h
        split at h
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          obtain ⟨_, hRestFree⟩ := hcond
          simp only [Option.some.injEq] at h
          subst h
          obtain ⟨aFuel', hget', hval', hrem'⟩ :=
            rebindCallArgs_spec (fv := fv) (cn2 := cn2) (F := F) hget
          rw [hget] at hget' hrem'
          unfold eraseCode?
          simp only [hpl, hget', hrem', hval', hRestFree, Bool.and_self, ↓reduceIte]
        · cases h
  | .trap =>
    unfold eraseCode? at h
    simp only [rebindCode]
    unfold eraseCode?
    exact h
termination_by c.size
decreasing_by
  all_goals simp only [Code.size]
  all_goals omega

theorem eraseAlts?_rebindAlts {P P2 : Program} {plan : FuelPlan} {minFuel F : Nat}
    (hknown : P2.known = P.known) (hctors : P2.ctors = P.ctors)
    (fv sv : List Var) (cn1 cn2 : List (Var × Nat)) (alts alts' : List Alt)
    (h : eraseAlts? P plan minFuel true fv sv cn1 alts = some alts') :
    eraseAlts? P2 plan F false fv sv cn2 (rebindAlts P plan F fv sv alts) = some alts' := by
  match alts with
  | [] =>
    simp only [eraseAlts?, Option.some.injEq] at h
    subst h
    simp [rebindAlts, eraseAlts?]
  | .mk k b :: rest =>
    unfold eraseAlts? at h
    cases hb : eraseCode? P plan minFuel true fv sv cn1 b with
    | none => simp [hb] at h
    | some b' =>
      cases hr : eraseAlts? P plan minFuel true fv sv cn1 rest with
      | none => simp [hb, hr] at h
      | some rest' =>
        simp only [hb, hr, Option.some.injEq] at h
        subst h
        simp only [rebindAlts]
        unfold eraseAlts?
        rw [eraseCode?_rebindCode hknown hctors fv sv cn1 cn2 b b' hb]
        rw [eraseAlts?_rebindAlts hknown hctors fv sv cn1 cn2 rest rest' hr]
termination_by Code.altsSize alts + 1
decreasing_by
  all_goals simp_wf
  all_goals simp only [Code.altsSize]
  all_goals first | omega | (have := Code.size_pos b; omega)

theorem eraseOpt?_rebindOpt {P P2 : Program} {plan : FuelPlan} {minFuel F : Nat}
    (hknown : P2.known = P.known) (hctors : P2.ctors = P.ctors)
    (fv sv : List Var) (cn1 cn2 : List (Var × Nat)) (d d' : Option Code)
    (h : eraseOpt? P plan minFuel true fv sv cn1 d = some d') :
    eraseOpt? P2 plan F false fv sv cn2 (rebindOpt P plan F fv sv d) = some d' := by
  match d with
  | none =>
    simp only [eraseOpt?, Option.some.injEq] at h
    subst h
    simp [rebindOpt, eraseOpt?]
  | some c =>
    unfold eraseOpt? at h
    cases hc : eraseCode? P plan minFuel true fv sv cn1 c with
    | none => simp [hc] at h
    | some c' =>
      simp only [hc, Option.map_some, Option.some.injEq] at h
      subst h
      simp only [rebindOpt]
      unfold eraseOpt?
      rw [eraseCode?_rebindCode hknown hctors fv sv cn1 cn2 c c' hc]
      rfl
termination_by Code.optSize d + 1
decreasing_by
  simp only [Code.optSize]
  omega

end

private def rebindStep (P : Program) (plan : FuelPlan) (F : Nat)
    (acc : Src.NatMap Fun) (f : FunId) : Src.NatMap Fun :=
  match P.fun? f with
  | none => acc
  | some fd =>
    let (fv, sv) := match plan.get? f with
      | none => ([], [])
      | some spec =>
        match fd.params[spec.slot]? with
        | none => ([], [])
        | some (pFuel, _) =>
          ([pFuel], match spec.mode with | .peel => [pFuel] | .pass => [])
    acc.insert f { fd with body := rebindCode P plan F fv sv fd.body }

private theorem foldl_rebindStep_get?_not_mem (P : Program) (plan : FuelPlan) (F : Nat) :
    ∀ (gs : List FunId) (acc : Src.NatMap Fun) (f : FunId),
      f ∉ gs →
      (gs.foldl (rebindStep P plan F) acc).get? f = acc.get? f
  | [], _, _, _ => rfl
  | g :: gs, acc, f, hnot => by
    simp only [List.mem_cons, not_or] at hnot
    simp only [List.foldl_cons]
    rw [foldl_rebindStep_get?_not_mem P plan F gs _ f hnot.2]
    unfold rebindStep
    cases P.fun? g with
    | none => rfl
    | some _ => exact Src.NatMap.get?_insert_ne _ _ hnot.1

private theorem foldl_rebindStep_get?_mem (P : Program) (plan : FuelPlan) (F : Nat) :
    ∀ (gs : List FunId) (acc : Src.NatMap Fun) (f : FunId),
      gs.Nodup → f ∈ gs →
      (∀ g, P.fun? g = none → acc.get? g = none) →
      (gs.foldl (rebindStep P plan F) acc).get? f =
        (P.fun? f).map fun fd =>
          let (fv, sv) := match plan.get? f with
            | none => ([], [])
            | some spec =>
              match fd.params[spec.slot]? with
              | none => ([], [])
              | some (pFuel, _) =>
                ([pFuel], match spec.mode with | .peel => [pFuel] | .pass => [])
          { fd with body := rebindCode P plan F fv sv fd.body }
  | [], _, _, _, hmem, _ => by cases hmem
  | g :: gs, acc, f, hnd, hmem, hnone => by
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    by_cases hfg : f = g
    · subst hfg
      rw [foldl_rebindStep_get?_not_mem P plan F gs _ f hnd.1]
      unfold rebindStep
      cases hPf : P.fun? f with
      | none =>
        simp only [Option.map_none]
        exact hnone f hPf
      | some fd =>
        simp only [Option.map_some]
        exact Src.NatMap.get?_insert_self _ _ _
    · have hfgs : f ∈ gs := by
        rcases List.mem_cons.mp hmem with rfl | hgs
        · exact (hfg rfl).elim
        · exact hgs
      refine foldl_rebindStep_get?_mem P plan F gs (rebindStep P plan F acc g) f hnd.2 hfgs ?_
      intro h hPh
      unfold rebindStep
      cases hPg : P.fun? g with
      | none => exact hnone h hPh
      | some _ =>
        have hne : h ≠ g := fun heq => by subst heq; rw [hPh] at hPg; cases hPg
        rw [Src.NatMap.get?_insert_ne _ _ hne]
        exact hnone h hPh

theorem rebindExternalFuel_fun?_of_lt (P : Program) (plan : FuelPlan) (F : Nat)
    {f : FunId} (hlt : f < P.size) :
    (rebindExternalFuel P plan F).fun? f =
      (P.fun? f).map fun fd =>
        let (fv, sv) := match plan.get? f with
          | none => ([], [])
          | some spec =>
            match fd.params[spec.slot]? with
            | none => ([], [])
            | some (pFuel, _) =>
              ([pFuel], match spec.mode with | .peel => [pFuel] | .pass => [])
        { fd with body := rebindCode P plan F fv sv fd.body } := by
  exact foldl_rebindStep_get?_mem P plan F (List.range P.size) P.funs f
    List.nodup_range (List.mem_range.mpr hlt) (fun _ h => h)

private theorem eraseFunsAux_rebindExternalFuel {P : Program} {plan : FuelPlan}
    {minFuel F : Nat} :
    ∀ {fs : List FunId} {acc res : Src.NatMap Fun},
      (∀ f ∈ fs, f < P.size) →
      eraseFunsAux P plan minFuel true fs acc = some res →
      eraseFunsAux (rebindExternalFuel P plan F) plan F false fs acc = some res
  | [], _, _, _, h => h
  | f :: fs, acc, res, hlt, h => by
    have hfLt : f < P.size := hlt f (List.mem_cons_self ..)
    have hfsLt : ∀ g ∈ fs, g < P.size := fun g hg => hlt g (List.mem_cons_of_mem f hg)
    unfold eraseFunsAux at h ⊢
    rw [rebindExternalFuel_fun?_of_lt P plan F hfLt]
    cases hPf : P.fun? f with
    | none =>
      simp only [hPf, Option.map_none] at h ⊢
      exact eraseFunsAux_rebindExternalFuel hfsLt h
    | some fd =>
      simp only [hPf, Option.map_some] at h ⊢
      cases hEf : eraseFun? P plan minFuel true f fd with
      | none => simp [hEf] at h
      | some fd' =>
        simp only [hEf] at h
        have hEfReb : eraseFun? (rebindExternalFuel P plan F) plan F false f
            (let (fv, sv) := match plan.get? f with
              | none => ([], [])
              | some spec =>
                match fd.params[spec.slot]? with
                | none => ([], [])
                | some (pFuel, _) =>
                  ([pFuel], match spec.mode with | .peel => [pFuel] | .pass => [])
            { fd with body := rebindCode P plan F fv sv fd.body }) = some fd' := by
          unfold eraseFun? at hEf ⊢
          cases hpl : plan.get? f with
          | none =>
            simp only [hpl] at hEf ⊢
            cases hb : eraseCode? P plan minFuel true [] [] [] fd.body with
            | none => simp [hb] at hEf
            | some body' =>
              simp only [hb, Option.map_some, Option.some.injEq] at hEf
              subst hEf
              rw [eraseCode?_rebindCode (P := P) (P2 := rebindExternalFuel P plan F) rfl rfl [] [] [] [] fd.body body' hb]
              rfl
          | some spec =>
            simp only [hpl] at hEf ⊢
            cases hnd : varsNodup (fd.params.map (·.1)) with
            | false => simp [hnd] at hEf
            | true =>
              simp only [hnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEf
              cases hparam : fd.params[spec.slot]? with
              | none => simp [hparam] at hEf
              | some p =>
                rcases p with ⟨pFuel, pRep⟩
                simp only [hparam] at hEf ⊢
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases hb : eraseCode? P plan minFuel true [pFuel]
                    (match spec.mode with | .peel => [pFuel] | .pass => []) [] fd.body with
                | none => simp [hb] at hEf
                | some body' =>
                  simp only [hb, Option.map_some, Option.some.injEq] at hEf
                  subst hEf
                  rw [eraseCode?_rebindCode (P := P) (P2 := rebindExternalFuel P plan F) rfl rfl [pFuel]
                    (match spec.mode with | .peel => [pFuel] | .pass => []) [] [] fd.body body' hb]
                  rfl
        rw [hEfReb]
        exact eraseFunsAux_rebindExternalFuel hfsLt h

/-- Key rebinding bridge: any program certified under `allowAnyExternal = true` is certified
strictly (`allowAnyExternal = false`) at fuel threshold `F` after `rebindExternalFuel P plan F`,
producing the **exact same** fuel-erased program `P'`. -/
theorem eraseProgram?_rebindExternalFuel {P P' : Program} {plan : FuelPlan} {minFuel : Nat}
    (hProg : eraseProgram? P plan minFuel true = some P') (F : Nat) :
    eraseProgram? (rebindExternalFuel P plan F) plan F false = some P' := by
  unfold eraseProgram? at hProg ⊢
  cases haux : eraseFunsAux P plan minFuel true (List.range P.size) .leaf with
  | none => simp [haux] at hProg
  | some funs' =>
    simp only [haux, Option.map_some, Option.some.injEq] at hProg
    subst hProg
    have hSize : (rebindExternalFuel P plan F).size = P.size := rfl
    rw [hSize]
    rw [eraseFunsAux_rebindExternalFuel (F := F) (fun _ hf => List.mem_range.mp hf) haux]
    rfl

/-- **Headline Theorem 7 (Existential-Fuel Rebound Backward Soundness)**:
For any program certified with `allowAnyExternal = true` (`eraseProgram? P plan minFuel true = some P'`),
any non-erased entrypoint `f` (`plan.get? f = none`), and any clock `k`:
evaluating `P'` on `f vs` to `.ok v` implies that for **every** `F ≥ k`, the externally-rebound
program `rebindExternalFuel P plan F` evaluates `f vs` to `.ok v` at clock `k`. -/
theorem evalCall_fuelErase_rebound {P P' : Program} {plan : FuelPlan} {minFuel : Nat}
    (hProg : eraseProgram? P plan minFuel true = some P')
    {k : Nat}
    {f : FunId} (hnotErased : plan.get? f = none)
    {vs : List Val} {v : Val}
    (heval : evalCall P' k f vs = .ok v) :
    ∀ F : Nat, k ≤ F → evalCall (rebindExternalFuel P plan F) k f vs = .ok v :=
  fun F hFk =>
    evalCall_fuelErase_exact (eraseProgram?_rebindExternalFuel hProg F) hFk hnotErased heval

/-- **Headline Theorem 8 (Per-SCC Existential-Fuel Rebound Backward Soundness)**:
Same as `evalCall_fuelErase_rebound` for fuel-erased functions `f ∈ plan`. -/
theorem evalCall_fuelErase_erased_rebound {P P' : Program} {plan : FuelPlan} {minFuel : Nat}
    (hProg : eraseProgram? P plan minFuel true = some P')
    {k : Nat}
    {f : FunId} {spec : FuelSpec} (hsome : plan.get? f = some spec)
    {vs : List Val} {v : Val}
    (heval : evalCall P' k f vs = .ok v) :
    ∀ F : Nat, k ≤ F →
      evalCall (rebindExternalFuel P plan F) k f (insertAt spec.slot (.lit (.nat F)) vs) = .ok v :=
  fun F hFk =>
    evalCall_fuelErase_erased (eraseProgram?_rebindExternalFuel hProg F) hFk hsome heval F hFk

end RebindSoundness

/-! ## 6. Untrusted Auto-Detection & `@[circuit_fuel]` / `@[circuit_nofuel]` Planner -/

section Planner

mutual

private def collectCallsCode (acc : Std.HashSet FunId) : Code → Std.HashSet FunId
  | .bind _ (.call g _) k => collectCallsCode (acc.insert g) k
  | .bind _ _ k => collectCallsCode acc k
  | .jp _ _ _ b k => collectCallsCode (collectCallsCode acc b) k
  | .case _ alts d => collectCallsOpt (collectCallsAlts acc alts) d
  | .tcall g _ => acc.insert g
  | .jmp _ _ | .ret _ | .trap => acc

private def collectCallsAlts (acc : Std.HashSet FunId) : List Alt → Std.HashSet FunId
  | [] => acc
  | .mk _ b :: rest => collectCallsAlts (collectCallsCode acc b) rest

private def collectCallsOpt (acc : Std.HashSet FunId) : Option Code → Std.HashSet FunId
  | none => acc
  | some c => collectCallsCode acc c

end

/-- Compute recursive `FunId`s (members of any SCC of size > 1 or with a self-loop)
via iterative Tarjan's algorithm. -/
private def recursiveFunIds (P : Program) : Std.HashSet FunId := Id.run do
  let n := P.size
  let mut adj : Array (Array Nat) := Array.replicate n #[]
  for (f, fd) in P.funList do
    if f < n then
      let callees := (collectCallsCode {} fd.body).toList.filter (· < n)
      adj := adj.set! f callees.toArray
  let unseen := n
  let mut index := Array.replicate n unseen
  let mut low := Array.replicate n 0
  let mut onStack := Array.replicate n false
  let mut stack : Array Nat := #[]
  let mut comp := Array.replicate n 0
  let mut counter := 0
  let mut nextComp := 0
  let maxTarjanSteps := 2 * n + P.funList.foldl (fun acc (_, fd) => acc + (collectCallsCode {} fd.body).size) 0 + 1
  for root in [0:n] do
    if index[root]! != unseen then continue
    index := index.set! root counter
    low := low.set! root counter
    counter := counter + 1
    stack := stack.push root
    onStack := onStack.set! root true
    let mut frames : Array (Nat × Nat) := #[(root, 0)]
    for _ in [0:maxTarjanSteps] do
      if frames.isEmpty then break
      let (v, i) := frames.back!
      let edges := adj[v]!
      if i < edges.size then
        frames := frames.set! (frames.size - 1) (v, i + 1)
        let w := edges[i]!
        if index[w]! == unseen then
          index := index.set! w counter
          low := low.set! w counter
          counter := counter + 1
          stack := stack.push w
          onStack := onStack.set! w true
          frames := frames.push (w, 0)
        else if onStack[w]! then
          low := low.set! v (min low[v]! index[w]!)
      else
        frames := frames.pop
        if frames.size > 0 then
          let (u, _) := frames.back!
          low := low.set! u (min low[u]! low[v]!)
        if low[v]! == index[v]! then
          for _ in [0:n + 1] do
            if stack.isEmpty then break
            let w := stack.back!
            stack := stack.pop
            onStack := onStack.set! w false
            comp := comp.set! w nextComp
            if w == v then break
          nextComp := nextComp + 1
  let mut compSize : Array Nat := Array.replicate nextComp 0
  for c in comp do
    if c < compSize.size then
      compSize := compSize.modify c (· + 1)
  let mut recs : Std.HashSet FunId := {}
  for v in [0:n] do
    let c := comp[v]!
    if (c < compSize.size && compSize[c]! > 1) || adj[v]!.contains v then
      recs := recs.insert v
  return recs

/-- Conservative check that a `0`-fuel arm is a small non-recursive failure/empty leaf
(trap, `Bool.false`, or a small constructor leaf such as `Except.error`, `Option.none`,
or `{ ok := false, ... }`, never `Bool.true`, `{ ok := true, ... }`, a raw `Nat`, or a call). -/
private def isFailZeroArm (P : Program) (c : Code) : Bool :=
  c.size ≤ 64 && (collectCallsCode {} c).isEmpty && returnsFailLeaf {} {} c
where
  returnsFailLeaf (ctors falseVars : Std.HashSet Var) : Code → Bool
    | .trap => true
    | .bind y (.ctor ci as) k =>
      let isFalse := P.known.boolFalse == some ci.key
      let isTrue := P.known.boolTrue == some ci.key
      let hasFalseArg := as.any fun a => match a with
        | .var z => falseVars.contains z
        | _ => false
      let isFailCtor :=
        if isTrue then false
        else if isFalse then true
        else if ci.arity ≤ 1 then true
        else ci.tag != 0 || hasFalseArg
      let ctors' := if isFailCtor then ctors.insert y else ctors
      let falseVars' := if isFalse then falseVars.insert y else falseVars
      returnsFailLeaf ctors' falseVars' k
    | .bind y (.arg (.var z)) k =>
      let ctors' := if ctors.contains z then ctors.insert y else ctors
      let falseVars' := if falseVars.contains z then falseVars.insert y else falseVars
      returnsFailLeaf ctors' falseVars' k
    | .bind _ _ k => returnsFailLeaf ctors falseVars k
    | .ret (.var z) => ctors.contains z
    | _ => false

/-- Check whether `c` scrutinizes `pFuel` at entry (`case pFuel` or `natEq pFuel 0`)
and return the `0`-arm body (if found) so auto-detection can verify `isFailZeroArm`. -/
private def findFuelPeelZeroArm (P : Program) (pFuel : Var) : Nat → Code → Option Code
  | 0, _ => none
  | depth + 1, c =>
    match c with
    | .case x alts d =>
      if x == pFuel then
        match P.known.natSucc, P.known.natZero with
        | some kSucc, some kZero =>
          if (selectAlt kSucc alts d).isSome then
            selectAlt kZero alts d
          else none
        | _, _ => none
      else none
    | .bind b (.prim .natBeq as) (.case b' alts d) =>
      if b == b' && natEqZeroVar? as == some pFuel then
        match boolFalseCtor? P, P.known.boolTrue with
        | some ci, some kTrue =>
          if (selectAlt ci.key alts d).isSome then
            selectAlt kTrue alts d
          else none
        | _, _ => none
      else findFuelPeelZeroArm P pFuel depth (.case b' alts d)
    | .bind y _ k =>
      if y == pFuel then none else findFuelPeelZeroArm P pFuel depth k
    | .jp _ _ _ _ k => findFuelPeelZeroArm P pFuel depth k
    | _ => none

/-- Find all parameter indices `i` of `fd` that pass local fuel-peel detection. -/
private def detectPeelSlots (P : Program) (fd : Fun) (requireFailZero : Bool) : List Nat :=
  if !varsNodup (fd.params.map (·.1)) then []
  else
    (fd.params.zipIdx).filterMap fun ((pFuel, _), idx) =>
      match findFuelPeelZeroArm P pFuel 128 fd.body with
      | some zeroBody =>
        if !requireFailZero || isFailZeroArm P zeroBody then some idx else none
      | none => none

private structure FuelGraph where
  constEntries : Std.HashSet (FunId × Nat) := {}
  fwdEdges : Std.HashMap (FunId × Nat) (List (FunId × Nat)) := {}
  revEdges : Std.HashMap (FunId × Nat) (List (FunId × Nat)) := {}

private def FuelGraph.addEdge (fg : FuelGraph) (u v : FunId × Nat) : FuelGraph :=
  let fPrev := fg.fwdEdges[u]?.getD []
  let rPrev := fg.revEdges[v]?.getD []
  { fg with
    fwdEdges := if fPrev.contains v then fg.fwdEdges else fg.fwdEdges.insert u (v :: fPrev)
    revEdges := if rPrev.contains u then fg.revEdges else fg.revEdges.insert v (u :: rPrev) }

private def recordFuelCallArgs (minFuel : Nat) (f : FunId) (g : FunId)
    (paramOf : Std.HashMap Var Nat) (constNats : Std.HashMap Var Nat)
    (as : List Arg) (fg0 : FuelGraph) : FuelGraph := Id.run do
  let mut fg := fg0
  for (a, gSlot) in as.zipIdx do
    match a with
    | .lit (.nat c) =>
      if minFuel ≤ c then
        fg := { fg with constEntries := fg.constEntries.insert (g, gSlot) }
    | .var x =>
      match constNats[x]? with
      | some c =>
        if minFuel ≤ c then
          fg := { fg with constEntries := fg.constEntries.insert (g, gSlot) }
      | none =>
        if let some cSlot := paramOf[x]? then
          fg := fg.addEdge (f, cSlot) (g, gSlot)
    | _ => ()
  return fg

mutual

private def collectFuelGraphCode (P : Program) (minFuel : Nat) (f : FunId)
    (paramOf : Std.HashMap Var Nat) (constNats : Std.HashMap Var Nat) :
    Code → FuelGraph → FuelGraph
  | .bind y r k, fg0 =>
    let (paramOf', constNats', fg1) := match r with
      | .arg (.var x) =>
        let p' := match paramOf[x]? with
          | some i => paramOf.insert y i
          | none => paramOf.erase y
        let c' := match constNats[x]? with
          | some c => constNats.insert y c
          | none => constNats.erase y
        (p', c', fg0)
      | .arg (.lit (.nat c)) =>
        let c' := if minFuel ≤ c then constNats.insert y c else constNats.erase y
        (paramOf.erase y, c', fg0)
      | .proj x kC 0 =>
        let p' := if P.known.natSucc == some kC then
          match paramOf[x]? with | some i => paramOf.insert y i | none => paramOf.erase y
        else paramOf.erase y
        (p', constNats.erase y, fg0)
      | .prim .natSub [.var x, .lit (.nat 1)] =>
        let p' := match paramOf[x]? with | some i => paramOf.insert y i | none => paramOf.erase y
        (p', constNats.erase y, fg0)
      | .prim .natPred [.var x] =>
        let p' := match paramOf[x]? with | some i => paramOf.insert y i | none => paramOf.erase y
        (p', constNats.erase y, fg0)
      | .call g as =>
        let fg' := recordFuelCallArgs minFuel f g paramOf constNats as fg0
        let c' := if as.isEmpty then
          match constNatFunVal? P g with
          | some c => if minFuel ≤ c then constNats.insert y c else constNats.erase y
          | none => constNats.erase y
        else constNats.erase y
        (paramOf.erase y, c', fg')
      | _ => (paramOf.erase y, constNats.erase y, fg0)
    collectFuelGraphCode P minFuel f paramOf' constNats' k fg1
  | .jp _ ps _ b k, fg0 =>
    let pb := ps.foldl (fun m p => m.erase p) paramOf
    let cb := ps.foldl (fun m p => m.erase p) constNats
    collectFuelGraphCode P minFuel f paramOf constNats k
      (collectFuelGraphCode P minFuel f pb cb b fg0)
  | .case _ alts d, fg0 =>
    collectFuelGraphOpt P minFuel f paramOf constNats d
      (collectFuelGraphAlts P minFuel f paramOf constNats alts fg0)
  | .tcall g as, fg0 =>
    recordFuelCallArgs minFuel f g paramOf constNats as fg0
  | .jmp _ _, fg0 | .ret _, fg0 | .trap, fg0 => fg0

private def collectFuelGraphAlts (P : Program) (minFuel : Nat) (f : FunId)
    (paramOf : Std.HashMap Var Nat) (constNats : Std.HashMap Var Nat) :
    List Alt → FuelGraph → FuelGraph
  | [], fg => fg
  | .mk _ b :: rest, fg =>
    collectFuelGraphAlts P minFuel f paramOf constNats rest
      (collectFuelGraphCode P minFuel f paramOf constNats b fg)

private def collectFuelGraphOpt (P : Program) (minFuel : Nat) (f : FunId)
    (paramOf : Std.HashMap Var Nat) (constNats : Std.HashMap Var Nat) :
    Option Code → FuelGraph → FuelGraph
  | none, fg => fg
  | some c, fg => collectFuelGraphCode P minFuel f paramOf constNats c fg

end

mutual

/-- Collect any callees `g ∈ plan` that caused `eraseCode?` to reject an external caller `c`
(e.g., because the caller passed a dynamic or `< minFuel` fuel argument). -/
private def collectOffendingCallees (P : Program) (plan : FuelPlan) (minFuel : Nat)
    (allowAnyExternal : Bool) (fv sv : List Var) (cn : List (Var × Nat)) :
    Code → List FunId
  | .bind y (.proj x kSucc 0) rest =>
    if sv.contains x && P.known.natSucc == some kSucc then
      collectOffendingCallees P plan minFuel allowAnyExternal (y :: fv) (eraseVar y sv) (eraseAssoc y cn) rest
    else
      collectOffendingCallees P plan minFuel allowAnyExternal (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest
  | .bind y (.prim .natSub [.var x, .lit (.nat 1)]) rest =>
    if sv.contains x then
      collectOffendingCallees P plan minFuel allowAnyExternal (y :: fv) (eraseVar y sv) (eraseAssoc y cn) rest
    else
      collectOffendingCallees P plan minFuel allowAnyExternal (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest
  | .bind y (.prim .natPred [.var x]) rest =>
    if sv.contains x then
      collectOffendingCallees P plan minFuel allowAnyExternal (y :: fv) (eraseVar y sv) (eraseAssoc y cn) rest
    else
      collectOffendingCallees P plan minFuel allowAnyExternal (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest
  | .bind y (.arg (.var z)) rest =>
    if fv.contains z then
      let sv' := if sv.contains z then y :: sv else eraseVar y sv
      collectOffendingCallees P plan minFuel allowAnyExternal (y :: fv) sv' (eraseAssoc y cn) rest
    else
      let cn' := match lookupAssoc z cn with
        | some c => (y, c) :: eraseAssoc y cn
        | none => eraseAssoc y cn
      collectOffendingCallees P plan minFuel allowAnyExternal (eraseVar y fv) (eraseVar y sv) cn' rest
  | .bind y (.arg (.lit (.nat c))) rest =>
    let cn' := if minFuel ≤ c then (y, c) :: eraseAssoc y cn else eraseAssoc y cn
    collectOffendingCallees P plan minFuel allowAnyExternal (eraseVar y fv) (eraseVar y sv) cn' rest
  | .bind y (.call g as) rest =>
    let (bad, cn') := match plan.get? g with
      | some spec =>
        let b := match as[spec.slot]? with
          | some aFuel =>
            if isValidFuelArg fv cn minFuel allowAnyExternal aFuel &&
                (removeAt spec.slot as).all (argFreeOf fv) then [] else [g]
          | none => [g]
        (b, eraseAssoc y cn)
      | none =>
        let cn1 :=
          if as.isEmpty then
            match constNatFunVal? P g with
            | some c => if minFuel ≤ c then (y, c) :: eraseAssoc y cn else eraseAssoc y cn
            | none => eraseAssoc y cn
          else eraseAssoc y cn
        ([], cn1)
    bad ++ collectOffendingCallees P plan minFuel allowAnyExternal
      (eraseVar y fv) (eraseVar y sv) cn' rest
  | .bind y _ rest =>
    collectOffendingCallees P plan minFuel allowAnyExternal
      (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest
  | .jp _ ps _ b rest =>
    collectOffendingCallees P plan minFuel allowAnyExternal
      (eraseVars ps fv) (eraseVars ps sv) (eraseAssocs ps cn) b ++
    collectOffendingCallees P plan minFuel allowAnyExternal fv sv cn rest
  | .case _ alts d =>
    collectOffendingAlts P plan minFuel allowAnyExternal fv sv cn alts ++
    collectOffendingOpt P plan minFuel allowAnyExternal fv sv cn d
  | .tcall g as =>
    match plan.get? g with
    | some spec =>
      match as[spec.slot]? with
      | some aFuel =>
        if isValidFuelArg fv cn minFuel allowAnyExternal aFuel &&
            (removeAt spec.slot as).all (argFreeOf fv) then [] else [g]
      | none => [g]
    | none => []
  | .jmp _ _ | .ret _ | .trap => []

private def collectOffendingAlts (P : Program) (plan : FuelPlan) (minFuel : Nat)
    (allowAnyExternal : Bool) (fv sv : List Var) (cn : List (Var × Nat)) :
    List Alt → List FunId
  | [] => []
  | .mk _ b :: rest =>
    collectOffendingCallees P plan minFuel allowAnyExternal fv sv cn b ++
    collectOffendingAlts P plan minFuel allowAnyExternal fv sv cn rest

private def collectOffendingOpt (P : Program) (plan : FuelPlan) (minFuel : Nat)
    (allowAnyExternal : Bool) (fv sv : List Var) (cn : List (Var × Nat)) :
    Option Code → List FunId
  | none => []
  | some c => collectOffendingCallees P plan minFuel allowAnyExternal fv sv cn c

end

mutual

/-- Untrusted diagnostic: locate the first syntactic node in `c` where `eraseCode?` fails. -/
private def firstFuelReject (P : Program) (plan : FuelPlan) (minFuel : Nat)
    (allowAnyExternal : Bool) (fv sv : List Var) (cn : List (Var × Nat)) : Code → Option String
  | .bind y r rest =>
    match r with
    | .call g as =>
      match plan.get? g with
      | some spec =>
        match as[spec.slot]? with
        | none => some s!"call f{g}: arity<{spec.slot}"
        | some aFuel =>
          let as' := removeAt spec.slot as
          if isValidFuelArg fv cn minFuel allowAnyExternal aFuel && as'.all (argFreeOf fv) then
            firstFuelReject P plan minFuel allowAnyExternal (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest
          else some s!"call f{g}[{spec.slot}]={reprStr aFuel}"
      | none =>
        if as.all (argFreeOf fv) then
          let cn' :=
            if as.isEmpty then
              match constNatFunVal? P g with
              | some c => if minFuel ≤ c then (y, c) :: eraseAssoc y cn else eraseAssoc y cn
              | none => eraseAssoc y cn
            else eraseAssoc y cn
          firstFuelReject P plan minFuel allowAnyExternal (eraseVar y fv) (eraseVar y sv) cn' rest
        else some s!"nonplan-call f{g}(uses-fuel)"
    | .arg (.var z) =>
      if fv.contains z then
        let sv' := if sv.contains z then y :: sv else eraseVar y sv
        firstFuelReject P plan minFuel allowAnyExternal (y :: fv) sv' (eraseAssoc y cn) rest
      else
        let cn' := match lookupAssoc z cn with
          | some c => (y, c) :: eraseAssoc y cn
          | none => eraseAssoc y cn
        firstFuelReject P plan minFuel allowAnyExternal (eraseVar y fv) (eraseVar y sv) cn' rest
    | .arg (.lit (.nat c)) =>
      let cn' := if minFuel ≤ c then (y, c) :: eraseAssoc y cn else eraseAssoc y cn
      firstFuelReject P plan minFuel allowAnyExternal (eraseVar y fv) (eraseVar y sv) cn' rest
    | .arg _ =>
      firstFuelReject P plan minFuel allowAnyExternal (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest
    | .ctor ci as =>
      if as.all (argFreeOf fv) then
        firstFuelReject P plan minFuel allowAnyExternal (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest
      else some s!"ctor({reprStr ci.key},uses-fuel)"
    | .proj x kC i =>
      if i == 0 && sv.contains x && P.known.natSucc == some kC then
        firstFuelReject P plan minFuel allowAnyExternal (y :: fv) (eraseVar y sv) (eraseAssoc y cn) rest
      else if !fv.contains x then
        firstFuelReject P plan minFuel allowAnyExternal (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest
      else some s!"proj(v{x},uses-fuel)"
    | .prim op as =>
      if isDropFuelSub sv op as then
        firstFuelReject P plan minFuel allowAnyExternal (y :: fv) (eraseVar y sv) (eraseAssoc y cn) rest
      else
        match op with
        | .natBeq =>
          match rest with
          | .case b' alts d =>
            if y == b' && isSuccEqZero sv as then
              match boolFalseCtor? P with
              | none => some "natBeq:noBoolFalse"
              | some ci =>
                match _hsel : selectAlt ci.key alts d with
                | none => some "natBeq:noFalseAlt"
                | some fb => firstFuelReject P plan minFuel allowAnyExternal (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) fb
            else if as.all (argFreeOf fv) then
              firstFuelReject P plan minFuel allowAnyExternal (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) (.case b' alts d)
            else some "prim(natBeq,uses-fuel)"
          | rest' =>
            if as.all (argFreeOf fv) then
              firstFuelReject P plan minFuel allowAnyExternal (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest'
            else some "prim(natBeq,uses-fuel)"
        | op' =>
          if as.all (argFreeOf fv) then
            firstFuelReject P plan minFuel allowAnyExternal (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn) rest
          else some s!"prim({op'.name},uses-fuel)"
  | .jp _ ps _ b c' =>
    (firstFuelReject P plan minFuel allowAnyExternal (eraseVars ps fv) (eraseVars ps sv) (eraseAssocs ps cn) b).orElse
      fun _ => firstFuelReject P plan minFuel allowAnyExternal fv sv cn c'
  | .jmp j as =>
    if as.all (argFreeOf fv) then none else some s!"jmp j{j}(uses-fuel)"
  | .case x alts d =>
    if sv.contains x then
      match P.known.natSucc with
      | none => some "case:noNatSucc"
      | some kSucc =>
        match _hsel : selectAlt kSucc alts d with
        | none => some "case:noSuccAlt"
        | some sb => firstFuelReject P plan minFuel allowAnyExternal fv sv cn sb
    else if !fv.contains x then
      (firstFuelRejectAlts P plan minFuel allowAnyExternal fv sv cn alts).orElse
        fun _ => firstFuelRejectOpt P plan minFuel allowAnyExternal fv sv cn d
    else some s!"case(v{x},non-succ-fuel)"
  | .ret a =>
    if argFreeOf fv a then none else some "ret(uses-fuel)"
  | .tcall g as =>
    match plan.get? g with
    | some spec =>
      match as[spec.slot]? with
      | none => some s!"tcall f{g}:arity<{spec.slot}"
      | some aFuel =>
        if isValidFuelArg fv cn minFuel allowAnyExternal aFuel && (removeAt spec.slot as).all (argFreeOf fv) then none
        else some s!"tcall f{g}[{spec.slot}]={reprStr aFuel}"
    | none =>
      if as.all (argFreeOf fv) then none else some s!"nonplan-tcall f{g}(uses-fuel)"
  | .trap => none
termination_by c => c.size
decreasing_by
  all_goals first
    | (simp only [Code.size]; omega)
    | (have := selectAlt_size_le _hsel; simp only [Code.size]; omega)

private def firstFuelRejectAlts (P : Program) (plan : FuelPlan) (minFuel : Nat)
    (allowAnyExternal : Bool) (fv sv : List Var) (cn : List (Var × Nat)) : List Alt → Option String
  | [] => none
  | .mk _ b :: rest =>
    (firstFuelReject P plan minFuel allowAnyExternal fv sv cn b).orElse fun _ =>
      firstFuelRejectAlts P plan minFuel allowAnyExternal fv sv cn rest
termination_by alts => Code.altsSize alts + 1
decreasing_by
  all_goals simp_wf
  all_goals simp only [Code.altsSize]
  all_goals first | omega | (have := Code.size_pos b; omega)

private def firstFuelRejectOpt (P : Program) (plan : FuelPlan) (minFuel : Nat)
    (allowAnyExternal : Bool) (fv sv : List Var) (cn : List (Var × Nat)) : Option Code → Option String
  | none => none
  | some c => firstFuelReject P plan minFuel allowAnyExternal fv sv cn c
termination_by d => Code.optSize d + 1
decreasing_by
  simp only [Code.optSize]
  omega

end

/-- Extract source `CId` from a `GKey` (for resolving `@[circuit_fuel]` / `@[circuit_nofuel]`). -/
private def gkeyCId? : Key.GKey → Option Src.CId
  | .const c _ | .byName c _ => some c
  | .spec g _ | .worker g _ | .entry g _ => gkeyCId? g
  | .recStar _ _ | .wrapper _ _ | .lam _ _ | .dispatch _ => none

mutual

private def collectCalleesCode : Code → Std.HashSet FunId → Std.HashSet FunId
  | .bind _ (.call g _) k, acc => collectCalleesCode k (acc.insert g)
  | .bind _ _ k, acc => collectCalleesCode k acc
  | .jp _ _ _ b k, acc => collectCalleesCode k (collectCalleesCode b acc)
  | .case _ alts d, acc => collectCalleesOpt d (collectCalleesAlts alts acc)
  | .tcall g _, acc => acc.insert g
  | _, acc => acc

private def collectCalleesAlts : List Alt → Std.HashSet FunId → Std.HashSet FunId
  | [], acc => acc
  | .mk _ b :: rest, acc => collectCalleesAlts rest (collectCalleesCode b acc)

private def collectCalleesOpt : Option Code → Std.HashSet FunId → Std.HashSet FunId
  | none, acc => acc
  | some c, acc => collectCalleesCode c acc

end

private def eraseVarOpt (y : Var) (xs : List Var) : List Var :=
  if xs.isEmpty then [] else eraseVar y xs

private def eraseAssocOpt (y : Var) (cs : List (Var × Nat)) : List (Var × Nat) :=
  if cs.isEmpty then [] else eraseAssoc y cs

private def argListFreeOf (fuelVars : List Var) (as : List Arg) : Bool :=
  fuelVars.isEmpty || as.all (argFreeOf fuelVars)

mutual

/-- Boolean-only mirror of `eraseCode?` for the untrusted planner (avoids reconstructing
`Code` ASTs during fixed-point pruning; certified `eraseProgram?` decides the final plan). -/
private def checkCodeOk (P : Program) (plan : FuelPlan) (minFuel : Nat) (allowAnyExternal : Bool)
    (fuelVars succVars : List Var) (constNats : List (Var × Nat)) : Code → Bool
  | .bind y r rest =>
    match r with
    | .call g as =>
      match plan.get? g with
      | some spec =>
        match as[spec.slot]? with
        | none => false
        | some aFuel =>
          let as' := removeAt spec.slot as
          isValidFuelArg fuelVars constNats minFuel allowAnyExternal aFuel &&
            argListFreeOf fuelVars as' &&
            checkCodeOk P plan minFuel allowAnyExternal
              (eraseVarOpt y fuelVars) (eraseVarOpt y succVars) (eraseAssocOpt y constNats) rest
      | none =>
        argListFreeOf fuelVars as &&
          let constNats' :=
            if as.isEmpty then
              match constNatFunVal? P g with
              | some c =>
                if minFuel ≤ c then (y, c) :: eraseAssocOpt y constNats else eraseAssocOpt y constNats
              | none => eraseAssocOpt y constNats
            else eraseAssocOpt y constNats
          checkCodeOk P plan minFuel allowAnyExternal
            (eraseVarOpt y fuelVars) (eraseVarOpt y succVars) constNats' rest
    | .arg (.var z) =>
      if fuelVars.contains z then
        let succVars' := if succVars.contains z then y :: succVars else eraseVarOpt y succVars
        checkCodeOk P plan minFuel allowAnyExternal
          (y :: fuelVars) succVars' (eraseAssocOpt y constNats) rest
      else
        let constNats' := match lookupAssoc z constNats with
          | some c => (y, c) :: eraseAssocOpt y constNats
          | none => eraseAssocOpt y constNats
        checkCodeOk P plan minFuel allowAnyExternal
          (eraseVarOpt y fuelVars) (eraseVarOpt y succVars) constNats' rest
    | .arg (.lit (.nat c)) =>
      let constNats' :=
        if minFuel ≤ c then (y, c) :: eraseAssocOpt y constNats
        else eraseAssocOpt y constNats
      checkCodeOk P plan minFuel allowAnyExternal
        (eraseVarOpt y fuelVars) (eraseVarOpt y succVars) constNats' rest
    | .arg (.lit (.str _)) | .arg .erased =>
      checkCodeOk P plan minFuel allowAnyExternal
        (eraseVarOpt y fuelVars) (eraseVarOpt y succVars) (eraseAssocOpt y constNats) rest
    | .ctor _ as =>
      argListFreeOf fuelVars as &&
        checkCodeOk P plan minFuel allowAnyExternal
          (eraseVarOpt y fuelVars) (eraseVarOpt y succVars) (eraseAssocOpt y constNats) rest
    | .proj x kC i =>
      if i == 0 && succVars.contains x && P.known.natSucc == some kC then
        checkCodeOk P plan minFuel allowAnyExternal
          (y :: fuelVars) (eraseVarOpt y succVars) (eraseAssocOpt y constNats) rest
      else if !fuelVars.contains x then
        checkCodeOk P plan minFuel allowAnyExternal
          (eraseVarOpt y fuelVars) (eraseVarOpt y succVars) (eraseAssocOpt y constNats) rest
      else false
    | .prim op as =>
      if isDropFuelSub succVars op as then
        checkCodeOk P plan minFuel allowAnyExternal
          (y :: fuelVars) (eraseVarOpt y succVars) (eraseAssocOpt y constNats) rest
      else
        match op with
        | .natBeq =>
          match rest with
          | .case b' alts d =>
            if y == b' && isSuccEqZero succVars as then
              match boolFalseCtor? P with
              | none => false
              | some ci =>
                match _hsel : selectAlt ci.key alts d with
                | none => false
                | some falseBody =>
                  checkCodeOk P plan minFuel allowAnyExternal
                    (eraseVarOpt y fuelVars) (eraseVarOpt y succVars) (eraseAssocOpt y constNats) falseBody
            else
              argListFreeOf fuelVars as &&
                checkCodeOk P plan minFuel allowAnyExternal
                  (eraseVarOpt y fuelVars) (eraseVarOpt y succVars) (eraseAssocOpt y constNats) (.case b' alts d)
          | rest' =>
            argListFreeOf fuelVars as &&
              checkCodeOk P plan minFuel allowAnyExternal
                (eraseVarOpt y fuelVars) (eraseVarOpt y succVars) (eraseAssocOpt y constNats) rest'
        | _ =>
          argListFreeOf fuelVars as &&
            checkCodeOk P plan minFuel allowAnyExternal
              (eraseVarOpt y fuelVars) (eraseVarOpt y succVars) (eraseAssocOpt y constNats) rest
  | .jp _ ps _ b c' =>
    let fvB := if fuelVars.isEmpty then [] else eraseVars ps fuelVars
    let svB := if succVars.isEmpty then [] else eraseVars ps succVars
    let cnB := if constNats.isEmpty then [] else eraseAssocs ps constNats
    checkCodeOk P plan minFuel allowAnyExternal fvB svB cnB b &&
      checkCodeOk P plan minFuel allowAnyExternal fuelVars succVars constNats c'
  | .jmp _ as => argListFreeOf fuelVars as
  | .case x alts d =>
    if succVars.contains x then
      match P.known.natSucc with
      | none => false
      | some kSucc =>
        match _hsel : selectAlt kSucc alts d with
        | none => false
        | some succBody =>
          checkCodeOk P plan minFuel allowAnyExternal fuelVars succVars constNats succBody
    else if !fuelVars.contains x then
      checkAltsOk P plan minFuel allowAnyExternal fuelVars succVars constNats alts &&
        checkOptOk P plan minFuel allowAnyExternal fuelVars succVars constNats d
    else false
  | .ret a => fuelVars.isEmpty || argFreeOf fuelVars a
  | .tcall g as =>
    match plan.get? g with
    | some spec =>
      match as[spec.slot]? with
      | none => false
      | some aFuel =>
        let as' := removeAt spec.slot as
        isValidFuelArg fuelVars constNats minFuel allowAnyExternal aFuel &&
          argListFreeOf fuelVars as'
    | none => argListFreeOf fuelVars as
  | .trap => true
termination_by c => c.size
decreasing_by
  all_goals first
    | (simp only [Code.size]; omega)
    | (have := selectAlt_size_le _hsel; simp only [Code.size]; omega)

private def checkAltsOk (P : Program) (plan : FuelPlan) (minFuel : Nat) (allowAnyExternal : Bool)
    (fuelVars succVars : List Var) (constNats : List (Var × Nat)) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest =>
    checkCodeOk P plan minFuel allowAnyExternal fuelVars succVars constNats b &&
      checkAltsOk P plan minFuel allowAnyExternal fuelVars succVars constNats rest
termination_by alts => Code.altsSize alts + 1
decreasing_by
  all_goals simp_wf
  all_goals simp only [Code.altsSize]
  all_goals first | omega | (have := Code.size_pos b; omega)

private def checkOptOk (P : Program) (plan : FuelPlan) (minFuel : Nat) (allowAnyExternal : Bool)
    (fuelVars succVars : List Var) (constNats : List (Var × Nat)) : Option Code → Bool
  | none => true
  | some c => checkCodeOk P plan minFuel allowAnyExternal fuelVars succVars constNats c
termination_by d => Code.optSize d + 1
decreasing_by
  simp only [Code.optSize]
  omega

end

private def checkFunOk (P : Program) (plan : FuelPlan) (minFuel : Nat) (allowAnyExternal : Bool)
    (f : FunId) (fd : Fun) : Bool :=
  match plan.get? f with
  | none => checkCodeOk P plan minFuel allowAnyExternal [] [] [] fd.body
  | some spec =>
    if !varsNodup (fd.params.map (·.1)) then false
    else
      match fd.params[spec.slot]? with
      | none => false
      | some (pFuel, _) =>
        let succVars := match spec.mode with
          | .peel => [pFuel]
          | .pass => []
        checkCodeOk P plan minFuel allowAnyExternal [pFuel] succVars [] fd.body

/-- Untrusted constant-fuel-reachability planner with 2-phase fail-closed pruning against
certified `eraseProgram?` and concise rejection diagnostics. -/
def planFuelEraseWithDiag (src : Src.Program) (P : Program) (sched : Schedule.CircuitSchedule := {})
    (minFuel : Nat := 256) (allowAnyExternal : Bool := false) : FuelPlan × String := Id.run do
  let recs := recursiveFunIds P
  let exportSet : Std.HashSet FunId := P.exports.foldl (·.insert ·) {}
  let mut noFuelSet : Std.HashSet FunId := exportSet
  let mut explicitFuelSet : Std.HashSet FunId := {}
  for (f, fd) in P.funList do
    let addr? := (gkeyCId? fd.key).map src.addr
    let fs := sched.forFun f addr?
    if fs.noFuel then
      noFuelSet := noFuelSet.insert f
    else if fs.fuelParam.isSome then
      explicitFuelSet := explicitFuelSet.insert f
  -- Build parameter-forwarding / constant-fuel entry graph.
  let mut fg : FuelGraph := {}
  for (f, fd) in P.funList do
    let mut paramOf : Std.HashMap Var Nat := {}
    for ((v, _), i) in fd.params.zipIdx do
      paramOf := paramOf.insert v i
    fg := collectFuelGraphCode P minFuel f paramOf {} fd.body fg
  -- Forward BFS from constant-fuel (`≥ minFuel`) entry points so dynamic `Nat` loop counters
  -- (`n`, `pNum.val`, `depth`, `limit`) are never misclassified as `fuel`.
  let mut constReach : Std.HashSet (FunId × Nat) := fg.constEntries
  let mut work : List (FunId × Nat) := fg.constEntries.toList
  for _ in [0:65536] do
    match work with
    | [] => break
    | u :: rest =>
      work := rest
      for v in fg.fwdEdges[u]?.getD [] do
        if !constReach.contains v then
          constReach := constReach.insert v
          work := v :: work
  -- Seed `FuelMode.peel` ONLY on constant-fuel-reachable (or explicit `@[circuit_fuel]`) slots.
  let mut map : Std.HashMap FunId FuelSpec := {}
  for (f, fd) in P.funList do
    if noFuelSet.contains f then continue
    let isExplicit := explicitFuelSet.contains f
    if isExplicit || recs.contains f then
      let cands := detectPeelSlots P fd (!isExplicit)
      let picked? :=
        if allowAnyExternal then cands.head?
        else if isExplicit then
          (cands.find? fun sl => constReach.contains (f, sl)).orElse fun _ => cands.head?
        else
          cands.find? fun sl => constReach.contains (f, sl)
      if let some slot := picked? then
        map := map.insert f ⟨slot, .peel⟩
  let seededPeel := map.size
  if map.isEmpty then
    return (.leaf, s!"constEntries={fg.constEntries.size}, constReach={constReach.size}, seeded=0")
  -- Seed non-recursive functions that receive forwarded constant-reachable fuel into an unused
  -- parameter slot as `.pass` so a dead `_fuel : Nat` parameter never breaks fuel erasure of
  -- its callers. Certified `eraseFun?` validates every entry fail-closed.
  let hasPlanCaller (u : FunId × Nat) : Bool :=
    (fg.revEdges[u]?.getD []).any fun (caller, cSlot) =>
      match map[caller]? with
      | some sp => sp.slot == cSlot
      | none => false
  for (f, fd) in P.funList do
    if noFuelSet.contains f || map.contains f then continue
    if !varsNodup (fd.params.map (·.1)) then continue
    for ((pFuel, _), slot) in fd.params.zipIdx do
      let u := (f, slot)
      if (constReach.contains u || (allowAnyExternal && hasPlanCaller u)) &&
          !(fg.revEdges[u]?.getD []).isEmpty &&
          checkCodeOk P .leaf minFuel true [pFuel] [] [] fd.body then
        map := map.insert f ⟨slot, .pass⟩
        break
  -- Backward BFS from seeded `peel` (and unused-fuel `pass`) nodes along `revEdges ∩ constReach`
  -- to seed `pass` wrappers.
  let mut passWork : List (FunId × Nat) := map.toList.map fun (f, sp) => (f, sp.slot)
  let mut passSeen : Std.HashSet (FunId × Nat) := passWork.foldl (·.insert ·) {}
  for _ in [0:65536] do
    match passWork with
    | [] => break
    | v :: rest =>
      passWork := rest
      for u@(caller, cSlot) in fg.revEdges[v]?.getD [] do
        if !passSeen.contains u && !noFuelSet.contains caller && !map.contains caller &&
            (allowAnyExternal || constReach.contains u) then
          if let some cfd := P.fun? caller then
            if varsNodup (cfd.params.map (·.1)) && cSlot < cfd.params.length then
              passSeen := passSeen.insert u
              map := map.insert caller ⟨cSlot, .pass⟩
              passWork := u :: passWork
  let seededTotal := map.size
  let mut callersOf : Std.HashMap FunId (List FunId) := {}
  for (f, fd) in P.funList do
    for g in collectCalleesCode fd.body {} do
      callersOf := callersOf.insert g (f :: callersOf.getD g [])
  let mut memRejects : Array String := #[]
  let mut extRejects : Array String := #[]
  let mut round := 0
  let mut dirtyMembers : Std.HashSet FunId := map.fold (init := {}) fun s f _ => s.insert f
  -- Safe 2-phase pruning to fixed point: drop failing `map` members first before blaming callees
  -- of external callers, so a broken member never falsely kills valid `peel` callees.
  for _ in [0:(map.size + 8)] do
    if map.isEmpty then break
    let plan := Src.NatMap.ofList map.toList
    let mut badMembers : Std.HashSet FunId := {}
    if !dirtyMembers.isEmpty then
      for (f, fd) in P.funList do
        if dirtyMembers.contains f then
          if let some spec := plan.get? f then
            if !checkFunOk P plan minFuel allowAnyExternal f fd then
              badMembers := badMembers.insert f
              if memRejects.size < 8 then
                let (fv, sv) := match fd.params[spec.slot]? with
                  | none => ([], [])
                  | some (pFuel, _) => ([pFuel], match spec.mode with | .peel => [pFuel] | .pass => [])
                let why := (firstFuelReject P plan minFuel allowAnyExternal fv sv [] fd.body).getD "sig"
                memRejects := memRejects.push s!"f{f}[{spec.slot}]({why})"
    if !badMembers.isEmpty then
      let mut nextDirty : Std.HashSet FunId := {}
      for d in badMembers do
        map := map.erase d
      for d in badMembers do
        for c in callersOf.getD d [] do
          if map.contains c then
            nextDirty := nextDirty.insert c
      dirtyMembers := nextDirty
      round := round + 1
      continue
    dirtyMembers := {}
    let mut extCallers : Std.HashSet FunId := {}
    for (g, _) in map.toList do
      for c in callersOf.getD g [] do
        if !map.contains c then
          extCallers := extCallers.insert c
    let mut badCallees : Std.HashSet FunId := {}
    for (f, fd) in P.funList do
      if extCallers.contains f then
        if !checkFunOk P plan minFuel allowAnyExternal f fd then
          if extRejects.size < 8 then
            let why := (firstFuelReject P plan minFuel allowAnyExternal [] [] [] fd.body).getD "sig"
            extRejects := extRejects.push s!"f{f}({why})"
          for bad in collectOffendingCallees P plan minFuel allowAnyExternal [] [] [] fd.body do
            badCallees := badCallees.insert bad
    if badCallees.isEmpty then break
    let mut nextDirty : Std.HashSet FunId := {}
    for d in badCallees do
      map := map.erase d
    for d in badCallees do
      for c in callersOf.getD d [] do
        if map.contains c then
          nextDirty := nextDirty.insert c
    dirtyMembers := nextDirty
    round := round + 1
  let diagStr :=
    s!"constEntries={fg.constEntries.size}, constReach={constReach.size}, \
      seededPeel={seededPeel}, seededPass={seededTotal - seededPeel}, pruneRounds={round}, \
      memRejects=[{String.intercalate ", " memRejects.toList}], \
      extRejects=[{String.intercalate ", " extRejects.toList}]"
  let hasPeel := map.toList.any fun (_, sp) => sp.mode == .peel
  if !hasPeel then return (.leaf, diagStr)
  return (Src.NatMap.ofList map.toList, diagStr)

/-- Untrusted fuel-erasure planner with fixed-point fail-closed validation against `eraseProgram?`. -/
def planFuelErase (src : Src.Program) (P : Program) (sched : Schedule.CircuitSchedule := {})
    (minFuel : Nat := 256) (allowAnyExternal : Bool := false) : FuelPlan :=
  (planFuelEraseWithDiag src P sched minFuel allowAnyExternal).1

/-- Summary of a certified `FuelErase` pass execution. -/
structure FuelEraseResult where
  program : Program
  plan : FuelPlan
  erasedCount : Nat
  peelCount : Nat
  passCount : Nat
  /-- True iff the same plan also passes strict `minFuel = 2^39` (`depthRowBound`) acceptance.
  Note (`H6` / `A1b-11`): `2^39` matches only the raw Formal Aiur trace row cap (`rows.length ≤ 2^39`),
  NOT the end-to-end `IxVMCertChain` Fir clock bound (`ixvmGroupedClockBound` / `ixvmInlineFuseClockBound`),
  which multiplies `rows.length` by the inlining/binding slope factor; end-to-end discharge uses
  `minFuel55Bound := 2^55` (or the parametric row-cap budget). -/
  exact2Pow39 : Bool
  diag : String := ""
  deriving Inhabited

/-- Formal Aiur `Depth` raw trace row bound (`2^39`).
Note (`H6` / `A1b-11`): end-to-end compiled `IxVM` soundness requires `minFuel` to dominate the
derived Fir clock bound (`ixvmGroupedClockBound` or `ixvmInlineFuseClockBound`), not merely raw
`rows.length`; see `minFuel55Bound` (`2^55`) and `eraseProgram?_mono_minFuel`. -/
def depthRowBound : Nat := 2 ^ 39

/-- Wave-5 end-to-end certified fuel threshold (`2^55`, `H6` / `C3b-9`): matches the `2^55`
fuel literals emitted in `IxCCAiur/IxVM/ClaimVerify.lean` and `IxCCAiur/IxVM/PureVerify.lean`
and discharges `ixvmGroupedClockBound` / `ixvmInlineFuseClockBound` via
`IxVMCertChain.ixvmC_sound_of_minFuel55` / `ixvmC_sound_inlineFuse_of_minFuel55` (or the
parametric row-cap theorems). -/
def minFuel55Bound : Nat := 2 ^ 55

/-- Computable strict (`allowAnyExternal = false`) `eraseProgram?` acceptance check at a chosen
`minFuel` threshold (e.g. `minFuel55Bound = 2^55`). -/
def checkEraseAtMinFuel (P : Program) (plan : FuelPlan) (minFuel : Nat) : Bool :=
  (eraseProgram? P plan minFuel false).isSome

/-- Run auto-detected + `@[circuit_fuel]` certified fuel erasure on `P`.
Always fail-closed: returns unmodified `P` if no sound fuel erasure applies. -/
def runFuelErase (src : Src.Program) (P : Program) (sched : Schedule.CircuitSchedule := {})
    (minFuel : Nat := 256) (allowAnyExternal : Bool := false) : FuelEraseResult :=
  let (plan, diag) := planFuelEraseWithDiag src P sched minFuel allowAnyExternal
  let entries := plan.toList
  if entries.isEmpty then
    { program := P, plan := .leaf, erasedCount := 0, peelCount := 0, passCount := 0,
      exact2Pow39 := true, diag }
  else
    match eraseProgram? P plan minFuel allowAnyExternal with
    | none =>
      { program := P, plan := .leaf, erasedCount := 0, peelCount := 0, passCount := 0,
        exact2Pow39 := true, diag }
    | some P' =>
      let peelCount := (entries.filter fun (_, sp) => sp.mode == .peel).length
      let passCount := entries.length - peelCount
      let exact39 :=
        (!allowAnyExternal && decide (depthRowBound ≤ minFuel)) ||
        (eraseProgram? P plan depthRowBound false).isSome
      let diag' :=
        if exact39 then diag
        else
          let lowCalls : List String := Id.run do
            let mut out : Array String := #[]
            for (f, fd) in P.funList do
              if out.size ≥ 6 then break
              if (plan.get? f).isNone then
                if (eraseFun? P plan depthRowBound false f fd).isNone then
                  let why := (firstFuelReject P plan depthRowBound false [] [] [] fd.body).getD "sig"
                  out := out.push s!"f{f}({why})"
            return out.toList
          s!"{diag}, lowFuel39=[{String.intercalate ", " lowCalls}]"
      { program := P', plan, erasedCount := entries.length, peelCount, passCount,
        exact2Pow39 := exact39, diag := diag' }

end Planner

/-! ## 6.5. `minFuel` Monotonicity of `eraseProgram?` (`H6` / `C3b-9`) -/

section MinFuelMono

/-- Pointwise sub-map relation on tracked constant `Nat` fuel environments: every `(x, c)`
tracked in `cn₂` is tracked with the exact same constant `c` in `cn₁`. -/
def ConstNatsSub (cn₂ cn₁ : List (Var × Nat)) : Prop :=
  ∀ x c, lookupAssoc x cn₂ = some c → lookupAssoc x cn₁ = some c

theorem lookupAssoc_eraseAssocs_mem {xs : List Var} {y : Var} {cs : List (Var × Nat)}
    (hmem : y ∈ xs) :
    lookupAssoc y (eraseAssocs xs cs) = none := by
  induction cs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [eraseAssocs, List.filter_cons]
    by_cases hkx : k ∈ xs
    · have hmc : xs.contains k = true := List.contains_iff_mem.mpr hkx
      simp only [hmc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ih
    · have hmc : xs.contains k = false :=
        Bool.eq_false_iff.mpr (by simpa [List.contains_iff_mem] using hkx)
      have hky : (k == y) = false := beq_false_of_ne (fun h => hkx (h ▸ hmem))
      simp only [hmc, Bool.not_false, ↓reduceIte, lookupAssoc, hky, Bool.false_eq_true]
      exact ih

theorem ConstNatsSub.refl (cn : List (Var × Nat)) : ConstNatsSub cn cn :=
  fun _ _ h => h

theorem ConstNatsSub.ofEraseAssoc {cn₂ cn₁ : List (Var × Nat)} (y : Var)
    (h : ConstNatsSub cn₂ cn₁) :
    ConstNatsSub (eraseAssoc y cn₂) (eraseAssoc y cn₁) := by
  intro x c hx
  by_cases hxy : x = y
  · subst hxy; rw [lookupAssoc_eraseAssoc_self] at hx; cases hx
  · rw [lookupAssoc_eraseAssoc_ne hxy] at hx ⊢
    exact h x c hx

theorem ConstNatsSub.ofEraseAssocs {cn₂ cn₁ : List (Var × Nat)} (xs : List Var)
    (h : ConstNatsSub cn₂ cn₁) :
    ConstNatsSub (eraseAssocs xs cn₂) (eraseAssocs xs cn₁) := by
  intro x c hx
  by_cases hmem : x ∈ xs
  · rw [lookupAssoc_eraseAssocs_mem hmem] at hx; cases hx
  · rw [lookupAssoc_eraseAssocs_not_mem hmem] at hx ⊢
    exact h x c hx

theorem ConstNatsSub.cons_same {cn₂ cn₁ : List (Var × Nat)} (y : Var) (v : Nat)
    (h : ConstNatsSub cn₂ cn₁) :
    ConstNatsSub ((y, v) :: eraseAssoc y cn₂) ((y, v) :: eraseAssoc y cn₁) := by
  intro x c hx
  simp only [lookupAssoc] at hx ⊢
  cases hyx : (y == x) with
  | true =>
    simp only [hyx, ↓reduceIte] at hx ⊢
    exact hx
  | false =>
    simp only [hyx, Bool.false_eq_true, ↓reduceIte] at hx ⊢
    exact h.ofEraseAssoc y x c hx

theorem ConstNatsSub.cons_right {cn₂ cn₁ : List (Var × Nat)} (y : Var) (v : Nat)
    (h : ConstNatsSub cn₂ cn₁) :
    ConstNatsSub (eraseAssoc y cn₂) ((y, v) :: eraseAssoc y cn₁) := by
  intro x c hx
  by_cases hxy : x = y
  · subst hxy; rw [lookupAssoc_eraseAssoc_self] at hx; cases hx
  · have hyx : (y == x) = false := beq_false_of_ne (Ne.symm hxy)
    simp only [lookupAssoc, hyx, Bool.false_eq_true, ↓reduceIte]
    exact h.ofEraseAssoc y x c hx

theorem ConstNatsSub.insert_if_le {cn₂ cn₁ : List (Var × Nat)} {m₁ m₂ : Nat}
    (hle : m₁ ≤ m₂) (y : Var) (c : Nat) (h : ConstNatsSub cn₂ cn₁) :
    ConstNatsSub
      (if m₂ ≤ c then (y, c) :: eraseAssoc y cn₂ else eraseAssoc y cn₂)
      (if m₁ ≤ c then (y, c) :: eraseAssoc y cn₁ else eraseAssoc y cn₁) := by
  by_cases h2 : m₂ ≤ c
  · have h1 : m₁ ≤ c := Nat.le_trans hle h2
    simp only [h2, h1, ↓reduceIte]
    exact h.cons_same y c
  · simp only [h2, ↓reduceIte]
    by_cases h1 : m₁ ≤ c
    · simp only [h1, ↓reduceIte]
      exact h.cons_right y c
    · simp only [h1, ↓reduceIte]
      exact h.ofEraseAssoc y

theorem ConstNatsSub.copy_var {cn₂ cn₁ : List (Var × Nat)} (y z : Var)
    (h : ConstNatsSub cn₂ cn₁) :
    ConstNatsSub
      (match lookupAssoc z cn₂ with
        | some c => (y, c) :: eraseAssoc y cn₂
        | none => eraseAssoc y cn₂)
      (match lookupAssoc z cn₁ with
        | some c => (y, c) :: eraseAssoc y cn₁
        | none => eraseAssoc y cn₁) := by
  cases hz2 : lookupAssoc z cn₂ with
  | some c =>
    rw [h z c hz2]
    exact h.cons_same y c
  | none =>
    cases hz1 : lookupAssoc z cn₁ with
    | some c => exact h.cons_right y c
    | none => exact h.ofEraseAssoc y

theorem isValidFuelArg_mono_minFuel {fv : List Var} {cn₂ cn₁ : List (Var × Nat)}
    {m₁ m₂ : Nat} {allowAnyExternal : Bool} {a : Arg}
    (hle : m₁ ≤ m₂) (hsub : ConstNatsSub cn₂ cn₁)
    (hv : isValidFuelArg fv cn₂ m₂ allowAnyExternal a = true) :
    isValidFuelArg fv cn₁ m₁ allowAnyExternal a = true := by
  cases a with
  | var x =>
    simp only [isValidFuelArg, Bool.or_eq_true] at hv ⊢
    rcases hv with (hfv | hcn) | hallow
    · exact .inl (.inl hfv)
    · cases hx2 : lookupAssoc x cn₂ with
      | none => simp [hx2] at hcn
      | some c =>
        simp only [hx2, decide_eq_true_eq] at hcn
        rw [hsub x c hx2]
        exact .inl (.inr (decide_eq_true (Nat.le_trans hle hcn)))
    · exact .inr hallow
  | lit l =>
    cases l with
    | nat c =>
      simp only [isValidFuelArg, Bool.or_eq_true, decide_eq_true_eq] at hv ⊢
      rcases hv with hmc | hallow
      · exact .inl (Nat.le_trans hle hmc)
      · exact .inr hallow
    | str _ => exact hv
  | erased => exact hv

mutual

theorem eraseCode?_mono_minFuel {P : Program} {plan : FuelPlan}
    {m₁ m₂ : Nat} {allowAnyExternal : Bool} (hle : m₁ ≤ m₂)
    (c : Code) {fv sv : List Var} {cn₂ cn₁ : List (Var × Nat)} {c' : Code}
    (hsub : ConstNatsSub cn₂ cn₁)
    (h : eraseCode? P plan m₂ allowAnyExternal fv sv cn₂ c = some c') :
    eraseCode? P plan m₁ allowAnyExternal fv sv cn₁ c = some c' := by
  match c with
  | .bind y r rest =>
    cases r with
    | call g as =>
      unfold eraseCode? at h ⊢
      cases hpl : plan.get? g with
      | none =>
        simp only [hpl] at h ⊢
        cases hfree : as.all (argFreeOf fv) with
        | true =>
          simp only [hfree, ↓reduceIte] at h ⊢
          set cn₂' :=
            if as.isEmpty then
              match constNatFunVal? P g with
              | some cv => if m₂ ≤ cv then (y, cv) :: eraseAssoc y cn₂ else eraseAssoc y cn₂
              | none => eraseAssoc y cn₂
            else eraseAssoc y cn₂
          set cn₁' :=
            if as.isEmpty then
              match constNatFunVal? P g with
              | some cv => if m₁ ≤ cv then (y, cv) :: eraseAssoc y cn₁ else eraseAssoc y cn₁
              | none => eraseAssoc y cn₁
            else eraseAssoc y cn₁
          have hsub' : ConstNatsSub cn₂' cn₁' := by
            dsimp only [cn₂', cn₁']
            cases as.isEmpty with
            | false => exact hsub.ofEraseAssoc y
            | true =>
              cases constNatFunVal? P g with
              | none => exact hsub.ofEraseAssoc y
              | some cv => exact hsub.insert_if_le hle y cv
          cases hrest : eraseCode? P plan m₂ allowAnyExternal (eraseVar y fv) (eraseVar y sv) cn₂' rest with
          | none => rw [hrest] at h; cases h
          | some rest' =>
            rw [hrest] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            rw [eraseCode?_mono_minFuel hle rest hsub' hrest]
            rfl
        | false => simp only [hfree, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | some spec =>
        simp only [hpl] at h ⊢
        cases hslot : as[spec.slot]? with
        | none => simp only [hslot] at h; cases h
        | some aFuel =>
          simp only [hslot] at h ⊢
          cases hcond : (isValidFuelArg fv cn₂ m₂ allowAnyExternal aFuel &&
              (removeAt spec.slot as).all (argFreeOf fv)) with
          | true =>
            simp only [hcond, ↓reduceIte] at h
            simp only [Bool.and_eq_true] at hcond
            have hcond1 : (isValidFuelArg fv cn₁ m₁ allowAnyExternal aFuel &&
                (removeAt spec.slot as).all (argFreeOf fv)) = true :=
              Bool.and_eq_true_iff.mpr ⟨isValidFuelArg_mono_minFuel hle hsub hcond.1, hcond.2⟩
            simp only [hcond1, ↓reduceIte]
            cases hrest : eraseCode? P plan m₂ allowAnyExternal
                (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn₂) rest with
            | none => rw [hrest] at h; cases h
            | some rest' =>
              rw [hrest] at h
              simp only [Option.map_some, Option.some.injEq] at h
              subst h
              rw [eraseCode?_mono_minFuel hle rest (hsub.ofEraseAssoc y) hrest]
              rfl
          | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
    | arg a =>
      cases a with
      | var z =>
        unfold eraseCode? at h ⊢
        dsimp only at h ⊢
        cases hz : fv.contains z with
        | true =>
          simp only [hz, ↓reduceIte] at h ⊢
          exact eraseCode?_mono_minFuel hle rest (hsub.ofEraseAssoc y) h
        | false =>
          simp only [hz, Bool.false_eq_true, ↓reduceIte] at h ⊢
          set cn₂' := match lookupAssoc z cn₂ with
            | some c => (y, c) :: eraseAssoc y cn₂
            | none => eraseAssoc y cn₂
          cases hrest : eraseCode? P plan m₂ allowAnyExternal (eraseVar y fv) (eraseVar y sv) cn₂' rest with
          | none => rw [hrest] at h; cases h
          | some rest' =>
            rw [hrest] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            rw [eraseCode?_mono_minFuel hle rest (hsub.copy_var y z) hrest]
            rfl
      | lit l =>
        cases l with
        | nat cv =>
          unfold eraseCode? at h ⊢
          dsimp only at h ⊢
          set cn₂' := if m₂ ≤ cv then (y, cv) :: eraseAssoc y cn₂ else eraseAssoc y cn₂
          cases hrest : eraseCode? P plan m₂ allowAnyExternal (eraseVar y fv) (eraseVar y sv) cn₂' rest with
          | none => rw [hrest] at h; cases h
          | some rest' =>
            rw [hrest] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            rw [eraseCode?_mono_minFuel hle rest (hsub.insert_if_le hle y cv) hrest]
            rfl
        | str s =>
          unfold eraseCode? at h ⊢
          dsimp only at h ⊢
          cases hrest : eraseCode? P plan m₂ allowAnyExternal
              (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn₂) rest with
          | none => rw [hrest] at h; cases h
          | some rest' =>
            rw [hrest] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            rw [eraseCode?_mono_minFuel hle rest (hsub.ofEraseAssoc y) hrest]
            rfl
      | erased =>
        unfold eraseCode? at h ⊢
        dsimp only at h ⊢
        cases hrest : eraseCode? P plan m₂ allowAnyExternal
            (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn₂) rest with
        | none => rw [hrest] at h; cases h
        | some rest' =>
          rw [hrest] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          rw [eraseCode?_mono_minFuel hle rest (hsub.ofEraseAssoc y) hrest]
          rfl
    | ctor ci as =>
      unfold eraseCode? at h ⊢
      dsimp only at h ⊢
      cases hfree : as.all (argFreeOf fv) with
      | true =>
        simp only [hfree, ↓reduceIte] at h ⊢
        cases hrest : eraseCode? P plan m₂ allowAnyExternal
            (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn₂) rest with
        | none => rw [hrest] at h; cases h
        | some rest' =>
          rw [hrest] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          rw [eraseCode?_mono_minFuel hle rest (hsub.ofEraseAssoc y) hrest]
          rfl
      | false => simp only [hfree, Bool.false_eq_true, ↓reduceIte] at h; cases h
    | proj x kC i =>
      unfold eraseCode? at h ⊢
      dsimp only at h ⊢
      cases hdrop : (i == 0 && sv.contains x && P.known.natSucc == some kC) with
      | true =>
        simp only [hdrop, ↓reduceIte] at h ⊢
        exact eraseCode?_mono_minFuel hle rest (hsub.ofEraseAssoc y) h
      | false =>
        simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hfree : (!fv.contains x) with
        | true =>
          simp only [hfree, ↓reduceIte] at h ⊢
          cases hrest : eraseCode? P plan m₂ allowAnyExternal
              (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn₂) rest with
          | none => rw [hrest] at h; cases h
          | some rest' =>
            rw [hrest] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            rw [eraseCode?_mono_minFuel hle rest (hsub.ofEraseAssoc y) hrest]
            rfl
        | false => simp only [hfree, Bool.false_eq_true, ↓reduceIte] at h; cases h
    | prim op as =>
      unfold eraseCode? at h ⊢
      dsimp only at h ⊢
      cases hdrop : isDropFuelSub sv op as with
      | true =>
        simp only [hdrop, ↓reduceIte] at h ⊢
        exact eraseCode?_mono_minFuel hle rest (hsub.ofEraseAssoc y) h
      | false =>
        simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at h ⊢
        have hFallback : ∀ (op' : Lam.Prim) (rest0 : Code),
            rest0.size ≤ rest.size →
            (if as.all (argFreeOf fv) then
              (eraseCode? P plan m₂ allowAnyExternal
                (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn₂) rest0).map
                (.bind y (.prim op' as))
            else none) = some c' →
            (if as.all (argFreeOf fv) then
              (eraseCode? P plan m₁ allowAnyExternal
                (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn₁) rest0).map
                (.bind y (.prim op' as))
            else none) = some c' := by
          intro op' rest0 hsz hfb
          cases hfree : as.all (argFreeOf fv) with
          | true =>
            simp only [hfree, ↓reduceIte] at hfb ⊢
            cases hrest : eraseCode? P plan m₂ allowAnyExternal
                (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn₂) rest0 with
            | none => rw [hrest] at hfb; cases hfb
            | some rest' =>
              rw [hrest] at hfb
              simp only [Option.map_some, Option.some.injEq] at hfb
              subst hfb
              rw [eraseCode?_mono_minFuel hle rest0 (hsub.ofEraseAssoc y) hrest]
              rfl
          | false => simp only [hfree, Bool.false_eq_true, ↓reduceIte] at hfb; cases hfb
        cases op with
        | natBeq =>
          generalize hrestEq : rest = restVal
          cases restVal with
          | case b' alts d =>
            rw [hrestEq] at h
            dsimp only at h ⊢
            cases hcond : (y == b' && isSuccEqZero sv as) with
            | true =>
              simp only [hcond, ↓reduceIte] at h ⊢
              cases hci : boolFalseCtor? P with
              | none => rw [hci] at h; cases h
              | some ci =>
                rw [hci] at h
                dsimp only at h ⊢
                split at h
                · cases h
                · rename_i falseBody hsel
                  cases hfb : eraseCode? P plan m₂ allowAnyExternal
                      (eraseVar y fv) (eraseVar y sv) (eraseAssoc y cn₂) falseBody with
                  | none => rw [hfb] at h; cases h
                  | some fb' =>
                    rw [hfb] at h
                    simp only [Option.map_some, Option.some.injEq] at h
                    subst h
                    have _ : falseBody.size < rest.size := by
                      rw [hrestEq]
                      have := selectAlt_size_le hsel
                      simp only [Code.size]
                      omega
                    rw [eraseCode?_mono_minFuel hle falseBody (hsub.ofEraseAssoc y) hfb]
                    rfl
            | false =>
              simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h ⊢
              exact hFallback .natBeq (.case b' alts d) (by rw [hrestEq]) h
          | bind _ _ _ | jp _ _ _ _ _ | jmp _ _ | ret _ | tcall _ _ | trap =>
            rw [hrestEq] at h
            exact hFallback .natBeq _ (by rw [hrestEq]) h
        | _ => exact hFallback _ _ (Nat.le_refl _) h
  | .jp j ps isRec b c2 =>
    unfold eraseCode? at h ⊢
    cases hb : eraseCode? P plan m₂ allowAnyExternal (eraseVars ps fv) (eraseVars ps sv)
        (eraseAssocs ps cn₂) b with
    | none => rw [hb] at h; cases h
    | some b' =>
      cases hc2 : eraseCode? P plan m₂ allowAnyExternal fv sv cn₂ c2 with
      | none => rw [hb, hc2] at h; cases h
      | some c2' =>
        rw [hb, hc2] at h
        simp only [Option.some.injEq] at h
        subst h
        rw [eraseCode?_mono_minFuel hle b (hsub.ofEraseAssocs ps) hb,
            eraseCode?_mono_minFuel hle c2 hsub hc2]
  | .jmp j as =>
    unfold eraseCode? at h ⊢
    exact h
  | .case x alts d =>
    unfold eraseCode? at h ⊢
    cases hsv : sv.contains x with
    | true =>
      simp only [hsv, ↓reduceIte] at h ⊢
      cases hk : P.known.natSucc with
      | none => rw [hk] at h; cases h
      | some kSucc =>
        rw [hk] at h
        dsimp only at h ⊢
        split at h
        · cases h
        · rename_i succBody hsel
          have _ := selectAlt_size_le hsel
          exact eraseCode?_mono_minFuel hle succBody hsub h
    | false =>
      simp only [hsv, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hfree : (!fv.contains x) with
      | true =>
        simp only [hfree, ↓reduceIte] at h ⊢
        cases halts : eraseAlts? P plan m₂ allowAnyExternal fv sv cn₂ alts with
        | none => rw [halts] at h; cases h
        | some alts' =>
          cases hd : eraseOpt? P plan m₂ allowAnyExternal fv sv cn₂ d with
          | none => rw [halts, hd] at h; cases h
          | some d' =>
            rw [halts, hd] at h
            simp only [Option.some.injEq] at h
            subst h
            rw [eraseAlts?_mono_minFuel hle alts hsub halts,
                eraseOpt?_mono_minFuel hle d hsub hd]
      | false => simp only [hfree, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | .ret a =>
    unfold eraseCode? at h ⊢
    exact h
  | .tcall g as =>
    unfold eraseCode? at h ⊢
    cases hpl : plan.get? g with
    | none =>
      simp only [hpl] at h ⊢
      exact h
    | some spec =>
      simp only [hpl] at h ⊢
      cases hslot : as[spec.slot]? with
      | none => rw [hslot] at h; cases h
      | some aFuel =>
        simp only [hslot] at h ⊢
        cases hcond : (isValidFuelArg fv cn₂ m₂ allowAnyExternal aFuel &&
            (removeAt spec.slot as).all (argFreeOf fv)) with
        | true =>
          simp only [hcond, ↓reduceIte] at h
          simp only [Bool.and_eq_true] at hcond
          have hcond1 : (isValidFuelArg fv cn₁ m₁ allowAnyExternal aFuel &&
              (removeAt spec.slot as).all (argFreeOf fv)) = true :=
            Bool.and_eq_true_iff.mpr ⟨isValidFuelArg_mono_minFuel hle hsub hcond.1, hcond.2⟩
          simp only [hcond1, ↓reduceIte]
          exact h
        | false => simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | .trap =>
    unfold eraseCode? at h ⊢
    exact h
termination_by c.size
decreasing_by
  all_goals first
    | omega
    | (simp only [Code.size]; omega)

theorem eraseAlts?_mono_minFuel {P : Program} {plan : FuelPlan}
    {m₁ m₂ : Nat} {allowAnyExternal : Bool} (hle : m₁ ≤ m₂)
    (alts : List Alt) {fv sv : List Var} {cn₂ cn₁ : List (Var × Nat)} {alts' : List Alt}
    (hsub : ConstNatsSub cn₂ cn₁)
    (h : eraseAlts? P plan m₂ allowAnyExternal fv sv cn₂ alts = some alts') :
    eraseAlts? P plan m₁ allowAnyExternal fv sv cn₁ alts = some alts' := by
  match alts with
  | [] =>
    unfold eraseAlts? at h ⊢
    exact h
  | .mk k b :: rest =>
    unfold eraseAlts? at h ⊢
    cases hb : eraseCode? P plan m₂ allowAnyExternal fv sv cn₂ b with
    | none => rw [hb] at h; cases h
    | some b' =>
      cases hr : eraseAlts? P plan m₂ allowAnyExternal fv sv cn₂ rest with
      | none => rw [hb, hr] at h; cases h
      | some rest' =>
        rw [hb, hr] at h
        simp only [Option.some.injEq] at h
        subst h
        have _ := Code.size_pos b
        rw [eraseCode?_mono_minFuel hle b hsub hb,
            eraseAlts?_mono_minFuel hle rest hsub hr]
termination_by Code.altsSize alts + 1
decreasing_by
  all_goals simp_wf
  all_goals simp only [Code.altsSize]
  all_goals omega

theorem eraseOpt?_mono_minFuel {P : Program} {plan : FuelPlan}
    {m₁ m₂ : Nat} {allowAnyExternal : Bool} (hle : m₁ ≤ m₂)
    (d : Option Code) {fv sv : List Var} {cn₂ cn₁ : List (Var × Nat)} {d' : Option Code}
    (hsub : ConstNatsSub cn₂ cn₁)
    (h : eraseOpt? P plan m₂ allowAnyExternal fv sv cn₂ d = some d') :
    eraseOpt? P plan m₁ allowAnyExternal fv sv cn₁ d = some d' := by
  match d with
  | none =>
    unfold eraseOpt? at h ⊢
    exact h
  | some c =>
    unfold eraseOpt? at h ⊢
    cases hc : eraseCode? P plan m₂ allowAnyExternal fv sv cn₂ c with
    | none => rw [hc] at h; cases h
    | some c' =>
      rw [hc] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      rw [eraseCode?_mono_minFuel hle c hsub hc]
      rfl
termination_by Code.optSize d + 1
decreasing_by
  all_goals simp only [Code.optSize]
  all_goals omega

end

theorem eraseFun?_mono_minFuel {P : Program} {plan : FuelPlan}
    {m₁ m₂ : Nat} {allowAnyExternal : Bool} {f : FunId} {fd fd' : Fun}
    (hle : m₁ ≤ m₂)
    (h : eraseFun? P plan m₂ allowAnyExternal f fd = some fd') :
    eraseFun? P plan m₁ allowAnyExternal f fd = some fd' := by
  unfold eraseFun? at h ⊢
  cases hpl : plan.get? f with
  | none =>
    simp only [hpl] at h ⊢
    cases hb : eraseCode? P plan m₂ allowAnyExternal [] [] [] fd.body with
    | none => rw [hb] at h; cases h
    | some body' =>
      rw [hb] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      rw [eraseCode?_mono_minFuel hle fd.body (ConstNatsSub.refl []) hb]
      rfl
  | some spec =>
    simp only [hpl] at h ⊢
    cases hnd : (!varsNodup (fd.params.map (·.1))) with
    | true => simp only [hnd, ↓reduceIte] at h; cases h
    | false =>
      simp only [hnd, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hslot : fd.params[spec.slot]? with
      | none => rw [hslot] at h; cases h
      | some p =>
        rcases p with ⟨pFuel, _⟩
        simp only [hslot] at h ⊢
        cases hb : eraseCode? P plan m₂ allowAnyExternal [pFuel]
            (match spec.mode with | .peel => [pFuel] | .pass => []) [] fd.body with
        | none => rw [hb] at h; cases h
        | some body' =>
          rw [hb] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          rw [eraseCode?_mono_minFuel hle fd.body (ConstNatsSub.refl []) hb]
          rfl

private theorem eraseFunsAux_mono_minFuel {P : Program} {plan : FuelPlan}
    {m₁ m₂ : Nat} {allowAnyExternal : Bool} (hle : m₁ ≤ m₂) :
    ∀ {fs : List FunId} {acc res : Src.NatMap Fun},
      eraseFunsAux P plan m₂ allowAnyExternal fs acc = some res →
      eraseFunsAux P plan m₁ allowAnyExternal fs acc = some res
  | [], _, _, h => h
  | f :: fs, acc, res, h => by
    simp only [eraseFunsAux] at h ⊢
    cases hPg : P.fun? f with
    | none =>
      simp only [hPg] at h ⊢
      exact eraseFunsAux_mono_minFuel hle h
    | some fd =>
      simp only [hPg] at h ⊢
      cases hEf : eraseFun? P plan m₂ allowAnyExternal f fd with
      | none => simp [hEf] at h
      | some fd' =>
        simp only [hEf] at h
        rw [eraseFun?_mono_minFuel hle hEf]
        exact eraseFunsAux_mono_minFuel hle h

/-- **`minFuel` Monotonicity of `eraseProgram?` (`H6` / `C3b-9`):**
If `eraseProgram? P plan m₂ allowAnyExternal = some P'`, then for EVERY `m₁ ≤ m₂`,
`eraseProgram? P plan m₁ allowAnyExternal` accepts and produces the **exact same**
erased program `P'`. In particular, raising source fuel literals to `≥ 2^55` (or higher)
and verifying `eraseProgram? P plan minFuel55Bound false = some P'` automatically
certifies every smaller fuel threshold `m₁ ≤ 2^55`. -/
theorem eraseProgram?_mono_minFuel {P P' : Program} {plan : FuelPlan}
    {m₁ m₂ : Nat} {allowAnyExternal : Bool}
    (hle : m₁ ≤ m₂)
    (h : eraseProgram? P plan m₂ allowAnyExternal = some P') :
    eraseProgram? P plan m₁ allowAnyExternal = some P' := by
  unfold eraseProgram? at h ⊢
  cases haux : eraseFunsAux P plan m₂ allowAnyExternal (List.range P.size) .leaf with
  | none => simp [haux] at h
  | some funs' =>
    simp only [haux, Option.map_some, Option.some.injEq] at h
    subst h
    rw [eraseFunsAux_mono_minFuel hle haux]
    rfl

/-- `checkEraseAtMinFuel` is antitone in the `minFuel` threshold: accepting at `m₂` implies
accepting at every `m₁ ≤ m₂`. -/
theorem checkEraseAtMinFuel_mono {P : Program} {plan : FuelPlan} {m₁ m₂ : Nat}
    (hle : m₁ ≤ m₂) (h : checkEraseAtMinFuel P plan m₂ = true) :
    checkEraseAtMinFuel P plan m₁ = true := by
  unfold checkEraseAtMinFuel at h ⊢
  cases he : eraseProgram? P plan m₂ false with
  | none => simp [he] at h
  | some P' => rw [eraseProgram?_mono_minFuel hle he]; rfl

/-- Specializing `eraseProgram?_mono_minFuel` to `minFuel55Bound = 2^55`. -/
theorem eraseProgram?_mono_of_minFuel55 {P P' : Program} {plan : FuelPlan}
    (h55 : eraseProgram? P plan minFuel55Bound false = some P') :
    ∀ {m : Nat}, m ≤ 2 ^ 55 → eraseProgram? P plan m false = some P' :=
  fun hle => eraseProgram?_mono_minFuel hle h55

end MinFuelMono

/-! ## 7. Executable Self-Tests (`#guard`) & Axiom Fence -/

section SelfTests

private def testKnown : Lam.Known :=
  { natZero := some (.src 0)
    natSucc := some (.src 1)
    boolFalse := some (.src 2)
    boolTrue := some (.src 3) }

private def testCtors : List Lam.CtorInfo :=
  [ { key := .src 0, tag := 0, arity := 0 }
  , { key := .src 1, tag := 1, arity := 1 }
  , { key := .src 2, tag := 0, arity := 0 }
  , { key := .src 3, tag := 1, arity := 0 } ]

private def testFalseInfo : CtorInfo :=
  { key := .src 2, tag := 0, nobj := 0, fieldKinds := [] }

private def testTrueInfo : CtorInfo :=
  { key := .src 3, tag := 1, nobj := 0, fieldKinds := [] }

/-- Synthetic fueled countdown parity checker + forwarding wrapper + external caller:
- `f0 (x)`: calls `f1 1000 x` (external caller with literal fuel `1000 ≥ 256`)
- `f1 (fuel, x)`: wrapper forwarding `fuel` to `f2 fuel x` (`FuelMode.pass`)
- `f2 (fuel, x)`: matches `fuel` (`0 => false`, `n+1 => if x == 0 then true else f2 n (x - 1)`) (`FuelMode.peel`) -/
private def testProg : Program :=
  let f0 : Fun := {
    key := .const 10 []
    params := [(0, .tobj)]
    body := .tcall 1 [.lit (.nat 1000), .var 0]
    vars := 1
  }
  let f1 : Fun := {
    key := .const 11 []
    params := [(0, .tobj), (1, .tobj)]
    body := .tcall 2 [.var 0, .var 1]
    vars := 2
  }
  let f2 : Fun := {
    key := .const 12 []
    params := [(0, .tobj), (1, .tobj)]
    body :=
      .case 0
        [ .mk (.src 0) (.bind 2 (.ctor testFalseInfo []) (.ret (.var 2)))
        , .mk (.src 1)
            (.bind 3 (.proj 0 (.src 1) 0)
              (.case 1
                [ .mk (.src 0) (.bind 4 (.ctor testTrueInfo []) (.ret (.var 4)))
                , .mk (.src 1)
                    (.bind 5 (.proj 1 (.src 1) 0)
                      (.tcall 2 [.var 3, .var 5])) ]
                none)) ]
        none
    vars := 6
  }
  { funs := Src.NatMap.ofList [(0, f0), (1, f1), (2, f2)]
    size := 3
    exports := [0]
    ctors := testCtors
    known := testKnown }

private def testPlan : FuelPlan :=
  Src.NatMap.ofList [(1, ⟨0, .pass⟩), (2, ⟨0, .peel⟩)]

-- Certified `eraseProgram?` accepts `testPlan` at `minFuel = 256` and rejects at `minFuel = 2000`.
#guard (eraseProgram? testProg testPlan 256 false).isSome == true
#guard (eraseProgram? testProg testPlan 2000 false).isSome == false

-- Erased program strips fuel param from `f1` and `f2` and produces the exact same value on `f0(5)`.
#guard (match eraseProgram? testProg testPlan 256 false with
  | some P' =>
    let ar1 := ((P'.fun? 1).map (·.params.length)).getD 99
    let ar2 := ((P'.fun? 2).map (·.params.length)).getD 99
    let rOrig := evalCall testProg 20 0 [.lit (.nat 5)]
    let rNew := evalCall P' 20 0 [.lit (.nat 5)]
    ar1 == 1 && ar2 == 1 &&
      (match rOrig, rNew with | .ok v1, .ok v2 => v1 == v2 | _, _ => false)
  | none => false) == true

-- Negative test: if `f2` returns `fuel` (uses it as data), `eraseProgram?` MUST reject fail-closed.
private def testBadProg : Program :=
  let f2Bad : Fun := {
    key := .const 12 []
    params := [(0, .tobj), (1, .tobj)]
    body :=
      .case 0
        [ .mk (.src 0) (.ret (.lit (.nat 0)))
        , .mk (.src 1) (.bind 3 (.proj 0 (.src 1) 0) (.ret (.var 3))) ]
        none
    vars := 4
  }
  { testProg with funs := testProg.funs.insert 2 f2Bad }

#guard (eraseProgram? testBadProg testPlan 256 false).isSome == false
#guard checkEraseAtMinFuel testProg testPlan 256 == true
#guard checkEraseAtMinFuel testProg testPlan 1000 == true
#guard checkEraseAtMinFuel testProg testPlan minFuel55Bound == false

-- Trap-only checker rejects `testProg` (its 0-fuel arm returns `false`, not `.trap`).
#guard allZeroArmsTrap testProg testPlan == false
#guard (eraseProgramTrapOnly? testProg testPlan 256).isSome == false

-- Trap-only variant of `testProg`: `f2`'s 0-fuel arm is syntactically `.trap`.
private def testTrapProg : Program :=
  let f2Trap : Fun := {
    key := .const 12 []
    params := [(0, .tobj), (1, .tobj)]
    body :=
      .case 0
        [ .mk (.src 0) .trap
        , .mk (.src 1)
            (.bind 3 (.proj 0 (.src 1) 0)
              (.case 1
                [ .mk (.src 0) (.bind 4 (.ctor testTrueInfo []) (.ret (.var 4)))
                , .mk (.src 1)
                    (.bind 5 (.proj 1 (.src 1) 0)
                      (.tcall 2 [.var 3, .var 5])) ]
                none)) ]
        none
    vars := 6
  }
  { testProg with funs := testProg.funs.insert 2 f2Trap }

#guard allZeroArmsTrap testTrapProg testPlan == true
#guard (eraseProgramTrapOnly? testTrapProg testPlan 256).isSome == true
#guard (eraseProgram? testProg testPlan 2000 true).isSome == true

private theorem testProg_dom : ∀ f fd, testProg.fun? f = some fd → f < testProg.size := by
  intro f fd hf
  unfold Program.fun? testProg Src.NatMap.ofList at hf
  dsimp only [List.foldl] at hf
  by_cases h2 : f = 2
  · subst h2; decide
  · rw [Src.NatMap.get?_insert_ne _ _ h2] at hf
    by_cases h1 : f = 1
    · subst h1; decide
    · rw [Src.NatMap.get?_insert_ne _ _ h1] at hf
      by_cases h0 : f = 0
      · subst h0; decide
      · rw [Src.NatMap.get?_insert_ne _ _ h0] at hf
        cases hf

private theorem testTrapProg_dom : ∀ f fd, testTrapProg.fun? f = some fd → f < testTrapProg.size := by
  intro f fd hf
  unfold Program.fun? testTrapProg at hf
  dsimp only at hf
  by_cases h2 : f = 2
  · subst h2; decide
  · rw [Src.NatMap.get?_insert_ne _ _ h2] at hf
    exact testProg_dom f fd hf

private theorem testF2_body_erase {P : Program} {minFuel : Nat} {allowAnyExternal : Bool}
    (hKnown : P.known = testKnown) (zeroArm : Code) :
    eraseCode? P testPlan minFuel allowAnyExternal [0] [0] []
      (.case 0
        [ .mk (.src 0) zeroArm
        , .mk (.src 1)
            (.bind 3 (.proj 0 (.src 1) 0)
              (.case 1
                [ .mk (.src 0) (.bind 4 (.ctor testTrueInfo []) (.ret (.var 4)))
                , .mk (.src 1)
                    (.bind 5 (.proj 1 (.src 1) 0)
                      (.tcall 2 [.var 3, .var 5])) ]
                none)) ]
        none) =
    some (.case 1
      [ .mk (.src 0) (.bind 4 (.ctor testTrueInfo []) (.ret (.var 4)))
      , .mk (.src 1)
          (.bind 5 (.proj 1 (.src 1) 0)
            (.tcall 2 [.var 5])) ]
      none) := by
  unfold eraseCode?
  rw [hKnown]
  change eraseCode? P testPlan minFuel allowAnyExternal [0] [0] []
    (.bind 3 (.proj 0 (.src 1) 0)
      (.case 1
        [ .mk (.src 0) (.bind 4 (.ctor testTrueInfo []) (.ret (.var 4)))
        , .mk (.src 1) (.bind 5 (.proj 1 (.src 1) 0) (.tcall 2 [.var 3, .var 5])) ]
        none)) = _
  unfold eraseCode?
  rw [hKnown]
  change eraseCode? P testPlan minFuel allowAnyExternal [3, 0] [0] []
    (.case 1
      [ .mk (.src 0) (.bind 4 (.ctor testTrueInfo []) (.ret (.var 4)))
      , .mk (.src 1) (.bind 5 (.proj 1 (.src 1) 0) (.tcall 2 [.var 3, .var 5])) ]
      none) = _
  unfold eraseCode?
  change (match
      eraseAlts? P testPlan minFuel allowAnyExternal [3, 0] [0] []
        [ .mk (.src 0) (.bind 4 (.ctor testTrueInfo []) (.ret (.var 4)))
        , .mk (.src 1) (.bind 5 (.proj 1 (.src 1) 0) (.tcall 2 [.var 3, .var 5])) ],
      eraseOpt? P testPlan minFuel allowAnyExternal [3, 0] [0] [] none with
    | some alts', some d' => some (Code.case 1 alts' d')
    | _, _ => none) = _
  have hArm0 : eraseCode? P testPlan minFuel allowAnyExternal [3, 0] [0] []
      (.bind 4 (.ctor testTrueInfo []) (.ret (.var 4))) =
      some (.bind 4 (.ctor testTrueInfo []) (.ret (.var 4))) := by
    unfold eraseCode?
    change (eraseCode? P testPlan minFuel allowAnyExternal [3, 0] [0] [] (.ret (.var 4))).map
      (Code.bind 4 (.ctor testTrueInfo [])) = _
    unfold eraseCode?
    rfl
  have hArm1 : eraseCode? P testPlan minFuel allowAnyExternal [3, 0] [0] []
      (.bind 5 (.proj 1 (.src 1) 0) (.tcall 2 [.var 3, .var 5])) =
      some (.bind 5 (.proj 1 (.src 1) 0) (.tcall 2 [.var 5])) := by
    unfold eraseCode?
    rw [hKnown]
    change (eraseCode? P testPlan minFuel allowAnyExternal [3, 0] [0] []
      (.tcall 2 [.var 3, .var 5])).map (Code.bind 5 (.proj 1 (.src 1) 0)) = _
    unfold eraseCode?
    rfl
  have hAlts : eraseAlts? P testPlan minFuel allowAnyExternal [3, 0] [0] []
      [ .mk (.src 0) (.bind 4 (.ctor testTrueInfo []) (.ret (.var 4)))
      , .mk (.src 1) (.bind 5 (.proj 1 (.src 1) 0) (.tcall 2 [.var 3, .var 5])) ] =
      some [ .mk (.src 0) (.bind 4 (.ctor testTrueInfo []) (.ret (.var 4)))
           , .mk (.src 1) (.bind 5 (.proj 1 (.src 1) 0) (.tcall 2 [.var 5])) ] := by
    unfold eraseAlts?
    rw [hArm0]
    unfold eraseAlts?
    rw [hArm1]
    unfold eraseAlts?
    rfl
  have hOpt : eraseOpt? P testPlan minFuel allowAnyExternal [3, 0] [0] [] none = some none := by
    unfold eraseOpt?; rfl
  rw [hAlts, hOpt]

private def testProgErased : Program :=
  let f0' : Fun := {
    key := .const 10 []
    params := [(0, .tobj)]
    body := .tcall 1 [.var 0]
    vars := 1
  }
  let f1' : Fun := {
    key := .const 11 []
    params := [(1, .tobj)]
    body := .tcall 2 [.var 1]
    vars := 2
  }
  let f2' : Fun := {
    key := .const 12 []
    params := [(1, .tobj)]
    body :=
      .case 1
        [ .mk (.src 0) (.bind 4 (.ctor testTrueInfo []) (.ret (.var 4)))
        , .mk (.src 1)
            (.bind 5 (.proj 1 (.src 1) 0)
              (.tcall 2 [.var 5])) ]
        none
    vars := 6
  }
  { testProg with funs := ((Src.NatMap.leaf.insert 0 f0').insert 1 f1').insert 2 f2' }

private theorem testProg_erase_eq {minFuel : Nat} {allowAnyExternal : Bool}
    (hFuel : (decide (minFuel ≤ 1000) || allowAnyExternal) = true) :
    eraseProgram? testProg testPlan minFuel allowAnyExternal = some testProgErased := by
  have hBody0 : eraseCode? testProg testPlan minFuel allowAnyExternal [] [] []
      (.tcall 1 [.lit (.nat 1000), .var 0]) = some (.tcall 1 [.var 0]) := by
    unfold eraseCode?
    change (if ((decide (minFuel ≤ 1000) || allowAnyExternal) && true) = true then
      some (Code.tcall 1 [.var 0]) else none) = _
    rw [hFuel]; rfl
  have hBody1 : eraseCode? testProg testPlan minFuel allowAnyExternal [0] [] []
      (.tcall 2 [.var 0, .var 1]) = some (.tcall 2 [.var 1]) := by
    unfold eraseCode?; rfl
  have hBody2 := testF2_body_erase (P := testProg) (minFuel := minFuel)
    (allowAnyExternal := allowAnyExternal) rfl
    (.bind 2 (.ctor testFalseInfo []) (.ret (.var 2)))
  unfold eraseProgram?
  change (eraseFunsAux testProg testPlan minFuel allowAnyExternal [0, 1, 2] .leaf).map _ = _
  have hEf0 : eraseFun? testProg testPlan minFuel allowAnyExternal 0
      ({ key := .const 10 [], params := [(0, .tobj)],
         body := .tcall 1 [.lit (.nat 1000), .var 0], vars := 1 } : Fun) =
      some ({ key := .const 10 [], params := [(0, .tobj)],
              body := .tcall 1 [.var 0], vars := 1 } : Fun) := by
    unfold eraseFun?
    change (eraseCode? testProg testPlan minFuel allowAnyExternal [] [] []
      (.tcall 1 [.lit (.nat 1000), .var 0])).map _ = _
    rw [hBody0]; rfl
  have hEf1 : eraseFun? testProg testPlan minFuel allowAnyExternal 1
      ({ key := .const 11 [], params := [(0, .tobj), (1, .tobj)],
         body := .tcall 2 [.var 0, .var 1], vars := 2 } : Fun) =
      some ({ key := .const 11 [], params := [(1, .tobj)],
              body := .tcall 2 [.var 1], vars := 2 } : Fun) := by
    unfold eraseFun?
    change (eraseCode? testProg testPlan minFuel allowAnyExternal [0] [] []
      (.tcall 2 [.var 0, .var 1])).map _ = _
    rw [hBody1]; rfl
  have hEf2 : eraseFun? testProg testPlan minFuel allowAnyExternal 2
      ({ key := .const 12 [], params := [(0, .tobj), (1, .tobj)],
         body := .case 0
           [ .mk (.src 0) (.bind 2 (.ctor testFalseInfo []) (.ret (.var 2)))
           , .mk (.src 1)
               (.bind 3 (.proj 0 (.src 1) 0)
                 (.case 1
                   [ .mk (.src 0) (.bind 4 (.ctor testTrueInfo []) (.ret (.var 4)))
                   , .mk (.src 1)
                       (.bind 5 (.proj 1 (.src 1) 0)
                         (.tcall 2 [.var 3, .var 5])) ]
                   none)) ]
           none, vars := 6 } : Fun) =
      some ({ key := .const 12 [], params := [(1, .tobj)],
              body := .case 1
                [ .mk (.src 0) (.bind 4 (.ctor testTrueInfo []) (.ret (.var 4)))
                , .mk (.src 1) (.bind 5 (.proj 1 (.src 1) 0) (.tcall 2 [.var 5])) ]
                none, vars := 6 } : Fun) := by
    unfold eraseFun?
    change (eraseCode? testProg testPlan minFuel allowAnyExternal [0] [0] [] _).map _ = _
    rw [hBody2]; rfl
  have hP0 : testProg.fun? 0 = some ({
      key := .const 10 [], params := [(0, .tobj)],
      body := .tcall 1 [.lit (.nat 1000), .var 0], vars := 1 } : Fun) := rfl
  have hP1 : testProg.fun? 1 = some ({
      key := .const 11 [], params := [(0, .tobj), (1, .tobj)],
      body := .tcall 2 [.var 0, .var 1], vars := 2 } : Fun) := rfl
  have hP2 : testProg.fun? 2 = some ({
      key := .const 12 [], params := [(0, .tobj), (1, .tobj)],
      body := .case 0
        [ .mk (.src 0) (.bind 2 (.ctor testFalseInfo []) (.ret (.var 2)))
        , .mk (.src 1)
            (.bind 3 (.proj 0 (.src 1) 0)
              (.case 1
                [ .mk (.src 0) (.bind 4 (.ctor testTrueInfo []) (.ret (.var 4)))
                , .mk (.src 1)
                    (.bind 5 (.proj 1 (.src 1) 0)
                      (.tcall 2 [.var 3, .var 5])) ]
                none)) ]
        none, vars := 6 } : Fun) := rfl
  simp only [eraseFunsAux, hP0, hEf0, hP1, hEf1, hP2, hEf2, Option.map_some]
  rfl

private theorem testTrapProg_allZeroArmsTrap :
    allZeroArmsTrap testTrapProg testPlan = true := by
  unfold allZeroArmsTrap
  change (codeZeroArmsTrap testTrapProg [0] [0]
    (.case 0
      [ .mk (.src 0) .trap
      , .mk (.src 1)
          (.bind 3 (.proj 0 (.src 1) 0)
            (.case 1
              [ .mk (.src 0) (.bind 4 (.ctor testTrueInfo []) (.ret (.var 4)))
              , .mk (.src 1) (.bind 5 (.proj 1 (.src 1) 0) (.tcall 2 [.var 3, .var 5])) ]
              none)) ]
      none) && true) = true
  unfold codeZeroArmsTrap
  change ((true && codeZeroArmsTrap testTrapProg [0] [0]
    (.bind 3 (.proj 0 (.src 1) 0)
      (.case 1
        [ .mk (.src 0) (.bind 4 (.ctor testTrueInfo []) (.ret (.var 4)))
        , .mk (.src 1) (.bind 5 (.proj 1 (.src 1) 0) (.tcall 2 [.var 3, .var 5])) ]
        none))) && true) = true
  unfold codeZeroArmsTrap
  change ((true && codeZeroArmsTrap testTrapProg [3, 0] [0]
    (.case 1
      [ .mk (.src 0) (.bind 4 (.ctor testTrueInfo []) (.ret (.var 4)))
      , .mk (.src 1) (.bind 5 (.proj 1 (.src 1) 0) (.tcall 2 [.var 3, .var 5])) ]
      none)) && true) = true
  unfold codeZeroArmsTrap
  change ((true && (altsZeroArmsTrap testTrapProg [3, 0] [0]
      [ .mk (.src 0) (.bind 4 (.ctor testTrueInfo []) (.ret (.var 4)))
      , .mk (.src 1) (.bind 5 (.proj 1 (.src 1) 0) (.tcall 2 [.var 3, .var 5])) ] &&
    optZeroArmsTrap testTrapProg [3, 0] [0] none)) && true) = true
  have hArm0 : codeZeroArmsTrap testTrapProg [3, 0] [0]
      (.bind 4 (.ctor testTrueInfo []) (.ret (.var 4))) = true := by
    unfold codeZeroArmsTrap
    change codeZeroArmsTrap testTrapProg [3, 0] [0] (.ret (.var 4)) = true
    unfold codeZeroArmsTrap; rfl
  have hArm1 : codeZeroArmsTrap testTrapProg [3, 0] [0]
      (.bind 5 (.proj 1 (.src 1) 0) (.tcall 2 [.var 3, .var 5])) = true := by
    unfold codeZeroArmsTrap
    change codeZeroArmsTrap testTrapProg [3, 0] [0] (.tcall 2 [.var 3, .var 5]) = true
    unfold codeZeroArmsTrap; rfl
  have hAlts : altsZeroArmsTrap testTrapProg [3, 0] [0]
      [ .mk (.src 0) (.bind 4 (.ctor testTrueInfo []) (.ret (.var 4)))
      , .mk (.src 1) (.bind 5 (.proj 1 (.src 1) 0) (.tcall 2 [.var 3, .var 5])) ] = true := by
    unfold altsZeroArmsTrap; rw [hArm0]
    unfold altsZeroArmsTrap; rw [hArm1]
    unfold altsZeroArmsTrap; rfl
  have hOpt : optZeroArmsTrap testTrapProg [3, 0] [0] none = true := by
    unfold optZeroArmsTrap; rfl
  rw [hAlts, hOpt]; rfl

private theorem testTrapProg_erase_256 :
    eraseProgramTrapOnly? testTrapProg testPlan 256 = some testProgErased := by
  unfold eraseProgramTrapOnly?
  rw [testTrapProg_allZeroArmsTrap]
  simp only [↓reduceIte]
  have hBody0 : eraseCode? testTrapProg testPlan 256 false [] [] []
      (.tcall 1 [.lit (.nat 1000), .var 0]) = some (.tcall 1 [.var 0]) := by
    unfold eraseCode?; rfl
  have hBody1 : eraseCode? testTrapProg testPlan 256 false [0] [] []
      (.tcall 2 [.var 0, .var 1]) = some (.tcall 2 [.var 1]) := by
    unfold eraseCode?; rfl
  have hBody2 := testF2_body_erase (P := testTrapProg) (minFuel := 256)
    (allowAnyExternal := false) rfl .trap
  unfold eraseProgram?
  change (eraseFunsAux testTrapProg testPlan 256 false [0, 1, 2] .leaf).map _ = _
  have hEf0 : eraseFun? testTrapProg testPlan 256 false 0
      ({ key := .const 10 [], params := [(0, .tobj)],
         body := .tcall 1 [.lit (.nat 1000), .var 0], vars := 1 } : Fun) =
      some ({ key := .const 10 [], params := [(0, .tobj)],
              body := .tcall 1 [.var 0], vars := 1 } : Fun) := by
    unfold eraseFun?
    change (eraseCode? testTrapProg testPlan 256 false [] [] []
      (.tcall 1 [.lit (.nat 1000), .var 0])).map _ = _
    rw [hBody0]; rfl
  have hEf1 : eraseFun? testTrapProg testPlan 256 false 1
      ({ key := .const 11 [], params := [(0, .tobj), (1, .tobj)],
         body := .tcall 2 [.var 0, .var 1], vars := 2 } : Fun) =
      some ({ key := .const 11 [], params := [(1, .tobj)],
              body := .tcall 2 [.var 1], vars := 2 } : Fun) := by
    unfold eraseFun?
    change (eraseCode? testTrapProg testPlan 256 false [0] [] []
      (.tcall 2 [.var 0, .var 1])).map _ = _
    rw [hBody1]; rfl
  have hEf2 : eraseFun? testTrapProg testPlan 256 false 2
      ({ key := .const 12 [], params := [(0, .tobj), (1, .tobj)],
         body := .case 0
           [ .mk (.src 0) .trap
           , .mk (.src 1)
               (.bind 3 (.proj 0 (.src 1) 0)
                 (.case 1
                   [ .mk (.src 0) (.bind 4 (.ctor testTrueInfo []) (.ret (.var 4)))
                   , .mk (.src 1)
                       (.bind 5 (.proj 1 (.src 1) 0)
                         (.tcall 2 [.var 3, .var 5])) ]
                   none)) ]
           none, vars := 6 } : Fun) =
      some ({ key := .const 12 [], params := [(1, .tobj)],
              body := .case 1
                [ .mk (.src 0) (.bind 4 (.ctor testTrueInfo []) (.ret (.var 4)))
                , .mk (.src 1) (.bind 5 (.proj 1 (.src 1) 0) (.tcall 2 [.var 5])) ]
                none, vars := 6 } : Fun) := by
    unfold eraseFun?
    change (eraseCode? testTrapProg testPlan 256 false [0] [0] [] _).map _ = _
    rw [hBody2]; rfl
  have hP0 : testTrapProg.fun? 0 = some ({
      key := .const 10 [], params := [(0, .tobj)],
      body := .tcall 1 [.lit (.nat 1000), .var 0], vars := 1 } : Fun) := rfl
  have hP1 : testTrapProg.fun? 1 = some ({
      key := .const 11 [], params := [(0, .tobj), (1, .tobj)],
      body := .tcall 2 [.var 0, .var 1], vars := 2 } : Fun) := rfl
  have hP2 : testTrapProg.fun? 2 = some ({
      key := .const 12 [], params := [(0, .tobj), (1, .tobj)],
      body := .case 0
        [ .mk (.src 0) .trap
        , .mk (.src 1)
            (.bind 3 (.proj 0 (.src 1) 0)
              (.case 1
                [ .mk (.src 0) (.bind 4 (.ctor testTrueInfo []) (.ret (.var 4)))
                , .mk (.src 1)
                    (.bind 5 (.proj 1 (.src 1) 0)
                      (.tcall 2 [.var 3, .var 5])) ]
                none)) ]
        none, vars := 6 } : Fun) := rfl
  simp only [eraseFunsAux, hP0, hEf0, hP1, hEf1, hP2, hEf2, Option.map_some]
  rfl

private theorem evalCall_testF2_aux {P : Program} (zeroArm : Code)
    (hKnown : P.known = testKnown)
    (hP2 : P.fun? 2 = some {
      key := .const 12 [], params := [(0, .tobj), (1, .tobj)],
      body := .case 0
        [ .mk (.src 0) zeroArm
        , .mk (.src 1)
            (.bind 3 (.proj 0 (.src 1) 0)
              (.case 1
                [ .mk (.src 0) (.bind 4 (.ctor testTrueInfo []) (.ret (.var 4)))
                , .mk (.src 1)
                    (.bind 5 (.proj 1 (.src 1) 0)
                      (.tcall 2 [.var 3, .var 5])) ]
                none)) ]
        none, vars := 6 }) :
    ∀ (n k F : Nat), n ≤ k → n ≤ F →
      evalCall P (k + 1) 2 [.lit (.nat (F + 1)), .lit (.nat n)] = .ok (.ctor testTrueInfo [])
  | 0, k, F, _, _ => by
    rw [evalCall_of P (k + 1) hP2]
    simp only [callFun, List.length_cons, List.length_nil, ↓reduceIte, later,
      List.map_cons, List.map_nil, bindAll]
    rw [eval_case, Src.NatMap.get?_insert_ne _ _ (by decide), Src.NatMap.get?_insert_self]
    simp only [Result.ofOption, Result.bind_ok, Val.asCtor, hKnown, testKnown, Option.map_some]
    rw [evalAlts_cons]
    simp only [show Key.CtorKey.src 0 ≠ Key.CtorKey.src 1 by decide, ↓reduceIte]
    rw [evalAlts_cons]
    simp only [↓reduceIte]
    rw [eval_bind_proj, evalRhs_proj,
      Src.NatMap.get?_insert_ne _ _ (by decide), Src.NatMap.get?_insert_self]
    simp only [Result.ofOption, Result.bind_ok, projVal, Val.asCtor,
      hKnown, testKnown, Option.map_some, ↓reduceIte, List.getElem?_cons_zero]
    rw [eval_case, Src.NatMap.get?_insert_ne _ _ (by decide), Src.NatMap.get?_insert_self]
    simp only [Result.ofOption, Result.bind_ok, Val.asCtor, hKnown, testKnown, Option.map_some]
    rw [evalAlts_cons]
    simp only [↓reduceIte]
    rw [eval_bind_ctor]
    simp only [evalRhs_ctor, evalArgs, Result.ofOption, Result.bind_ok, testTrueInfo, CtorInfo.arity,
      List.length_nil, ↓reduceIte]
    rw [eval_ret]
    simp only [Arg.eval, Src.NatMap.get?_insert_self, Result.ofOption]
  | n + 1, k, F, hk, hF => by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rw [evalCall_of P (k' + 1 + 1) hP2]
    simp only [callFun, List.length_cons, List.length_nil, ↓reduceIte, later,
      List.map_cons, List.map_nil, bindAll]
    rw [eval_case, Src.NatMap.get?_insert_ne _ _ (by decide), Src.NatMap.get?_insert_self]
    simp only [Result.ofOption, Result.bind_ok, Val.asCtor, hKnown, testKnown, Option.map_some]
    rw [evalAlts_cons]
    simp only [show Key.CtorKey.src 0 ≠ Key.CtorKey.src 1 by decide, ↓reduceIte]
    rw [evalAlts_cons]
    simp only [↓reduceIte]
    rw [eval_bind_proj, evalRhs_proj,
      Src.NatMap.get?_insert_ne _ _ (by decide), Src.NatMap.get?_insert_self]
    simp only [Result.ofOption, Result.bind_ok, projVal, Val.asCtor,
      hKnown, testKnown, Option.map_some, ↓reduceIte, List.getElem?_cons_zero]
    rw [eval_case, Src.NatMap.get?_insert_ne _ _ (by decide), Src.NatMap.get?_insert_self]
    simp only [Result.ofOption, Result.bind_ok, Val.asCtor, hKnown, testKnown, Option.map_some]
    rw [evalAlts_cons]
    simp only [show Key.CtorKey.src 0 ≠ Key.CtorKey.src 1 by decide, ↓reduceIte]
    rw [evalAlts_cons]
    simp only [↓reduceIte]
    rw [eval_bind_proj, evalRhs_proj,
      Src.NatMap.get?_insert_ne _ _ (by decide), Src.NatMap.get?_insert_self]
    simp only [Result.ofOption, Result.bind_ok, projVal, Val.asCtor,
      hKnown, testKnown, Option.map_some, ↓reduceIte, List.getElem?_cons_zero]
    rw [eval_tcall]
    simp only [evalArgs, Arg.eval]
    rw [Src.NatMap.get?_insert_ne _ _ (by decide), Src.NatMap.get?_insert_self,
      Src.NatMap.get?_insert_self]
    simp only [Result.ofOption, Result.bind_ok]
    exact evalCall_testF2_aux zeroArm hKnown hP2 n k' F' (by omega) (by omega)

private theorem evalCall_testF0_aux {P : Program} (zeroArm : Code)
    (hKnown : P.known = testKnown)
    (hP0 : P.fun? 0 = some {
      key := .const 10 [], params := [(0, .tobj)],
      body := .tcall 1 [.lit (.nat 1000), .var 0], vars := 1 })
    (hP1 : P.fun? 1 = some {
      key := .const 11 [], params := [(0, .tobj), (1, .tobj)],
      body := .tcall 2 [.var 0, .var 1], vars := 2 })
    (hP2 : P.fun? 2 = some {
      key := .const 12 [], params := [(0, .tobj), (1, .tobj)],
      body := .case 0
        [ .mk (.src 0) zeroArm
        , .mk (.src 1)
            (.bind 3 (.proj 0 (.src 1) 0)
              (.case 1
                [ .mk (.src 0) (.bind 4 (.ctor testTrueInfo []) (.ret (.var 4)))
                , .mk (.src 1)
                    (.bind 5 (.proj 1 (.src 1) 0)
                      (.tcall 2 [.var 3, .var 5])) ]
                none)) ]
        none, vars := 6 })
    {k n : Nat} (hk : n + 3 ≤ k) (hn : n ≤ 999) :
    evalCall P k 0 [.lit (.nat n)] = .ok (.ctor testTrueInfo []) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
  rw [evalCall_of P (k' + 3) hP0]
  simp only [callFun, List.length_cons, List.length_nil, ↓reduceIte, later,
    List.map_cons, List.map_nil, bindAll]
  rw [eval_tcall]
  simp only [evalArgs, Arg.eval, Src.NatMap.get?_insert_self, Result.ofOption, Result.bind_ok]
  rw [evalCall_of P (k' + 2) hP1]
  simp only [callFun, List.length_cons, List.length_nil, ↓reduceIte, later,
    List.map_cons, List.map_nil, bindAll]
  rw [eval_tcall]
  simp only [evalArgs, Arg.eval]
  rw [Src.NatMap.get?_insert_ne _ _ (by decide), Src.NatMap.get?_insert_self,
    Src.NatMap.get?_insert_self]
  simp only [Result.ofOption, Result.bind_ok]
  exact evalCall_testF2_aux zeroArm hKnown hP2 n k' 999 (by omega) hn

/-- Concrete non-vacuity test for `evalCall_fuelErase_exact_fwd` on `testProg`/`testPlan`
at clock `k = 50 ≤ 256` and concrete input `x = 5`. -/
private theorem testProg_fwd_nonvacuity :
    ∃ P', eraseProgram? testProg testPlan 256 false = some P' ∧
      evalCall P' 50 0 [.lit (.nat 5)] = .ok (.ctor testTrueInfo []) := by
  have hEr := testProg_erase_eq (minFuel := 256) (allowAnyExternal := false) (by decide)
  have hRun : evalCall testProg 50 0 [.lit (.nat 5)] = .ok (.ctor testTrueInfo []) :=
    evalCall_testF0_aux _ rfl rfl rfl rfl (by omega) (by omega)
  have hPlan : testPlan.get? 0 = none := rfl
  exact ⟨testProgErased, hEr, evalCall_fuelErase_exact_fwd hEr testProg_dom (by omega) hPlan hRun⟩

/-- Concrete non-vacuity test for `evalCall_fuelErase_fwd_unbounded` on `testTrapProg`/`testPlan`
at clock `k = 500 > 256` (strictly exceeding `minFuel`) and concrete input `x = 5`. -/
private theorem testTrapProg_fwd_unbounded_nonvacuity :
    ∃ P', eraseProgramTrapOnly? testTrapProg testPlan 256 = some P' ∧
      evalCall P' 500 0 [.lit (.nat 5)] = .ok (.ctor testTrueInfo []) := by
  have hEr := testTrapProg_erase_256
  have hRun : evalCall testTrapProg 500 0 [.lit (.nat 5)] = .ok (.ctor testTrueInfo []) :=
    evalCall_testF0_aux _ rfl rfl rfl rfl (by omega) (by omega)
  have hPlan : testPlan.get? 0 = none := rfl
  exact ⟨testProgErased, hEr, evalCall_fuelErase_fwd_unbounded hEr testTrapProg_dom hPlan hRun⟩

/-- Concrete non-vacuity test for `evalCall_fuelErase_rebound` on `testProg`/`testPlan`
with `allowAnyExternal = true` at `minFuel = 2000` (where strict `allowAnyExternal = false`
rejects because `f0` passes fuel `1000 < 2000`). -/
private theorem testProg_rebound_nonvacuity :
    ∃ P', eraseProgram? testProg testPlan 2000 true = some P' ∧
      ∀ F : Nat, 20 ≤ F →
        evalCall (rebindExternalFuel testProg testPlan F) 20 0 [.lit (.nat 5)] =
          .ok (.ctor testTrueInfo []) := by
  have hEr256 := testProg_erase_eq (minFuel := 256) (allowAnyExternal := false) (by decide)
  have hEr2000 := testProg_erase_eq (minFuel := 2000) (allowAnyExternal := true) (by decide)
  have hRunOrig : evalCall testProg 20 0 [.lit (.nat 5)] = .ok (.ctor testTrueInfo []) :=
    evalCall_testF0_aux _ rfl rfl rfl rfl (by omega) (by omega)
  have hPlan : testPlan.get? 0 = none := rfl
  have hRunP' : evalCall testProgErased 20 0 [.lit (.nat 5)] = .ok (.ctor testTrueInfo []) :=
    evalCall_fuelErase_exact_fwd hEr256 testProg_dom (by omega) hPlan hRunOrig
  exact ⟨testProgErased, hEr2000, evalCall_fuelErase_rebound hEr2000 hPlan hRunP'⟩

end SelfTests

/-- info: 'IxCC.AiurBackend.FuelErase.eraseProgram?_mono_minFuel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eraseProgram?_mono_minFuel

/-- info: 'IxCC.AiurBackend.FuelErase.evalCall_fuelErase_exact_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_fuelErase_exact_fwd

/-- info: 'IxCC.AiurBackend.FuelErase.evalCall_fuelErase_erased_fwd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_fuelErase_erased_fwd

/-- info: 'IxCC.AiurBackend.FuelErase.evalCall_fuelErase_fwd_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_fuelErase_fwd_unbounded

/-- info: 'IxCC.AiurBackend.FuelErase.evalCall_fuelErase_erased_fwd_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_fuelErase_erased_fwd_unbounded

/-- info: 'IxCC.AiurBackend.FuelErase.evalCall_fuelErase_rebound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_fuelErase_rebound

/-- info: 'IxCC.AiurBackend.FuelErase.evalCall_fuelErase_erased_rebound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalCall_fuelErase_erased_rebound

end IxCC.AiurBackend.FuelErase
