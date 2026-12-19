import IxCC.X86.Exe.Plain.Proof.Decimal

/-! # Specification of the executable shell on `Nat`s of any size

What every finite trace of the shell of a program lowered with counted `Nat` cells is
(`PlainShowsBig`), under the same platform specifications as `PlainShows`
(`Process.Loaded`, `Process.Syscall`, `Process.Step`). It differs from `PlainShows` in three
places:

1. every decimal numeral is an argument (`parseArgsListBig`): no argument is too large;
2. the object's call is `LinkedAt.callBig`: `cx_init`, the arguments placed in the region
   (`X86.placeArgs`), the root on the placed words, the result read back with `Nat`s of any size;
3. a value is printed whatever its size (`PlainCallMatchesBig`); for a value of at least `2^63`
   the shell may instead report heap exhaustion, which it does when the region leaves fewer than
   `20·sz + 64` bytes on both sides of the result's cell of `sz` limbs (the digits are written
   there). The statement does not name that condition: it only allows the report for values that
   are not word-sized. -/

set_option autoImplicit false

namespace IxCC.X86.Exe.Plain

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.Sem (Result Obs)

/-! ## Arguments -/

/-- Outcome of reading one argument as a decimal natural number of any size. -/
inductive ParseBig where
  | ok (n : Nat)
  | bad
  deriving DecidableEq, Repr

/-- One argument's bytes as a non-empty decimal numeral. -/
def parseArgBytesBig : List Nat → ParseBig
  | [] => .bad
  | b :: rest =>
    match parseDigitsAux 0 (b :: rest) with
    | none => .bad
    | some n => .ok n

/-- Outcome of reading the arguments left to right (the first non-numeral stops it). -/
inductive ParseArgsBig where
  | ok (ns : List Nat)
  | bad
  deriving DecidableEq, Repr

/-- The arguments' byte lists, left to right. -/
def parseArgsListBig : List (List Nat) → ParseArgsBig
  | [] => .ok []
  | a :: rest =>
    match parseArgBytesBig a with
    | .ok n =>
      match parseArgsListBig rest with
      | .ok ns => .ok (n :: ns)
      | .bad => .bad
    | .bad => .bad

theorem parseArgsListBig_ok_length {args : List (List Nat)} {ns : List Nat}
    (h : parseArgsListBig args = .ok ns) : ns.length = args.length := by
  induction args generalizing ns with
  | nil => simp [parseArgsListBig] at h; subst h; rfl
  | cons a rest ih =>
    simp only [parseArgsListBig] at h
    cases ha : parseArgBytesBig a with
    | bad => simp [ha] at h
    | ok n =>
      simp only [ha] at h
      cases hr : parseArgsListBig rest with
      | bad => simp [hr] at h
      | ok ns' =>
        simp only [hr, ParseArgsBig.ok.injEq] at h
        subst h
        simp [ih hr]

private theorem natDecimalAux_ne_nil : ∀ (f n : Nat) (acc : List UInt8), natDecimalAux (f + 1) n acc ≠ []
  | 0, n, acc => by unfold natDecimalAux; dsimp only; split <;> simp [natDecimalAux]
  | f + 1, n, acc => by
    unfold natDecimalAux
    dsimp only
    split
    · simp
    · exact natDecimalAux_ne_nil f _ _

theorem natDecimal_ne_nil (n : Nat) : natDecimal n ≠ [] := natDecimalAux_ne_nil n n []

/-- The shell's numeral of `n` is read as `n`. -/
theorem parseArgBytesBig_natDecimal (n : Nat) :
    parseArgBytesBig ((natDecimal n).map UInt8.toNat) = .ok n := by
  have h := parseDigitsAux_natDecimal n
  cases hd : (natDecimal n).map UInt8.toNat with
  | nil => exact absurd (List.map_eq_nil_iff.mp hd) (natDecimal_ne_nil n)
  | cons b rest =>
    rw [hd] at h
    simp [parseArgBytesBig, h]

/-- An argument read as a natural agrees with the word-sized reading below `2^64`. -/
theorem parseArgBytesBig_of_parseArgBytes {a : List Nat} {n : Nat}
    (h : parseArgBytes a = .ok n) : parseArgBytesBig a = .ok n := by
  cases a with
  | nil => simp [parseArgBytes] at h
  | cons b rest =>
    simp only [parseArgBytes] at h
    cases hd : parseDigitsAux 0 (b :: rest) with
    | none => simp [hd] at h
    | some m =>
      simp only [hd] at h
      split at h
      · cases h; simp [parseArgBytesBig, hd]
      · cases h

/-! ## The object's call and the outcomes -/

/-- What `L.callBig r ns k` says about the shell's outcome for `result`: a value of any size;
otherwise as `PlainCallMatches`. -/
def PlainCallMatchesBig (result : ResultKind) (res : Result (Option Obs)) : PlainOutcome → Prop
  | .value v =>
    match result with
    | .nat => res = .ok (some (.nat v))
    | .enum n => res = .ok (some (.ctor v [])) ∧ v < n
  | out => PlainCallMatches result res out

/-- `objPlainCall` over `LinkedAt.callBig`. -/
def objPlainCallBig (linked : Driver → Driver.Site → LinkedAt) (textSize : Nat)
    (result : ResultKind) (ns : List Nat) (out : PlainOutcome) : Prop :=
  ∃ (D : Driver) (site : Driver.Site) (r : Linked.Root) (k : Nat),
    (linked D site).linked.roots[0]? = some r ∧
    D.Ok textSize ∧
    (D.withSite site).Ok textSize ∧
    PlainCallMatchesBig result ((linked D site).callBig r ns k) out

/-- **The observable traces of the shell on `Nat`s of any size**: `PlainShows` with every
numeral an argument, the object's call `callBig`, and the value arm printing a value of any
size or, for a value of at least `2^63` only, possibly reporting heap exhaustion instead. -/
def PlainShowsBig (linked : Driver → Driver.Site → LinkedAt) (textSize arity : Nat)
    (result : ResultKind) (D : Nat) (args : List (List Nat)) (σ : List Sys) : Prop :=
  PlainRefused arity D σ ∨
  σ <+: started D ∨
  ∃ ρ, σ = started D ++ ρ ∧
    ((args.length ≠ arity ∨ args = []) ∧ ReportsMsg arity .count ρ ∨
     args.length = arity ∧
      match parseArgsListBig args with
      | .bad => ReportsMsg arity .numeral ρ
      | .ok ns =>
        (∃ v, objPlainCallBig linked textSize result ns (.value v) ∧
          (PrintsResult result v ρ ∨ 2 ^ 63 ≤ v ∧ ReportsMsg arity .heap ρ)) ∨
        (objPlainCallBig linked textSize result ns .notValue ∧ ReportsMsg arity .notValue ρ) ∨
        (∃ m, objPlainCallBig linked textSize result ns (.fail m) ∧ ReportsMsg arity m ρ) ∨
        (objPlainCallBig linked textSize result ns .timeout ∧ ρ = []) ∨
        objPlainCallBig linked textSize result ns .stuck)

end IxCC.X86.Exe.Plain
