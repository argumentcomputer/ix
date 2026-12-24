import IxCCCorrect.Ep1Bridge.RestrictLit
import IxCCCorrect.ReadClosure

/-!
# The binary's reading inside the theorem environment's (`IxCCCorrect.Ep1Bridge.SubReading`)

Gap G5 of the EP1 bridge (`docs/ep1-bridge.md`). The binary's claim commits a small environment
`E_bin`, read as `r`; the theorems about its target live in a larger environment `E_thm`, read
as `rT`. `SubReading r rT` is a decided fact about the two readings (`subReadingB`,
`subReading_of_B`): `r`'s names are distinct, `rT` holds every constant of `r` under its name and
every projection table of a structure of `r` alike, every term `r` stores resolves in `r`
(`Closure.Resolves`), and `r` holds `Nat.zero`, `Nat.succ`, `False`, `Eq` and the two `Bool`
constructors.

With it every model of `rT.kenv` restricts to a model of `r.kenv` with the same constant values
(`restrictLit`, at the key set `HeldIn r.kenv`), and a denotation in the restricted model of a
term that mentions only `r`'s keys is one in the larger model (`transfers_of_subReading`). IxCK's
own `Model.restrict` does not apply: it asks the projection tables to agree at every structure,
and `E_thm` stores tables for structures `E_bin` does not hold.
-/

set_option autoImplicit false

namespace IxCC.Correct.Ep1Bridge

open Ix.Kernel Ix.Kernel.SetTheory
open IxCC.Grounding (KEnv KKey KExpr)
open IxCC.Correct.Lit (RefsInL NatKeys)
open IxCC.Correct.Closure (HeldIn Resolves)

universe w

/-- The keys the restriction needs `r` to hold besides its own references. -/
def baseKeys : List KKey :=
  [natZeroName, natSuccName, falseName, eqName, boolTrueName, boolFalseName]

/-- **`r` is a sub-reading of `rT`**, comparing stored definitions modulo `ReducibilityHint`
(`stripHint`, which `Denotes` and `Model` never inspect, so anonymous `def`/`abbrev` hint
collisions on identical values do not break sub-reading). -/
def SubReading (r rT : EnvReading) : Prop :=
  (r.kenv.consts.map (·.name)).Nodup ∧
  (∀ c ∈ r.kenv.consts, (rT.kenv.find? c.name).map stripHint = some (stripHint c)) ∧
  (∀ c ∈ r.kenv.consts,
    rT.kenv.find? (projTableName c.name) = r.kenv.find? (projTableName c.name)) ∧
  Resolves r.kenv ∧
  (∀ n ∈ baseKeys, (r.kenv.find? n).isSome = true)

/-- **`SubReading`, decided.** -/
def subReadingB (r rT : EnvReading) : Bool :=
  decide ((r.kenv.consts.map (·.name)).Nodup) &&
  r.kenv.consts.all (fun c => (rT.kenv.find? c.name).map stripHint == some (stripHint c)) &&
  r.kenv.consts.all (fun c =>
    rT.kenv.find? (projTableName c.name) == r.kenv.find? (projTableName c.name)) &&
  r.kenv.consts.all (Closure.constResolvesB r.kenv) &&
  baseKeys.all (fun n => (r.kenv.find? n).isSome)

theorem subReading_of_B {r rT : EnvReading} (h : subReadingB r rT = true) : SubReading r rT := by
  simp only [subReadingB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hnd, hfind⟩, hproj⟩, hres⟩, hbase⟩ := h
  exact ⟨hnd, hfind, hproj, fun c hc => Closure.constResolves_of_B (hres c hc), hbase⟩

/-- With distinct names, a constant is what its name finds. -/
theorem find?_self_of_nodup :
    ∀ {l : List (ConstantInfo .anon)} {c : ConstantInfo .anon},
      (l.map (·.name)).Nodup → c ∈ l → l.find? (·.name == c.name) = some c
  | [], _, _, h => nomatch h
  | d :: l, c, hnd, hc => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hc with rfl | hc'
    · simp
    · have hne : d.name ≠ c.name := fun h => hnd.1 (h ▸ List.mem_map_of_mem hc')
      simp [hne, find?_self_of_nodup hnd.2 hc']

/-- **The two readings agree on `r`'s keys** (modulo `ReducibilityHint`). -/
theorem find?_agree {r rT : EnvReading} (h : SubReading r rT) {n : KKey}
    (hn : HeldIn r.kenv n) :
    (r.kenv.find? n).map stripHint = (rT.kenv.find? n).map stripHint := by
  obtain ⟨c, hc, rfl⟩ := hn
  rw [h.2.1 c hc]
  unfold Env.find?
  rw [find?_self_of_nodup h.1 hc, Option.map_some]

/-- **… and on the projection tables of `r`'s structures.** -/
theorem findProj?_agree {r rT : EnvReading} (h : SubReading r rT) {T : KKey}
    (hT : HeldIn r.kenv T) (i : Nat) : r.kenv.findProj? T i = rT.kenv.findProj? T i := by
  obtain ⟨c, hc, rfl⟩ := hT
  unfold Env.findProj?
  rw [h.2.2.1 c hc]

theorem natKeys_of_subReading {r rT : EnvReading} (h : SubReading r rT) :
    NatKeys (HeldIn r.kenv) :=
  ⟨Closure.heldIn_of_find (h.2.2.2.2 _ (by simp [baseKeys])),
    Closure.heldIn_of_find (h.2.2.2.2 _ (by simp [baseKeys]))⟩

variable {V : Type w} [SetTheory V]

/-- **Every model of the theorem environment restricts to the binary's**, with the same constant
values, and a denotation there of a term mentioning only the binary's keys is one in the larger
model. -/
theorem transfers_of_subReading {r rT : EnvReading} (h : SubReading r rT)
    (N : Model V rT.kenv) :
    ∃ M : Model V r.kenv, M.cval = N.cval ∧
      ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V) (e : KExpr) (X : V),
        RefsInL (HeldIn r.kenv) e → Denotes M.cval r.kenv φ ρ e X →
          Denotes N.cval rT.kenv φ ρ e X := by
  have hfind : ∀ n, HeldIn r.kenv n →
      (r.kenv.find? n).map stripHint = (rT.kenv.find? n).map stripHint :=
    fun _ hn => find?_agree h hn
  have hproj : ∀ T i, HeldIn r.kenv T → r.kenv.findProj? T i = rT.kenv.findProj? T i :=
    fun _ i hT => findProj?_agree h hT i
  have hnat := natKeys_of_subReading h
  have hheld : ∀ n ∈ baseKeys, HeldIn r.kenv n := fun n hn => Closure.heldIn_of_find (h.2.2.2.2 n hn)
  obtain ⟨htype, hvalue, hrhs, hctor, hbody⟩ := Closure.closedTerms_of_resolves h.2.2.2.1
  have hsub : ∀ c ∈ r.kenv.consts, ∃ c' ∈ rT.kenv.consts, stripHint c' = stripHint c := by
    intro c hc
    have hf := h.2.1 c hc
    cases h' : rT.kenv.find? c.name with
    | none => simp [h'] at hf
    | some c' =>
      rw [h', Option.map_some] at hf
      exact ⟨c', List.mem_of_find?_eq_some h', Option.some.inj hf⟩
  refine ⟨restrictLit N hfind hproj hnat hsub (fun c hc => ⟨c, hc, rfl⟩) htype hvalue hrhs
    (hheld _ (by simp [baseKeys])) (hheld _ (by simp [baseKeys]))
    ⟨hheld _ (by simp [baseKeys]), hheld _ (by simp [baseKeys])⟩ hctor hbody, rfl, ?_⟩
  intro φ ρ e X he hX
  exact denotes_monoL (fun n hn => (hfind n hn).symm) (fun T i hT => (hproj T i hT).symm) hnat
    hX he

end IxCC.Correct.Ep1Bridge
