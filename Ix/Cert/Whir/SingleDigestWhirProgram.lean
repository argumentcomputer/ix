import Ix.Cert.Whir.SingleDigestChallenger
import CryptixProofs.CertiWHIR.Exec.WhirRefines

/-! # Online jobs for the WHIR verifier

Each program defines a decision tree before fixing an oracle. Its bound
covers every sequence of answers, including inconsistent repeated reads.
The equality is for every table. These constructions inspect a response
only after the corresponding query has been issued.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest.Footprint.WHIR

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.Oracle (OracleComp)
open Cryptix.CertiWHIR Cryptix.CertiWHIR.Exec.Refines

variable {α β : Type} {H : Oracle} {m n : Nat}

/-- A finite support for a single run. The same log fixes the output
for every table agreeing on its entries. -/
def Recorded (H : Oracle) (bound : Nat) (f : Oracle → α) : Prop :=
  ∃ log, Covers H f log ∧ log.length ≤ bound

namespace Recorded

theorem const (H : Oracle) (n : Nat) (v : α) : Recorded H n (fun _ => v) :=
  ⟨[], ⟨fun _ mem => (by cases mem), fun _ _ => rfl⟩, Nat.zero_le _⟩

theorem fromJob {f : Oracle → α} (H : Oracle) (c : Job α)
    (run : ∀ G, c.run G = f G) (bound : c.QueryBound n) : Recorded H n f :=
  ⟨calls H c, covers H c run, length_le bound⟩

theorem mono {f : Oracle → α} (a : Recorded H n f) (le : n ≤ m) : Recorded H m f := by
  obtain ⟨log, cover, size⟩ := a
  exact ⟨log, cover, size.trans le⟩

theorem map {f : Oracle → α} (a : Recorded H n f) (g : α → β) :
    Recorded H n (fun G => g (f G)) := by
  obtain ⟨log, ⟨valid, replay⟩, size⟩ := a
  exact ⟨log, ⟨valid, fun G h => congrArg g (replay G h)⟩, size⟩

theorem step {f : Oracle → α} {g : Oracle → α → β} (a : Recorded H n f)
    (b : Recorded H m (fun G => g G (f H))) :
    Recorded H (n + m) (fun G => g G (f G)) := by
  obtain ⟨pre, ⟨vp, rp⟩, lp⟩ := a
  obtain ⟨post, ⟨vq, rq⟩, lq⟩ := b
  refine ⟨pre ++ post, ⟨?_, ?_⟩, by rw [List.length_append]; exact Nat.add_le_add lp lq⟩
  · intro e mem
    exact (List.mem_append.mp mem).elim (vp e) (vq e)
  · intro G agree
    have first : Agrees G pre := fun e mem => agree e (List.mem_append.mpr (.inl mem))
    have last : Agrees G post := fun e mem => agree e (List.mem_append.mpr (.inr mem))
    dsimp only
    rw [rp G first]
    exact rq G last

theorem bind {f : Oracle → Option α} {g : Oracle → α → Option β} (a : Recorded H n f)
    (b : ∀ v, f H = some v → Recorded H m (fun G => g G v)) :
    Recorded H (n + m) (fun G => f G >>= g G) := by
  apply step (g := fun G v => v >>= g G) a
  cases h : f H with
  | none => exact const _ _ _
  | some v => exact b v h

theorem read {f : Option α} {g : Oracle → α → Option β}
    (b : ∀ v, Recorded H m (fun G => g G v)) :
    Recorded H m (fun G => f >>= g G) := by
  cases f with
  | none => exact const _ _ _
  | some v => exact b v

theorem readEq {v : α} {f : Option α} {g : Oracle → α → Option β}
    (h : f = some v) (b : Recorded H n (fun G => g G v)) :
    Recorded H n (fun G => f >>= g G) := by
  subst f
  exact b

theorem loop {ι : Type} (xs : List ι) (start : α) {g : Oracle → ι → α → Option (ForInStep α)}
    (cost : ι → Nat) (body : ∀ i ∈ xs, ∀ s, Recorded H (cost i) (fun G => g G i s)) :
    Recorded H ((xs.map cost).sum) (fun G => forIn xs start (g G)) := by
  induction xs generalizing start with
  | nil => exact const _ _ _
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, List.forIn_cons]
    apply bind (body i (by simp) start)
    intro v _
    cases v with
    | done _ => exact const _ _ _
    | yield s => exact ih s (fun j jmem => body j (List.mem_cons_of_mem _ jmem))

theorem rounds (count : Nat) (start : α) {g : Oracle → Nat → α → Option (ForInStep α)}
    (cost : Nat) (body : ∀ i, i < count → ∀ s, Recorded H cost (fun G => g G i s)) :
    Recorded H (count * cost) (fun G => forIn [0:count] start (g G)) := by
  simp only [range_zero_forIn_eq_list]
  have h := loop (g := g) (H := H) (List.range count) start (fun _ => cost)
    (fun i mem => body i (List.mem_range.mp mem))
  simpa using h

end Recorded

variable {ι : Type}

/-- One query tree for all tables, with a uniform worst-case bound. -/
structure Program (n : Nat) (f : Oracle → α) where
  job : Job α
  bound : job.QueryBound n
  run : ∀ G, job.run G = f G

namespace Program

def fromJob {f : Oracle → α} (c : Job α) (run : ∀ G, c.run G = f G)
    (bound : c.QueryBound n) : Program n f :=
  ⟨c, bound, run⟩

theorem recorded {f : Oracle → α} (a : Program n f) (H : Oracle) : Recorded H n f :=
  Recorded.fromJob H a.job a.run a.bound

def const (n : Nat) (v : α) : Program n (fun _ => v) :=
  ⟨.pure v, OracleComp.queryBound_pure _ _, fun _ => rfl⟩

def mono {f : Oracle → α} (a : Program n f) (le : n ≤ m) : Program m f :=
  ⟨a.job, a.bound.mono le, a.run⟩

def step {f : Oracle → α} {g : Oracle → α → β} (a : Program n f)
    (b : ∀ v, Program m (fun G => g G v)) : Program (n + m) (fun G => g G (f G)) where
  job := a.job.bind fun v => (b v).job
  bound := a.bound.bind fun v => (b v).bound
  run G := by rw [OracleComp.run_bind, a.run, (b _).run]

def map {f : Oracle → α} (a : Program n f) (g : α → β) :
    Program n (fun G => g (f G)) :=
  step (g := fun _ v => g v) (m := 0) a (fun v => const _ (g v))

def bind {f : Oracle → Option α} {g : Oracle → α → Option β} (a : Program n f)
    (b : ∀ v, Program m (fun G => g G v)) : Program (n + m) (fun G => f G >>= g G) :=
  step (g := fun G v => v >>= g G) a fun
    | none => const _ none
    | some v => b v

/-- A local shape check keeps the continuation bounded even on arbitrary
answer sequences. For every real table the checked property follows from
the preceding computation. -/
def bindChecked {f : Oracle → Option α} {g : Oracle → α → Option β} (a : Program n f)
    (P : α → Prop) [DecidablePred P] (ok : ∀ H v, f H = some v → P v)
    (b : ∀ v, P v → Program m (fun G => g G v)) :
    Program (n + m) (fun G => f G >>= g G) := by
  let next : Option α → Job (Option β) := fun
    | none => .pure none
    | some v => if h : P v then (b v h).job else .pure none
  refine ⟨a.job.bind next, a.bound.bind ?_, ?_⟩
  · rintro (_ | v)
    · exact OracleComp.queryBound_pure _ _
    · by_cases h : P v
      · simpa only [next, h, ↓reduceDIte] using (b v h).bound
      · simp only [next, h, ↓reduceDIte]
        exact OracleComp.queryBound_pure _ _
  · intro G
    rw [OracleComp.run_bind, a.run]
    cases h : f G with
    | none => rfl
    | some v =>
      have valid := ok G v h
      simp only [next, valid, ↓reduceDIte]
      exact (b v valid).run G

def read {f : Option α} {g : Oracle → α → Option β}
    (b : ∀ v, Program m (fun G => g G v)) :
    Program m (fun G => f >>= g G) := by
  cases f with
  | none => exact const _ _
  | some v => exact b v

def readEq {v : α} {f : Option α} {g : Oracle → α → Option β}
    (h : f = some v) (b : Program n (fun G => g G v)) :
    Program n (fun G => f >>= g G) := by
  subst f
  exact b

def loop (xs : List ι) (start : α) {g : Oracle → ι → α → Option (ForInStep α)}
    (cost : ι → Nat) (body : ∀ i ∈ xs, ∀ s, Program (cost i) (fun G => g G i s)) :
    Program ((xs.map cost).sum) (fun G => forIn xs start (g G)) := by
  cases xs with
  | nil => exact const _ _
  | cons i is =>
    simp only [List.map_cons, List.sum_cons, List.forIn_cons]
    apply bind (body i (by simp) start)
    intro v
    cases v with
    | done _ => exact const _ _
    | yield s =>
      exact loop is s cost (fun j jmem => body j (List.mem_cons_of_mem _ jmem))

def rounds (count : Nat) (start : α) {g : Oracle → Nat → α → Option (ForInStep α)}
    (cost : Nat) (body : ∀ i, i < count → ∀ s, Program cost (fun G => g G i s)) :
    Program (count * cost) (fun G => forIn [0:count] start (g G)) := by
  simp only [range_zero_forIn_eq_list]
  have h := loop (g := g) (List.range count) start (fun _ => cost)
    (fun i mem => body i (List.mem_range.mp mem))
  simpa using h

def guard {p : Prop} [Decidable p] {x : α} {f : Oracle → α} (a : Program n f) :
    Program n (fun G => if p then x else f G) := by
  by_cases h : p
  · simp only [h, ↓reduceIte]
    exact const _ _
  · simpa only [h, ↓reduceIte] using a

def branch {p : Prop} [Decidable p] {f g : Oracle → α}
    (a : Program n f) (b : Program n g) :
    Program n (fun G => if p then f G else g G) := by
  by_cases h : p
  · simpa only [h, ↓reduceIte] using a
  · simpa only [h, ↓reduceIte] using b

def readChoice {p : Prop} [Decidable p] {a b : Option α}
    {g : Oracle → α → Option β} (r : ∀ v, Program n (fun G => g G v)) :
    Program n (fun G => if p then a >>= g G else b >>= g G) :=
  branch (read r) (read r)

def check {p : Prop} [Decidable p] {g : Oracle → Unit → Option β}
    (ok : Program n (fun G => g G ())) :
    Program n (fun G => if p then (failure : Option Unit) >>= g G else g G ()) :=
  branch (show Program n (fun _ => (none : Option β)) from const _ _) ok

def array (xs : Array ι) {start : Oracle → α} {g : Oracle → ι → α → Option (ForInStep α)}
    (cost : ι → Nat) (a : Program n start)
    (b : ∀ i s, Program (cost i) (fun G => g G i s)) :
    Program (n + (xs.toList.map cost).sum) (fun G => forIn xs (start G) (g G)) := by
  apply step (g := fun G s => forIn xs s (g G)) a
  intro _
  simp only [← Array.forIn_toList]
  exact loop _ _ cost (fun i _ => b i)

def starting (count : Nat) {start : Oracle → α}
    {g : Oracle → Nat → α → Option (ForInStep α)} (cost : Nat)
    (a : Program n start) (b : ∀ i s, Program cost (fun G => g G i s)) :
    Program (n + count * cost) (fun G => forIn [0:count] (start G) (g G)) := by
  apply step (g := fun G s => forIn [0:count] s (g G)) a
  intro _
  exact rounds _ _ cost (fun i _ => b i)

def fst {f : Oracle → α} {b : β} (a : Program n f) :
    Program n (fun G => (f G, b)) := a.map fun x => (x, b)

def snd {f : Oracle → β} {a : α} (b : Program n f) :
    Program n (fun G => (a, f G)) := b.map fun x => (a, x)

def readExcept {f : Except String α} {g : Oracle → α → Except String β}
    (b : ∀ v, Program m (fun G => g G v)) : Program m (fun G => f >>= g G) := by
  cases f with
  | error e => exact const _ _
  | ok v => exact b v

def bindExcept {f : Oracle → Except String α} {g : Oracle → α → Except String β}
    (a : Program n f) (b : ∀ v, Program m (fun G => g G v)) :
    Program (n + m) (fun G => f G >>= g G) :=
  step (g := fun G v => v >>= g G) a fun
    | .error e => const _ (Except.error e : Except String β)
    | .ok v => b v

def unlessGuard {p : Prop} [Decidable p] {x : α} {f : Oracle → α}
    (a : Program n f) : Program n (fun G => if p then f G else x) :=
  branch a (const _ _)

def via {f : Oracle → α} {g : Oracle → β} (a : Program n f)
    (post : α → β) (same : ∀ G, post (f G) = g G) : Program n g := by
  rw [← show (fun G => post (f G)) = g from funext same]
  exact a.map post

end Program

end Ix.Cert.Whir.SingleDigest.Footprint.WHIR
