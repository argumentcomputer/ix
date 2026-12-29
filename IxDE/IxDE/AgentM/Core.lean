import Ix.Address
import Ix.TagRegistry
import Ix.Version
import IxDE.AgentM.Wire

/-!
# `IxDE.AgentM.Core` — Zero-Mathlib Fueled Interaction Trees & 6-Level Spawn Spectrum

Pure Lean 4.37.1 (`Init`-only, zero Mathlib) core for **IxDE 0.7 Gate G4**, ported from
`Ant.ix` (`Antix/AgentM.lean`) and `Cybernet.ix` (`Cybernetix/Harness/AgentM.lean`, `Spawn.lean`)
and extended across the full 6-level spawn spectrum (`L0`–`L4⁻`) with `64 B` `B2M16` `E9 0D`
`StoredPlan` addressing:

- **Inductive fueled interaction trees (`AgentM S α := ret | tau | vis`):**
  First-order effect signature `S : Sig` (`Op : Type`, `Res : Op → Type` — equivalent to a
  strictly-positive `Type → Type` effect container while remaining in `Type 0` so `OracleSig`,
  `mrecF`, `Turn.resume`, and `IO`-based `Episode.record` compose without universe lifts).
  `tau` is both guardedness and cost tick, collapsing strong bisimulation to plain `Eq`.
- **`LawfulMonad (AgentM S)`:** `ret_bind`, `bind_ret`, `bind_assoc`.
- **Gas accounting & demonic safety:** `GasBound c t n`, `Runs.gas_le` (universal over
  adversarial oracle responses), `Runs.deterministic`, and `interpMetered_eq` (the dynamic
  meter is dead code on certified plans).
- **Oracle bridge:** `drive` / `driveO`, `interpOracle_driveO`, `driveO_gas`.
- **Spawn-tree conservation across the 6-level spawn spectrum (`L0`–`L4⁻`) via `spawnCost = bd d + 1`:**
  - `mrecF_gas` and `spawnCount_le`
  - **L0:** pure non-spawning tool plans (`spawnCount_embedR_eq_zero`)
  - **L1:** prompt-parametric `Template` (`template_spawn_conserves`, `template_spawn_trace_le`)
  - **L2:** typed-parameter `TypedTemplate` (`typed_template_spawn_conserves`)
  - **L3:** compositional combinator AST (`CombPlan`, static `combGas` computed at admission
    with zero proof search, `combPlan_gas`, `comb_spawn_conserves`)
  - **L4:** arbitrary content-addressed `StoredPlan` (`E9 0D` binary codec + `64 B` `B2M16`
    `Address`, `PlanStore`, `store_spawn_conserves`)
  - **L4⁻:** uncertified metered fallback (`runUncertifiedMetered` + dynamic trace-cost bound).

Zero `sorry`, zero `admit`, zero Mathlib, standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false

namespace IxDE.AgentM

/-- A first-order effect signature: operations and their dependent response family. -/
structure Sig where
  Op : Type
  Res : Op → Type

/-- The agent monad: inductive fueled interaction trees.
    `tau` is both the explicit internal step and a cost tick. -/
inductive AgentM (S : Sig) (α : Type) : Type where
  | ret (a : α)
  | tau (t : AgentM S α)
  | vis (o : S.Op) (k : S.Res o → AgentM S α)

namespace AgentM

variable {S D S₁ S₂ : Sig} {α β γ : Type}

def bind : AgentM S α → (α → AgentM S β) → AgentM S β
  | .ret a, f => f a
  | .tau t, f => .tau (t.bind f)
  | .vis o k, f => .vis o fun r => (k r).bind f

instance : Monad (AgentM S) where
  pure := .ret
  bind := bind

@[simp] theorem ret_bind (a : α) (f : α → AgentM S β) :
    (AgentM.ret a).bind f = f a := rfl

@[simp] theorem bind_ret (t : AgentM S α) : t.bind .ret = t := by
  induction t with
  | ret a => rfl
  | tau t ih => simp [bind, ih]
  | vis o k ih => simp only [bind, vis.injEq, heq_eq_eq, true_and]; funext r; exact ih r

theorem bind_assoc (t : AgentM S α) (f : α → AgentM S β) (g : β → AgentM S γ) :
    (t.bind f).bind g = t.bind fun a => (f a).bind g := by
  induction t with
  | ret a => rfl
  | tau t ih => simp [bind, ih]
  | vis o k ih => simp only [bind, vis.injEq, heq_eq_eq, true_and]; funext r; exact ih r

/-- The monad laws are kernel-proved theorems, not axioms. -/
instance : LawfulMonad (AgentM S) :=
  LawfulMonad.mk' _
    (fun t => by simp [Functor.map, bind_ret t])
    (fun _ _ => rfl)
    (fun t f g => bind_assoc t f g)

/-- Emit one operation and return its response. -/
def trigger (o : S.Op) : AgentM S (S.Res o) := .vis o .ret

/-- Fold a monadic handler over the tree. Effects acquire meaning only at the rim. -/
def interp {m : Type → Type} [Monad m] (h : ∀ o : S.Op, m (S.Res o)) : AgentM S α → m α
  | .ret a => pure a
  | .tau t => t.interp h
  | .vis o k => h o >>= fun r => (k r).interp h

/-- Dynamic metered interpreter for uncertified (`L4⁻`) plans. Returns `none` on exhaustion. -/
def interpMetered {m : Type → Type} [Monad m] (h : ∀ o : S.Op, m (S.Res o)) (c : S.Op → Nat) :
    AgentM S α → Nat → m (Option α)
  | .ret a, _ => pure (some a)
  | .tau _, 0 => pure none
  | .tau t, n + 1 => t.interpMetered h c n
  | .vis o k, n =>
      if c o ≤ n then
        h o >>= fun r => (k r).interpMetered h c (n - c o)
      else
        pure none

/-! ## 1. Gas Accounting (`GasBound`) -/

/-- `GasBound c t n`: along EVERY path through `t` (for all adversarial responses),
    the sum of operation costs (per `c`) plus internal `tau` ticks is at most `n`. -/
inductive GasBound (c : S.Op → Nat) : AgentM S α → Nat → Prop where
  | ret {a : α} {n : Nat} : GasBound c (.ret a) n
  | tau {t : AgentM S α} {n : Nat} :
      GasBound c t n → GasBound c (.tau t) (n + 1)
  | vis {o : S.Op} {k : S.Res o → AgentM S α} {n : Nat} :
      (∀ r, GasBound c (k r) n) → GasBound c (.vis o k) (n + c o)

namespace GasBound

theorem weaken {c : S.Op → Nat} {t : AgentM S α} {n m : Nat}
    (h : GasBound c t n) (hle : n ≤ m) : GasBound c t m := by
  induction h generalizing m with
  | ret => exact .ret
  | @tau t n _ ih =>
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      exact .tau (ih (by omega))
  | @vis o k n _ ih =>
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + c o := ⟨m - c o, by omega⟩
      exact .vis fun r => ih r (by omega)

/-- Gas is additive under monadic sequencing. -/
theorem bind {c : S.Op → Nat} {t : AgentM S α} {f : α → AgentM S β} {n m : Nat}
    (ht : GasBound c t n) (hf : ∀ a, GasBound c (f a) m) :
    GasBound c (t.bind f) (n + m) := by
  induction ht with
  | @ret a n => exact (hf a).weaken (by omega)
  | @tau t n _ ih => exact (GasBound.tau ih).weaken (by omega)
  | @vis o k n _ ih => exact (GasBound.vis fun r => ih r).weaken (by omega)

@[simp] theorem trigger {c : S.Op → Nat} (o : S.Op) :
    GasBound c (AgentM.trigger o) (c o) := by
  have h : GasBound c (AgentM.vis o AgentM.ret) (0 + c o) := .vis fun _ => .ret
  simpa [AgentM.trigger] using h

/-- Lowering operation costs preserves gas certificates. -/
theorem mono_cost {c c' : S.Op → Nat} (hcc : ∀ o, c' o ≤ c o)
    {t : AgentM S α} {n : Nat} (h : GasBound c t n) : GasBound c' t n := by
  induction h with
  | ret => exact .ret
  | tau _ ih => exact .tau ih
  | @vis o k m _ ih =>
      exact (GasBound.vis fun r => ih r).weaken (by have := hcc o; omega)

end GasBound

/-! ## 2. Trace Semantics & Demonic Safety (`Runs`) -/

/-- One observed interaction event: an operation paired with the environment's response. -/
abbrev Event (S : Sig) := (o : S.Op) × S.Res o

/-- `Runs t tr a`: one complete execution of `t` under recorded responses `tr`, returning `a`.
    Universal quantification over `tr` is the demonic reading (adversarial environment). -/
inductive Runs : AgentM S α → List (Event S) → α → Prop where
  | ret {a : α} : Runs (.ret a) [] a
  | tau {t : AgentM S α} {tr a} : Runs t tr a → Runs (.tau t) tr a
  | vis {o : S.Op} {k : S.Res o → AgentM S α} {r tr a} :
      Runs (k r) tr a → Runs (.vis o k) (⟨o, r⟩ :: tr) a

/-- Total logical cost of a trace under pricing `c`. -/
def traceCost (c : S.Op → Nat) : List (Event S) → Nat
  | [] => 0
  | ⟨o, _⟩ :: tr => c o + traceCost c tr

theorem traceCost_append (c : S.Op → Nat) (tr₁ tr₂ : List (Event S)) :
    traceCost c (tr₁ ++ tr₂) = traceCost c tr₁ + traceCost c tr₂ := by
  induction tr₁ with
  | nil => simp [traceCost]
  | cons e rest ih => simp [traceCost, ih, Nat.add_assoc]

/-- **Demonic trace-cost theorem**: every execution trace of a certified plan costs at most
    its certified bound — universally over all adversarial oracle responses. -/
theorem Runs.gas_le {c : S.Op → Nat} {t : AgentM S α} {tr a n}
    (hr : Runs t tr a) (hg : GasBound c t n) : traceCost c tr ≤ n := by
  induction hr generalizing n with
  | ret => exact Nat.zero_le n
  | tau _ ih =>
      cases hg with
      | tau hg => have := ih hg; omega
  | @vis o k r tr a _ ih =>
      cases hg with
      | vis hk => have := ih (hk r); simp only [traceCost]; omega

/-- **Determinism modulo the oracle**: identical recorded responses yield identical outcomes. -/
theorem Runs.deterministic {t : AgentM S α} {tr : List (Event S)} {a b : α}
    (ha : Runs t tr a) (hb : Runs t tr b) : a = b := by
  induction ha generalizing b with
  | ret => cases hb; rfl
  | tau _ ih => cases hb with | tau hb => exact ih hb
  | vis _ ih => cases hb with | vis hb => exact ih hb

/-- **Dynamic meter is dead code on certified plans**: under a valid `GasBound`, `interpMetered`
    never trips and agrees exactly with `some <$> interp` over every lawful monad `m`. -/
theorem interpMetered_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (h : ∀ o : S.Op, m (S.Res o)) {c : S.Op → Nat} {t : AgentM S α} {n : Nat}
    (hg : GasBound c t n) :
    t.interpMetered h c n = some <$> t.interp h := by
  induction hg with
  | ret => simp [interpMetered, interp]
  | tau _ ih => simpa [interpMetered, interp] using ih
  | @vis o k n' _ ih =>
      simp only [interpMetered, interp]
      split
      · simp only [Nat.add_sub_cancel, map_bind]
        exact bind_congr fun r => ih r
      · omega

/-! ## 3. Signature Algebra (`Sig.sum`, `SigHom`, `translate`) -/

/-- Disjoint union of effect signatures. -/
def Sig.sum (D S : Sig) : Sig where
  Op := D.Op ⊕ S.Op
  Res := Sum.elim D.Res S.Res

/-- Left-embed a tree into a summed signature. -/
def embedL : AgentM D α → AgentM (Sig.sum D S) α
  | .ret a => .ret a
  | .tau t => .tau t.embedL
  | .vis o k => .vis (Sum.inl o) fun r => (k r).embedL

/-- Right-embed a tree into a summed signature. -/
def embedR : AgentM S α → AgentM (Sig.sum D S) α
  | .ret a => .ret a
  | .tau t => .tau t.embedR
  | .vis o k => .vis (Sum.inr o) fun r => (k r).embedR

/-- First-order signature morphism (syntactic adapter; per Ontology Rule R5, true capability
    attenuation additionally requires `Grant.Le` / `SpawnDerived` + `Meter` proofs). -/
structure SigHom (S₁ S₂ : Sig) where
  onOp : S₁.Op → S₂.Op
  onRes : ∀ o, S₂.Res (onOp o) → S₁.Res o

/-- Transport an interaction tree along a signature morphism. -/
def translate (φ : SigHom S₁ S₂) : AgentM S₁ α → AgentM S₂ α
  | .ret a => .ret a
  | .tau t => .tau (t.translate φ)
  | .vis o k => .vis (φ.onOp o) fun r => (k (φ.onRes o r)).translate φ

theorem GasBound.translate {φ : SigHom S₁ S₂}
    {c₁ : S₁.Op → Nat} {c₂ : S₂.Op → Nat}
    (hφ : ∀ o, c₂ (φ.onOp o) ≤ c₁ o)
    {t : AgentM S₁ α} {n : Nat} (h : GasBound c₁ t n) :
    GasBound c₂ (t.translate φ) n := by
  induction h with
  | ret => exact .ret
  | tau _ ih => exact .tau ih
  | @vis o k m _ ih =>
      exact (GasBound.vis fun r => ih (φ.onRes o r)).weaken (by have := hφ o; omega)

/-! ## 4. Fueled Iteration & Oracle Bridge (`iterF`, `drive`, `driveO`) -/

/-- Fueled loop: fuel is spent once per unfolding; `none` means fuel exhausted. -/
def iterF (body : γ → AgentM S (γ ⊕ β)) : Nat → γ → AgentM S (Option β)
  | 0, _ => .ret none
  | n + 1, g =>
      (body g).bind fun
        | .inl g' => .tau (iterF body n g')
        | .inr b => .ret (some b)

/-- Loops have linear gas: fuel times per-iteration cost. -/
theorem iterF_gas {c : S.Op → Nat} {body : γ → AgentM S (γ ⊕ β)} {b : Nat}
    (hb : ∀ g, GasBound c (body g) b) :
    ∀ (n : Nat) (g : γ), GasBound c (iterF body n g) (n * (b + 2))
  | 0, _ => .ret
  | n + 1, g => by
      have hcont : ∀ x : γ ⊕ β,
          GasBound c
            (match x with
              | .inl g' => AgentM.tau (iterF body n g')
              | .inr r => AgentM.ret (some r))
            (n * (b + 2) + 1) := by
        rintro (g' | r)
        · exact .tau (iterF_gas hb n g')
        · exact .ret
      exact ((hb g).bind hcont).weaken (by rw [Nat.succ_mul]; omega)

/-- Policy decision at one step, as first-order data. -/
inductive Step (S : Sig) (α : Type) where
  | act (o : S.Op)
  | finish (a : α)

/-- A pure oracle policy over interaction history. -/
abbrev Policy (S : Sig) (α : Type) := List (Event S) → Step S α

/-- Pure-policy agent loop (proof-side presentation). -/
def drive (π : Policy S α) : Nat → List (Event S) → AgentM S (Option α)
  | 0, _ => .ret none
  | n + 1, h =>
      match π h with
      | .finish a => .ret (some a)
      | .act o => .vis o fun r => .tau (drive π n (h ++ [⟨o, r⟩]))

/-- The demonic cage theorem: uniform in the adversarial policy `π`. -/
theorem drive_gas {c : S.Op → Nat} {mc : Nat} (hc : ∀ o, c o ≤ mc)
    (π : Policy S α) :
    ∀ (n : Nat) (h : List (Event S)), GasBound c (drive π n h) (n * (mc + 2))
  | 0, _ => .ret
  | n + 1, h => by
      unfold drive
      match π h with
      | .finish a => exact .ret
      | .act o =>
          refine (GasBound.vis fun r => .tau (drive_gas hc π n _)).weaken ?_
          have := hc o
          rw [Nat.succ_mul]
          omega

/-- Oracle consultation as an explicit effect signature (runtime presentation). -/
def OracleSig (S : Sig) (α : Type) : Sig where
  Op := List (Event S)
  Res := fun _ => Step S α

/-- Agent loop in oracle-event form. -/
def driveO : Nat → List (Event S) → AgentM (Sig.sum (OracleSig S α) S) (Option α)
  | 0, _ => .ret none
  | n + 1, h =>
      .vis (Sum.inl h) fun step =>
        match step with
        | .finish a => .ret (some a)
        | .act o => .vis (Sum.inr o) fun r => .tau (driveO n (h ++ [⟨o, r⟩]))

/-- Interpret oracle consultations with a pure policy `π`. -/
def interpOracle (π : Policy S α) :
    AgentM (Sig.sum (OracleSig S α) S) β → AgentM S β
  | .ret b => .ret b
  | .tau t => .tau (interpOracle π t)
  | .vis (Sum.inl h) k => interpOracle π (k (π h))
  | .vis (Sum.inr o) k => .vis o fun r => interpOracle π (k r)

/-- **The oracle bridge**: interpreting `driveO` with `π` yields `drive π` identically. -/
theorem interpOracle_driveO (π : Policy S α) :
    ∀ (n : Nat) (h : List (Event S)),
      interpOracle π (driveO (α := α) n h) = drive π n h := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro h
      unfold driveO drive
      cases hs : π h with
      | finish a => simp [interpOracle, hs]
      | act o => simp [interpOracle, hs, ih]

/-- **Demonic cage in oracle-event form**: uniform over all oracle answers. -/
theorem driveO_gas {c : S.Op → Nat} {mc co : Nat} (hc : ∀ o, c o ≤ mc) :
    ∀ (n : Nat) (h : List (Event S)),
      GasBound (Sum.elim (fun _ => co) c) (driveO (α := α) n h)
        (n * (co + mc + 2))
  | 0, _ => .ret
  | n + 1, h => by
      unfold driveO
      refine (GasBound.vis (n := n * (co + mc + 2) + mc + 1) fun step => ?_).weaken
        (by rw [Nat.succ_mul]; simp [OracleSig]; omega)
      match step with
      | .finish a => exact .ret
      | .act o =>
          refine (GasBound.vis fun r => .tau (driveO_gas hc n _)).weaken ?_
          have := hc o
          simp
          omega

/-! ## 5. Spawn-Tree Conservation (`mrecF`, `spawnCost`, `mrecF_gas`, `spawnCount_le`) -/

/-- One interpretation layer of `mrec`: splice in child trees on spawn events (`inl`). -/
def mrecGo (body : ∀ d : D.Op, AgentM (Sig.sum D S) (D.Res d))
    (rec : AgentM (Sig.sum D S) α → AgentM S (Option α)) :
    AgentM (Sig.sum D S) α → AgentM S (Option α)
  | .ret a => .ret (some a)
  | .tau t => .tau (mrecGo body rec t)
  | .vis (Sum.inl d) k => .tau (rec ((body d).bind k))
  | .vis (Sum.inr o) k => .vis o fun r => mrecGo body rec (k r)

/-- Fueled mutual recursion: fuel bounds total spawn unfoldings across the tree. -/
def mrecF (body : ∀ d : D.Op, AgentM (Sig.sum D S) (D.Res d)) :
    Nat → AgentM (Sig.sum D S) α → AgentM S (Option α)
  | 0, _ => .ret none
  | fuel + 1, t => mrecGo body (mrecF body fuel) t

/-- **Grant pricing law**: spawning `d` costs `bd d + 1`. -/
def spawnCost (bd : D.Op → Nat) (c : S.Op → Nat) : (Sig.sum D S).Op → Nat :=
  Sum.elim (fun d => bd d + 1) c

theorem GasBound.embedR {c : S.Op → Nat} {bd : D.Op → Nat}
    {t : AgentM S α} {n : Nat} (h : GasBound c t n) :
    GasBound (spawnCost bd c) (t.embedR (D := D)) n := by
  induction h with
  | ret => exact .ret
  | tau _ ih => exact .tau ih
  | vis _ ih => exact .vis ih

/-- **Spawn-tree gas conservation**: if every spawnable child honors its published grant
    (with its own spawns priced at their grants), then the root certificate bounds total gas
    across the entire spawn tree for all fuel and all adversarial oracle behaviors. -/
theorem mrecF_gas {c : S.Op → Nat} {bd : D.Op → Nat}
    {body : ∀ d : D.Op, AgentM (Sig.sum D S) (D.Res d)}
    (hbody : ∀ d, GasBound (spawnCost bd c) (body d) (bd d)) :
    ∀ (fuel : Nat) {t : AgentM (Sig.sum D S) α} {n : Nat},
      GasBound (spawnCost bd c) t n → GasBound c (mrecF body fuel t) n := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; exact .ret
  | succ fuel ih =>
      intro t n h
      induction h with
      | ret => exact .ret
      | tau _ ihh => exact .tau ihh
      | @vis o k n' hk ihk =>
          cases o with
          | inl d =>
              have h₁ : GasBound (spawnCost bd c) ((body d).bind k) (bd d + n') :=
                (hbody d).bind hk
              exact (GasBound.tau (ih h₁)).weaken (by simp [spawnCost]; omega)
          | inr o' => exact .vis ihk

/-- Count spawn events along a trace over `Sig.sum D S`. -/
def spawnCount {D S : Sig} : List (Event (Sig.sum D S)) → Nat :=
  traceCost (Sum.elim (fun _ => 1) (fun _ => 0))

/-- **Spawn-tree size bound**: because `spawnCost` charges `bd d + 1 ≥ 1` per spawn,
    a root gas bound `n` also caps total spawn requests at `n` along every trace. -/
theorem spawnCount_le {c : S.Op → Nat} {bd : D.Op → Nat}
    {parent : AgentM (Sig.sum D S) α} {n : Nat}
    (hp : GasBound (spawnCost bd c) parent n)
    {tr : List (Event (Sig.sum D S))} {a : α} (hr : Runs parent tr a) :
    spawnCount tr ≤ n :=
  hr.gas_le (hp.mono_cost (by rintro (d | o) <;> simp [spawnCost]))

/-! ## 6. Full 6-Level Spawn Spectrum (`L0`–`L4⁻`) -/

/-! ### Level 0 (`L0`): Pure Non-Spawning Tool Plans -/

private theorem spawnCount_embedR_aux {u : AgentM (Sig.sum D S) α}
    {tr : List (Event (Sig.sum D S))} {a : α}
    (hr : Runs u tr a) : ∀ (t : AgentM S α), u = t.embedR → spawnCount tr = 0 := by
  induction hr with
  | ret => intro _ _; rfl
  | tau _ ih =>
      intro t ht
      cases t with
      | ret _ => cases ht
      | vis _ _ => cases ht
      | tau t' =>
          cases ht
          exact ih t' rfl
  | @vis o k r tr a _ ih =>
      intro t ht
      cases t with
      | ret _ => cases ht
      | tau _ => cases ht
      | vis o' k' =>
          cases ht
          have hrest := ih (k' r) rfl
          simpa [spawnCount, traceCost] using hrest

/-- Any trace of a pure tool plan embedded via `embedR` performs zero spawns. -/
theorem spawnCount_embedR_eq_zero {t : AgentM S α} {tr : List (Event (Sig.sum D S))} {a : α}
    (hr : Runs (t.embedR (D := D)) tr a) : spawnCount tr = 0 :=
  spawnCount_embedR_aux hr t rfl

/-! ### Level 1 (`L1`): Prompt-Parametric Static Templates -/

structure SpawnCall (TId : Type) where
  template : TId
  prompt : String
  deriving BEq, DecidableEq, Repr

def SpawnSig (TId Out : Type) : Sig where
  Op := SpawnCall TId
  Res := fun _ => Out

structure Template (S : Sig) (c : S.Op → Nat) (Out : Type) where
  run : String → AgentM S Out
  bound : Nat
  certified : ∀ p, GasBound c (run p) bound

def templateBody {TId Out : Type} {c : S.Op → Nat} (tbl : TId → Template S c Out) :
    ∀ d : (SpawnSig TId Out).Op,
      AgentM (Sig.sum (SpawnSig TId Out) S) ((SpawnSig TId Out).Res d) :=
  fun call => ((tbl call.template).run call.prompt).embedR

def templateGrant {TId Out : Type} {c : S.Op → Nat} (tbl : TId → Template S c Out) :
    (SpawnSig TId Out).Op → Nat :=
  fun call => (tbl call.template).bound

/-- **L1 conservation**: root gas bounds the entire template spawn tree. -/
theorem template_spawn_conserves {TId Out : Type} {c : S.Op → Nat}
    (tbl : TId → Template S c Out) (fuel : Nat)
    {parent : AgentM (Sig.sum (SpawnSig TId Out) S) α} {n : Nat}
    (hp : GasBound (spawnCost (templateGrant tbl) c) parent n) :
    GasBound c (mrecF (templateBody tbl) fuel parent) n :=
  mrecF_gas
    (fun (call : SpawnCall TId) => ((tbl call.template).certified call.prompt).embedR)
    fuel hp

theorem template_spawn_trace_le {TId Out : Type} {c : S.Op → Nat}
    (tbl : TId → Template S c Out) (fuel : Nat)
    {parent : AgentM (Sig.sum (SpawnSig TId Out) S) α} {n : Nat}
    (hp : GasBound (spawnCost (templateGrant tbl) c) parent n)
    {tr : List (Event S)} {a : Option α}
    (hr : Runs (mrecF (templateBody tbl) fuel parent) tr a) :
    traceCost c tr ≤ n :=
  hr.gas_le (template_spawn_conserves tbl fuel hp)

/-! ### Level 2 (`L2`): Typed-Parameter Templates -/

structure TypedSpawnCall (TId : Type) (Param : TId → Type) where
  template : TId
  param : Param template

def TypedSpawnSig (TId : Type) (Param : TId → Type) (Out : Type) : Sig where
  Op := TypedSpawnCall TId Param
  Res := fun _ => Out

structure TypedTemplate (S : Sig) (c : S.Op → Nat) (P Out : Type) where
  run : P → AgentM S Out
  bound : P → Nat
  certified : ∀ p, GasBound c (run p) (bound p)

def typedTemplateBody {TId Out : Type} {Param : TId → Type} {c : S.Op → Nat}
    (tbl : ∀ id : TId, TypedTemplate S c (Param id) Out) :
    ∀ d : (TypedSpawnSig TId Param Out).Op,
      AgentM (Sig.sum (TypedSpawnSig TId Param Out) S) ((TypedSpawnSig TId Param Out).Res d) :=
  fun call => ((tbl call.template).run call.param).embedR

def typedTemplateGrant {TId Out : Type} {Param : TId → Type} {c : S.Op → Nat}
    (tbl : ∀ id : TId, TypedTemplate S c (Param id) Out) :
    (TypedSpawnSig TId Param Out).Op → Nat :=
  fun call => (tbl call.template).bound call.param

/-- **L2 conservation**: typed-parameter templates conserve gas via `mrecF_gas`. -/
theorem typed_template_spawn_conserves {TId Out : Type} {Param : TId → Type} {c : S.Op → Nat}
    (tbl : ∀ id : TId, TypedTemplate S c (Param id) Out) (fuel : Nat)
    {parent : AgentM (Sig.sum (TypedSpawnSig TId Param Out) S) α} {n : Nat}
    (hp : GasBound (spawnCost (typedTemplateGrant tbl) c) parent n) :
    GasBound c (mrecF (typedTemplateBody tbl) fuel parent) n :=
  mrecF_gas
    (fun (call : TypedSpawnCall TId Param) => ((tbl call.template).certified call.param).embedR)
    fuel hp

/-! ### Level 3 (`L3`): Compositional Combinator ASTs (Zero Proof Search at Admission) -/

/-- First-order combinator AST over `Sig.sum D S` whose worst-case gas is computed
    compositionally at admission without invoking proof search. -/
inductive CombPlan (D S : Sig) : Type where
  | noop
  | tool (o : S.Op)
  | spawn (d : D.Op)
  | seq (p₁ p₂ : CombPlan D S)
  | branch (o : S.Op) (choose : S.Res o → Bool) (onTrue onFalse : CombPlan D S)
  | repeatN (k : Nat) (body : CombPlan D S)

/-- Compositional worst-case gas computed in O(|AST|) at admission. -/
def CombPlan.gas (bd : D.Op → Nat) (c : S.Op → Nat) : CombPlan D S → Nat
  | .noop => 0
  | .tool o => c o
  | .spawn d => bd d + 1
  | .seq p₁ p₂ => p₁.gas bd c + p₂.gas bd c
  | .branch o _ p₁ p₂ => c o + max (p₁.gas bd c) (p₂.gas bd c)
  | .repeatN k body => k * (body.gas bd c + 1)

/-- Denotation of a combinator AST into `AgentM (Sig.sum D S) Unit`. -/
def CombPlan.eval : CombPlan D S → AgentM (Sig.sum D S) Unit
  | .noop => .ret ()
  | .tool o => .vis (Sum.inr o) fun _ => .ret ()
  | .spawn d => .vis (Sum.inl d) fun _ => .ret ()
  | .seq p₁ p₂ => p₁.eval.bind fun _ => p₂.eval
  | .branch o choose p₁ p₂ =>
      .vis (Sum.inr o) fun r => if choose r then p₁.eval else p₂.eval
  | .repeatN 0 _ => .ret ()
  | .repeatN (k + 1) body => body.eval.bind fun _ => .tau ((CombPlan.repeatN k body).eval)

/-- **L3 admission theorem**: every `CombPlan` is automatically certified at `p.gas bd c`
    with zero proof search! -/
theorem CombPlan.gas_sound (bd : D.Op → Nat) (c : S.Op → Nat) (p : CombPlan D S) :
    GasBound (spawnCost bd c) p.eval (p.gas bd c) := by
  induction p with
  | noop =>
      simp only [CombPlan.eval, CombPlan.gas]
      exact .ret
  | tool o =>
      have h : GasBound (spawnCost bd c) (.vis (Sum.inr o) fun _ => .ret ()) (0 + c o) :=
        .vis fun _ => .ret
      simpa [CombPlan.eval, CombPlan.gas, spawnCost] using h
  | spawn d =>
      have h : GasBound (spawnCost bd c) (.vis (Sum.inl d) fun _ => .ret ()) (0 + (bd d + 1)) :=
        .vis fun _ => .ret
      simpa [CombPlan.eval, CombPlan.gas, spawnCost] using h
  | seq p₁ p₂ ih₁ ih₂ =>
      simp only [CombPlan.eval, CombPlan.gas]
      exact ih₁.bind fun _ => ih₂
  | branch o choose p₁ p₂ ih₁ ih₂ =>
      simp only [CombPlan.eval, CombPlan.gas]
      have h : GasBound (spawnCost bd c)
          (.vis (Sum.inr o) fun r => if choose r then p₁.eval else p₂.eval)
          (max (p₁.gas bd c) (p₂.gas bd c) + c o) :=
        .vis fun r => by
          split
          · exact ih₁.weaken (Nat.le_max_left _ _)
          · exact ih₂.weaken (Nat.le_max_right _ _)
      exact h.weaken (by omega)
  | repeatN k body ih =>
      induction k with
      | zero =>
          simp only [CombPlan.eval, CombPlan.gas]
          exact .ret
      | succ k ihk =>
          simp only [CombPlan.eval, CombPlan.gas]
          have hstep : GasBound (spawnCost bd c)
              (body.eval.bind fun _ => .tau (CombPlan.repeatN k body).eval)
              (body.gas bd c + (k * (body.gas bd c + 1) + 1)) :=
            ih.bind fun _ => .tau ihk
          exact hstep.weaken (by rw [Nat.succ_mul]; omega)

/-- **L3 conservation**: combining `CombPlan.gas_sound` with `mrecF_gas`. -/
theorem comb_spawn_conserves {c : S.Op → Nat} {bd : D.Op → Nat}
    {body : ∀ d : D.Op, AgentM (Sig.sum D S) (D.Res d)}
    (hbody : ∀ d, GasBound (spawnCost bd c) (body d) (bd d))
    (fuel : Nat) (p : CombPlan D S) :
    GasBound c (mrecF body fuel p.eval) (p.gas bd c) :=
  mrecF_gas hbody fuel (p.gas_sound bd c)

/-! ### Level 4 (`L4`): Arbitrary Content-Addressed `StoredPlan` (`E9 0D`, `64 B` `B2M16`) -/

/-- Spawn-level tag recorded in `StoredPlanRecord` (`E9 0D`). -/
inductive SpawnLevel where
  | l0NonSpawning
  | l1PromptTemplate
  | l2TypedTemplate
  | l3CombinatorAst
  | l4StoredPlan
  | l4MinusUncertified
  deriving BEq, DecidableEq, Repr, Inhabited

def SpawnLevel.toU8 : SpawnLevel → UInt8
  | .l0NonSpawning => 0
  | .l1PromptTemplate => 1
  | .l2TypedTemplate => 2
  | .l3CombinatorAst => 3
  | .l4StoredPlan => 4
  | .l4MinusUncertified => 5

def SpawnLevel.ofU8? : UInt8 → Option SpawnLevel
  | 0 => some .l0NonSpawning
  | 1 => some .l1PromptTemplate
  | 2 => some .l2TypedTemplate
  | 3 => some .l3CombinatorAst
  | 4 => some .l4StoredPlan
  | 5 => some .l4MinusUncertified
  | _ => none

/-- Canonical `E9 0D` (`storedPlan`) binary metadata record (ZERO JSON), content-addressed
    by `64 B` `B2M16` `Address`. -/
structure StoredPlanRecord where
  planName : String
  spawnLevel : SpawnLevel
  certifiedGasBound : UInt64
  envRoot : Address
  programAddr : Address
  grantAddr : Address
  deriving BEq, DecidableEq, Repr, Inhabited

namespace StoredPlanRecord

open Wire

def encodeBytes (r : StoredPlanRecord) (ver : Ix.IxVersion := Ix.IxVersion.current) : List UInt8 :=
  e9Header TAG_E9_STORED_PLAN ver ++
    encString r.planName ++
    [r.spawnLevel.toU8] ++
    encU64LE r.certifiedGasBound ++
    encAddr64 r.envRoot ++
    encAddr64 r.programAddr ++
    encAddr64 r.grantAddr

def encode (r : StoredPlanRecord) (ver : Ix.IxVersion := Ix.IxVersion.current) : ByteArray :=
  ByteArray.mk (encodeBytes r ver).toArray

/-- Decode a canonical `E9 0D` `StoredPlanRecord`, validating via `Ix.TagRegistry.peekHeader`. -/
def decode (bytes : ByteArray) : Except String StoredPlanRecord := do
  let body ← stripTagRegistryHeader .storedPlan bytes
  requireNoTrailing "storedPlan" <|
    match decString body with
    | none => none
    | some (planName, r1) =>
      match r1 with
      | [] => none
      | lvlB :: r2 =>
        match SpawnLevel.ofU8? lvlB with
        | none => none
        | some spawnLevel =>
          match decU64LE r2 with
          | none => none
          | some (certifiedGasBound, r3) =>
            match decAddr64 r3 with
            | none => none
            | some (envRoot, r4) =>
              match decAddr64 r4 with
              | none => none
              | some (programAddr, r5) =>
                match decAddr64 r5 with
                | none => none
                | some (grantAddr, r6) =>
                  some ({ planName, spawnLevel, certifiedGasBound, envRoot, programAddr, grantAddr }, r6)

/-- Canonical `64 B` `B2M16` content address of a `StoredPlanRecord` (`E9 0D`). -/
def address (r : StoredPlanRecord) : Address :=
  Address.b2m16Pure r.encode

end StoredPlanRecord

/-- Spawn-by-`64 B`-`B2M16`-`Address`; `none` answers a dangling or rejected plan address. -/
def AddrSig (Addr Out : Type) : Sig where
  Op := Addr
  Res := fun _ => Option Out

/-- A verified content-addressed plan store (`Addr := Address` in production). -/
structure PlanStore (Addr : Type) (S : Sig) (c : S.Op → Nat) (Out : Type)
    (grant : Addr → Nat) where
  decode : Addr → Option (AgentM (Sig.sum (AddrSig Addr Out) S) Out)
  certified : ∀ a t, decode a = some t →
    GasBound (spawnCost grant c) t (grant a)

def storeBody {Addr Out : Type} {c : S.Op → Nat} {grant : Addr → Nat}
    (st : PlanStore Addr S c Out grant) :
    ∀ d : (AddrSig Addr Out).Op,
      AgentM (Sig.sum (AddrSig Addr Out) S) ((AddrSig Addr Out).Res d) :=
  fun a =>
    match st.decode a with
    | some t => t.bind fun x => .ret (some x)
    | none => .ret none

/-- **L4 conservation**: arbitrary content-addressed recursive plans conserve root gas. -/
theorem store_spawn_conserves {Addr Out : Type} {c : S.Op → Nat}
    {grant : Addr → Nat} (st : PlanStore Addr S c Out grant) (fuel : Nat)
    {parent : AgentM (Sig.sum (AddrSig Addr Out) S) α} {n : Nat}
    (hp : GasBound (spawnCost grant c) parent n) :
    GasBound c (mrecF (storeBody st) fuel parent) n := by
  refine mrecF_gas (fun a => ?_) fuel hp
  unfold storeBody
  split
  case _ t hd =>
    exact ((st.certified a t hd).bind (m := 0) fun _ => .ret).weaken (by omega)
  case _ => exact .ret

/-! ### Level 4⁻ (`L4⁻`): Uncertified Dynamic Metered Fallback -/

/-- Run an uncertified plan under a deterministic environment while recording every executed
    event and enforcing hard dynamic gas cap `budget`. -/
def runMeteredLogged (env : ∀ o : S.Op, S.Res o) (c : S.Op → Nat) :
    AgentM S α → Nat → List (Event S) → Option α × List (Event S)
  | .ret a, _, log => (some a, log)
  | .tau _, 0, log => (none, log)
  | .tau t, n + 1, log => runMeteredLogged env c t n log
  | .vis o k, n, log =>
      if c o ≤ n then
        let r := env o
        runMeteredLogged env c (k r) (n - c o) (log ++ [⟨o, r⟩])
      else
        (none, log)

/-- **L4⁻ dynamic safety**: even for completely uncertified plans without a `GasBound`,
    `runMeteredLogged` NEVER spends more than `budget` additional gas! -/
theorem runMeteredLogged_cost_le (env : ∀ o : S.Op, S.Res o) (c : S.Op → Nat)
    (t : AgentM S α) :
    ∀ (budget : Nat) (log : List (Event S)),
      traceCost c (runMeteredLogged env c t budget log).2 ≤ traceCost c log + budget := by
  induction t with
  | ret a =>
      intro budget log
      simp [runMeteredLogged]
  | tau t ih =>
      intro budget log
      cases budget with
      | zero => simp [runMeteredLogged]
      | succ n =>
          have h := ih n log
          simp only [runMeteredLogged]
          omega
  | vis o k ih =>
      intro budget log
      simp only [runMeteredLogged]
      split
      · rename_i hle
        have h := ih (env o) (budget - c o) (log ++ [⟨o, env o⟩])
        rw [traceCost_append] at h
        simp only [traceCost] at h
        omega
      · dsimp only
        omega

end AgentM

end IxDE.AgentM
