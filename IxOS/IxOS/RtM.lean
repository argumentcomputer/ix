import IxOS.Types

/-!
# Primitive IxOS Runtime-Interaction Monad (`IxOS.RtM`)

Exposes the living IxOS runtime to Ix/Lean programmers as a **kernel-pure algebraic
interaction monad** (modeled directly on `IxCC.Sys.Prog` rather than opaque `IO`):

1. **Direct-style `do` notation (`Monad RtM`, `LawfulMonad RtM`)**:
   Programmers write ordinary Lean `do`-blocks returning `RtM α` for monadic SIP
   entrypoints (while side-effect-free `.pure` entrypoints remain plain `A → B`).
2. **Manifestly productive `loop` node**:
   Long-lived services (shells, servers, drivers, supervisors) are total (`zero partial`)
   with a structurally recursive `head` reduction.
3. **Zero ambient authority**:
   Privileged runtime operations (`lookupEntry`, `loadCode`, `spawn`, `kill`, `io`)
   require explicit typed capability tokens (`LookupCap`, `LoadCap`, `SpawnCap`, `KillCap`,
   `IoCap`) checked both statically in Lean's type system and dynamically by `MonitorState.step`.
   Low-level slab allocation/release (`slabAlloc`/`slabFree`) remain invisible inside
   `IxCC`'s allocator fast path; programmers only see high-level `freeze`, `dropFrozen`,
   and zero-copy `sendFrozen` / `sendOwned` / `recv`.
4. **Dual lowering to native `.ixsip` code**:
   - Direct coroutine lowering compiles `RtM.call` to direct `call rel32` into the 9 fixed
     `StubId` trampolines inside the 2 GiB W^X code window;
   - `IxCC.Sys.Session` (X4) lowering compiles `RtM` to a pure `StepMachine` (`init` + `step`)
     with an empty stack at every runtime yield.
5. **Static operation confinement (`UsesOnly`)**:
   Proves at compile time which `RtOpTag` subset a monadic SIP can ever invoke.
-/

set_option autoImplicit false

namespace IxOS

/-! ## 1. Typed Zero-Copy Handles (Indexed by 256-Bit Ixon Type Address) -/

/-- Typed handle to a zero-copy read-only frozen pointer (`rc < 0`, `PF_R`) of type `ta`. -/
structure FrozenPtr (ta : Digest) where
  arena  : ArenaId
  offset : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Typed handle to a zero-copy exclusively writable (`!`) slab value of type `ta`. -/
structure OwnedPtr (ta : Digest) where
  slab   : SlabId
  offset : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Typed send-endpoint capability for channel `Chan ta`. -/
structure SendChan (ta : Digest) where
  id : ChanId
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Typed receive-endpoint capability for channel `Chan ta`. -/
structure RecvChan (ta : Digest) where
  id : ChanId
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-! ## 2. Primitive Runtime Operations (`RtOp`) & Typed Responses (`RtRes`) -/

/-- Coarse tag classifying every `RtOp` for static `UsesOnly` confinement proofs. -/
inductive RtOpTag where
  | self
  | yield
  | exit
  | freeze
  | dropFrozen
  | openChan
  | sendWord
  | sendFrozen
  | sendOwned
  | recv
  | closeChan
  | lookupEntry
  | loadCode
  | spawn
  | kill
  | io
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Primitive runtime error returned to a SIP on rejected operations. -/
abbrev RtErr := String

/-- Primitive runtime interaction requests issued by a monadic SIP to the living runtime. -/
inductive RtOp where
  | self
  | yield
  | exit        (code : UInt8)
  | freeze      (slab : SlabId) (typeAddr : Digest)
  | dropFrozen  (arena : ArenaId)
  | openChan    (receiver : SipId) (typeAddr : Digest) (cap : Nat)
  | sendWord    (cid : ChanId) (val : UInt64) (typeAddr : Digest)
  | sendFrozen  (cid : ChanId) (arena : ArenaId) (offset : Nat) (typeAddr : Digest)
  | sendOwned   (cid : ChanId) (slab : SlabId) (offset : Nat) (typeAddr : Digest)
  | recv        (cid : ChanId) (recvCls : Nat)
  | closeChan   (cid : ChanId)
  | lookupEntry (cap : LookupCap) (targetAddr : Digest)
  | loadCode    (cap : LoadCap) (mod : CodeModule)
  | spawn       (cap : SpawnCap) (targetAddr : Digest) (args : List SpawnArg)
                (fuelBudget : Nat) (stackBase : UInt64) (stackSize : Nat)
  | kill        (cap : KillCap) (target : SipId) (reason : KillReason)
  | io          (cap : IoCap) (tag : Nat) (bytes : List UInt8)
  deriving BEq, DecidableEq, Repr

/-- Extract the confinement tag of an `RtOp`. -/
def RtOp.tag : RtOp → RtOpTag
  | .self              => .self
  | .yield             => .yield
  | .exit _            => .exit
  | .freeze _ _        => .freeze
  | .dropFrozen _      => .dropFrozen
  | .openChan _ _ _    => .openChan
  | .sendWord _ _ _    => .sendWord
  | .sendFrozen _ _ _ _ => .sendFrozen
  | .sendOwned _ _ _ _ => .sendOwned
  | .recv _ _          => .recv
  | .closeChan _       => .closeChan
  | .lookupEntry _ _   => .lookupEntry
  | .loadCode _ _      => .loadCode
  | .spawn _ _ _ _ _ _ => .spawn
  | .kill _ _ _        => .kill
  | .io _ _ _          => .io

/-- Typed response returned by the living runtime for each `RtOp`. -/
def RtRes : RtOp → Type
  | .self              => SipId
  | .yield             => Unit
  | .exit _            => Empty
  | .freeze _ _        => Except RtErr ArenaId
  | .dropFrozen _      => Except RtErr Unit
  | .openChan _ _ _    => Except RtErr ChanId
  | .sendWord _ _ _    => Except RtErr Unit
  | .sendFrozen _ _ _ _ => Except RtErr Unit
  | .sendOwned _ _ _ _ => Except RtErr Unit
  | .recv _ _          => Except RtErr Payload
  | .closeChan _       => Except RtErr Unit
  | .lookupEntry _ _   => Option (CodeId × EntrySpec)
  | .loadCode _ _      => Except RtErr CodeId
  | .spawn _ _ _ _ _ _ => Except RtErr SipId
  | .kill _ _ _        => Except RtErr Unit
  | .io _ _ _          => Except RtErr (List UInt8)

/-! ## 3. Kernel-Pure Interaction Monad `RtM` (`Monad`, `LawfulMonad`, Productive `loop`) -/

/-- Kernel-pure interaction tree over `RtOp` with a manifestly productive `loop` node
(matching `IxCC.Sys.Prog`). Every `loop` iteration either exits immediately with
`done? s = some g` (continuing to `after g`) or emits one concrete `nextOp s` before
resuming `body s r`. -/
inductive RtM : Type → Type 1 where
  | ret  {α : Type} (a : α) : RtM α
  | call {α : Type} (op : RtOp) (k : RtRes op → RtM α) : RtM α
  | loop {α σ γ : Type} (init : σ)
      (done? : σ → Option γ)
      (nextOp : σ → RtOp)
      (body : (s : σ) → RtRes (nextOp s) → RtM (Sum σ γ))
      (after : γ → RtM α) : RtM α

namespace RtM

/-- Structurally recursive sequencing (`bind`), O(1) on `loop`. -/
def bind {α β : Type} : RtM α → (α → RtM β) → RtM β
  | .ret a, f => f a
  | .call op k, f => .call op (fun r => bind (k r) f)
  | .loop init done? nextOp body after, f =>
      .loop init done? nextOp body (fun g => bind (after g) f)

/-- Functorial `map`. -/
def map {α β : Type} (f : α → β) (p : RtM α) : RtM β :=
  bind p (fun a => .ret (f a))

instance : Monad RtM where
  pure := .ret
  bind := RtM.bind

theorem pure_bind {α β : Type} (a : α) (f : α → RtM β) :
    bind (.ret a) f = f a := rfl

theorem bind_pure {α : Type} : ∀ (p : RtM α), bind p .ret = p
  | .ret _ => rfl
  | .call op k => by
      simp only [bind]
      congr
      funext r
      exact bind_pure (k r)
  | .loop init done? nextOp body after => by
      simp only [bind]
      congr
      funext g
      exact bind_pure (after g)

theorem bind_assoc {α β γ : Type} :
    ∀ (p : RtM α) (f : α → RtM β) (g : β → RtM γ),
      bind (bind p f) g = bind p (fun a => bind (f a) g)
  | .ret _, _, _ => rfl
  | .call op k, f, g => by
      simp only [bind]
      congr
      funext r
      exact bind_assoc (k r) f g
  | .loop init done? nextOp body after, f, g => by
      simp only [bind]
      congr
      funext x
      exact bind_assoc (after x) f g

instance : LawfulMonad RtM := LawfulMonad.mk' RtM
  (id_map := fun p => bind_pure p)
  (pure_bind := fun a f => pure_bind a f)
  (bind_assoc := fun p f g => bind_assoc p f g)

/-! ## 4. Ergonomic Primitive Operations -/

def op (o : RtOp) : RtM (RtRes o) := .call o .ret

def self : RtM SipId := op .self
def yield : RtM Unit := op .yield
def exit (code : UInt8) : RtM Empty := op (.exit code)

def freeze {ta : Digest} (ptr : OwnedPtr ta) : RtM (Except RtErr (FrozenPtr ta)) := do
  match ← op (.freeze ptr.slab ta) with
  | .ok aid => pure (.ok { arena := aid, offset := ptr.offset })
  | .error e => pure (.error e)

def dropFrozen {ta : Digest} (ptr : FrozenPtr ta) : RtM (Except RtErr Unit) :=
  op (.dropFrozen ptr.arena)

def openChan (ta : Digest) (receiver : SipId) (cap : Nat) :
    RtM (Except RtErr (SendChan ta × RecvChan ta)) := do
  match ← op (.openChan receiver ta cap) with
  | .ok cid => pure (.ok ({ id := cid }, { id := cid }))
  | .error e => pure (.error e)

def sendWord {ta : Digest} (ch : SendChan ta) (val : UInt64) : RtM (Except RtErr Unit) :=
  op (.sendWord ch.id val ta)

def sendFrozen {ta : Digest} (ch : SendChan ta) (ptr : FrozenPtr ta) : RtM (Except RtErr Unit) :=
  op (.sendFrozen ch.id ptr.arena ptr.offset ta)

def sendOwned {ta : Digest} (ch : SendChan ta) (ptr : OwnedPtr ta) : RtM (Except RtErr Unit) :=
  op (.sendOwned ch.id ptr.slab ptr.offset ta)

def recv {ta : Digest} (ch : RecvChan ta) (recvCls : Nat := 1) : RtM (Except RtErr Payload) :=
  op (.recv ch.id recvCls)

def closeChan (cid : ChanId) : RtM (Except RtErr Unit) :=
  op (.closeChan cid)

def lookupEntry (cap : LookupCap) (targetAddr : Digest) : RtM (Option (CodeId × EntrySpec)) :=
  op (.lookupEntry cap targetAddr)

def loadCode (cap : LoadCap) (mod : CodeModule) : RtM (Except RtErr CodeId) :=
  op (.loadCode cap mod)

def spawn (cap : SpawnCap) (targetAddr : Digest) (args : List SpawnArg)
    (fuelBudget : Nat := 1000) (stackBase : UInt64 := 0xFFFF880000000000)
    (stackSize : Nat := 4096) : RtM (Except RtErr SipId) :=
  op (.spawn cap targetAddr args fuelBudget stackBase stackSize)

def kill (cap : KillCap) (target : SipId) (reason : KillReason := .monitorKill) :
    RtM (Except RtErr Unit) :=
  op (.kill cap target reason)

def io (cap : IoCap) (tag : Nat) (bytes : List UInt8) : RtM (Except RtErr (List UInt8)) :=
  op (.io cap tag bytes)

/-! ## 5. Single-Step Head Reduction & Static Operation Confinement (`UsesOnly`) -/

/-- Result of reducing an `RtM α` program to its next observable interaction with the
living runtime (zero `partial`, zero fuel). -/
inductive StepHead (α : Type) : Type 1 where
  | done    (val : α) : StepHead α
  | request (op : RtOp) (k : RtRes op → RtM α) : StepHead α

/-- Structurally recursive reduction of `RtM α` to either completion or its next `RtOp`. -/
def head {α : Type} : RtM α → StepHead α
  | .ret a => .done a
  | .call op k => .request op k
  | .loop init done? nextOp body after =>
      match done? init with
      | some g => head (after g)
      | none =>
        .request (nextOp init) fun r =>
          bind (body init r) fun
            | .inl s' => .loop s' done? nextOp body after
            | .inr g  => after g

/-- Static confinement predicate: every `RtOp` reachable anywhere in `p` has its tag inside
`allowed`. -/
def UsesOnly (allowed : RtOpTag → Prop) : {α : Type} → RtM α → Prop
  | _, .ret _ => True
  | _, .call op k => allowed op.tag ∧ ∀ r, UsesOnly allowed (k r)
  | _, .loop _ _ nextOp body after =>
      (∀ s, allowed (nextOp s).tag) ∧
      (∀ s r, UsesOnly allowed (body s r)) ∧
      (∀ g, UsesOnly allowed (after g))

theorem bind_usesOnly {allowed : RtOpTag → Prop} {α β : Type}
    {p : RtM α} {f : α → RtM β}
    (hp : UsesOnly allowed p) (hf : ∀ a, UsesOnly allowed (f a)) :
    UsesOnly allowed (bind p f) := by
  induction p with
  | ret a => exact hf a
  | call op k ih => exact ⟨hp.1, fun r => ih r (hp.2 r) hf⟩
  | loop init done? nextOp body after _ ihAfter =>
    exact ⟨hp.1, hp.2.1, fun g => ihAfter g (hp.2.2 g) hf⟩

/-- **Head Confinement (`head_usesOnly`)**:
if `p` satisfies `UsesOnly allowed`, then whenever `head p` emits an `RtOp`, that op's tag
lies in `allowed` and every continuation state preserves `UsesOnly allowed`. -/
theorem head_usesOnly {allowed : RtOpTag → Prop} {α : Type} :
    ∀ {p : RtM α}, UsesOnly allowed p →
      match head p with
      | .done _ => True
      | .request op k => allowed op.tag ∧ ∀ r, UsesOnly allowed (k r)
  | .ret _, _ => trivial
  | .call _ _, hp => hp
  | .loop init done? nextOp body after, hp => by
      unfold head
      cases hd : done? init with
      | some g =>
        exact head_usesOnly (hp.2.2 g)
      | none =>
        refine ⟨hp.1 init, fun r => ?_⟩
        exact bind_usesOnly (hp.2.1 init r) (fun res => by
          cases res with
          | inl s' => exact hp
          | inr g  => exact hp.2.2 g)

/-! ## 6. Universe-0 (`Type 0`) `RtStepMachine` & `RtPureStep` (`IxCC` Compilation Layer)

Mirrors `IxCC.Sys.Prog`'s universe-0 `StepMachine` / `PureStep` compilation architecture:
`RtM` lives in `Type 1` (for ergonomic higher-order `do`-notation continuations), while
`RtStepMachine S` and `RtPureStep S` live strictly in `Type 0` (zero closures, zero `Type 1`),
making them directly compilable by `IxCC` with an empty SIP stack at every yield point. -/

/-- Universe-0 platform answer delivered by the living IxOS runtime to an `RtStepMachine`. -/
inductive RtAnswer where
  | sipId     (sid : SipId)
  | unit
  | okArena   (aid : ArenaId)
  | okChan    (cid : ChanId)
  | okPayload (p : Payload)
  | okCode    (cid : CodeId)
  | okEntry   (found : Option (CodeId × EntrySpec))
  | okBytes   (bs : List UInt8)
  | err       (msg : RtErr)
  deriving BEq, DecidableEq, Repr

/-- Decode a first-order `RtAnswer` into the typed response `RtRes op` expected by `op`. -/
def RtAnswer.decode : (op : RtOp) → RtAnswer → Option (RtRes op)
  | .self,              .sipId sid   => some sid
  | .yield,             .unit        => some ()
  | .exit _,            _            => none
  | .freeze _ _,        .okArena a   => some (.ok a)
  | .freeze _ _,        .err e       => some (.error e)
  | .dropFrozen _,      .unit        => some (.ok ())
  | .dropFrozen _,      .err e       => some (.error e)
  | .openChan _ _ _,    .okChan c    => some (.ok c)
  | .openChan _ _ _,    .err e       => some (.error e)
  | .sendWord _ _ _,    .unit        => some (.ok ())
  | .sendWord _ _ _,    .err e       => some (.error e)
  | .sendFrozen _ _ _ _,.unit        => some (.ok ())
  | .sendFrozen _ _ _ _,.err e       => some (.error e)
  | .sendOwned _ _ _ _, .unit        => some (.ok ())
  | .sendOwned _ _ _ _, .err e       => some (.error e)
  | .recv _ _,          .okPayload p => some (.ok p)
  | .recv _ _,          .err e       => some (.error e)
  | .closeChan _,       .unit        => some (.ok ())
  | .closeChan _,       .err e       => some (.error e)
  | .lookupEntry _ _,   .okEntry res => some res
  | .loadCode _ _,      .okCode cid  => some (.ok cid)
  | .loadCode _ _,      .err e       => some (.error e)
  | .spawn _ _ _ _ _ _, .sipId sid   => some (.ok sid)
  | .spawn _ _ _ _ _ _, .err e       => some (.error e)
  | .kill _ _ _,        .unit        => some (.ok ())
  | .kill _ _ _,        .err e       => some (.error e)
  | .io _ _ _,          .okBytes bs  => some (.ok bs)
  | .io _ _ _,          .err e       => some (.error e)
  | _,                  _            => none

/-- Observable universe-0 action emitted by an `RtM Unit` trace or `RtStepMachine`. -/
inductive RtAction where
  | done
  | request   (op : RtOp)
  | badAnswer (op : RtOp) (got : RtAnswer)
  deriving BEq, DecidableEq, Repr

/-- Exact kernel-pure trace semantics of `RtM Unit` over a list of runtime answers. -/
def next (p : RtM Unit) : List RtAnswer → RtAction
  | [] =>
      match head p with
      | .done () => .done
      | .request op _ => .request op
  | ans :: rest =>
      match head p with
      | .done () => .done
      | .request op k =>
          match RtAnswer.decode op ans with
          | some r => next (k r) rest
          | none   => .badAnswer op ans

/-- **Universe-0 (`Type 0`) IxOS StepMachine** over an algebraic heap state `S : Type`.
Zero `Type 1` quantifiers and zero closures in `S`, so `observe` and `step` compile
directly through `IxCC` with an empty SIP stack between yields. -/
structure RtStepMachine (S : Type) : Type where
  init    : S
  observe : S → RtAction
  step    : S → RtAnswer → Option S

/-- Run a universe-0 `RtStepMachine S` over a list of runtime answers. -/
def RtStepMachine.run {S : Type} (m : RtStepMachine S) (s : S) : List RtAnswer → RtAction
  | [] => m.observe s
  | ans :: rest =>
      match m.observe s with
      | .done => .done
      | .badAnswer op got => .badAnswer op got
      | .request op =>
          match m.step s ans with
          | some s' => m.run s' rest
          | none    => .badAnswer op ans

/-- **General bisimulation theorem (`RtStepMachine.simulates_next`)**:
any simulation relation `R : S → RtM Unit → Prop` preserved by one head step guarantees
that `m.run s answers = RtM.next p answers` for EVERY answer list `answers`. -/
theorem RtStepMachine.simulates_next {S : Type} (m : RtStepMachine S) (R : S → RtM Unit → Prop)
    (hDone : ∀ s p, R s p → RtM.head p = .done () → m.observe s = .done)
    (hReq : ∀ s p op k, R s p → RtM.head p = .request op k →
      m.observe s = .request op ∧
      ∀ ans,
        match RtAnswer.decode op ans with
        | some r => ∃ s', m.step s ans = some s' ∧ R s' (k r)
        | none   => m.step s ans = none)
    {s : S} {p : RtM Unit} (hR : R s p) (answers : List RtAnswer) :
    m.run s answers = RtM.next p answers := by
  induction answers generalizing s p with
  | nil =>
      simp only [RtStepMachine.run, RtM.next]
      cases hh : RtM.head p with
      | done u =>
          cases u
          exact hDone s p hR hh
      | request op k =>
          exact (hReq s p op k hR hh).1
  | cons ans rest ih =>
      simp only [RtStepMachine.run, RtM.next]
      cases hh : RtM.head p with
      | done u =>
          cases u
          rw [hDone s p hR hh]
      | request op k =>
          have ⟨hobs, hstep⟩ := hReq s p op k hR hh
          rw [hobs]
          have hs := hstep ans
          cases hd : RtAnswer.decode op ans with
          | none =>
              simp only [hd] at hs ⊢
              simp [hs]
          | some r =>
              simp only [hd] at hs ⊢
              obtain ⟨s', hs', hR'⟩ := hs
              simp only [hs']
              exact ih hR'

/-- Universe-0 (`Type 0`) sans-IO step system over `RtOp` that canonically generates BOTH
a directly `IxCC`-compilable `RtStepMachine S` and an equivalent `RtM Unit` program. -/
structure RtPureStep (S : Type) : Type where
  init    : S
  isDone  : S → Bool
  nextOp  : S → RtOp
  advance : (s : S) → RtRes (nextOp s) → S

/-- Lower an `RtPureStep S` into a universe-0 `RtStepMachine S`. -/
def RtPureStep.toStepMachine {S : Type} (ps : RtPureStep S) : RtStepMachine S where
  init := ps.init
  observe s := if ps.isDone s then .done else .request (ps.nextOp s)
  step s ans :=
    if ps.isDone s then none
    else (RtAnswer.decode (ps.nextOp s) ans).map (ps.advance s)

/-- Embed an `RtPureStep S` into `RtM Unit` via productive `RtM.loop`. -/
def RtPureStep.toRtMFrom {S : Type} (ps : RtPureStep S) (s : S) : RtM Unit :=
  .loop s
    (fun st => if ps.isDone st then some () else none)
    ps.nextOp
    (fun st r => .ret (.inl (ps.advance st r)))
    .ret

def RtPureStep.toRtM {S : Type} (ps : RtPureStep S) : RtM Unit :=
  ps.toRtMFrom ps.init

/-- **Canonical Lowering Correctness (`RtPureStep.toStepMachine_eq_next`)**:
every universe-0 `RtPureStep S` step machine produces the exact same `RtAction` trace as
`RtM.next ps.toRtM` on every answer sequence. -/
theorem RtPureStep.toStepMachine_eq_next {S : Type} (ps : RtPureStep S)
    (answers : List RtAnswer) :
    ps.toStepMachine.run ps.init answers = RtM.next ps.toRtM answers := by
  let R : S → RtM Unit → Prop := fun s p => p = ps.toRtMFrom s
  apply RtStepMachine.simulates_next ps.toStepMachine R
  · intro s p hR hh
    subst hR
    simp only [RtPureStep.toRtMFrom, RtM.head] at hh
    cases hd : ps.isDone s with
    | true => simp [RtPureStep.toStepMachine, hd]
    | false => simp [hd] at hh
  · intro s p op k hR hh
    subst hR
    simp only [RtPureStep.toRtMFrom, RtM.head] at hh
    cases hd : ps.isDone s with
    | true => simp [hd] at hh
    | false =>
        simp only [hd] at hh
        cases hh
        refine ⟨by simp [RtPureStep.toStepMachine, hd], fun ans => ?_⟩
        simp only [RtPureStep.toStepMachine, hd]
        cases hdec : RtAnswer.decode (ps.nextOp s) ans with
        | none => rfl
        | some r =>
            refine ⟨ps.advance s r, rfl, ?_⟩
            rfl
  · rfl

/-! ## 7. Packed Numeric `StepMachine` ABI (`IxCC.Exe.Machine` Compatible + IxOS Extensions)

Matches `IxCC.Exe.Machine`'s packed word ABI (`w = nextState * 2048 + req`, with tagged odd
`Nat` word `2 * w + 1` returned in `rdx`) bit-for-bit on request kinds `0..3` (`arg`, `write 1`,
`write 2`, `exit`), and assigns the reserved kinds `4..5` to IxOS `read` and cooperative `yield`.
This lets any `ixcc`-compiled Lean numeric `StepMachine` (`step : Nat → Nat → Nat`) execute
natively as an `.monadicStep` `.ixsip` inside `ixosd` without modifying `IxCC`. -/

/-- Packed request span (`2048 = 8 kinds × 256 payload bytes`), matching `IxCC.Exe.Machine`. -/
def stepRequestSpan : Nat := 2048

/-- First-order requests encoded in the low 11 bits of a `.monadicStep` result word:
- `0`: `arg` (next spawn argument byte)
- `1`: `write 1 byte` (stdout)
- `2`: `write 2 byte` (stderr)
- `3`: `exit code`
- `4`: `read` (next stdin byte; yields on `-EAGAIN`)
- `5`: `yield` (cooperative `ixos_yield`)
- `6`: `rtOp op` (zero-copy IPC / lookup / spawn / load / kill sub-command `op < 256`)
- `7`: `bufPut byte` (append `byte < 256` into this SIP's 64 KiB outbound staging slab) -/
inductive StepReq where
  | arg
  | write  (fd byte : Nat)
  | exit   (code : Nat)
  | read
  | yield
  | rtOp   (op : Nat)
  | bufPut (byte : Nat)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Encode a `StepReq` into `[0, 2048)`. -/
def StepReq.encode : StepReq → Nat
  | .arg        => 0
  | .write fd b => (if fd = 2 then 2 else 1) + 8 * b
  | .exit c     => 3 + 8 * c
  | .read       => 4
  | .yield      => 5
  | .rtOp op    => 6 + 8 * op
  | .bufPut b   => 7 + 8 * b

/-- Decode the low 11-bit request field `r < 2048` into a `StepReq`. -/
def StepReq.decode (r : Nat) : Option StepReq :=
  match r % 8 with
  | 0 => if r / 8 = 0 then some .arg else none
  | 1 => some (.write 1 (r / 8))
  | 2 => some (.write 2 (r / 8))
  | 3 => some (.exit (r / 8))
  | 4 => if r / 8 = 0 then some .read else none
  | 5 => if r / 8 = 0 then some .yield else none
  | 6 => some (.rtOp (r / 8))
  | 7 => some (.bufPut (r / 8))
  | _ => none

/-- Validity predicate for packed `StepReq` payloads. -/
def StepReq.Valid : StepReq → Prop
  | .arg        => True
  | .write fd b => (fd = 1 ∨ fd = 2) ∧ b < 256
  | .exit c     => c < 256
  | .read       => True
  | .yield      => True
  | .rtOp op    => op < 256
  | .bufPut b   => b < 256

theorem StepReq.decode_encode {q : StepReq} (hq : q.Valid) :
    StepReq.decode q.encode = some q := by
  cases q with
  | arg   => rfl
  | read  => rfl
  | yield => rfl
  | write fd b =>
      obtain ⟨hfd | hfd, _⟩ := hq <;> subst hfd <;> simp [encode, decode] <;> omega
  | exit c =>
      simp [encode, decode]; omega
  | rtOp op =>
      simp [encode, decode]; omega
  | bufPut b =>
      simp [encode, decode]; omega

theorem StepReq.encode_lt {q : StepReq} (hq : q.Valid) :
    q.encode < stepRequestSpan := by
  cases q with
  | arg   => decide
  | read  => decide
  | yield => decide
  | write fd b =>
      obtain ⟨hfd | hfd, hb⟩ := hq <;> subst hfd <;> simp [encode, stepRequestSpan] <;> omega
  | exit c =>
      simp only [Valid] at hq
      simp only [encode, stepRequestSpan]; omega
  | rtOp op =>
      simp only [Valid] at hq
      simp only [encode, stepRequestSpan]; omega
  | bufPut b =>
      simp only [Valid] at hq
      simp only [encode, stepRequestSpan]; omega

end RtM

end IxOS
