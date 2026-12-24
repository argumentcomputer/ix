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

end RtM

end IxOS
