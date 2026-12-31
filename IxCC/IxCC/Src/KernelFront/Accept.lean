import IxCC.Ixon.V3.Env
import IxCC.Src.KernelFront.Order
import IxCK.Kernel.Admission.Tier
import IxCK.Resource.Check

/-! # Acceptance of an environment by the certified kernel

The kernel front end's first step: the environment IxCC decoded
(`V3.decodeAnonymousEnv`, IxCC's framing of the `.ixe` envelope, which the
kernel package does not frame) is handed, record for record and byte for byte,
to the certified kernel's tiered entry, which authenticates, reads, checks and
installs it:

    role-bound envelope → records and blobs by address, the binding section
      → the artifact's prelude records, the check order (`Order`, untrusted)
      → `Ix.Kernel.Admission.checkBytesTieredUsing`:
          byte admission of every record, the role table's admission,
          canonical decoding, the partition into logical and tier records,
          `checkConstantsWith` (the kernel's reader and the verified fold
          `Ix.Kernel.Cached.checkDecls .verified`) over the logical records,
          the typing tier over the `partial` and `unsafe` definitions

The tiered entry is the whole-artifact entry `ix check-lean` admits a
role-bound artifact with: a closure Lean's compiler wrote holds `partial` and
`unsafe` definitions (the compiler's companions of other definitions), which
the logical entry alone (`checkBytesWith`) declines. Its logical part is
`checkConstantsWith` unchanged, so every theorem about that entry applies to
the logical environment as stated (`Ix.Kernel.Admission.checkConstantsTiered_ok`:
the reading's fidelity, a model, a strong model through
`Ix.Kernel.Cached.checkDecls_strongModel`); the tier constants are typed with
every tier constant opaque and are absent from the logical environment, and no
logical record names one (the entry's fence). IxCC's own policy then refuses a
program that reaches a tier constant (`Src.Admit`, codes `partial` and
`unsafe`).

The hash is IxCC's pure BLAKE3 (`hash`), the function IxCC authenticates with;
the prelude is the artifact's own records of the prelude roles, read by the
kernel's reader under the artifact's table, as `ix check-lean` admits an
artifact; the limits are IxCC's decoder's caps (`defaultLimits`), so the
entry's batch limits never refuse what ingress let through.

The entry and the reading take the artifact's own reducibility hints
(`HintTable.of`: the envelope's hints section, a block member's hint looked up
under its projection record's address, as `ix check-lean` passes them). Hints
are advice about the order in which conversion unfolds definitions: every
theorem of the entry holds for every hint function, so no guarantee depends on
their being right, but the kernel's work does. Without them the kernel's reader
computes every height itself and has no `abbrev`, and a conversion Lean's kernel
closes in a millisecond can take time exponential in a literal's size
(`IxCC/plans/aiur-backend/KERNEL-NOTES.md`, section 10). The kernel can decline
on fuel under one hint function and accept under another, so a verdict is about
the artifact as stored, hints section included.

Besides the entry's verdict the front end keeps the reader's declarations of
the logical records and the tier reader's declarations of the tier records
(`Accepted.decls`, `Accepted.tierDecls`): the reading the annotator asks the
kernel about. They are the reader's output on the same inputs as the entry's
(`Accepted.read`, `Accepted.tierRead`).

Only role-bound environments are accepted: the kernel admits a closure only
under a role table. A closure the kernel declines or rejects is refused with
the kernel's reason (`Refusal`). -/

namespace IxCC.Src.KernelFront

open Ix.Kernel (ConstRef Role)

/-- The kernel entry's content hash: IxCC's pure `B2M16`
(`IxCC.Ixon.Address.b2m16Pure`), with the kernel's 64-byte address type. -/
def hash (bytes : ByteArray) : KAddr := ⟨(Ixon.Address.b2m16Pure bytes).hash⟩

/-- The kernel's address of one of IxCC's. -/
def kaddr (a : Ixon.Address) : KAddr := ⟨a.hash⟩

/-- The entry's batch limits: IxCC's decoder's caps (16,384 constants and as
many blobs, 16 MiB in all, 1 MiB per record, its universe-node budget, depth
16,384 and the default level budget), so a closure IxCC's ingress read passes
the entry's preflight. -/
def defaultLimits : Ix.Kernel.Admission.Limits :=
  { maxRecords := 16384, maxBlobs := 16384, maxTotalBytes := 16 * 1024 * 1024,
    maxRecordBytes := 1024 * 1024, maxRecordUnivNodes := Ixon.V3.univNodeLimit,
    maxDepth := 16384, workers := none, levelBudget := Ix.Kernel.Level.defaultLevelBudget }

/-- Where the front end refused an environment. -/
inductive Stage where
  /-- the envelope is not role-bound -/
  | envelope
  /-- byte admission or decoding -/
  | bytes
  /-- the role table's admission -/
  | binding
  /-- the table binds a role to no member of the closure, or a member twice;
  or the prepared inputs are not the envelope's -/
  | coverage
  /-- the artifact's prelude records -/
  | prelude
  /-- the kernel's reader -/
  | read
  /-- the verified fold, the fence or the typing tier -/
  | kernel
  /-- the N5 resource mode checker hook -/
  | modeCheck
  deriving Repr, BEq, Inhabited

def Stage.word : Stage → String
  | .envelope => "envelope" | .bytes => "bytes" | .binding => "binding"
  | .coverage => "coverage" | .prelude => "prelude" | .read => "read" | .kernel => "kernel"
  | .modeCheck => "mode-check"

/-- The kernel's declines of policy, not of typing: the artifact uses
`sorryAx` (the kernel installs nothing for it), uses a `specVersion = 4`
inert compiler-trust constant (`Lean.trustCompiler`, `Lean.ofReduceBool`,
`Lean.ofReduceNat`, `Lean.reduceBool`, `Lean.reduceNat`), or holds an axiom
other than `propext`, `Classical.choice` and `Quot.sound`. Each is reported via
`CheckError.notImplemented`, told apart by the leading prose part of its
structured message (`MsgPart.text`), not by the rendered line. -/
inductive PolicyDecline where
  | sorryAx
  | nonStandardAxiom
  | compilerTrust
  deriving Repr, BEq, Inhabited

/-- The policy decline a kernel failure is, if it is one. -/
def policyOf : Ix.Kernel.CheckError .anon → Option PolicyDecline
  | .notImplemented (.text s _ :: _) =>
    if s.startsWith "use of the sorryAx axiom" then some .sorryAx
    else if s.startsWith "non-standard axiom" then some .nonStandardAxiom
    else if s.startsWith "use of compiler-trust constant" ||
        s.startsWith "use of a compiler-trust constant" then some .compilerTrust
    else none
  | _ => none

/-- A refusal, with the kernel's own classification where it gave one
(`Ix.Kernel.Admission.TierError.outcome`: a reject where the input is shown
wrong, a decline otherwise), and the record it names where the kernel's error
names one by address or by its position among the records (for the census;
an error at a declaration of the logical fold names a declaration, not a
record). -/
structure Refusal where
  stage : Stage
  outcome : Option Ix.Kernel.Admission.Outcome := none
  message : String
  record : Option KAddr := none
  /-- The kernel's policy decline, if the refusal is one (`policyOf`). -/
  policy : Option PolicyDecline := none
  /-- The limit the refusal is a decline by, if it is one (`Admission.Error.limit`): a setting
  raises it (`ixcc`'s `--max-*` and `IX_KERNEL_*`, exit 6). -/
  limit : Option Ix.Kernel.Admission.Resource := none
  deriving Inhabited

def Refusal.render (r : Refusal) : String :=
  let o := match r.outcome with
    | some .rejected => " (rejected)"
    | some .declined => " (declined)"
    | none => ""
  s!"kernel front end, {r.stage.word}{o}: {r.message}"

/-- A plain-words line for the kernel's two policy declines, which `ixcc` prints
after the kernel's own line. -/
def PolicyDecline.explain : PolicyDecline → String
  | .sorryAx =>
    "the artifact holds a use of `sorry` (`sorryAx`) somewhere among its records; the certified \
    kernel accepts an artifact only whole, so every root of it is refused, reached or not \
    (IxCC/docs/compile-boundary.md, \"What ingress refuses, and how\")"
  | .nonStandardAxiom =>
    "the artifact holds an axiom other than `propext`, `Classical.choice` and `Quot.sound` \
    somewhere among its records; the certified kernel accepts an artifact only whole, so \
    every root of it is refused, reached or not (IxCC/docs/compile-boundary.md, \"What \
    ingress refuses, and how\")"
  | .compilerTrust =>
    "the artifact uses a compiler-trust constant (`Lean.trustCompiler`, `Lean.ofReduceBool`, \
    `Lean.ofReduceNat`, `Lean.reduceBool`, or `Lean.reduceNat`) somewhere among its records; \
    native compiler evaluation is outside the certified theory, so the kernel tolerates those \
    roles only as unused declarations (IxCC/docs/compile-boundary.md, \"What ingress refuses, \
    and how\")"

/-- The refusal as ingress reports it: the kernel's line, and for a policy
decline one more line in plain words (`PolicyDecline.explain`). -/
def Refusal.report (r : Refusal) : String :=
  match r.policy with
  | some p => r.render ++ "\n" ++ p.explain
  | none => r.render

instance : ToString Refusal := ⟨Refusal.render⟩

/-- Whether a kernel failure is a decline by the level budget (`Cached.levelBudgetPrefix`). -/
def limitOfCheckError : Ix.Kernel.CheckError .anon → Option Ix.Kernel.Admission.Resource
  | .internal m =>
    if m.any (fun | .text p _ => p == Ix.Kernel.Cached.levelBudgetPrefix | _ => false) then
      some .levelBudget
    else none
  | _ => none

/-- A logical entry's failure as a refusal. -/
def Refusal.ofError (e : Ix.Kernel.Admission.Error) : Refusal :=
  let stage : Stage := match e with
    | .limit _ | .duplicate .. | .mismatch .. | .decode .. | .levels .. => .bytes
    | .binding _ | .unpinned .. => .binding
    | .prelude _ | .preludeCopy => .prelude
    | .read .. => .read
    | .kernel .. | .axiomRoleUnbound _ => .kernel
  let record : Option KAddr := match e with
    | .duplicate _ _ a | .mismatch _ _ a | .decode _ a _ | .levels _ a _ => some a
    | _ => none
  let policy : Option PolicyDecline := match e with
    | .kernel ce _ => policyOf ce
    | _ => none
  let limit : Option Ix.Kernel.Admission.Resource := match e with
    | .limit r => some r
    | .kernel ce _ => limitOfCheckError ce
    | _ => none
  { stage, outcome := some e.outcome, message := toString e, record, policy, limit }

/-- A tiered entry's failure as a refusal, a record position read back to the
record's address. -/
def Refusal.ofTierError (records : Ix.Kernel.Admission.Records)
    (e : Ix.Kernel.Admission.TierError) : Refusal :=
  let at_ (i : Nat) : String := match records[i]? with
    | some (a, _) => s!" (record {a})"
    | none => ""
  match e with
  | .entry e' => { Refusal.ofError e' with outcome := some e.outcome }
  | .fence a _ => { stage := .kernel, outcome := some e.outcome, message := toString e, record := some a }
  | .read i _ => { stage := .read, outcome := some e.outcome, message := toString e ++ at_ i,
                   record := records[i]?.map (·.1) }
  | .tier ce i => { stage := .kernel, outcome := some e.outcome, message := toString e ++ at_ i,
                     record := records[i]?.map (·.1), policy := policyOf ce,
                     limit := limitOfCheckError ce }

/-- The closure's records and blobs by address, sorted, in the kernel's types. -/
def recordsOf (env : Ixon.V3.Env) : Array (KAddr × ByteArray) :=
  (env.consts.toArray.map fun (a, b) => (kaddr a, b)).qsort fun x y => x.1.cmpBytes y.1 == .lt

def blobsOf (env : Ixon.V3.Env) : List (KAddr × ByteArray) :=
  ((env.blobs.toArray.map fun (a, b) => (kaddr a, b)).qsort fun x y => x.1.cmpBytes y.1 == .lt).toList

/-- The records sorted by address, as `recordsOf` gives them: what the
acceptance compares the ordered records with. -/
def sortRecords (records : List (KAddr × ByteArray)) : List (KAddr × ByteArray) :=
  (records.toArray.qsort fun x y => x.1.cmpBytes y.1 == .lt).toList

/-- A hint as the envelope's hints section codes it: `0` opaque, `1` abbrev,
`2 + h` regular at height `h` (`IxCC.Ixon.V3.Env.hints`). -/
def hintOfCode (h : UInt64) : Ix.Kernel.ReducibilityHint :=
  if h == 0 then .opaque else if h == 1 then .abbrev else .regular (h.toNat - 2)

/-- **The artifact's reducibility hints, as the kernel's entries take them**:
the hints section by address, and the address a block member's hint is
recorded under, its projection record's (the compiler records a hint per named
constant, and a member of a block is named by its projection). Built once per
artifact; `lookup` is two probes. -/
structure HintTable where
  projAt : Std.HashMap (ConstRef KAddr) KAddr := {}
  hints : Std.HashMap KAddr Ix.Kernel.ReducibilityHint := {}
  deriving Inhabited

/-- The hint table of an artifact: its hints section (`hints`) and its records
decoded (`constants`), the projection records naming the block members. -/
def HintTable.of (hints : Array (Ixon.Address × UInt64)) (constants : List (KAddr × KConstant)) :
    HintTable :=
  { projAt := constants.foldl (fun m (a, c) =>
      match c.info with
      | .dPrj q => m.insert (.member q.block q.idx.toNat) a
      | _ => m) {}
    hints := hints.foldl (fun m (a, h) => m.insert (kaddr a) (hintOfCode h)) {} }

/-- The hint the entry is given for a constant reference: the one recorded
under the member's projection record, or under the block's own address. -/
def HintTable.lookup (t : HintTable) (r : ConstRef KAddr) : Option Ix.Kernel.ReducibilityHint :=
  t.hints[(t.projAt[r]?).getD r.block]?

/-- The prelude source the entry is given: the artifact's own prelude. -/
def preludeSource (pre : Ix.Kernel.Reader.Prelude .anon) :
    Ix.Kernel.RoleTable → Except String (Ix.Kernel.Reader.Prelude .anon) :=
  fun _ => .ok pre

/-- What the kernel accepted: the entry's inputs in the order they were
supplied, its verdict, and the reading the annotator asks the kernel about,
with the runs that produced them. -/
structure Accepted where
  binding : Ix.Kernel.Admission.Binding
  table : Ix.Kernel.RoleTable
  pre : Ix.Kernel.Reader.Prelude .anon
  limits : Ix.Kernel.Admission.Limits
  /-- The closure's records, in check order. -/
  records : Ix.Kernel.Admission.Records
  blobs : Ix.Kernel.Ingress.Blobs
  /-- The reducibility hints the entry and the reading ran with: the
  artifact's own (`HintTable.of`, `AcceptedFrom`). -/
  hints : HintTable
  /-- The logical environment the entry installed. -/
  env : Ix.Kernel.Env .anon
  /-- The tier constants (the `partial` and `unsafe` definitions), typed. -/
  tier : List (Ix.Kernel.Tier.TierConst .anon)
  /-- **The entry's accept.** -/
  accepted : Ix.Kernel.Admission.checkBytesTieredUsing (preludeSource pre) hash binding limits
    records blobs hints.lookup = .ok (env, tier)
  /-- Untrusted `(definition, equation theorem)` pairs from the sidecar's `eqn` proposals, from
  which `resourceModeCheck` binds its run table (`runTableOf`); empty, recursion is read through
  the kernel's recursors. -/
  eqns : List (KAddr × KAddr) := []
  /-- The records, decoded by the kernel's canonical decoder, in check order. -/
  constants : List (KAddr × KConstant)
  decoded : Ix.Kernel.Admission.decodeWithin limits records = .ok constants
  /-- The reader's declarations of the logical records, behind the prelude:
  what the fold ran over. -/
  evidence : Ix.Kernel.Evidences .anon
  readDecls : Array (Ix.Kernel.Declaration .anon)
  read : Ix.Kernel.Admission.readStream hash table pre
    (Ix.Kernel.Admission.partitionTier constants).1 blobs hints.lookup = .ok (evidence, readDecls)
  /-- The tier reader's declarations of the tier records. -/
  tierDecls : Array (Nat × Ix.Kernel.Tier.TierDecl .anon)
  tierRead : Ix.Kernel.Admission.readTier
    (Ix.Kernel.Admission.streamContext hash table pre constants blobs hints.lookup)
    (Ix.Kernel.Admission.partitionTier constants).2 = .ok tierDecls

/-- The declarations the fold ran over: the reader's, behind the prelude. -/
def Accepted.decls (a : Accepted) : Array (Ix.Kernel.Declaration .anon) :=
  Ix.Kernel.Frontend.preparePrelude a.pre.ix a.readDecls

/-- The reader's context for the accepted records: the stores, the role
bindings and the keys the reading gave every reference
(`Ix.Kernel.Admission.streamContext`, as the entry builds it for the tier
reader). -/
def Accepted.ctx (a : Accepted) : Ix.Kernel.Reader.Ctx .anon :=
  Ix.Kernel.Admission.streamContext hash a.table a.pre a.constants a.blobs a.hints.lookup

/-! ## Bounded-chunk parallel helpers (provably equal to their sequential specs) -/

/-- Evaluate `f` on bounded consecutive chunks of `xs` via `Task.spawn` and
flatten in input order. Falls back to sequential `Array.map` on tiny arrays. -/
def parMap {α β : Type} (width : Nat) (f : α → β) (xs : Array α) : Array β :=
  if xs.size < 32 then xs.map f
  else
    let width := max 1 width
    let n := xs.size
    let size := (n + width - 1) / width
    let chunks := if size == 0 then 0 else (n + size - 1) / size
    (((Array.range chunks).map fun c => Task.spawn fun _ =>
      (xs.extract (c * size) ((c + 1) * size)).map f).map Task.get).flatten

private theorem slices_flatten {α : Type} (xs : Array α) (s : Nat) :
    ∀ k, ((Array.range k).map fun c => xs.extract (c * s) ((c + 1) * s)).flatten =
      xs.extract 0 (k * s) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Array.range_succ, Array.map_append, Array.flatten_append, ih]
    rw [show ((#[k] : Array Nat).map fun c => xs.extract (c * s) ((c + 1) * s)).flatten =
      xs.extract (k * s) ((k + 1) * s) by simp]
    rw [Array.extract_append_extract, Nat.min_eq_left (Nat.zero_le _),
      Nat.max_eq_right (Nat.mul_le_mul_right s (Nat.le_succ k))]

private theorem ceil_mul_ge (n s : Nat) (pos : 0 < s) : n ≤ (n + s - 1) / s * s := by
  have split := Nat.div_add_mod (n + s - 1) s
  have small := Nat.mod_lt (n + s - 1) pos
  generalize (n + s - 1) / s = q at split ⊢
  generalize (n + s - 1) % s = r at split small
  rw [Nat.mul_comm] at split
  omega

private theorem chunks_cover (n w : Nat) (wpos : 0 < w) :
    n ≤ (if ((n + w - 1) / w == 0) = true then 0
      else (n + (n + w - 1) / w - 1) / ((n + w - 1) / w)) * ((n + w - 1) / w) := by
  by_cases zero : (n + w - 1) / w = 0
  · have := ceil_mul_ge n w wpos
    rw [zero, Nat.zero_mul] at this
    simp only [zero]
    omega
  · simp only [zero, beq_iff_eq, ite_false]
    exact ceil_mul_ge n _ (Nat.pos_of_ne_zero zero)

private theorem slices_map {α β : Type} (f : α → β) (xs : Array α) (s k : Nat)
    (cover : xs.size ≤ k * s) :
    ((Array.range k).map fun c => (xs.extract (c * s) ((c + 1) * s)).map f).flatten = xs.map f := by
  have slices := slices_flatten xs s k
  rw [Array.extract_eq_self_of_le cover] at slices
  have mapped := congrArg (Array.map f) slices
  rw [Array.map_flatten, Array.map_map] at mapped
  simpa [Function.comp_def] using mapped

/-- Parallel chunked map preserves every value and its original position. -/
theorem parMap_eq {α β : Type} (width : Nat) (f : α → β) (xs : Array α) :
    parMap width f xs = xs.map f := by
  unfold parMap
  split
  · rfl
  · simp only [Array.map_map, Function.comp_def]
    exact slices_map _ xs _ _ (chunks_cover xs.size (max 1 width)
      (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 width)))

/-- Evaluate `f` on consecutive chunks of size `chunkSz` via `Task.spawn` in reverse chunk order
(so heavy end-of-file items start immediately on idle cores) and flatten in original input order.
Falls back to sequential `Array.map` on tiny arrays. -/
def parMapChunked {α β : Type} (chunkSz : Nat) (f : α → β) (xs : Array α) : Array β :=
  if xs.size < 32 then xs.map f
  else
    let size := max 1 chunkSz
    let n := xs.size
    let chunks := (n + size - 1) / size
    let tasksRev := (Array.range chunks).reverse.map fun c => Task.spawn fun _ =>
      (xs.extract (c * size) ((c + 1) * size)).map f
    (tasksRev.reverse.map Task.get).flatten

/-- Evaluate `f (init ())` on bounded chunks across `width` tasks (spawning in reverse order),
building thread-local state `init ()` once per task to eliminate cross-thread atomic RC
contention on shared `Std.HashMap`s. Provably identical to `xs.map (f (init ()))`. -/
def parMapWorkers {α β γ : Type} (width : Nat) (init : Unit → γ) (f : γ → α → β)
    (xs : Array α) : Array β :=
  if xs.size < 32 then xs.map (f (init ()))
  else
    let width := max 1 width
    let n := xs.size
    let size := (n + width - 1) / width
    let chunks := if size == 0 then 0 else (n + size - 1) / size
    let tasksRev := (Array.range chunks).reverse.map fun c => Task.spawn fun _ =>
      let ctx := init ()
      (xs.extract (c * size) ((c + 1) * size)).map (f ctx)
    (tasksRev.reverse.map Task.get).flatten

private theorem parMapWorkers_eq {α β γ : Type} (width : Nat) (init : Unit → γ) (f : γ → α → β)
    (xs : Array α) : parMapWorkers width init f xs = xs.map (f (init ())) := by
  unfold parMapWorkers
  split
  · rfl
  · simp only [Array.map_reverse, Array.reverse_reverse, Array.map_map, Function.comp_def]
    exact slices_map (f (init ())) xs _ _ (chunks_cover xs.size (max 1 width)
      (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 width)))

private def cloneAssoc {α β : Type} :
    Std.DHashMap.Internal.AssocList α (fun _ => β) →
    Std.DHashMap.Internal.AssocList α (fun _ => β)
  | .nil => .nil
  | .cons k v t => .cons k v (cloneAssoc t)

private theorem cloneAssoc_eq {α β : Type} :
    ∀ l : Std.DHashMap.Internal.AssocList α (fun _ => β), cloneAssoc l = l
  | .nil => rfl
  | .cons _ _ t => by rw [cloneAssoc, cloneAssoc_eq t]

private def cloneAssocPair {α β γ : Type} :
    Std.DHashMap.Internal.AssocList α (fun _ => β × γ) →
    Std.DHashMap.Internal.AssocList α (fun _ => β × γ)
  | .nil => .nil
  | .cons k (a, b) t => .cons k (a, b) (cloneAssocPair t)

private theorem cloneAssocPair_eq {α β γ : Type} :
    ∀ l : Std.DHashMap.Internal.AssocList α (fun _ => β × γ), cloneAssocPair l = l
  | .nil => rfl
  | .cons _ (_, _) t => by rw [cloneAssocPair, cloneAssocPair_eq t]

/-- Allocate a thread-local copy of `m`'s bucket array and `AssocList` spine so parallel
workers do not contend on atomic reference counts of shared `Std.HashMap` nodes.
Provably identical to `m` (`cloneHashMap_eq`). -/
private def cloneHashMap {α β : Type} [BEq α] [Hashable α] (m : Std.HashMap α β) : Std.HashMap α β :=
  let buckets' := m.inner.inner.buckets.map cloneAssoc
  ⟨⟨⟨m.inner.inner.size, buckets'⟩, by
    have hca : (cloneAssoc : Std.DHashMap.Internal.AssocList α (fun _ => β) → _) = id :=
      funext cloneAssoc_eq
    have hb : buckets' = m.inner.inner.buckets := by simp [buckets', hca]
    rw [hb]; exact m.inner.wf⟩⟩

private theorem cloneHashMap_eq {α β : Type} [BEq α] [Hashable α] (m : Std.HashMap α β) :
    cloneHashMap m = m := by
  cases m with | mk dm =>
  cases dm with | mk raw wf =>
  cases raw with | mk sz bkts =>
  unfold cloneHashMap
  have hca : (cloneAssoc : Std.DHashMap.Internal.AssocList α (fun _ => β) → _) = id :=
    funext cloneAssoc_eq
  simp [hca]

/-- Thread-local clone of a `Std.HashMap` whose values are pairs (also cloning each pair cell). -/
private def cloneHashMapPair {α β γ : Type} [BEq α] [Hashable α] (m : Std.HashMap α (β × γ)) :
    Std.HashMap α (β × γ) :=
  let buckets' := m.inner.inner.buckets.map cloneAssocPair
  ⟨⟨⟨m.inner.inner.size, buckets'⟩, by
    have hca : (cloneAssocPair : Std.DHashMap.Internal.AssocList α (fun _ => β × γ) → _) = id :=
      funext cloneAssocPair_eq
    have hb : buckets' = m.inner.inner.buckets := by simp [buckets', hca]
    rw [hb]; exact m.inner.wf⟩⟩

private theorem cloneHashMapPair_eq {α β γ : Type} [BEq α] [Hashable α]
    (m : Std.HashMap α (β × γ)) : cloneHashMapPair m = m := by
  cases m with | mk dm =>
  cases dm with | mk raw wf =>
  cases raw with | mk sz bkts =>
  unfold cloneHashMapPair
  have hca : (cloneAssocPair : Std.DHashMap.Internal.AssocList α (fun _ => β × γ) → _) = id :=
    funext cloneAssocPair_eq
  simp [hca]

/-- Allocate a thread-local copy of `fe`'s hash index so parallel Phase-B workers do not
contend on `fe.idx` atomic reference counts. Provably identical to `fe` (`cloneFEnv_eq`). -/
private def cloneFEnv (fe : Ix.Kernel.FEnv .anon) : Ix.Kernel.FEnv .anon :=
  { fe with
    idx := cloneHashMapPair fe.idx
    hFrozen := by rw [cloneHashMapPair_eq]; exact fe.hFrozen }

private theorem cloneFEnv_eq (fe : Ix.Kernel.FEnv .anon) : cloneFEnv fe = fe := by
  cases fe
  unfold cloneFEnv
  simp [cloneHashMapPair_eq]

/-- Monomorphic Phase-B single-record checker specialized to `.verified, .anon`. -/
@[noinline] private def checkPendingAnon (fe : Ix.Kernel.FEnv .anon)
    (pc : Ix.Kernel.Cached.PendingCheck .anon) (core : Ix.Kernel.Cached.CoreConfig) :
    Except (Ix.Kernel.CheckError .anon) (Unit × Ix.Kernel.Cached.CState .anon) :=
  Ix.Kernel.Cached.checkPending .verified (md := .anon) fe pc { core }

private def checkPendingListLocal (fe : Ix.Kernel.FEnv .anon) :
    List (Ix.Kernel.Cached.PendingCheck .anon) → Ix.Kernel.Cached.CoreConfig →
    Except (Ix.Kernel.CheckError .anon × Nat) Unit
  | [], _ => .ok ()
  | pc :: rest, core =>
    match checkPendingAnon fe pc core with
    | .ok _ => checkPendingListLocal fe rest core
    | .error e => .error (e, pc.pos)

private theorem checkPendingListLocal_eq (fe : Ix.Kernel.FEnv .anon)
    (l : List (Ix.Kernel.Cached.PendingCheck .anon)) (core : Ix.Kernel.Cached.CoreConfig) :
    checkPendingListLocal fe l core = Ix.Kernel.Cached.checkPendingList .verified fe l core := by
  induction l with
  | nil => rfl
  | cons pc rest ih =>
    unfold checkPendingListLocal Ix.Kernel.Cached.checkPendingList checkPendingAnon
    cases Ix.Kernel.Cached.checkPending .verified fe pc { core } with
    | error _ => rfl
    | ok _ => exact ih

private theorem parMapChunked_eq {α β : Type} (chunkSz : Nat) (f : α → β) (xs : Array α) :
    parMapChunked chunkSz f xs = xs.map f := by
  unfold parMapChunked
  split
  · rfl
  · simp only [Array.map_reverse, Array.reverse_reverse, Array.map_map, Function.comp_def]
    have hpos : 0 < max 1 chunkSz := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 chunkSz)
    exact slices_map f xs (max 1 chunkSz) ((xs.size + max 1 chunkSz - 1) / max 1 chunkSz)
      (ceil_mul_ge xs.size (max 1 chunkSz) hpos)

private def mismatchEntry (hfn : ByteArray → KAddr)
    (record : (KAddr × ByteArray) × Nat) : Option (Nat × KAddr) :=
  let ((address, bytes), position) := record
  if hfn bytes == address then none else some (position, address)

private theorem firstMismatch_eq_findSome? (hfn : ByteArray → KAddr)
    (records : Ix.Kernel.Admission.Records) (position : Nat) :
    Ix.Kernel.Admission.firstMismatch hfn position records =
      ((records.zipIdx position).map (mismatchEntry hfn)).findSome? id := by
  induction records generalizing position with
  | nil => rfl
  | cons record rest ih =>
    obtain ⟨address, bytes⟩ := record
    simp only [Ix.Kernel.Admission.firstMismatch, List.zipIdx_cons, List.map_cons,
      List.findSome?_cons, mismatchEntry, id_eq]
    cases hfn bytes == address <;> simp [ih]

private def firstMismatchParallel (tasks : Nat) (hfn : ByteArray → KAddr)
    (records : Ix.Kernel.Admission.Records) : Option (Nat × KAddr) :=
  (parMap tasks (mismatchEntry hfn) records.zipIdx.toArray).toList.findSome? id

private theorem firstMismatchParallel_eq (tasks : Nat) (hfn : ByteArray → KAddr)
    (records : Ix.Kernel.Admission.Records) :
    firstMismatchParallel tasks hfn records = Ix.Kernel.Admission.firstMismatch hfn 0 records := by
  simp only [firstMismatchParallel, parMap_eq, Array.toList_map]
  exact (firstMismatch_eq_findSome? hfn records 0).symm

/-- Parallel payload authentication across bounded chunks, preserving exact first mismatch. -/
def authenticateParallel (tasks : Nat) (hfn : ByteArray → KAddr)
    (records blobs : Ix.Kernel.Admission.Records) : Except Ix.Kernel.Admission.ByteError Unit :=
  match firstMismatchParallel tasks hfn records with
  | some (position, address) => .error (.mismatch .records position address)
  | none =>
    match firstMismatchParallel tasks hfn blobs with
    | some (position, address) => .error (.mismatch .blobs position address)
    | none => .ok ()

theorem authenticateParallel_eq (tasks : Nat) (hfn : ByteArray → KAddr)
    (records blobs : Ix.Kernel.Admission.Records) :
    authenticateParallel tasks hfn records blobs =
      Ix.Kernel.Admission.authenticate hfn records blobs := by
  simp only [authenticateParallel, Ix.Kernel.Admission.authenticate, firstMismatchParallel_eq]
  rfl

private def decodeEntry (limits : Ix.Kernel.Admission.Limits)
    (record : (KAddr × ByteArray) × Nat) :
    Except Ix.Kernel.Admission.ByteError (KAddr × KConstant) := do
  let ((address, bytes), position) := record
  let constant ← (_root_.Ixon.Canonical.deConstant limits.maxRecordBytes
    limits.maxRecordUnivNodes bytes).mapError (.decode position address)
  pure (address, constant)

private theorem decodeLoop_eq_mapM (limits : Ix.Kernel.Admission.Limits)
    (records : Ix.Kernel.Admission.Records) (position : Nat)
    (reversed : Ix.Kernel.Ingress.Constants) :
    Ix.Kernel.Admission.decodeLoop limits position records reversed =
      List.mapM.loop (decodeEntry limits) (records.zipIdx position) reversed := by
  induction records generalizing position reversed with
  | nil => rfl
  | cons record rest ih =>
    obtain ⟨address, bytes⟩ := record
    simp only [Ix.Kernel.Admission.decodeLoop, List.zipIdx_cons, List.mapM.loop, decodeEntry,
      Except.mapError, bind, Except.bind, pure, Except.pure]
    cases _root_.Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes bytes
    · rfl
    · exact ih (position + 1) _

private def decodeRecordsParallel (tasks : Nat) (limits : Ix.Kernel.Admission.Limits)
    (records : Ix.Kernel.Admission.Records) :
    Except Ix.Kernel.Admission.ByteError Ix.Kernel.Ingress.Constants :=
  (parMap tasks (decodeEntry limits) records.zipIdx.toArray).toList.mapM id

private theorem decodeRecordsParallel_eq (tasks : Nat) (limits : Ix.Kernel.Admission.Limits)
    (records : Ix.Kernel.Admission.Records) :
    decodeRecordsParallel tasks limits records =
      Ix.Kernel.Admission.decodeRecords limits records := by
  simp only [decodeRecordsParallel, parMap_eq, Array.toList_map,
    List.mapM_map, Function.comp_def, id_eq]
  exact (decodeLoop_eq_mapM limits records 0 []).symm

private def scanDepthsParallel (tasks : Nat) (limits : Ix.Kernel.Admission.Limits)
    (records : Ix.Kernel.Admission.Records) : Except Ix.Kernel.Admission.ByteError Unit :=
  if (parMap tasks (fun p : KAddr × ByteArray => !Ix.Kernel.Admission.scanFails limits p.2)
      records.toArray).toList.all id then .ok ()
  else .error (.limit .depth)

private theorem scanDepthsParallel_eq (tasks : Nat) (limits : Ix.Kernel.Admission.Limits)
    (records : Ix.Kernel.Admission.Records) :
    scanDepthsParallel tasks limits records = Ix.Kernel.Admission.scanDepths limits records := by
  rw [Ix.Kernel.Admission.scanDepths_eq_all]
  unfold scanDepthsParallel
  rw [parMap_eq, Array.toList_map, List.all_map]
  rfl

private def expandedDepthsParallel (tasks : Nat) (limits : Ix.Kernel.Admission.Limits)
    (constants : Ix.Kernel.Ingress.Constants) : Except Ix.Kernel.Admission.ByteError Unit :=
  if (parMap tasks (fun p : KAddr × KConstant => !Ix.Kernel.Admission.expandedFails limits p.2)
      constants.toArray).toList.all id then .ok ()
  else .error (.limit .depth)

private theorem expandedDepthsParallel_eq (tasks : Nat) (limits : Ix.Kernel.Admission.Limits)
    (constants : Ix.Kernel.Ingress.Constants) :
    expandedDepthsParallel tasks limits constants =
      Ix.Kernel.Admission.expandedDepths limits constants := by
  rw [Ix.Kernel.Admission.expandedDepths_eq_all]
  unfold expandedDepthsParallel
  rw [parMap_eq, Array.toList_map, List.all_map]
  rfl

/-- Parallel depth scan, canonical decoding, and expanded-depth check. -/
def decodeWithinParallel (tasks : Nat) (limits : Ix.Kernel.Admission.Limits)
    (records : Ix.Kernel.Admission.Records) :
    Except Ix.Kernel.Admission.ByteError Ix.Kernel.Ingress.Constants := do
  scanDepthsParallel tasks limits records
  let constants ← (decodeRecordsParallel tasks limits records).mapError
    Ix.Kernel.Admission.ByteError.asLimit
  expandedDepthsParallel tasks limits constants
  pure constants

theorem decodeWithinParallel_eq (tasks : Nat) (limits : Ix.Kernel.Admission.Limits)
    (records : Ix.Kernel.Admission.Records) :
    decodeWithinParallel tasks limits records =
      Ix.Kernel.Admission.decodeWithin limits records := by
  unfold decodeWithinParallel Ix.Kernel.Admission.decodeWithin
  rw [scanDepthsParallel_eq, decodeRecordsParallel_eq]
  cases Ix.Kernel.Admission.scanDepths limits records with
  | error e => rfl
  | ok u =>
    cases u
    simp only [bind, Except.bind]
    cases Ix.Kernel.Admission.decodeRecords limits records with
    | error e => rfl
    | ok cs =>
      simp only [Except.mapError, expandedDepthsParallel_eq]

private theorem decodeLoop_append (limits : Ix.Kernel.Admission.Limits) :
    ∀ (pos : Nat) (recs : Ix.Kernel.Admission.Records) (rev : Ix.Kernel.Ingress.Constants),
      Ix.Kernel.Admission.decodeLoop limits pos recs rev =
        (Ix.Kernel.Admission.decodeLoop limits pos recs []).map (rev.reverse ++ ·)
  | _, [], rev => by simp [Ix.Kernel.Admission.decodeLoop, Except.map]
  | pos, (a, b) :: rest, rev => by
    simp only [Ix.Kernel.Admission.decodeLoop, Except.mapError, bind, Except.bind]
    cases _root_.Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes b with
    | error e => rfl
    | ok c =>
      dsimp only
      rw [decodeLoop_append limits (pos + 1) rest ((a, c) :: rev),
        decodeLoop_append limits (pos + 1) rest [(a, c)]]
      cases Ix.Kernel.Admission.decodeLoop limits (pos + 1) rest [] <;>
        simp [Except.map, List.reverse_cons, List.append_assoc]

private theorem decodeLoop_ok_props (limits : Ix.Kernel.Admission.Limits) :
    ∀ (pos : Nat) (recs : Ix.Kernel.Admission.Records) (cs : Ix.Kernel.Ingress.Constants),
      Ix.Kernel.Admission.decodeLoop limits pos recs [] = .ok cs →
      cs.length = recs.length ∧
      ∀ (i : Nat) (h1 : i < recs.length) (h2 : i < cs.length),
        cs[i].1 = recs[i].1 ∧
        _root_.Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes
          recs[i].2 = .ok cs[i].2
  | _, [], cs, h => by
    simp only [Ix.Kernel.Admission.decodeLoop, List.reverse_nil, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, fun _ h1 => by cases h1⟩
  | pos, (a, b) :: rest, cs, h => by
    simp only [Ix.Kernel.Admission.decodeLoop, Except.mapError, bind, Except.bind] at h
    cases hc : _root_.Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes b with
    | error e => rw [hc] at h; cases h
    | ok c =>
      rw [hc] at h
      dsimp only at h
      rw [decodeLoop_append] at h
      cases ht : Ix.Kernel.Admission.decodeLoop limits (pos + 1) rest [] with
      | error e => rw [ht] at h; cases h
      | ok tail =>
        rw [ht] at h
        simp only [Except.map, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append, Except.ok.injEq] at h
        subst h
        obtain ⟨hlen, hrest⟩ := decodeLoop_ok_props limits (pos + 1) rest tail ht
        refine ⟨by simp [hlen], fun i h1 h2 => ?_⟩
        cases i with
        | zero => exact ⟨rfl, hc⟩
        | succ k => exact hrest k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

private theorem decodeLoop_of_indices (limits : Ix.Kernel.Admission.Limits)
    (sorted : Array (KAddr × ByteArray)) (decodedArr : Array (KAddr × KConstant))
    (hsize : decodedArr.size = sorted.size)
    (hde : ∀ (i : Fin sorted.size),
      (decodedArr[i.1]'(by omega)).1 = sorted[i].1 ∧
      _root_.Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes
        sorted[i].2 = .ok (decodedArr[i.1]'(by omega)).2) :
    ∀ (pos : Nat) (idxs : List (Fin sorted.size)) (rev : Ix.Kernel.Ingress.Constants),
      Ix.Kernel.Admission.decodeLoop limits pos (idxs.map fun i => sorted[i]) rev =
        .ok (rev.reverse ++ idxs.map fun i => decodedArr[i.1]'(by omega))
  | _, [], rev => by simp [Ix.Kernel.Admission.decodeLoop]
  | pos, i :: rest, rev => by
    obtain ⟨ha, hc⟩ := hde i
    simp only [List.map_cons, Ix.Kernel.Admission.decodeLoop, Except.mapError, bind, Except.bind,
      hc]
    have hpair : (sorted[i].1, (decodedArr[i.1]'(by omega)).2) = decodedArr[i.1]'(by omega) :=
      Prod.ext ha.symm rfl
    rw [hpair, decodeLoop_of_indices limits sorted decodedArr hsize hde (pos + 1) rest
      ((decodedArr[i.1]'(by omega)) :: rev)]
    simp [List.reverse_cons, List.append_assoc]

private theorem decodeWithin_of_indices {limits : Ix.Kernel.Admission.Limits}
    {sorted : Array (KAddr × ByteArray)} {decoded : List (KAddr × KConstant)}
    (hdec : Ix.Kernel.Admission.decodeWithin limits sorted.toList = .ok decoded)
    (hsize : decoded.toArray.size = sorted.size)
    (idxs : List (Fin sorted.size)) :
    Ix.Kernel.Admission.decodeWithin limits (idxs.map fun i => sorted[i]) =
      .ok (idxs.map fun i => decoded.toArray[i.1]'(by omega)) := by
  unfold Ix.Kernel.Admission.decodeWithin at hdec ⊢
  rw [Ix.Kernel.Admission.scanDepths_eq_all] at hdec ⊢
  cases hscan : sorted.toList.all (fun p => !Ix.Kernel.Admission.scanFails limits p.2) with
  | false => simp [hscan, bind, Except.bind] at hdec
  | true =>
    simp only [hscan, ↓reduceIte, bind, Except.bind] at hdec
    cases hdr : Ix.Kernel.Admission.decodeRecords limits sorted.toList with
    | error e => rw [hdr] at hdec; cases hdec
    | ok cs =>
      rw [hdr] at hdec
      simp only [Except.mapError, Ix.Kernel.Admission.expandedDepths_eq_all] at hdec
      cases hexp : cs.all (fun p => !Ix.Kernel.Admission.expandedFails limits p.2) with
      | false => simp [hexp] at hdec
      | true =>
        simp only [hexp, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hdec
        subst hdec
        obtain ⟨_, hprops⟩ := decodeLoop_ok_props limits 0 sorted.toList cs hdr
        have hscan' : (idxs.map fun i => sorted[i]).all
            (fun p => !Ix.Kernel.Admission.scanFails limits p.2) = true := by
          rw [List.all_eq_true] at hscan ⊢
          intro p hp
          rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
          exact hscan sorted[i] (Array.mem_toList_iff.mpr (Array.getElem_mem _))
        have hde : ∀ (i : Fin sorted.size),
            (cs.toArray[i.1]'(by omega)).1 = sorted[i].1 ∧
            _root_.Ixon.Canonical.deConstant limits.maxRecordBytes limits.maxRecordUnivNodes
              sorted[i].2 = .ok (cs.toArray[i.1]'(by omega)).2 := by
          intro i
          have h1 : i.1 < sorted.toList.length := by simp [i.2]
          have h2 : i.1 < cs.length := by
            have := hsize
            simp only [List.size_toArray] at this
            omega
          simpa using hprops i.1 h1 h2
        have hdr' : Ix.Kernel.Admission.decodeRecords limits (idxs.map fun i => sorted[i]) =
            .ok (idxs.map fun i => cs.toArray[i.1]'(by omega)) := by
          simpa [Ix.Kernel.Admission.decodeRecords] using
            decodeLoop_of_indices limits sorted cs.toArray hsize hde 0 idxs []
        have hexp' : (idxs.map fun i => cs.toArray[i.1]'(by omega)).all
            (fun p => !Ix.Kernel.Admission.expandedFails limits p.2) = true := by
          rw [List.all_eq_true] at hexp ⊢
          intro p hp
          rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
          have hmem : cs.toArray[i.1]'(by omega) ∈ cs := by
            have h2 : i.1 < cs.length := by
              have := hsize
              simp only [List.size_toArray] at this
              omega
            exact List.getElem_mem h2
          exact hexp _ hmem
        simp only [hscan', ↓reduceIte, bind, Except.bind, hdr', Except.mapError,
          Ix.Kernel.Admission.expandedDepths_eq_all, hexp', pure, Except.pure]

private def limitsDecEq (a b : Ix.Kernel.Admission.Limits) : Decidable (a = b) := by
  cases a with | mk a1 a2 a3 a4 a5 a6 a7 a8 =>
  cases b with | mk b1 b2 b3 b4 b5 b6 b7 b8 =>
  by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;> by_cases h3 : a3 = b3 <;>
    by_cases h4 : a4 = b4 <;> by_cases h5 : a5 = b5 <;> by_cases h6 : a6 = b6 <;>
    by_cases h7 : a7 = b7 <;> by_cases h8 : a8 = b8
  · exact isTrue (by subst h1 h2 h3 h4 h5 h6 h7 h8; rfl)
  all_goals exact isFalse (by intro h; cases h; contradiction)

/-- Decoded records cached by `prepare` alongside their `decodeWithin` proof so
`acceptPrepared` avoids re-decoding the same records. -/
structure DecodedCache (records : Ix.Kernel.Admission.Records) where
  limits : Ix.Kernel.Admission.Limits
  constants : List (KAddr × KConstant)
  ok : Ix.Kernel.Admission.decodeWithin limits records = .ok constants

/-- The entry's inputs before it runs: the binding section, the admitted
table, the artifact's prelude and the records in check order. Every one is a
choice of the host's (`Order`); the entry's theorems hold for each. -/
structure Prepared where
  binding : Ix.Kernel.Admission.Binding
  table : Ix.Kernel.RoleTable
  pre : Ix.Kernel.Reader.Prelude .anon
  records : Ix.Kernel.Admission.Records
  decoded? : Option (DecodedCache records) := none

/-- **The entry's inputs for a decoded environment** (untrusted): the
role-bound envelope's binding section, the table it admits, the artifact's own
prelude records read under it, and the closure's records in the kernel's check
order (`Order.wholeEnv`). -/
def prepare (env : Ixon.V3.Env) (limits : Ix.Kernel.Admission.Limits) : Except Refusal Prepared := do
  let some b := env.binding
    | throw { stage := .envelope, message := "the kernel admits only role-bound environments (0xE5); this one is unbound" }
  let binding : Ix.Kernel.Admission.Binding := ⟨kaddr b.address, b.bytes⟩
  let sorted := recordsOf env
  let blobs := blobsOf env
  let table ← (Ix.Kernel.Admission.admitBinding hash binding).mapError fun e =>
    Refusal.ofError (.binding e)
  -- the depth scan, the decode and the expanded check (`decodeWithin`), parallel across chunks
  match hdecP : decodeWithinParallel 32 limits sorted.toList with
  | .error e => throw (Refusal.ofError (Ix.Kernel.Admission.Error.ofBytes e))
  | .ok decoded =>
    have hdec : Ix.Kernel.Admission.decodeWithin limits sorted.toList = .ok decoded := by
      rwa [decodeWithinParallel_eq] at hdecP
    let decodedArr := decoded.toArray
    have hsize : decodedArr.size = sorted.size := by
      unfold Ix.Kernel.Admission.decodeWithin at hdec
      cases hs : Ix.Kernel.Admission.scanDepths limits sorted.toList with
      | error _ => rw [hs] at hdec; cases hdec
      | ok u =>
        cases u; rw [hs] at hdec
        simp only [bind, Except.bind] at hdec
        cases hr : Ix.Kernel.Admission.decodeRecords limits sorted.toList with
        | error _ => rw [hr] at hdec; cases hdec
        | ok cs =>
          rw [hr] at hdec
          simp only [Except.mapError] at hdec
          cases he : Ix.Kernel.Admission.expandedDepths limits cs with
          | error _ => rw [he] at hdec; cases hdec
          | ok u2 =>
            cases u2; rw [he] at hdec
            simp only [pure, Except.pure, Except.ok.injEq] at hdec
            subst hdec
            have hlen := (decodeLoop_ok_props limits 0 sorted.toList cs hr).1
            simpa [decodedArr] using hlen
    let store : RecordStore := decodedArr.foldl (fun m (a, c) => m.insert a c)
      (Std.HashMap.emptyWithCapacity decodedArr.size)
    (Order.checkBindings table store).mapError fun m => { stage := .coverage, message := m }
    let preRecords ← (Order.preludeRecords table (store[·]?) Ix.Kernel.preludeShape).mapError
      fun m => { stage := .prelude, message := m }
    let pre : Ix.Kernel.Reader.Prelude .anon ←
      (Ix.Kernel.Reader.readPrelude table preRecords #[] blobs).mapError
        fun m => { stage := .prelude, message := m }
    (Ix.Kernel.Reader.checkPreludeShape pre).mapError fun m => { stage := .prelude, message := m }
    (Ix.Kernel.Reader.checkFallbackRecursors pre).mapError fun m => { stage := .prelude, message := m }
    let order := Order.wholeEnv table pre decodedArr
    unless order.size == sorted.size do
      throw { stage := .coverage, message := s!"the check order covers {order.size} of {sorted.size} records" }
    let mut idxAt : Std.HashMap KAddr Nat := Std.HashMap.emptyWithCapacity sorted.size
    for h : i in [0:sorted.size] do
      idxAt := idxAt.insert sorted[i].1 i
    let mut idxs : Array (Fin sorted.size) := Array.mkEmpty order.size
    for a in order do
      let some idx := idxAt[a]? | throw { stage := .coverage, message := s!"unknown ordered record {a}" }
      if h : idx < sorted.size then
        idxs := idxs.push ⟨idx, h⟩
      else
        throw { stage := .coverage, message := s!"unknown ordered record {a}" }
    let idxsList := idxs.toList
    let ordered := idxsList.map fun i => sorted[i]
    let orderedConsts := idxsList.map fun i => decodedArr[i.1]'(by omega)
    have hord : Ix.Kernel.Admission.decodeWithin limits ordered = .ok orderedConsts :=
      decodeWithin_of_indices hdec hsize idxsList
    pure { binding, table, pre, records := ordered,
           decoded? := some { limits, constants := orderedConsts, ok := hord } }

/-- **What an acceptance of `env` is about**: the environment is role-bound;
the entry ran on its binding section, on exactly its records (sorted by
address the entry's records are the envelope's) and on exactly its blobs, at
the given batch limits, with the envelope's own reducibility hints (its hints
section, keyed by the records' own projections: a function of the artifact's
bytes, which the verifier computes as the producer does). -/
def AcceptedFrom (env : Ixon.V3.Env) (limits : Ix.Kernel.Admission.Limits) (a : Accepted) : Prop :=
  ∃ b, env.binding = some b ∧ (a.binding.address = kaddr b.address ∧ a.binding.bytes = b.bytes) ∧
    sortRecords a.records = (recordsOf env).toList ∧ a.blobs = blobsOf env ∧ a.limits = limits ∧
    a.hints = HintTable.of env.hints a.constants

/-- Reverse-spawned parallel Phase-B checker with thread-local `cloneFEnv` per task and
monomorphic `checkPendingListLocal`: spawns bounded chunks (32 chunks for the prefix plus
32 chunks for the heavy tail `1024` records, reverse-ordered so heavy proofs start at `t = 0`),
giving each task its own uncontended `FEnv` hash table. Provably identical to
`Ix.Kernel.Cached.checkPendingTasks` (`checkPendingFine_eq`). -/
def checkPendingFine (fe : Ix.Kernel.FEnv .anon) (pend : Array (Ix.Kernel.Cached.PendingCheck .anon))
    (workers : Option Nat) (core : Ix.Kernel.Cached.CoreConfig) :
    Except (Ix.Kernel.CheckError .anon × Nat) Unit :=
  match workers with
  | some 0 => checkPendingListLocal fe pend.toList core
  | some 1 => checkPendingListLocal fe pend.toList core
  | _ =>
    let all := pend.toList
    let n := pend.size
    let w := Nat.max 1 (workers.getD 32)
    let split := n - 1024
    let preChunk := Nat.max 1 ((split + w - 1) / w)
    let tailChunk := Nat.max 1 (((n - split) + w - 1) / w)
    let chunks :=
      Ix.Kernel.Cached.chunksOf (preChunk - 1) (all.take split) ++
      Ix.Kernel.Cached.chunksOf (tailChunk - 1) (all.drop split)
    let tasksRev := chunks.reverse.map fun l =>
      Task.spawn fun _ =>
        let feLocal := cloneFEnv fe
        checkPendingListLocal feLocal l core
    Ix.Kernel.Cached.awaitInOrder tasksRev.reverse

theorem checkPendingFine_eq (fe : Ix.Kernel.FEnv .anon)
    (pend : Array (Ix.Kernel.Cached.PendingCheck .anon))
    (workers : Option Nat) (core : Ix.Kernel.Cached.CoreConfig) :
    checkPendingFine fe pend workers core =
      Ix.Kernel.Cached.checkPendingTasks .verified fe pend workers core := by
  rw [Ix.Kernel.Cached.checkPendingTasks_eq]
  unfold checkPendingFine
  split
  · exact checkPendingListLocal_eq fe pend.toList core
  · exact checkPendingListLocal_eq fe pend.toList core
  · dsimp only
    have hfun : (fun l => Task.spawn fun _ => checkPendingListLocal (cloneFEnv fe) l core) =
        (fun l => Task.spawn fun _ => Ix.Kernel.Cached.checkPendingList .verified fe l core) := by
      funext l
      rw [cloneFEnv_eq, checkPendingListLocal_eq]
    rw [List.map_reverse, List.reverse_reverse, hfun, Ix.Kernel.Cached.awaitInOrder_walks,
      List.flatten_append, Ix.Kernel.Cached.chunksOf_flatten, Ix.Kernel.Cached.chunksOf_flatten,
      List.take_append_drop]

/-- Fast `checkDecls` using `checkPendingFine` for Phase B; provably equal to
`Ix.Kernel.Cached.checkDecls`. -/
def checkDeclsFine (ev : Ix.Kernel.Evidences .anon) (ds : Array (Ix.Kernel.Declaration .anon))
    (cfg : Ix.Kernel.Cached.FoldConfig) : Except (Ix.Kernel.CheckError .anon × Nat) (Ix.Kernel.Env .anon) := do
  let (p, _) ← (ds.foldlM (Ix.Kernel.Cached.annotDeclStep .verified ev)
      (0, Ix.Kernel.mkFEnv Ix.Kernel.Env.empty, #[])) { core := cfg.core }
  checkPendingFine p.2.1 p.2.2 cfg.workers cfg.core
  Ix.Kernel.checkUnits ds
  pure p.2.1.env

theorem checkDeclsFine_eq (ev : Ix.Kernel.Evidences .anon) (ds : Array (Ix.Kernel.Declaration .anon))
    (cfg : Ix.Kernel.Cached.FoldConfig) :
    checkDeclsFine ev ds cfg = Ix.Kernel.Cached.checkDecls .verified ev ds cfg := by
  unfold checkDeclsFine Ix.Kernel.Cached.checkDecls
  cases (ds.foldlM (Ix.Kernel.Cached.annotDeclStep .verified ev)
      (0, Ix.Kernel.mkFEnv Ix.Kernel.Env.empty, #[])) { core := cfg.core } with
  | error e => rfl
  | ok ps =>
    simp only [bind, Except.bind, checkPendingFine_eq]

/-- **The kernel's entry on prepared inputs**: refused unless the binding is
the envelope's and the records are exactly the envelope's (the same
address-and-bytes pairs, in the check order), then runs each stage of
`checkBytesTieredUsing` exactly once (parallelizing payload authentication,
reusing `prepare`'s proved `decodeWithin` output without re-decoding, and
reading logical/tier declarations once), constructing the exact proof witness
for `checkBytesTieredUsing`. -/
def acceptPrepared (env : Ixon.V3.Env) (limits : Ix.Kernel.Admission.Limits) (p : Prepared) :
    Except Refusal { a : Accepted // AcceptedFrom env limits a } :=
  match hb : env.binding with
  | none => throw { stage := .envelope, message := "the kernel admits only role-bound environments (0xE5); this one is unbound" }
  | some b =>
    if h1 : p.binding.address = kaddr b.address ∧ p.binding.bytes = b.bytes then
      if h2 : sortRecords p.records = (recordsOf env).toList then
        let blobs := blobsOf env
        match hpref : Ix.Kernel.Admission.preflight limits p.records blobs with
        | .error e => throw (Refusal.ofTierError p.records (.entry (Ix.Kernel.Admission.Error.ofBytes e)))
        | .ok () =>
          match huniq : Ix.Kernel.Admission.uniqueKeys p.records blobs with
          | .error e => throw (Refusal.ofTierError p.records (.entry (Ix.Kernel.Admission.Error.ofBytes e)))
          | .ok () =>
            match hauthP : authenticateParallel 32 hash p.records blobs with
            | .error e => throw (Refusal.ofTierError p.records (.entry (Ix.Kernel.Admission.Error.ofBytes e)))
            | .ok () =>
              have hauth : Ix.Kernel.Admission.authenticate hash p.records blobs = .ok () := by
                rwa [authenticateParallel_eq] at hauthP
              match hbind : Ix.Kernel.Admission.admitBinding hash p.binding with
              | .error e => throw (Refusal.ofTierError p.records (.entry (.binding e)))
              | .ok t =>
                let decRes : Except Ix.Kernel.Admission.ByteError
                    { cs : List (KAddr × KConstant) //
                      Ix.Kernel.Admission.decodeWithin limits p.records = .ok cs } :=
                  match p.decoded? with
                  | some dc =>
                    match limitsDecEq dc.limits limits with
                    | isTrue hlim => .ok ⟨dc.constants, hlim ▸ dc.ok⟩
                    | isFalse _ =>
                      match hdP : decodeWithinParallel 32 limits p.records with
                      | .error e => .error e
                      | .ok cs => .ok ⟨cs, by rwa [decodeWithinParallel_eq] at hdP⟩
                  | none =>
                    match hdP : decodeWithinParallel 32 limits p.records with
                    | .error e => .error e
                    | .ok cs => .ok ⟨cs, by rwa [decodeWithinParallel_eq] at hdP⟩
                match decRes with
                | .error e => throw (Refusal.ofTierError p.records (.entry (Ix.Kernel.Admission.Error.ofBytes e)))
                | .ok ⟨constants, hd⟩ =>
                  let hints := HintTable.of env.hints constants
                  match hpart : Ix.Kernel.Admission.partitionTier constants with
                  | (logical, tierRecs) =>
                    have hpart1 : (Ix.Kernel.Admission.partitionTier constants).1 = logical := by
                      rw [hpart]
                    have hpart2 : (Ix.Kernel.Admission.partitionTier constants).2 = tierRecs := by
                      rw [hpart]
                    match hfence : Ix.Kernel.Admission.fenceOf logical tierRecs with
                    | some (a, r) => throw (Refusal.ofTierError p.records (.fence a r))
                    | none =>
                      match hr : Ix.Kernel.Admission.readStream hash t p.pre logical blobs hints.lookup with
                      | .error e => throw (Refusal.ofTierError p.records (.entry e))
                      | .ok (evidence, readDecls) =>
                        -- Overlap tier reading (when any tier records exist) with logical checking.
                        let tierReadTask :=
                          if tierRecs.isEmpty then none
                          else some (Task.spawn fun _ =>
                            Ix.Kernel.Admission.readTier
                              (Ix.Kernel.Admission.streamContext hash t p.pre constants blobs hints.lookup)
                              tierRecs)
                        match hchkF : checkDeclsFine evidence
                            (Ix.Kernel.Frontend.preparePrelude p.pre.ix readDecls) limits.fold with
                        | .error (e, i) => throw (Refusal.ofTierError p.records (.entry (.kernel e i)))
                        | .ok kenv =>
                          have hchk : Ix.Kernel.Cached.checkDecls .verified evidence
                              (Ix.Kernel.Frontend.preparePrelude p.pre.ix readDecls) limits.fold = .ok kenv := by
                            rwa [checkDeclsFine_eq] at hchkF
                          let tierReadRes : Except (Nat × Ix.Kernel.Reader.ReadError)
                              { tds : Array (Nat × Ix.Kernel.Tier.TierDecl .anon) //
                                Ix.Kernel.Admission.readTier
                                  (Ix.Kernel.Admission.streamContext hash t p.pre constants blobs hints.lookup)
                                  tierRecs = .ok tds } :=
                            if hEmpty : tierRecs.isEmpty then
                              have hnil : tierRecs = #[] := Array.isEmpty_iff.mp hEmpty
                              .ok ⟨#[], by rw [hnil]; rfl⟩
                            else
                              match htr : (match tierReadTask with
                                | some task => task.get
                                | none => Ix.Kernel.Admission.readTier
                                    (Ix.Kernel.Admission.streamContext hash t p.pre constants blobs hints.lookup)
                                    tierRecs) with
                              | .error e => .error e
                              | .ok tds =>
                                have hres : Ix.Kernel.Admission.readTier
                                    (Ix.Kernel.Admission.streamContext hash t p.pre constants blobs hints.lookup)
                                    tierRecs = .ok tds := by
                                  simp only [tierReadTask, hEmpty, Bool.false_eq_true, ↓reduceIte] at htr; exact htr
                                .ok ⟨tds, hres⟩
                          match tierReadRes with
                          | .error (i, e) => throw (Refusal.ofTierError p.records (.read i e))
                          | .ok ⟨tierDecls, ht⟩ =>
                            match htier : Ix.Kernel.Tier.checkTierC (Ix.Kernel.mkFEnv kenv)
                                (tierDecls.toList.map (·.2)) limits.fold.core with
                            | .error (e, k) =>
                              throw (Refusal.ofTierError p.records (.tier e ((tierDecls[k]?.map (·.1)).getD k)))
                            | .ok (_, tier) =>
                              have ha : Ix.Kernel.Admission.checkBytesTieredUsing (preludeSource p.pre)
                                  hash p.binding limits p.records blobs hints.lookup = .ok (kenv, tier) := by
                                unfold Ix.Kernel.Admission.checkBytesTieredUsing
                                simp only [hpref, huniq, hauth, hbind, preludeSource, hd,
                                  Except.mapError, bind, Except.bind]
                                unfold Ix.Kernel.Admission.checkConstantsTiered
                                  Ix.Kernel.Admission.checkConstantsWith
                                simp only [hpart, hfence, hr, hchk, ht, htier,
                                  Except.mapError, bind, Except.bind, pure, Except.pure]
                              pure ⟨{ binding := p.binding, table := t, pre := p.pre, limits,
                                      records := p.records, blobs, hints, env := kenv, tier,
                                      accepted := ha, constants, decoded := hd, evidence,
                                      readDecls, read := hpart1.symm ▸ hr,
                                      tierDecls, tierRead := hpart2.symm ▸ ht },
                                    ⟨b, hb, h1, h2, rfl, rfl, rfl⟩⟩
      else throw { stage := .coverage, message := "the ordered records are not the envelope's records" }
    else throw { stage := .coverage, message := "the prepared binding is not the envelope's" }

/-- **The kernel's acceptance of a decoded environment.** Refuses an unbound
envelope, and refuses with the kernel's reason whatever the kernel's entry
does not accept. -/
def accept (env : Ixon.V3.Env) (limits : Ix.Kernel.Admission.Limits := defaultLimits) :
    Except Refusal Accepted := do
  let p ← prepare env limits
  let a ← acceptPrepared env limits p
  pure a.val

/-- **What an acceptance is.** The environment is role-bound; the kernel's
tiered entry ran on its binding section, on exactly its records (sorted by
address they are the envelope's) and on exactly its blobs, at IxCC's hash, with
the envelope's own reducibility hints, and accepted them, installing the
accepted logical environment. Every theorem of the tiered entry then applies
(`Ix.Kernel.Admission.checkBytesTieredUsing_ok`, `checkConstantsTiered_ok`),
each stated for every hint function. -/
theorem accept_spec {env : Ixon.V3.Env} {limits : Ix.Kernel.Admission.Limits} {a : Accepted}
    (h : accept env limits = .ok a) :
    AcceptedFrom env limits a ∧
      Ix.Kernel.Admission.checkBytesTieredUsing (preludeSource a.pre) hash a.binding a.limits
        a.records a.blobs a.hints.lookup = .ok (a.env, a.tier) := by
  refine ⟨?_, a.accepted⟩
  unfold accept at h
  cases hp : prepare env limits with
  | error e => simp [hp, bind, Except.bind] at h
  | ok p =>
    cases hq : acceptPrepared env limits p with
    | error e => simp [hp, hq, bind, Except.bind] at h
    | ok q =>
      simp only [hp, hq, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact q.property

@[inline] private def checkRecordResultAnonWithFe {ev : Ix.Kernel.Evidences .anon}
    {ds : List (Ix.Kernel.Declaration .anon)} {core : Ix.Kernel.Cached.CoreConfig}
    (e : Ix.Kernel.Cached.InstalledEnv .verified ev ds core)
    (feLocal : Ix.Kernel.FEnv .anon) (hfe : feLocal = e.fe)
    (k : Nat) (hk : k < e.pend.size) : Ix.Kernel.Cached.RecordResult .verified e :=
  match h : checkPendingAnon feLocal e.pend[k] core with
  | .ok ((), _) =>
    .ok ⟨k, Ix.Kernel.Cached.groupChecked_of_run .verified e hk (hfe ▸ h)⟩
  | .error err => .error (err, e.pend[k].pos)

private def phaseBWorkerProfiled {ev : Ix.Kernel.Evidences .anon}
    {ds : List (Ix.Kernel.Declaration .anon)} {core : Ix.Kernel.Cached.CoreConfig}
    (eInst : Ix.Kernel.Cached.InstalledEnv .verified ev ds core)
    (feLocal : Ix.Kernel.FEnv .anon) (hfe : feLocal = eInst.fe)
    (nextRef : IO.Ref Nat) (workers : Nat) :
    Nat →
    Array (Nat × Ix.Kernel.Cached.RecordResult .verified eInst) →
    Array (Nat × Nat × Nat × String) →
    IO (Array (Nat × Ix.Kernel.Cached.RecordResult .verified eInst) × Array (Nat × Nat × Nat × String))
  | 0, acc, slow => pure (acc, slow)
  | fuel + 1, acc, slow => do
    let total := eInst.pend.size
    let (lo, hi) ← nextRef.modifyGet fun cur =>
      if cur ≥ total then ((total, total), cur)
      else
        let rem := total - cur
        let batch := Nat.max 1 (Nat.min 32 (rem / (workers * 2)))
        let hi := Nat.min total (cur + batch)
        ((cur, hi), hi)
    if lo < hi then
      let mut acc := acc
      let mut slow := slow
      for idx in [lo:hi] do
        let k := total - 1 - idx
        if hk : k < eInst.pend.size then
          let t0 ← IO.monoMsNow
          let r := checkRecordResultAnonWithFe eInst feLocal hfe k hk
          let dt := (← IO.monoMsNow) - t0
          if dt ≥ 50 then
            let pc := eInst.pend[k]
            slow := slow.push (dt, k, pc.pos, s!"{pc.vg.kind.word}:{pc.vg.cvA.name}")
          acc := acc.push (k, r)
      phaseBWorkerProfiled eInst feLocal hfe nextRef workers fuel acc slow
    else
      pure (acc, slow)

/-- Opt-in profiled `accept` (used only when `IXCC_PHASE_LOG=1` is set in the CLI).
Executes the exact same stages and constructs the exact same `Accepted` proof witness as
`accept`, printing per-stage millisecond timings to stderr. -/
def acceptProfiled (env : Ixon.V3.Env) (limits : Ix.Kernel.Admission.Limits := defaultLimits) :
    IO (Except Refusal Accepted) := do
  let log := fun (name : String) (t0 : Nat) => do
    let t1 ← IO.monoMsNow
    IO.eprintln s!"[ixcc-phase] accept.{name}: {t1 - t0} ms"
    pure t1
  let t0 ← IO.monoMsNow
  let p ← match prepare env limits with
    | .error e => return .error e
    | .ok p => pure p
  let t1 ← log s!"prepare(n={p.records.length})" t0
  match hb : env.binding with
  | none => return .error { stage := .envelope, message := "the kernel admits only role-bound environments (0xE5); this one is unbound" }
  | some b =>
    if h1 : p.binding.address = kaddr b.address ∧ p.binding.bytes = b.bytes then
      if h2 : sortRecords p.records = (recordsOf env).toList then
        let t2 ← log "sortRecords" t1
        let blobs := blobsOf env
        match hpref : Ix.Kernel.Admission.preflight limits p.records blobs with
        | .error e => return .error (Refusal.ofTierError p.records (.entry (Ix.Kernel.Admission.Error.ofBytes e)))
        | .ok () =>
          match huniq : Ix.Kernel.Admission.uniqueKeys p.records blobs with
          | .error e => return .error (Refusal.ofTierError p.records (.entry (Ix.Kernel.Admission.Error.ofBytes e)))
          | .ok () =>
            let t3 ← log "preflight+unique" t2
            match hauthP : authenticateParallel 32 hash p.records blobs with
            | .error e => return .error (Refusal.ofTierError p.records (.entry (Ix.Kernel.Admission.Error.ofBytes e)))
            | .ok () =>
              have hauth : Ix.Kernel.Admission.authenticate hash p.records blobs = .ok () := by
                rwa [authenticateParallel_eq] at hauthP
              let t4 ← log s!"authenticate(n={p.records.length},blobs={blobs.length})" t3
              match hbind : Ix.Kernel.Admission.admitBinding hash p.binding with
              | .error e => return .error (Refusal.ofTierError p.records (.entry (.binding e)))
              | .ok t =>
                let decRes : Except Ix.Kernel.Admission.ByteError
                    { cs : List (KAddr × KConstant) //
                      Ix.Kernel.Admission.decodeWithin limits p.records = .ok cs } :=
                  match p.decoded? with
                  | some dc =>
                    match limitsDecEq dc.limits limits with
                    | isTrue hlim => .ok ⟨dc.constants, hlim ▸ dc.ok⟩
                    | isFalse _ =>
                      match hdP : decodeWithinParallel 32 limits p.records with
                      | .error e => .error e
                      | .ok cs => .ok ⟨cs, by rwa [decodeWithinParallel_eq] at hdP⟩
                  | none =>
                    match hdP : decodeWithinParallel 32 limits p.records with
                    | .error e => .error e
                    | .ok cs => .ok ⟨cs, by rwa [decodeWithinParallel_eq] at hdP⟩
                match decRes with
                | .error e => return .error (Refusal.ofTierError p.records (.entry (Ix.Kernel.Admission.Error.ofBytes e)))
                | .ok ⟨constants, hd⟩ =>
                  let t5 ← log "admitBinding+decodeWithin" t4
                  let hints := HintTable.of env.hints constants
                  match hpart : Ix.Kernel.Admission.partitionTier constants with
                  | (logical, tierRecs) =>
                    have hpart1 : (Ix.Kernel.Admission.partitionTier constants).1 = logical := by rw [hpart]
                    have hpart2 : (Ix.Kernel.Admission.partitionTier constants).2 = tierRecs := by rw [hpart]
                    match hfence : Ix.Kernel.Admission.fenceOf logical tierRecs with
                    | some (a, r) => return .error (Refusal.ofTierError p.records (.fence a r))
                    | none =>
                      let t6 ← log s!"partition+fence(logical={logical.length},tier={tierRecs.size},hints={env.hints.size})" t5
                      match hr : Ix.Kernel.Admission.readStream hash t p.pre logical blobs hints.lookup with
                      | .error e => return .error (Refusal.ofTierError p.records (.entry e))
                      | .ok (evidence, readDecls) =>
                        let t7 ← log s!"readStream(decls={readDecls.size})" t6
                        let tierReadTask :=
                          if tierRecs.isEmpty then none
                          else some (Task.spawn fun _ =>
                            Ix.Kernel.Admission.readTier
                              (Ix.Kernel.Admission.streamContext hash t p.pre constants blobs hints.lookup)
                              tierRecs)
                        let prepDecls := Ix.Kernel.Frontend.preparePrelude p.pre.ix readDecls
                        let tA0 ← IO.monoMsNow
                        match hphaseA : (prepDecls.foldlM (Ix.Kernel.Cached.annotDeclStep .verified evidence)
                            (0, Ix.Kernel.mkFEnv Ix.Kernel.Env.empty, #[])) { core := limits.fold.core } with
                        | .error (e, i) => return .error (Refusal.ofTierError p.records (.entry (.kernel e i)))
                        | .ok (pa, stA) =>
                          let tA1 ← log s!"checkDecls.phaseA(n={prepDecls.size},pend={pa.2.2.size})" tA0
                          have hrun : Ix.Kernel.Cached.InstallRun .verified evidence prepDecls.toList
                              (0, Ix.Kernel.mkFEnv Ix.Kernel.Env.empty, #[]) { core := limits.fold.core }
                              pa stA :=
                            Ix.Kernel.Cached.InstallRun.of_foldlM .verified prepDecls.toList _ _
                              (by rw [Array.foldlM_toList]; exact hphaseA)
                          let eInst : Ix.Kernel.Cached.InstalledEnv .verified evidence prepDecls.toList limits.fold.core :=
                            ⟨pa.2.1, pa.2.2, pa.1, stA, hrun⟩
                          let maxW := Nat.max 1 (limits.fold.workers.getD 64)
                          let nextRef ← IO.mkRef 0
                          let mut tasks := Array.emptyWithCapacity maxW
                          for _ in [0:maxW] do
                            tasks := tasks.push (← IO.asTask (prio := .dedicated) do
                              let tw0 ← IO.monoMsNow
                              let feLocal := cloneFEnv eInst.fe
                              let (res, slow) ← phaseBWorkerProfiled eInst feLocal (cloneFEnv_eq eInst.fe) nextRef maxW (eInst.pend.size + 1) #[] #[]
                              pure (res, slow, (← IO.monoMsNow) - tw0))
                          let mut tab : Array (Option (Ix.Kernel.Cached.RecordResult .verified eInst)) :=
                            Array.replicate eInst.pend.size none
                          let mut minW := 1000000000
                          let mut maxWDur := 0
                          let mut sumW := 0
                          let mut allSlow : Array (Nat × Nat × Nat × String) := #[]
                          for task in tasks do
                            let (arr, slow, dur) ← IO.ofExcept (← IO.wait task)
                            if dur < minW then minW := dur
                            if dur > maxWDur then maxWDur := dur
                            sumW := sumW + dur
                            for (k, r) in arr do tab := tab.set! k (some r)
                            for s in slow do allSlow := allSlow.push s
                          let topSlow := (allSlow.qsort fun x y => x.1 > y.1).extract 0 5
                          let tB1 ← log s!"checkDecls.phaseB(workers={maxW},minW={minW}ms,maxW={maxWDur}ms,sumW={sumW}ms,slow>=50ms={allSlow.size},top5={repr topSlow})" tA1
                          match Ix.Kernel.Cached.collectChecks .verified eInst tab 0 (fun _ h => nomatch h) with
                          | .error (e, i) => return .error (Refusal.ofTierError p.records (.entry (.kernel e i)))
                          | .ok ⟨hAll⟩ =>
                            match hunits : Ix.Kernel.checkUnits prepDecls with
                            | .error (e, i) => return .error (Refusal.ofTierError p.records (.entry (.kernel e i)))
                            | .ok () =>
                              let fc := Ix.Kernel.Cached.FullyChecked.assemble .verified eInst hAll
                              let kenv := fc.env
                              have hchk : Ix.Kernel.Cached.checkDecls .verified evidence prepDecls limits.fold = .ok kenv :=
                                Ix.Kernel.Cached.fullyChecked_checkDecls .verified fc hunits limits.fold.workers
                              let t8 ← log "checkDecls.units" tB1
                              let tierReadRes : Except (Nat × Ix.Kernel.Reader.ReadError)
                                  { tds : Array (Nat × Ix.Kernel.Tier.TierDecl .anon) //
                                    Ix.Kernel.Admission.readTier
                                      (Ix.Kernel.Admission.streamContext hash t p.pre constants blobs hints.lookup)
                                      tierRecs = .ok tds } :=
                                if hEmpty : tierRecs.isEmpty then
                                  have hnil : tierRecs = #[] := Array.isEmpty_iff.mp hEmpty
                                  .ok ⟨#[], by rw [hnil]; rfl⟩
                                else
                                  match htr : (match tierReadTask with
                                    | some task => task.get
                                    | none => Ix.Kernel.Admission.readTier
                                        (Ix.Kernel.Admission.streamContext hash t p.pre constants blobs hints.lookup)
                                        tierRecs) with
                                  | .error e => .error e
                                  | .ok tds =>
                                    have hres : Ix.Kernel.Admission.readTier
                                        (Ix.Kernel.Admission.streamContext hash t p.pre constants blobs hints.lookup)
                                        tierRecs = .ok tds := by
                                      simp only [tierReadTask, hEmpty, Bool.false_eq_true, ↓reduceIte] at htr; exact htr
                                    .ok ⟨tds, hres⟩
                              match tierReadRes with
                              | .error (i, e) => return .error (Refusal.ofTierError p.records (.read i e))
                              | .ok ⟨tierDecls, ht⟩ =>
                                match htier : Ix.Kernel.Tier.checkTierC (Ix.Kernel.mkFEnv kenv)
                                    (tierDecls.toList.map (·.2)) limits.fold.core with
                                | .error (e, k) =>
                                  return .error (Refusal.ofTierError p.records (.tier e ((tierDecls[k]?.map (·.1)).getD k)))
                                | .ok (_, tier) =>
                                  let _ ← log s!"tier(decls={tierDecls.size})" t8
                                  have ha : Ix.Kernel.Admission.checkBytesTieredUsing (preludeSource p.pre)
                                      hash p.binding limits p.records blobs hints.lookup = .ok (kenv, tier) := by
                                    unfold Ix.Kernel.Admission.checkBytesTieredUsing
                                    simp only [hpref, huniq, hauth, hbind, preludeSource, hd,
                                      Except.mapError, bind, Except.bind]
                                    unfold Ix.Kernel.Admission.checkConstantsTiered
                                      Ix.Kernel.Admission.checkConstantsWith
                                    simp only [hpart, hfence, hr, hchk, ht, htier, prepDecls,
                                      Except.mapError, bind, Except.bind, pure, Except.pure]
                                  have _ := h1
                                  have _ := h2
                                  let res : Accepted :=
                                    { binding := p.binding, table := t, pre := p.pre, limits := limits,
                                      records := p.records, blobs := blobs, hints := hints,
                                      env := kenv, tier := tier, accepted := ha,
                                      constants := constants, decoded := hd, evidence := evidence,
                                      readDecls := readDecls, read := hpart1.symm ▸ hr,
                                      tierDecls := tierDecls, tierRead := hpart2.symm ▸ ht }
                                  return .ok res
      else return .error { stage := .coverage, message := "the ordered records are not the envelope's records" }
    else return .error { stage := .coverage, message := "the prepared binding is not the envelope's" }

/-! ## N5 mode-checker hook

Runs `IxCK.Resource.check` on an accepted closure (`resourceModeCheck`): every
record's binder-data section must be complete and canonical (`recordWellFormed`),
every tier record (`partial`, `unsafe`) carries only default modes and no definition
assertions, definition assertions sit only where `IxCK.Resource.checkDefAssertsPlacement`
allows them, and the resource mode checker runs on every accepted closure, with every
logical record a seed and the run table bound from the sidecar's equations (`runTableOf`).
Callers may still supply a custom `ModeCheckHook`; `defaultModeCheck` runs
`resourceModeCheck`. -/

/-- Extensible resource-mode checking gate invoked on an accepted closure (`N5`). -/
abbrev ModeCheckHook := Accepted → Except Refusal Unit

/-- **The limits of IxCC's `N5` mode check**, at ingress (`resourceModeCheck`) and in
`verify-exe`'s re-run (`CompileClaim.checkClosureModes`): those of `ix compile`'s mode check
(`Ix.ModeCheck`, oracle depth 512). The class oracle spends one unit of its depth per binder of a
telescope (`IxCK.Resource.oTypeClassM`'s `∀` case), so at depth 16 it declined on
`GetElem.noConfusion` (16 binders), at depth 64 it declined on `Ix.Kernel.Role.rec`
(111 binders, reached once Finding 45 removed the `allDefault` short-circuit on `ixvm-c`), and at
depth 256 it declined on `phase1-boundary/fields255` (`mk255`, 257 binders) before reachability
decode could refuse its over-budget constructor.
The limits are part of what an accept claims (`IxCK.Resource.ModeSafe lim`), and
`IxCK.Resource.Proof.checkSound` holds at every limit (`CheckSound` quantifies over them);
no IxCC theorem takes the verdict as a hypothesis. -/
def modeCheckLimits : IxCK.Resource.Limits := { oracle := { depth := 512 } }

/-- **The run table of IxCC's `N5` mode check**, as `ix compile`'s (`Ix.ModeCheck.runTableOf`):
the equation theorem of each proposed definition whose record carries a non-default mode or an
assertion. The pairs are untrusted: a theorem is a kernel-accepted record, and the reading takes
from it only equations `∀ xs, f xs = rhs` (`IxCK.Resource.Reading.runTable`), binding the
constant the equation's left side names. The verdict is about the program as read with this
table. The pairs are not filtered by `Src.Table`'s `checkEqn` or by the resolve priority, so the
body the compiler lowers for a bound definition may differ from the equation's right side; no
lemma relates the two readings. The guarantees about compiled code come from
`Replayed.checkDefAsserts` and `Own.Plain.writtenHonouredE` on the compiled artifact. -/
def runTableOf (s : IxCK.Resource.Subject) (eqns : List (KAddr × KAddr)) : List KAddr :=
  (eqns.filterMap fun (f, t) => do
    let r ← Ix.Kernel.Reader.resolve s.store f
    let c ← s.store r.block
    match IxCK.Resource.recordDefault c with
    | .ok false => some t
    | _ => none).eraseDups

/-- A tier record (`partial`, `unsafe`) carries only default modes and no definition assertions:
nothing reads a tier definition's body, so a mode or an assertion on it would be a promise nothing
checks. -/
def checkTierRecordDefault (a : KAddr) (c : KConstant) : Except Refusal Unit :=
  match IxCK.Resource.recordDefault c with
  | .ok true => pure ()
  | .ok false =>
    throw { stage := .modeCheck, outcome := some .rejected,
            message := "a partial or unsafe (Tier-2) record carries non-default modes or definition assertions",
            record := some a }
  | .error e =>
    throw { stage := .modeCheck, outcome := some .rejected,
            message := s!"malformed modes: {e}", record := some a }

/-- **Where the mode checker's reading fails**: the first logical record, in the order
`IxCK.Resource.readProg` reads them, one of whose references does not read, with that reference
and the reading's message. It repeats the reading `IxCK.Resource.check` does (the same closure,
classifier and run table), so it names the record a refusal or decline of the reading is about;
it is `none` when the reading fails elsewhere (the run table, the raw recursors) or not at all.
Only the message of a failed check uses it. -/
def readingFailureAt (env : Ix.Kernel.Env .anon) (s : IxCK.Resource.Subject) :
    Option (KAddr × String) :=
  let rd := IxCK.Resource.Reading.make s
  let cl := IxCK.Resource.oracleClassifier env (IxCK.Resource.ctorShapes rd) modeCheckLimits.oracle
  match rd.runTable cl with
  | .error _ => none
  | .ok rt =>
    rd.closure.findSome? fun a => do
      let c ← s.store a
      (IxCK.Resource.refsOf a c).findSome? fun r =>
        match rd.readDef cl rt true r with
        | .error e => some (a, s!"{(repr r).pretty}: {e}")
        | .ok _ => none

/-- A mode-check verdict's message, with the record whose reading fails when there is one. -/
def readingFailureNote (env : Ix.Kernel.Env .anon) (s : IxCK.Resource.Subject) (msg : String) :
    String :=
  match readingFailureAt env s with
  | some (a, e) => s!"{msg} (at record {a}, reference {e})"
  | none => msg

/-- **The `N5` mode check over a decoded closure**:
1. every decoded record `(a, c) ∈ constants` (logical and tier) is `recordWellFormed`;
2. every tier record carries only default modes and no definition assertions
   (`checkTierRecordDefault`);
3. `IxCK.Resource.checkDefAssertsPlacement` accepts where the logical closure's definition
   assertions sit (none on a role-bound record, none on a definition with no run body outside
   the extern set);
4. `IxCK.Resource.check` runs on every accepted closure, every logical record a seed, with the
   run table `runTableOf subject eqns` bound: no all-default short cut and no seed filter, so
   `rolesDisjointOk` and `readProg` read the whole logical closure. -/
def resourceModeCheckCore (table : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon)
    (constants : List (KAddr × KConstant)) (blobs : Ix.Kernel.Ingress.Blobs)
    (eqns : List (KAddr × KAddr)) : Except Refusal Unit := do
  for (a, c) in constants do
    (IxCK.Resource.recordWellFormed a c).mapError fun e =>
      { stage := .modeCheck, outcome := some .rejected,
        message := s!"malformed modes: {e}", record := some a }
  for (_, a, c) in (Ix.Kernel.Admission.partitionTier constants).2.toList do
    checkTierRecordDefault a c
  let constMap : Std.HashMap KAddr KConstant :=
    constants.foldl (fun m (a, c) => m.insert a c) {}
  let blobMap : Std.HashMap KAddr ByteArray :=
    blobs.foldl (fun m (a, b) => m.insert a b) {}
  let logicalSeeds := (Ix.Kernel.Admission.partitionTier constants).1.map (·.1)
  let subject : IxCK.Resource.Subject := {
    table
    store := (constMap[·]?)
    blob := (blobMap[·]?)
    seeds := logicalSeeds
  }
  let _ ← (IxCK.Resource.checkDefAssertsPlacement subject).mapError fun e =>
    { stage := .modeCheck, outcome := some .rejected,
      message := s!"malformed modes: {e}" }
  let checked := { subject with runTable := runTableOf subject eqns }
  match IxCK.Resource.check modeCheckLimits env checked with
  | .accept _ _ => pure ()
  | .refuse at_ w =>
    throw { stage := .modeCheck, outcome := some .rejected,
            message := if at_ == "the reading" then readingFailureNote env checked s!"{at_}: {w}"
              else s!"{at_}: {w}" }
  | .decline r =>
    throw { stage := .modeCheck, outcome := some .declined,
            message := readingFailureNote env checked r }

/-! ### Fast parallel & cached `resourceModeCheckCore` (provably equal via `@[csimp]`) -/

private theorem kaddr_beq_iff (a b : KAddr) : (a == b) = true ↔ a = b := by
  cases a with | mk ha =>
  cases b with | mk hb =>
  cases ha with | mk da =>
  cases hb with | mk db =>
  change (da == db) = true ↔ _
  simp [beq_iff_eq]

private local instance : LawfulBEq KAddr where
  eq_of_beq h := (kaddr_beq_iff _ _).mp h
  rfl := (kaddr_beq_iff _ _).mpr rfl

private theorem forIn_id_congr {α β : Type} {f g : α → β → Id (ForInStep β)}
    (h : ∀ a b, f a b = g a b) :
    ∀ (xs : List α) (b : β), forIn (m := Id) xs b f = forIn (m := Id) xs b g
  | [], _ => rfl
  | a :: rest, b => by
    rw [List.forIn_cons, List.forIn_cons, h a b]
    cases g a b with
    | done _ => rfl
    | yield b' => exact forIn_id_congr h rest b'

private theorem forIn_except_congr {ε α β : Type} {f g : α → β → Except ε (ForInStep β)}
    (h : ∀ a b, f a b = g a b) :
    ∀ (xs : List α) (b : β), forIn (m := Except ε) xs b f = forIn (m := Except ε) xs b g
  | [], _ => rfl
  | a :: rest, b => by
    rw [List.forIn_cons, List.forIn_cons, h a b]
    cases g a b with
    | error _ => rfl
    | ok step =>
      cases step with
      | done _ => rfl
      | yield b' => exact forIn_except_congr h rest b'

private def exceptForM {α ε : Type} (f : α → Except ε Unit) : List α → Except ε Unit
  | [] => .ok ()
  | x :: rest =>
    match f x with
    | .error e => .error e
    | .ok () => exceptForM f rest

private theorem forIn_except_gen {α ε : Type} (f : α → Except ε Unit)
    {step : α → PUnit → Except ε (ForInStep PUnit)}
    (hstep : ∀ x u, step x u = match f x with
      | .error e => .error e
      | .ok () => .ok (ForInStep.yield PUnit.unit)) :
    ∀ (xs : List α), forIn (m := Except ε) xs PUnit.unit step = exceptForM f xs
  | [] => rfl
  | x :: rest => by
    rw [List.forIn_cons, hstep x PUnit.unit]
    unfold exceptForM
    cases f x with
    | error _ => rfl
    | ok u =>
      cases u
      exact forIn_except_gen f hstep rest

private theorem exceptForM_map_id {α ε : Type} (f : α → Except ε Unit) :
    ∀ (xs : List α), exceptForM id (xs.map f) = exceptForM f xs
  | [] => rfl
  | x :: rest => by
    simp only [List.map_cons, exceptForM, id_eq]
    cases f x with
    | error _ => rfl
    | ok u => cases u; exact exceptForM_map_id f rest

private theorem exceptForM_eq_parMap {α ε : Type} (w : Nat) (f : α → Except ε Unit) (xs : List α) :
    exceptForM id (parMap w f xs.toArray).toList = exceptForM f xs := by
  rw [parMap_eq, Array.toList_map, List.toList_toArray, exceptForM_map_id]

private theorem exceptForM_ok_mem {α ε : Type} {f : α → Except ε Unit} :
    ∀ {xs : List α}, exceptForM f xs = .ok () → ∀ x ∈ xs, f x = .ok ()
  | [], _, _, hm => by cases hm
  | x₀ :: rest, h, x, hm => by
    unfold exceptForM at h
    cases hx : f x₀ with
    | error _ => rw [hx] at h; cases h
    | ok u =>
      cases u
      rw [hx] at h
      rcases List.mem_cons.mp hm with rfl | htail
      · exact hx
      · exact exceptForM_ok_mem h x htail

private theorem foldl_insert_mem {κ α : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] :
    ∀ (xs : List (κ × α)) (m : Std.HashMap κ α) (k : κ) (v : α),
      (xs.foldl (fun acc (a, b) => acc.insert a b) m)[k]? = some v →
      (k, v) ∈ xs ∨ m[k]? = some v
  | [], _, _, _, h => .inr h
  | (a, b) :: rest, m, k, v, h => by
    rw [List.foldl_cons] at h
    rcases foldl_insert_mem rest (m.insert a b) k v h with hm | hm
    · exact .inl (List.mem_cons_of_mem _ hm)
    · rw [Std.HashMap.getElem?_insert] at hm
      split at hm
      · rename_i heq
        have hka : k = a := (beq_iff_eq.mp heq).symm
        cases hm
        subst hka
        exact .inl List.mem_cons_self
      · exact .inr hm

private theorem foldl_insert_getElem?_eq {κ α : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] :
    ∀ (xs : List (κ × α)) (m₁ m₂ : Std.HashMap κ α),
      (∀ k : κ, m₁[k]? = m₂[k]?) → ∀ k : κ,
        (xs.foldl (fun acc (a, b) => acc.insert a b) m₁)[k]? =
        (xs.foldl (fun acc (a, b) => acc.insert a b) m₂)[k]?
  | [], _, _, heq, k => heq k
  | (a, b) :: rest, m₁, m₂, heq, k => by
    simp only [List.foldl_cons]
    apply foldl_insert_getElem?_eq rest
    intro j
    simp only [Std.HashMap.getElem?_insert, heq j]

private def mapOfKeys {κ α : Type} [BEq κ] [Hashable κ]
    (f : κ → α) (keys : Array κ) : Std.HashMap κ α :=
  let pairs := parMap 32 (fun k => (k, f k)) keys
  pairs.foldl (fun m (k, v) => m.insert k v) (Std.HashMap.emptyWithCapacity keys.size)

private def cachedFn {κ α : Type} [BEq κ] [Hashable κ]
    (f : κ → α) (m : Std.HashMap κ α) (k : κ) : α :=
  match m[k]? with
  | some v => v
  | none => f k

private theorem mapOfKeys_sound {κ α : Type} [BEq κ] [Hashable κ] [LawfulBEq κ]
    (f : κ → α) (keys : Array κ) (k : κ) (v : α)
    (h : (mapOfKeys f keys)[k]? = some v) : v = f k := by
  unfold mapOfKeys at h
  rw [parMap_eq, ← Array.foldl_toList, Array.toList_map] at h
  rcases foldl_insert_mem (keys.toList.map fun k => (k, f k))
      (Std.HashMap.emptyWithCapacity keys.size) k v h with hm | hm
  · rcases List.mem_map.mp hm with ⟨k', _, heq⟩
    cases heq
    rfl
  · simp at hm

private theorem cachedFn_eq {κ α : Type} [BEq κ] [Hashable κ] [LawfulBEq κ]
    (f : κ → α) (keys : Array κ) :
    cachedFn f (mapOfKeys f keys) = f := by
  funext k
  unfold cachedFn
  cases h : (mapOfKeys f keys)[k]? with
  | none => rfl
  | some v => exact mapOfKeys_sound f keys k v h

private def buildAssocMap {κ α : Type} [BEq κ] [Hashable κ]
    (xs : Array (κ × α)) : Std.HashMap κ α :=
  xs.foldr (fun (k, v) m => m.insert k v) (Std.HashMap.emptyWithCapacity xs.size)

private theorem foldr_insert_getElem? {κ α : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] :
    ∀ (xs : List (κ × α)) (m : Std.HashMap κ α) (k : κ),
      (xs.foldr (fun (a, b) acc => acc.insert a b) m)[k]? =
        match xs.find? (fun p => p.1 == k) with
        | some (_, v) => some v
        | none => m[k]?
  | [], _, _ => rfl
  | (a, b) :: rest, m, k => by
    simp only [List.foldr_cons, List.find?_cons, Std.HashMap.getElem?_insert]
    cases (a == k) with
    | true => rfl
    | false => exact foldr_insert_getElem? rest m k

private theorem buildAssocMap_getElem? {κ α : Type} [BEq κ] [Hashable κ] [LawfulBEq κ]
    (xs : Array (κ × α)) (k : κ) :
    (buildAssocMap xs)[k]? = (xs.find? (·.1 == k)).map (·.2) := by
  unfold buildAssocMap
  rw [← Array.foldr_toList, foldr_insert_getElem?, ← Array.find?_toList]
  cases xs.toList.find? (fun p => p.1 == k) with
  | none => simp
  | some _ => rfl

private def hashSetOfArray {κ : Type} [BEq κ] [Hashable κ] (xs : Array κ) : Std.HashSet κ :=
  xs.foldl (fun s x => s.insert x) (Std.HashSet.emptyWithCapacity xs.size)

private theorem foldl_hashSet_contains {κ : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] :
    ∀ (xs : List κ) (s : Std.HashSet κ) (k : κ),
      (xs.foldl (fun acc x => acc.insert x) s).contains k = (s.contains k || xs.contains k)
  | [], _, _ => by simp
  | x :: rest, s, k => by
    rw [List.foldl_cons, foldl_hashSet_contains rest (s.insert x) k,
      Std.HashSet.contains_insert, List.contains_cons]
    cases h : (x == k) with
    | true =>
      have hk : (k == x) = true := beq_iff_eq.mpr (beq_iff_eq.mp h).symm
      simp [hk]
    | false =>
      have hk : (k == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm (beq_eq_false_iff_ne.mp h))
      simp [hk]

private theorem hashSetOfArray_contains {κ : Type} [BEq κ] [Hashable κ] [LawfulBEq κ]
    (xs : Array κ) (k : κ) :
    (hashSetOfArray xs).contains k = xs.contains k := by
  unfold hashSetOfArray
  rw [← Array.foldl_toList, foldl_hashSet_contains]
  simp

private theorem foldl_hashSet_any_eq {α κ : Type} [BEq κ] [Hashable κ] [LawfulBEq κ]
    (f : α → κ) (xs : Array α) (k : κ) :
    (xs.foldl (fun s x => s.insert (f x)) (Std.HashSet.emptyWithCapacity xs.size)).contains k =
      xs.any (fun x => f x == k) := by
  have h1 : xs.foldl (fun s x => s.insert (f x)) (Std.HashSet.emptyWithCapacity xs.size) =
      (xs.map f).foldl (fun s y => s.insert y) (Std.HashSet.emptyWithCapacity xs.size) := by
    rw [Array.foldl_map]
  rw [h1, ← Array.foldl_toList, foldl_hashSet_contains]
  simp only [Std.HashSet.contains_emptyWithCapacity, Bool.false_or, Array.toList_map,
    List.contains_eq_any_beq, List.any_map, Function.comp_def, ← Array.any_toList]
  congr 1; funext x
  by_cases h : f x = k
  · subst h; simp
  · have h1' : (k == f x) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
    have h2' : (f x == k) = false := beq_eq_false_iff_ne.mpr h
    rw [h1', h2']

private theorem forIn_unit_ok {α ε : Type}
    {step : α → PUnit → Except ε (ForInStep PUnit)}
    (hstep : ∀ a u, step a u = .ok (ForInStep.yield PUnit.unit)) :
    ∀ (xs : List α), forIn (m := Except ε) xs PUnit.unit step = .ok PUnit.unit
  | [] => rfl
  | a :: rest => by rw [List.forIn_cons, hstep a PUnit.unit]; exact forIn_unit_ok hstep rest

private theorem reading_complete_of_wf (rd : IxCK.Resource.Reading)
    (hwf : ∀ a c, rd.s.store a = some c → IxCK.Resource.recordWellFormed a c = .ok ()) :
    rd.complete =
      if rd.walked then .ok ()
      else .error "decline: the closure's walk reached its step limit" := by
  unfold IxCK.Resource.Reading.complete
  cases hw : rd.walked with
  | false => rfl
  | true =>
    simp only [↓reduceIte, ← Array.forIn_toList]
    rw [forIn_unit_ok (fun a _ => by
      cases hs : rd.s.store a with
      | none => rfl
      | some c => dsimp only; rw [hwf a c hs]; rfl) rd.closure.toList]
    rfl

private def checkDefAssertsPlacementFast (s : IxCK.Resource.Subject)
    (closure : Array KAddr) (walked : Bool) : Except String Bool := do
  unless walked do throw "decline: the closure's walk reached its step limit"
  let roleBlocks : Std.HashSet KAddr :=
    s.table.bound.foldl (init := {}) fun acc (_, x) =>
      let b := match Ix.Kernel.Reader.resolve s.store x with
        | some r => r.block
        | none => x
      acc.insert b
  let mut hasAsserts := false
  for a in closure do
    let some c := s.store a | continue
    unless c.modesCanonical do
      throw s!"record {a}: a theorem carries definition assertions"
    let defs : Array (Nat × _root_.Ixon.Definition) := match c.info with
      | .defn d => #[(0, d)]
      | .muts ms => ms.zipIdx.filterMap fun
        | (.defn d, i) => some (i, d)
        | _ => none
      | _ => #[]
    for (i, d) in defs do
      if d.asserts != {} then
        hasAsserts := true
        if roleBlocks.contains a then
          throw "a constant the role table binds sits in a record that carries modes"
        let ref : IxCK.Resource.Ref := .member a i
        let runnable := d.kind == .defn && d.safety == .safe
        unless runnable || IxCK.Resource.isExtern s ref do
          throw "an annotated constant with no run body is not in the extern set: its modes are promises nothing checks"
  return hasAsserts

private theorem reading_make_eq (s : IxCK.Resource.Subject) (fuel : Nat)
    (closure : Array KAddr) (walked : Bool)
    (hcw : IxCK.Resource.closureOf s.store (s.seeds ++ s.runTable ++ s.externs) fuel = (closure, walked)) :
    IxCK.Resource.Reading.make s fuel =
      { s
        cx := Ix.Kernel.Reader.contextWith (md := .anon) s.store s.blob s.table
          (closure.filterMap fun a => (s.store a).map (a, ·))
        closure, walked } := by
  unfold IxCK.Resource.Reading.make
  dsimp only
  rw [hcw]

private theorem checkDefAssertsPlacementFast_eq (s : IxCK.Resource.Subject)
    (closure : Array KAddr) (walked : Bool)
    (hcw : IxCK.Resource.closureOf s.store (s.seeds ++ s.runTable ++ s.externs)
      IxCK.Resource.closureFuel = (closure, walked))
    (hwf : ∀ a c, s.store a = some c → IxCK.Resource.recordWellFormed a c = .ok ()) :
    checkDefAssertsPlacementFast s closure walked = IxCK.Resource.checkDefAssertsPlacement s := by
  have hcomp := reading_complete_of_wf (IxCK.Resource.Reading.make s IxCK.Resource.closureFuel) hwf
  unfold IxCK.Resource.checkDefAssertsPlacement checkDefAssertsPlacementFast
  dsimp only
  rw [hcomp]
  simp only [reading_make_eq s IxCK.Resource.closureFuel closure walked hcw]
  cases walked with
  | false => rfl
  | true =>
    simp only [↓reduceIte, ← Array.forIn_toList]
    congr 1

private def ctorShapesAtRef (rd : IxCK.Resource.Reading) (r : IxCK.Resource.Ref) :
    Option (List IxCK.Resource.CtorShape) := do
  let ind ← IxCK.Resource.inductiveAt? rd.s r
  let x ← (rd.rcx IxCK.Resource.noClasses r).toOption
  let .member _ i := r | none
  let base := IxCK.Resource.rootBase x.c i
  let nP := ind.params.toNat
  (List.range ind.ctors.size).mapM fun ci => do
    let ctor ← ind.ctors[ci]?
    let type ← (x.toK [] ctor.typ).toOption
    let ((alls, _, _), _) ← ((IxCK.Resource.inBlock x.rm (IxCK.Resource.rootKey (base + 1 + ci))
      (IxCK.Resource.readForalls x IxCK.Resource.readFuel ctor.typ
        (IxCK.Resource.readSkel x IxCK.Resource.readFuel))).run {}).toOption
    pure { type, nParams := nP, erased := (alls.drop nP).map fun (m, _, _) => m.input == .erased }

private def ctorShapesFast (rd : IxCK.Resource.Reading)
    (m : Std.HashMap IxCK.Resource.Ref (Option (List IxCK.Resource.CtorShape)))
    (k : Ix.Kernel.Key .anon) : Option (List IxCK.Resource.CtorShape) := do
  let a ← IxCK.Resource.keyAddress rd.s k
  let r ← Ix.Kernel.Reader.resolve rd.s.store a
  cachedFn (ctorShapesAtRef rd) m r

private theorem ctorShapesFast_eq (rd : IxCK.Resource.Reading) (indRefs : Array IxCK.Resource.Ref) :
    ctorShapesFast rd (mapOfKeys (ctorShapesAtRef rd) indRefs) = IxCK.Resource.ctorShapes rd := by
  funext k
  unfold ctorShapesFast
  rw [cachedFn_eq]
  rfl

private def buildRoleMap (s : IxCK.Resource.Subject) :
    Std.HashMap IxCK.Resource.Ref Ix.Kernel.Role :=
  s.table.bound.foldr (fun (role, a) m =>
    match Ix.Kernel.Reader.resolve s.store a with
    | some r => m.insert r role
    | none => m) (Std.HashMap.emptyWithCapacity s.table.bound.size)

private theorem buildRoleMap_getElem? (s : IxCK.Resource.Subject) (r : IxCK.Resource.Ref) :
    (buildRoleMap s)[r]? = IxCK.Resource.roleOf? s r := by
  unfold buildRoleMap IxCK.Resource.roleOf?
  rw [← Array.foldr_toList, ← Array.find?_toList]
  suffices h : ∀ (xs : List (Ix.Kernel.Role × KAddr)) (m : Std.HashMap IxCK.Resource.Ref Ix.Kernel.Role),
      (xs.foldr (fun (role, a) acc =>
        match Ix.Kernel.Reader.resolve s.store a with
        | some r' => acc.insert r' role
        | none => acc) m)[r]? =
      match (xs.find? fun (_, a) => Ix.Kernel.Reader.resolve s.store a == some r).map (·.1) with
      | some role => some role
      | none => m[r]? by
    have := h s.table.bound.toList (Std.HashMap.emptyWithCapacity s.table.bound.size)
    rw [this]
    cases (s.table.bound.toList.find? fun (_, a) => Ix.Kernel.Reader.resolve s.store a == some r).map (·.1) <;>
      simp
  intro xs m
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨role, a⟩ := p
    simp only [List.foldr_cons, List.find?_cons]
    cases Ix.Kernel.Reader.resolve s.store a with
    | none => simpa using ih
    | some r' =>
      simp only [Std.HashMap.getElem?_insert]
      cases hbeq : (r' == r) with
      | true =>
        have : (some r' == some r) = true := by simpa using hbeq
        simp [this]
      | false =>
        have : (some r' == some r) = false := by simpa using hbeq
        simp [this, ih]

private def readDefFast (rd : IxCK.Resource.Reading) (cl : IxCK.Resource.Classifier)
    (rt : Array (IxCK.Resource.Ref × IxCK.Resource.RunDef))
    (roleMap : Std.HashMap IxCK.Resource.Ref Ix.Kernel.Role)
    (caseShapeMap : Std.HashMap IxCK.Resource.Ref (Option IxCK.Resource.CaseInfo))
    (caseOrTreeMap : Std.HashMap IxCK.Resource.Ref (Option IxCK.Resource.CaseInfo))
    (r : IxCK.Resource.Ref) : Except String IxCK.Resource.RunDef := do
  if let some role := roleMap[r]? then
    let some c := rd.s.store r.block | throw s!"record {r.block} is missing"
    unless (← IxCK.Resource.recordDefault c) do
      throw "a constant the role table binds sits in a record that carries modes"
    if let some p := IxCK.Resource.primOf rd.s role then return .prim p
  if let some (_, d) := rt.find? (·.1 == r) then
    return d
  let x ← rd.rcx cl r
  let caseOf := cachedFn (IxCK.Resource.caseShape rd.s rt 16) caseShapeMap
  match r with
  | .ctor b i ci => do
    let .muts ms := x.c.info | throw "a constructor outside a block"
    let some (.indc ind) := ms[i]? | throw "a constructor of no inductive"
    let some ctor := ind.ctors[ci]? | throw "constructor index out of range"
    let fields ← IxCK.Resource.readCtorFields x i ci ind.params.toNat ctor.fields.toNat ctor.typ
      (IxCK.Resource.rootKey (IxCK.Resource.rootBase x.c i + 1 + ci))
    pure (.ctor (.member b i) ci ind.params.toNat fields)
  | .member _ i => do
    let base := IxCK.Resource.rootBase x.c i
    if let some info := caseOf r then
      let some (_, d) := IxCK.Resource.definitionAt? rd.s r | throw "a case shape that is no definition"
      IxCK.Resource.caseModes x info d.typ d.value (IxCK.Resource.rootKey base) (IxCK.Resource.rootKey (base + 1))
      return .caseDef info
    let member : Option _root_.Ixon.MutConst := match x.c.info with
      | .muts ms => ms[i]?
      | .defn d => some (.defn d)
      | .recr rr => some (.recr rr)
      | _ => none
    match x.c.info, member with
    | .axio a, _ =>
      if IxCK.Resource.isExtern rd.s r then IxCK.Resource.externAt x a.typ (IxCK.Resource.rootKey 0)
      else IxCK.Resource.stuckAt x a.typ (IxCK.Resource.rootKey 0)
    | .quot q, _ => IxCK.Resource.stuckAt x q.typ (IxCK.Resource.rootKey 0)
    | _, some (.indc ind) =>
      pure (.ind ((List.range ind.ctors.size).toArray.map fun ci => ConstRef.ctor r.block i ci))
    | _, some (.recr rr) => IxCK.Resource.stuckAt x rr.typ (IxCK.Resource.rootKey base)
    | _, some (.defn d) =>
      let runnable := d.kind == .defn && d.safety == .safe
      if IxCK.Resource.isExtern rd.s r then IxCK.Resource.externAt x d.typ (IxCK.Resource.rootKey base)
      else if runnable then
        IxCK.Resource.readBody x (cachedFn (IxCK.Resource.caseOrTree rd.s rt 16) caseOrTreeMap)
          IxCK.Resource.readFuel true d.typ d.value
          (IxCK.Resource.rootKey base) (IxCK.Resource.rootKey (base + 1))
      else IxCK.Resource.stuckDefAt x d (IxCK.Resource.rootKey base)
    | _, _ => throw "no constant at this reference"

private theorem readDefFast_eq (rd : IxCK.Resource.Reading) (cl : IxCK.Resource.Classifier)
    (rt : Array (IxCK.Resource.Ref × IxCK.Resource.RunDef))
    (defnRefs : Array IxCK.Resource.Ref) (r : IxCK.Resource.Ref) :
    let caseShapeMap := mapOfKeys (IxCK.Resource.caseShape rd.s rt 16) defnRefs
    let caseOrTreeStep := fun r' =>
      match cachedFn (IxCK.Resource.caseShape rd.s rt 16) caseShapeMap r' with
      | some k => some { k with inner := #[] }
      | none => IxCK.Resource.matchTree rd.s rt 16 r'
    let caseOrTreeMap := mapOfKeys caseOrTreeStep defnRefs
    readDefFast rd cl rt (buildRoleMap rd.s) caseShapeMap caseOrTreeMap r =
      rd.readDef cl rt true r := by
  intro caseShapeMap caseOrTreeStep caseOrTreeMap
  have hstep : caseOrTreeStep = IxCK.Resource.caseOrTree rd.s rt 16 := by
    funext r'
    unfold IxCK.Resource.caseOrTree
    dsimp only [caseOrTreeStep, caseShapeMap]
    rw [cachedFn_eq]
    rfl
  unfold readDefFast IxCK.Resource.Reading.readDef
  have hcs : cachedFn (IxCK.Resource.caseShape rd.s rt 16) caseShapeMap =
      IxCK.Resource.caseShape rd.s rt 16 := cachedFn_eq _ _
  have hcot : cachedFn (IxCK.Resource.caseOrTree rd.s rt 16) caseOrTreeMap =
      IxCK.Resource.caseOrTree rd.s rt 16 := by
    dsimp only [caseOrTreeMap]
    rw [hstep, cachedFn_eq]
  simp only [buildRoleMap_getElem?, hcs, hcot]
  cases IxCK.Resource.roleOf? rd.s r with
  | none =>
    cases rt.find? (·.1 == r) with
    | some _ => rfl
    | none =>
      cases rd.rcx cl r with
      | error _ => rfl
      | ok x =>
        cases r with
        | ctor b i ci =>
          cases x.c.info with
          | muts ms =>
            cases ms[i]? with
            | none => rfl
            | some mc => cases mc <;> rfl
          | defn _ | recr _ | axio _ | quot _ | cPrj _ | rPrj _ | iPrj _ | dPrj _ => rfl
        | member b i =>
          cases IxCK.Resource.caseShape rd.s rt 16 (.member b i) with
          | some info =>
            cases IxCK.Resource.definitionAt? rd.s (.member b i) <;> rfl
          | none =>
            cases x.c.info with
            | muts ms =>
              cases ms[i]? with
              | none => rfl
              | some mc => cases mc <;> rfl
            | defn _ | recr _ | axio _ | quot _ | cPrj _ | rPrj _ | iPrj _ | dPrj _ => rfl
  | some role =>
    cases rd.s.store r.block with
    | none => rfl
    | some c =>
      cases IxCK.Resource.recordDefault c with
      | error _ => rfl
      | ok b =>
        cases b with
        | false => rfl
        | true =>
          cases IxCK.Resource.primOf rd.s role with
          | some _ => rfl
          | none =>
            cases rt.find? (·.1 == r) with
            | some _ => rfl
            | none =>
              cases rd.rcx cl r with
              | error _ => rfl
              | ok x =>
                cases r with
                | ctor b i ci =>
                  cases x.c.info with
                  | muts ms =>
                    cases ms[i]? with
                    | none => rfl
                    | some mc => cases mc <;> rfl
                  | defn _ | recr _ | axio _ | quot _ | cPrj _ | rPrj _ | iPrj _ | dPrj _ => rfl
                | member b i =>
                  cases IxCK.Resource.caseShape rd.s rt 16 (.member b i) with
                  | some info =>
                    cases IxCK.Resource.definitionAt? rd.s (.member b i) <;> rfl
                  | none =>
                    cases x.c.info with
                    | muts ms =>
                      cases ms[i]? with
                      | none => rfl
                      | some mc => cases mc <;> rfl
                    | defn _ | recr _ | axio _ | quot _ | cPrj _ | rPrj _ | iPrj _ | dPrj _ => rfl

private def collectExceptPairs {α β ε : Type} :
    List (Except ε (α × β)) → Array (α × β) → Except ε (Array (α × β))
  | [], acc => .ok acc
  | .error e :: _, _ => .error e
  | .ok p :: rest, acc => collectExceptPairs rest (acc.push p)

private theorem forIn_refs_gen (f : IxCK.Resource.Ref → Except String IxCK.Resource.RunDef)
    {step : IxCK.Resource.Ref → Array (IxCK.Resource.Ref × IxCK.Resource.RunDef) →
      Except String (ForInStep (Array (IxCK.Resource.Ref × IxCK.Resource.RunDef)))}
    (hstep : ∀ r acc, step r acc =
      match f r with
      | .error e => .error e
      | .ok d => .ok (ForInStep.yield (acc.push (r, d)))) :
    ∀ (rs : List IxCK.Resource.Ref) (acc : Array (IxCK.Resource.Ref × IxCK.Resource.RunDef)),
      forIn (m := Except String) rs acc step =
        collectExceptPairs (rs.map fun r => (r, ·) <$> f r) acc
  | [], _ => rfl
  | r :: rest, acc => by
    rw [List.forIn_cons, hstep r acc]
    simp only [List.map_cons, Functor.map, Except.map]
    cases f r with
    | error _ => rfl
    | ok d =>
      simp only [bind, Except.bind, collectExceptPairs]
      exact forIn_refs_gen f hstep rest (acc.push (r, d))

private theorem collectExceptPairs_append {α β ε : Type} :
    ∀ (xs ys : List (Except ε (α × β))) (acc : Array (α × β)),
      collectExceptPairs (xs ++ ys) acc =
        (collectExceptPairs xs acc).bind (collectExceptPairs ys)
  | [], _, _ => rfl
  | .error _ :: _, _, _ => rfl
  | .ok p :: rest, ys, acc => collectExceptPairs_append rest ys (acc.push p)

private theorem forIn_closure_refs_gen
    (store : Ix.Kernel.Reader.Store)
    (f : IxCK.Resource.Ref → Except String IxCK.Resource.RunDef)
    {step : KAddr → Array (IxCK.Resource.Ref × IxCK.Resource.RunDef) →
      Except String (ForInStep (Array (IxCK.Resource.Ref × IxCK.Resource.RunDef)))}
    (hstep : ∀ a acc, step a acc =
      match store a with
      | none => .ok (ForInStep.yield acc)
      | some c =>
        (collectExceptPairs ((IxCK.Resource.refsOf a c).toList.map fun r => (r, ·) <$> f r) acc).bind
          fun defs' => .ok (ForInStep.yield defs')) :
    ∀ (cs : List KAddr) (acc : Array (IxCK.Resource.Ref × IxCK.Resource.RunDef)),
      forIn (m := Except String) cs acc step =
      collectExceptPairs
        ((cs.flatMap fun a => match store a with
          | some c => (IxCK.Resource.refsOf a c).toList
          | none => []).map fun r => (r, ·) <$> f r) acc
  | [], _ => rfl
  | a :: rest, acc => by
    rw [List.forIn_cons, hstep a acc]
    simp only [List.flatMap_cons, List.map_append, collectExceptPairs_append]
    cases store a with
    | none =>
      simp only [List.map_nil, collectExceptPairs, bind, Except.bind]
      exact forIn_closure_refs_gen store f hstep rest acc
    | some c =>
      dsimp only
      cases collectExceptPairs ((IxCK.Resource.refsOf a c).toList.map fun r => (r, ·) <$> f r) acc with
      | error _ => rfl
      | ok acc' =>
        simp only [bind, Except.bind]
        exact forIn_closure_refs_gen store f hstep rest acc'

private def termTouchesNonDefaultSet (bad : Std.HashSet KAddr) : IxCK.Resource.Term → Bool
  | .const r _ => bad.contains r.block
  | .app f a _ => termTouchesNonDefaultSet bad f || termTouchesNonDefaultSet bad a
  | .lam _ _ _ _ b => termTouchesNonDefaultSet bad b
  | .letE _ _ v b => termTouchesNonDefaultSet bad v || termTouchesNonDefaultSet bad b
  | .proj s _ e _ => bad.contains s.block || termTouchesNonDefaultSet bad e
  | .case k mj alts ex _ =>
    bad.contains k.ind.block || termTouchesNonDefaultSet bad mj ||
      alts.attach.any (fun ⟨a, _⟩ => termTouchesNonDefaultSet bad a) ||
      ex.attach.any (fun ⟨e, _⟩ => termTouchesNonDefaultSet bad e)
  | _ => false

private theorem termTouchesNonDefaultSet_eq (bad : Array KAddr) :
    ∀ t : IxCK.Resource.Term,
      termTouchesNonDefaultSet (hashSetOfArray bad) t =
        IxCK.Resource.termTouchesNonDefault bad t
  | .irr => by simp [termTouchesNonDefaultSet, IxCK.Resource.termTouchesNonDefault]
  | .var _ _ => by simp [termTouchesNonDefaultSet, IxCK.Resource.termTouchesNonDefault]
  | .natLit _ => by simp [termTouchesNonDefaultSet, IxCK.Resource.termTouchesNonDefault]
  | .strLit _ => by simp [termTouchesNonDefaultSet, IxCK.Resource.termTouchesNonDefault]
  | .const r _ => by
    simp only [termTouchesNonDefaultSet, IxCK.Resource.termTouchesNonDefault, hashSetOfArray_contains]
  | .app f a _ => by
    simp only [termTouchesNonDefaultSet, IxCK.Resource.termTouchesNonDefault,
      termTouchesNonDefaultSet_eq bad f, termTouchesNonDefaultSet_eq bad a]
  | .lam _ _ _ _ b => by
    simp only [termTouchesNonDefaultSet, IxCK.Resource.termTouchesNonDefault,
      termTouchesNonDefaultSet_eq bad b]
  | .letE _ _ v b => by
    simp only [termTouchesNonDefaultSet, IxCK.Resource.termTouchesNonDefault,
      termTouchesNonDefaultSet_eq bad v, termTouchesNonDefaultSet_eq bad b]
  | .proj s _ e _ => by
    simp only [termTouchesNonDefaultSet, IxCK.Resource.termTouchesNonDefault,
      hashSetOfArray_contains, termTouchesNonDefaultSet_eq bad e]
  | .case k mj alts ex _ => by
    have halts : alts.attach.any (fun ⟨a, _⟩ => termTouchesNonDefaultSet (hashSetOfArray bad) a) =
        alts.attach.any (fun ⟨a, _⟩ => IxCK.Resource.termTouchesNonDefault bad a) := by
      congr 1; funext ⟨a, _⟩; exact termTouchesNonDefaultSet_eq bad a
    have hex : ex.attach.any (fun ⟨e, _⟩ => termTouchesNonDefaultSet (hashSetOfArray bad) e) =
        ex.attach.any (fun ⟨e, _⟩ => IxCK.Resource.termTouchesNonDefault bad e) := by
      congr 1; funext ⟨e, _⟩; exact termTouchesNonDefaultSet_eq bad e
    simp only [termTouchesNonDefaultSet, IxCK.Resource.termTouchesNonDefault,
      hashSetOfArray_contains, termTouchesNonDefaultSet_eq bad mj, halts, hex]

private def checkOneBody (lim : IxCK.Resource.Limits) (P : IxCK.Resource.Prog)
    (defsMap : Std.HashMap IxCK.Resource.Ref IxCK.Resource.RunDef)
    (r : IxCK.Resource.Ref) : Option (IxCK.Resource.Ref × Except IxCK.Resource.Halt Unit) :=
  match defsMap[r]? with
  | some (.body params res rc rsk body) =>
    some (r, (IxCK.Resource.anDef P lim.depth params res rc rsk body).run' { steps := lim.steps })
  | _ => none

private def foldBodyResults :
    List (Option (IxCK.Resource.Ref × Except IxCK.Resource.Halt Unit)) → Nat → IxCK.Resource.Verdict
  | [], n => .accept n false
  | none :: rest, n => foldBodyResults rest n
  | some (_, .ok ()) :: rest, n => foldBodyResults rest (n + 1)
  | some (r, .error (.refuse w)) :: _, _ => .refuse (IxCK.Resource.refName r) w
  | some (r, .error (.decline w)) :: _, _ => .decline s!"{IxCK.Resource.refName r}: {w}"

private def checkBodiesFast (lim : IxCK.Resource.Limits) (P : IxCK.Resource.Prog)
    (defsMap : Std.HashMap IxCK.Resource.Ref IxCK.Resource.RunDef)
    (rs : List IxCK.Resource.Ref) : IxCK.Resource.Verdict :=
  foldBodyResults (parMapChunked 16 (checkOneBody lim P defsMap) rs.toArray).toList 0

private def foldBodyPair :
    List (Option (IxCK.Resource.Ref × Except IxCK.Resource.Halt Unit)) → Nat →
    Option IxCK.Resource.Verdict × Nat
  | [], n => (none, n)
  | none :: rest, n => foldBodyPair rest n
  | some (_, .ok ()) :: rest, n => foldBodyPair rest (n + 1)
  | some (r, .error (.refuse w)) :: _, n => (some (.refuse (IxCK.Resource.refName r) w), n)
  | some (r, .error (.decline w)) :: _, n => (some (.decline s!"{IxCK.Resource.refName r}: {w}"), n)

private theorem foldBodyResults_eq_pair :
    ∀ (xs : List (Option (IxCK.Resource.Ref × Except IxCK.Resource.Halt Unit))) (n : Nat),
      foldBodyResults xs n =
        match (foldBodyPair xs n).1 with
        | some v => v
        | none => .accept (foldBodyPair xs n).2 false
  | [], _ => rfl
  | none :: rest, n => foldBodyResults_eq_pair rest n
  | some (_, .ok ()) :: rest, n => foldBodyResults_eq_pair rest (n + 1)
  | some (_, .error (.refuse _)) :: _, _ => rfl
  | some (_, .error (.decline _)) :: _, _ => rfl

private theorem forIn_checkBodies_pair (lim : IxCK.Resource.Limits) (P : IxCK.Resource.Prog)
    {step : IxCK.Resource.Ref → Option IxCK.Resource.Verdict × Nat →
      Id (ForInStep (Option IxCK.Resource.Verdict × Nat))}
    (hstep : ∀ r n, step r (none, n) =
      match P.find? r with
      | some (.body params res rc rsk body) =>
        match (IxCK.Resource.anDef P lim.depth params res rc rsk body).run' { steps := lim.steps } with
        | .ok () => pure (ForInStep.yield (none, n + 1))
        | .error (.refuse w) => pure (ForInStep.done (some (.refuse (IxCK.Resource.refName r) w), n))
        | .error (.decline w) => pure (ForInStep.done (some (.decline s!"{IxCK.Resource.refName r}: {w}"), n))
      | _ => pure (ForInStep.yield (none, n))) :
    ∀ (l : List IxCK.Resource.Ref) (n : Nat),
      forIn (m := Id) l (none, n) step =
        foldBodyPair (l.map (checkOneBody lim P (buildAssocMap P.defs))) n
  | [], _ => rfl
  | r :: rest, n => by
    simp only [List.map_cons, List.forIn_cons, hstep r n]
    unfold checkOneBody
    rw [buildAssocMap_getElem?]
    change _ = foldBodyPair ((match P.find? r with
      | some (.body params res rc rsk body) =>
        some (r, (IxCK.Resource.anDef P lim.depth params res rc rsk body).run' { steps := lim.steps })
      | _ => none) :: _) n
    cases P.find? r with
    | none => exact forIn_checkBodies_pair lim P hstep rest n
    | some d =>
      cases d with
      | body params res rc rsk body =>
        dsimp only
        cases (IxCK.Resource.anDef P lim.depth params res rc rsk body).run' { steps := lim.steps } with
        | ok u => cases u; exact forIn_checkBodies_pair lim P hstep rest (n + 1)
        | error hlt => cases hlt <;> rfl
      | _ =>
        exact forIn_checkBodies_pair lim P hstep rest n

private theorem checkBodiesFast_eq (lim : IxCK.Resource.Limits) (P : IxCK.Resource.Prog)
    (rs : List IxCK.Resource.Ref) :
    checkBodiesFast lim P (buildAssocMap P.defs) rs = IxCK.Resource.checkBodies lim P rs := by
  unfold checkBodiesFast IxCK.Resource.checkBodies
  rw [parMapChunked_eq, Array.toList_map, List.toList_toArray]
  simp only [Id.run, bind, pure]
  rw [forIn_checkBodies_pair lim P (fun r n => by
    cases P.find? r with
    | none => rfl
    | some d =>
      cases d with
      | body params res rc rsk body =>
        cases (IxCK.Resource.anDef P lim.depth params res rc rsk body).run' { steps := lim.steps } with
        | ok u => cases u; rfl
        | error hlt => cases hlt <;> rfl
      | _ => rfl) rs 0]
  rw [foldBodyResults_eq_pair]
  cases foldBodyPair (rs.map (checkOneBody lim P (buildAssocMap P.defs))) 0 with
  | mk o n => cases o <;> rfl

private def scanNonDefault (defFn : KAddr → Except String Bool)
    (defMap : Std.HashMap KAddr (Except String Bool))
    (store : Ix.Kernel.Reader.Store) :
    List KAddr → Array KAddr → Except IxCK.Resource.Verdict (Array KAddr)
  | [], acc => .ok acc
  | a :: rest, acc =>
    match store a with
    | none => scanNonDefault defFn defMap store rest acc
    | some _ =>
      match cachedFn defFn defMap a with
      | .ok true => scanNonDefault defFn defMap store rest acc
      | .ok false => scanNonDefault defFn defMap store rest (acc.push a)
      | .error e => .error (.refuse s!"record {a}" s!"malformed modes: {e}")

private def scanNonDefaultPair (defFn : KAddr → Except String Bool)
    (defMap : Std.HashMap KAddr (Except String Bool))
    (store : Ix.Kernel.Reader.Store) :
    List KAddr → Array KAddr → Option IxCK.Resource.Verdict × Array KAddr
  | [], acc => (none, acc)
  | a :: rest, acc =>
    match store a with
    | none => scanNonDefaultPair defFn defMap store rest acc
    | some _ =>
      match cachedFn defFn defMap a with
      | .ok true => scanNonDefaultPair defFn defMap store rest acc
      | .ok false => scanNonDefaultPair defFn defMap store rest (acc.push a)
      | .error e => (some (.refuse s!"record {a}" s!"malformed modes: {e}"), acc)

private theorem scanNonDefault_pair_rel (defFn : KAddr → Except String Bool)
    (defMap : Std.HashMap KAddr (Except String Bool))
    (store : Ix.Kernel.Reader.Store) :
    ∀ (xs : List KAddr) (acc : Array KAddr),
      match scanNonDefault defFn defMap store xs acc with
      | .error v => (scanNonDefaultPair defFn defMap store xs acc).1 = some v
      | .ok nd => scanNonDefaultPair defFn defMap store xs acc = (none, nd)
  | [], _ => rfl
  | a :: rest, acc => by
    unfold scanNonDefault scanNonDefaultPair
    cases store a with
    | none => exact scanNonDefault_pair_rel defFn defMap store rest acc
    | some _ =>
      cases cachedFn defFn defMap a with
      | error _ => rfl
      | ok b =>
        cases b with
        | true => exact scanNonDefault_pair_rel defFn defMap store rest acc
        | false => exact scanNonDefault_pair_rel defFn defMap store rest (acc.push a)

private theorem forIn_scanNonDefault_pair
    (defFn : KAddr → Except String Bool)
    (defMap : Std.HashMap KAddr (Except String Bool))
    (store : Ix.Kernel.Reader.Store)
    (hdef : ∀ a c, store a = some c → cachedFn defFn defMap a = IxCK.Resource.recordDefault c)
    {step : KAddr → Option IxCK.Resource.Verdict × Array KAddr →
      Id (ForInStep (Option IxCK.Resource.Verdict × Array KAddr))}
    (hstep : ∀ a acc, step a (none, acc) =
      match store a with
      | none => pure (ForInStep.yield (none, acc))
      | some c =>
        match IxCK.Resource.recordDefault c with
        | .ok true => pure (ForInStep.yield (none, acc))
        | .ok false => pure (ForInStep.yield (none, acc.push a))
        | .error e => pure (ForInStep.done (some (.refuse s!"record {a}" s!"malformed modes: {e}"), acc))) :
    ∀ (xs : List KAddr) (acc : Array KAddr),
      forIn (m := Id) xs (none, acc) step = scanNonDefaultPair defFn defMap store xs acc
  | [], _ => rfl
  | a :: rest, acc => by
    rw [List.forIn_cons, hstep a acc]
    unfold scanNonDefaultPair
    cases hs : store a with
    | none => exact forIn_scanNonDefault_pair defFn defMap store hdef hstep rest acc
    | some c =>
      dsimp only
      rw [hdef a c hs]
      cases IxCK.Resource.recordDefault c with
      | error _ => rfl
      | ok b =>
        cases b with
        | true => exact forIn_scanNonDefault_pair defFn defMap store hdef hstep rest acc
        | false => exact forIn_scanNonDefault_pair defFn defMap store hdef hstep rest (acc.push a)

private def checkFast (env : Ix.Kernel.Env .anon) (checked : IxCK.Resource.Subject)
    (closure : Array KAddr) (walked : Bool)
    (defMap : Std.HashMap KAddr (Except String Bool)) : IxCK.Resource.Verdict := Id.run do
  unless IxCK.Resource.rolesDisjointOk checked do
    return .refuse "the role table" "a primitive role is bound to an inductive type"
  unless walked do
    let e := "decline: the closure's walk reached its step limit"
    return if e.startsWith "decline:" then .decline s!"the closure: {e}" else .refuse "the closure" e
  let defFn : KAddr → Except String Bool := fun a =>
    match checked.store a with | some c => IxCK.Resource.recordDefault c | none => .ok true
  let nonDefault ← match scanNonDefault defFn defMap checked.store closure.toList #[] with
    | .ok nd => pure nd
    | .error v => return v
  let records := closure.filterMap fun a => (checked.store a).map (a, ·)
  let rd : IxCK.Resource.Reading :=
    { s := checked,
      cx := Ix.Kernel.Reader.contextWith (md := .anon) checked.store checked.blob checked.table records,
      closure := closure, walked := walked }
  let indRefs : Array IxCK.Resource.Ref := Id.run do
    let mut out : Array IxCK.Resource.Ref := #[]
    for a in closure do
      if let some c := checked.store a then
        if let .muts ms := c.info then
          for h : i in [0:ms.size] do
            if let .indc _ := ms[i] then
              out := out.push (.member a i)
    return out
  let ctorShapesMap := mapOfKeys (ctorShapesAtRef rd) indRefs
  let cl := IxCK.Resource.oracleClassifier env (ctorShapesFast rd ctorShapesMap) modeCheckLimits.oracle
  let rt ← match rd.runTable cl with
    | .ok rt => pure rt
    | .error e => return IxCK.Resource.readFailure "the reading" e
  let roleMap := buildRoleMap checked
  let defnRefs : Array IxCK.Resource.Ref := Id.run do
    let mut out : Array IxCK.Resource.Ref := Array.mkEmpty closure.size
    for a in closure do
      if let some c := checked.store a then
        match c.info with
        | .defn d => if d.kind == .defn && d.safety == .safe then out := out.push (.member a 0)
        | .muts ms =>
          for h : i in [0:ms.size] do
            if let .defn d := ms[i] then
              if d.kind == .defn && d.safety == .safe then out := out.push (.member a i)
        | _ => pure ()
    return out
  let caseShapeMap := mapOfKeys (IxCK.Resource.caseShape rd.s rt 16) defnRefs
  let caseOrTreeStep : IxCK.Resource.Ref → Option IxCK.Resource.CaseInfo := fun r' =>
    match cachedFn (IxCK.Resource.caseShape rd.s rt 16) caseShapeMap r' with
    | some k => some { k with inner := #[] }
    | none => IxCK.Resource.matchTree rd.s rt 16 r'
  let caseOrTreeMap := mapOfKeys caseOrTreeStep defnRefs
  let allRefs : Array IxCK.Resource.Ref := closure.flatMap fun a =>
    match checked.store a with
    | some c => IxCK.Resource.refsOf a c
    | none => #[]
  let readRes := parMapWorkers 32
    (fun () =>
      let clL := IxCK.Resource.oracleClassifier env (ctorShapesFast rd (cloneHashMap ctorShapesMap))
        modeCheckLimits.oracle
      (clL, cloneHashMap roleMap, cloneHashMap caseShapeMap, cloneHashMap caseOrTreeMap))
    (fun (clL, roleMapL, caseShapeMapL, caseOrTreeMapL) r =>
      (r, ·) <$> readDefFast rd clL rt roleMapL caseShapeMapL caseOrTreeMapL r)
    allRefs
  let defs ← match collectExceptPairs readRes.toList (Array.mkEmpty allRefs.size) with
    | .ok ds => pure ds
    | .error e => return IxCK.Resource.readFailure "the reading" e
  if let .error e := rd.rawRecursors cl defs then
    return IxCK.Resource.readFailure "the reading" e
  let P : IxCK.Resource.Prog := { defs, nat := IxCK.Resource.roleRef? checked .nat }
  if nonDefault.isEmpty && checked.runTable.isEmpty then return .accept 0 true
  let nonDefaultSet := hashSetOfArray nonDefault
  let rtBlocks := rt.foldl (fun s (f, _) => s.insert f.block) (Std.HashSet.emptyWithCapacity rt.size)
  let defsMap := buildAssocMap P.defs
  let touches (p : KAddr) : Bool :=
    nonDefaultSet.contains p || match checked.store p with
      | some pc => match pc.info with
        | .dPrj x => nonDefaultSet.contains x.block
        | .iPrj x => nonDefaultSet.contains x.block
        | .cPrj x => nonDefaultSet.contains x.block
        | .rPrj x => nonDefaultSet.contains x.block
        | _ => false
      | none => false
  let mut toCheck : Array IxCK.Resource.Ref := #[]
  for a in closure do
    let some c := checked.store a | continue
    if touches a || c.refs.any touches || rtBlocks.contains a then
      for r in IxCK.Resource.refsOf a c do toCheck := toCheck.push r
    else
      for r in IxCK.Resource.refsOf a c do
        if let some (.body _ _ _ _ t) := defsMap[r]? then
          if termTouchesNonDefaultSet nonDefaultSet t then toCheck := toCheck.push r
  checkBodiesFast modeCheckLimits P defsMap toCheck.toList

private theorem checkFast_eq (env : Ix.Kernel.Env .anon) (checked : IxCK.Resource.Subject)
    (closure : Array KAddr) (walked : Bool) (defKeys : Array KAddr)
    (hcw : IxCK.Resource.closureOf checked.store
      (checked.seeds ++ checked.runTable ++ checked.externs) modeCheckLimits.walk =
      (closure, walked))
    (hwf : ∀ a c, checked.store a = some c → IxCK.Resource.recordWellFormed a c = .ok ()) :
    let defFn : KAddr → Except String Bool := fun a =>
      match checked.store a with | some c => IxCK.Resource.recordDefault c | none => .ok true
    checkFast env checked closure walked (mapOfKeys defFn defKeys) =
      IxCK.Resource.check modeCheckLimits env checked := by
  intro defFn
  have hcomp := reading_complete_of_wf
    (IxCK.Resource.Reading.make checked modeCheckLimits.walk) hwf
  unfold checkFast IxCK.Resource.check
  cases hdisj : IxCK.Resource.rolesDisjointOk checked with
  | false => rfl
  | true =>
    dsimp only
    rw [hcomp]
    simp only [reading_make_eq checked modeCheckLimits.walk closure walked hcw, ↓reduceIte]
    cases walked with
    | false => rfl
    | true =>
      simp only [↓reduceIte, ← Array.forIn_toList, Id.run, bind, pure]
      have hdef : ∀ a c, checked.store a = some c →
          cachedFn defFn (mapOfKeys defFn defKeys) a = IxCK.Resource.recordDefault c := by
        intro a c hs
        rw [cachedFn_eq]
        simp only [defFn, hs]
      rw [forIn_scanNonDefault_pair defFn (mapOfKeys defFn defKeys) checked.store hdef
        (fun a acc => by
          cases checked.store a with
          | none => rfl
          | some c => cases IxCK.Resource.recordDefault c with
            | error _ => rfl
            | ok b => cases b <;> rfl) closure.toList #[]]
      have hrel := scanNonDefault_pair_rel defFn (mapOfKeys defFn defKeys) checked.store closure.toList #[]
      cases hsc : scanNonDefault defFn (mapOfKeys defFn defKeys) checked.store closure.toList #[] with
      | error v =>
        rw [hsc] at hrel
        simp only [hrel]
      | ok nonDefault =>
        rw [hsc] at hrel
        simp only [hrel]
        rw [ctorShapesFast_eq]
        let rd : IxCK.Resource.Reading :=
          { s := checked
            cx := Ix.Kernel.Reader.contextWith (md := .anon) checked.store checked.blob checked.table
              (closure.filterMap fun a => (checked.store a).map (a, ·))
            closure := closure
            walked := true }
        let cl := IxCK.Resource.oracleClassifier env (IxCK.Resource.ctorShapes rd) modeCheckLimits.oracle
        have hreadMake : IxCK.Resource.Reading.make checked = rd :=
          reading_make_eq checked IxCK.Resource.closureFuel closure true hcw
        unfold IxCK.Resource.readProg
        simp only [hreadMake, reading_complete_of_wf rd hwf, rd, ↓reduceIte, pure, Except.pure,
          bind, Except.bind]
        cases hrt : rd.runTable cl with
        | error _ => rfl
        | ok rt =>
          dsimp only
          rw [parMapWorkers_eq, Array.toList_map]
          simp only [cloneHashMap_eq, ctorShapesFast_eq]
          have hflat : (closure.flatMap fun a =>
              match checked.store a with
              | some c => IxCK.Resource.refsOf a c
              | none => #[]).toList =
              closure.toList.flatMap fun a =>
                match checked.store a with
                | some c => (IxCK.Resource.refsOf a c).toList
                | none => [] := by
            rw [Array.toList_flatMap]
            congr 1; funext a
            cases checked.store a <;> rfl
          rw [hflat]
          have hreadDefEq : ∀ defnRefs : Array IxCK.Resource.Ref,
              (fun r => (r, ·) <$>
                readDefFast rd cl rt (buildRoleMap checked)
                  (mapOfKeys (IxCK.Resource.caseShape rd.s rt 16) defnRefs)
                  (mapOfKeys (fun r' =>
                    match cachedFn (IxCK.Resource.caseShape rd.s rt 16)
                        (mapOfKeys (IxCK.Resource.caseShape rd.s rt 16) defnRefs) r' with
                    | some k => some { k with inner := #[] }
                    | none => IxCK.Resource.matchTree rd.s rt 16 r') defnRefs) r) =
              (fun r => (r, ·) <$> rd.readDef cl rt true r) := by
            intro defnRefs
            funext r
            exact congrArg ((r, ·) <$> ·) (readDefFast_eq rd cl rt defnRefs r)
          rw [hreadDefEq]
          have hmkEmpty : Array.mkEmpty (closure.flatMap fun a =>
              match checked.store a with
              | some c => IxCK.Resource.refsOf a c
              | none => #[]).size = (#[] : Array (IxCK.Resource.Ref × IxCK.Resource.RunDef)) := rfl
          rw [hmkEmpty]
          simp only [← Array.forIn_toList]
          have hdefsSub : ∀ step,
              (∀ a acc, step a acc = match checked.store a with
                | none => .ok (ForInStep.yield acc)
                | some c => (collectExceptPairs ((IxCK.Resource.refsOf a c).toList.map fun r =>
                    (r, ·) <$> rd.readDef cl rt true r) acc).bind fun defs' => .ok (ForInStep.yield defs')) →
              forIn (m := Except String) closure.toList #[] step =
                collectExceptPairs ((closure.toList.flatMap fun a =>
                  match checked.store a with
                  | some c => (IxCK.Resource.refsOf a c).toList
                  | none => []).map fun r => (r, ·) <$> rd.readDef cl rt true r) #[] :=
            fun _ hs => forIn_closure_refs_gen checked.store (rd.readDef cl rt true) hs closure.toList #[]
          rw [hdefsSub _ (fun a acc => by
            cases checked.store a with
            | none => rfl
            | some c =>
              dsimp only
              rw [forIn_refs_gen (rd.readDef cl rt true)
                (fun r dacc => by cases rd.readDef cl rt true r <;> rfl)
                (IxCK.Resource.refsOf a c).toList acc]
              rfl)]
          cases collectExceptPairs _ #[] with
          | error _ => rfl
          | ok defs =>
            dsimp only
            cases hraw : rd.rawRecursors cl defs with
            | error _ => rfl
            | ok u =>
              cases u
              dsimp only
              cases hfp : (nonDefault.isEmpty && checked.runTable.isEmpty) with
              | true => rfl
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                let P : IxCK.Resource.Prog := { defs, nat := IxCK.Resource.roleRef? checked .nat }
                rw [checkBodiesFast_eq modeCheckLimits P]
                congr 2
                apply forIn_id_congr
                intro a tc
                cases checked.store a with
                | none => rfl
                | some c =>
                  dsimp only
                  have hrtb : (rt.foldl (fun s (f, _) => s.insert f.block)
                        (Std.HashSet.emptyWithCapacity rt.size)).contains a =
                      rt.any (fun (f, _) => f.block == a) :=
                    foldl_hashSet_any_eq (fun p : IxCK.Resource.Ref × IxCK.Resource.RunDef => p.1.block) rt a
                  simp only [hashSetOfArray_contains, hrtb]
                  refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
                  congr 1
                  apply forIn_id_congr
                  intro r q
                  rw [buildAssocMap_getElem?]
                  change (match P.find? r with
                    | some (.body _ _ _ _ t) =>
                      if termTouchesNonDefaultSet (hashSetOfArray nonDefault) t then
                        pure (ForInStep.yield (q.push r))
                      else pure (ForInStep.yield q)
                    | _ => pure (ForInStep.yield q) : Id _) = _
                  cases P.find? r with
                  | none => rfl
                  | some d =>
                    cases d with
                    | body _ _ _ _ t => dsimp only; rw [termTouchesNonDefaultSet_eq]; rfl
                    | _ => rfl

private def runTableOfFast (s : IxCK.Resource.Subject)
    (defFn : KAddr → Except String Bool)
    (defMap : Std.HashMap KAddr (Except String Bool))
    (eqns : List (KAddr × KAddr)) : List KAddr :=
  (eqns.filterMap fun (f, t) => do
    let r ← Ix.Kernel.Reader.resolve s.store f
    let _ ← s.store r.block
    match cachedFn defFn defMap r.block with
    | .ok false => some t
    | _ => none).eraseDups

private theorem list_filterMap_congr {α β : Type} {f g : α → Option β} (h : ∀ x, f x = g x) :
    ∀ xs : List α, xs.filterMap f = xs.filterMap g
  | [] => rfl
  | x :: rest => by simp only [List.filterMap_cons, h x, list_filterMap_congr h rest]

private theorem runTableOfFast_eq (s : IxCK.Resource.Subject) (defKeys : Array KAddr)
    (eqns : List (KAddr × KAddr)) :
    let defFn : KAddr → Except String Bool := fun a =>
      match s.store a with | some c => IxCK.Resource.recordDefault c | none => .ok true
    runTableOfFast s defFn (mapOfKeys defFn defKeys) eqns = runTableOf s eqns := by
  intro defFn
  unfold runTableOfFast runTableOf
  congr 1
  apply list_filterMap_congr
  intro ⟨f, t⟩
  dsimp only [bind, Option.bind]
  cases Ix.Kernel.Reader.resolve s.store f with
  | none => rfl
  | some r =>
    dsimp only
    cases hs : s.store r.block with
    | none => rfl
    | some c =>
      dsimp only
      rw [cachedFn_eq]
      simp only [defFn, hs]

/-- Parallel, cache-accelerated `N5` mode check, provably identical to
`resourceModeCheckCore` (`resourceModeCheckCore_eq_fast`):
- checks `recordWellFormed` once in parallel across chunks, eliminating the 3 redundant
  whole-closure `recordWellFormed` scans inside `checkDefAssertsPlacement`, `check`, and `readProg`;
- runs `partitionTier` and `closureOf`/`Reading.make` once instead of 3 times;
- precomputes `recordDefault`, `roleOf?`, `ctorShapes`, `caseShape`, and `caseOrTree` in
  parallel into `Std.HashMap`s so per-node oracle and call-site lookups are O(1);
- runs `readDef` and `checkBodies` in parallel across chunks and replaces `Prog.find?`'s
  quadratic linear scan with an O(1) `Std.HashMap`. -/
private def modeCheckWfEntry (x : KAddr × KConstant) : Except Refusal Unit :=
  (IxCK.Resource.recordWellFormed x.1 x.2).mapError fun e =>
    { stage := .modeCheck, outcome := some .rejected,
      message := s!"malformed modes: {e}", record := some x.1 }

private def modeCheckTierEntry (x : Nat × KAddr × KConstant) : Except Refusal Unit :=
  checkTierRecordDefault x.2.1 x.2.2

private def modeCheckVerdict (env : Ix.Kernel.Env .anon) (checked : IxCK.Resource.Subject) :
    IxCK.Resource.Verdict → Except Refusal Unit
  | .accept _ _ => pure ()
  | .refuse at_ w =>
    throw { stage := .modeCheck, outcome := some .rejected,
            message := if at_ == "the reading" then readingFailureNote env checked s!"{at_}: {w}"
              else s!"{at_}: {w}" }
  | .decline r =>
    throw { stage := .modeCheck, outcome := some .declined,
            message := readingFailureNote env checked r }

private def modeCheckBodyFast (env : Ix.Kernel.Env .anon)
    (subject : IxCK.Resource.Subject) (eqns : List (KAddr × KAddr)) : Except Refusal Unit := do
  let cwSub := IxCK.Resource.closureOf subject.store
    (subject.seeds ++ subject.runTable ++ subject.externs) IxCK.Resource.closureFuel
  let _ ← (checkDefAssertsPlacementFast subject cwSub.1 cwSub.2).mapError fun e =>
    { stage := .modeCheck, outcome := some .rejected,
      message := s!"malformed modes: {e}" }
  let defFn : KAddr → Except String Bool := fun a =>
    match subject.store a with | some c => IxCK.Resource.recordDefault c | none => .ok true
  let defMap := mapOfKeys defFn cwSub.1
  let rtAddrs := runTableOfFast subject defFn defMap eqns
  let checked := { subject with runTable := rtAddrs }
  let cwChk :=
    if rtAddrs.isEmpty then cwSub
    else IxCK.Resource.closureOf checked.store
      (checked.seeds ++ checked.runTable ++ checked.externs) modeCheckLimits.walk
  modeCheckVerdict env checked (checkFast env checked cwChk.1 cwChk.2 defMap)

private theorem except_mapError_bind_congr {ε₁ ε₂ α β : Type}
    (f : ε₁ → ε₂) {x y : Except ε₁ α} {k₁ k₂ : α → Except ε₂ β}
    (hxy : x = y) (hk : ∀ a, k₁ a = k₂ a) :
    (x.mapError f).bind k₁ = (y.mapError f).bind k₂ := by
  subst hxy
  cases x with
  | error _ => rfl
  | ok a => exact hk a

private theorem modeCheckBodyFast_eq (env : Ix.Kernel.Env .anon)
    (subject : IxCK.Resource.Subject) (eqns : List (KAddr × KAddr))
    (hsubRT : subject.runTable = [])
    (hwf : ∀ a c, subject.store a = some c → IxCK.Resource.recordWellFormed a c = .ok ()) :
    modeCheckBodyFast env subject eqns =
    ((IxCK.Resource.checkDefAssertsPlacement subject).mapError fun e =>
      { stage := .modeCheck, outcome := some .rejected,
        message := s!"malformed modes: {e}" }).bind fun _ =>
      modeCheckVerdict env { subject with runTable := runTableOf subject eqns }
        (IxCK.Resource.check modeCheckLimits env { subject with runTable := runTableOf subject eqns }) := by
  unfold modeCheckBodyFast
  dsimp only
  cases hcwSub : IxCK.Resource.closureOf subject.store
      (subject.seeds ++ subject.runTable ++ subject.externs) IxCK.Resource.closureFuel with
  | mk subCl subW =>
    dsimp only
    apply except_mapError_bind_congr _ (checkDefAssertsPlacementFast_eq subject subCl subW hcwSub hwf)
    intro _
    rw [runTableOfFast_eq subject subCl eqns]
    let rtAddrs := runTableOf subject eqns
    let checked : IxCK.Resource.Subject := { subject with runTable := rtAddrs }
    cases hcwChk : IxCK.Resource.closureOf checked.store
        (checked.seeds ++ checked.runTable ++ checked.externs) modeCheckLimits.walk with
    | mk chkCl chkW =>
      have hcwEq : (if rtAddrs.isEmpty then (subCl, subW) else (chkCl, chkW)) = (chkCl, chkW) := by
        cases he : rtAddrs.isEmpty with
        | false => rfl
        | true =>
          have hnil : rtAddrs = [] := List.isEmpty_iff.mp he
          have hsame : IxCK.Resource.closureOf subject.store
              (subject.seeds ++ subject.runTable ++ subject.externs) IxCK.Resource.closureFuel =
              IxCK.Resource.closureOf checked.store
              (checked.seeds ++ checked.runTable ++ checked.externs) modeCheckLimits.walk := by
            simp only [checked, hnil, hsubRT, modeCheckLimits]
          rw [← hsame, hcwSub] at hcwChk
          simpa [he] using hcwChk
      rw [hcwEq]
      dsimp only
      exact congrArg (modeCheckVerdict env checked) (checkFast_eq env checked chkCl chkW subCl hcwChk hwf)

def resourceModeCheckCoreFast (table : Ix.Kernel.RoleTable) (env : Ix.Kernel.Env .anon)
    (constants : List (KAddr × KConstant)) (blobs : Ix.Kernel.Ingress.Blobs)
    (eqns : List (KAddr × KAddr)) : Except Refusal Unit := do
  exceptForM id (parMap 32 modeCheckWfEntry constants.toArray).toList
  let part := Ix.Kernel.Admission.partitionTier constants
  exceptForM modeCheckTierEntry part.2.toList
  let constMap : Std.HashMap KAddr KConstant :=
    constants.foldl (fun m (a, c) => m.insert a c)
      (Std.HashMap.emptyWithCapacity constants.length)
  let blobMap : Std.HashMap KAddr ByteArray :=
    blobs.foldl (fun m (a, b) => m.insert a b)
      (Std.HashMap.emptyWithCapacity blobs.length)
  let logicalSeeds := part.1.map (·.1)
  let subject : IxCK.Resource.Subject := {
    table
    store := (constMap[·]?)
    blob := (blobMap[·]?)
    seeds := logicalSeeds
  }
  modeCheckBodyFast env subject eqns

/-- Opt-in profiled `defaultModeCheck` (used only when `IXCC_PHASE_LOG=1` is set in the CLI). -/
def modeCheckProfiled (a : Accepted) : IO (Except Refusal Unit) := do
  let log := fun (name : String) (t0 : Nat) => do
    let t1 ← IO.monoMsNow
    IO.eprintln s!"[ixcc-phase] modeCheck.{name}: {t1 - t0} ms"
    pure t1
  let t0 ← IO.monoMsNow
  match exceptForM id (parMap 32 modeCheckWfEntry a.constants.toArray).toList with
  | .error e => return .error e
  | .ok () => pure ()
  let t1 ← log "recordWF" t0
  let part := Ix.Kernel.Admission.partitionTier a.constants
  match exceptForM modeCheckTierEntry part.2.toList with
  | .error e => return .error e
  | .ok () => pure ()
  let constMap : Std.HashMap KAddr KConstant :=
    a.constants.foldl (fun m (k, c) => m.insert k c)
      (Std.HashMap.emptyWithCapacity a.constants.length)
  let blobMap : Std.HashMap KAddr ByteArray :=
    a.blobs.foldl (fun m (k, b) => m.insert k b)
      (Std.HashMap.emptyWithCapacity a.blobs.length)
  let logicalSeeds := part.1.map (·.1)
  let subject : IxCK.Resource.Subject := {
    table := a.table, store := (constMap[·]?), blob := (blobMap[·]?), seeds := logicalSeeds
  }
  let t2 ← log "maps" t1
  let cwSub := IxCK.Resource.closureOf subject.store
    (subject.seeds ++ subject.runTable ++ subject.externs) IxCK.Resource.closureFuel
  let t3 ← log s!"closureOf(n={cwSub.1.size})" t2
  match (checkDefAssertsPlacementFast subject cwSub.1 cwSub.2).mapError (fun e =>
      ({ stage := .modeCheck, outcome := some .rejected, message := s!"malformed modes: {e}" } : Refusal)) with
  | .error e => return .error e
  | .ok _ => pure ()
  let t4 ← log "defAsserts" t3
  let defFn : KAddr → Except String Bool := fun k =>
    match subject.store k with | some c => IxCK.Resource.recordDefault c | none => .ok true
  let defMap := mapOfKeys defFn cwSub.1
  let rtAddrs := runTableOfFast subject defFn defMap a.eqns
  let checked := { subject with runTable := rtAddrs }
  let cwChk :=
    if rtAddrs.isEmpty then cwSub
    else IxCK.Resource.closureOf checked.store
      (checked.seeds ++ checked.runTable ++ checked.externs) modeCheckLimits.walk
  let t5 ← log s!"defMap+rt(rt={rtAddrs.length})" t4
  let closure := cwChk.1
  let walked := cwChk.2
  unless IxCK.Resource.rolesDisjointOk checked do
    return .error { stage := .modeCheck, outcome := some .rejected, message := "the role table: a primitive role is bound to an inductive type" }
  unless walked do
    return .error { stage := .modeCheck, outcome := some .declined, message := "the closure: decline: the closure's walk reached its step limit" }
  let nonDefault ← match scanNonDefault defFn defMap checked.store closure.toList #[] with
    | .ok nd => pure nd
    | .error v => return modeCheckVerdict a.env checked v
  let records := closure.filterMap fun k => (checked.store k).map (k, ·)
  let rd : IxCK.Resource.Reading :=
    { s := checked,
      cx := Ix.Kernel.Reader.contextWith (md := .anon) checked.store checked.blob checked.table records,
      closure := closure, walked := walked }
  let t6 ← log s!"rdMake(nd={nonDefault.size})" t5
  let indRefs : Array IxCK.Resource.Ref := Id.run do
    let mut out : Array IxCK.Resource.Ref := #[]
    for k in closure do
      if let some c := checked.store k then
        if let .muts ms := c.info then
          for h : i in [0:ms.size] do
            if let .indc _ := ms[i] then
              out := out.push (.member k i)
    return out
  let ctorShapesMap := mapOfKeys (ctorShapesAtRef rd) indRefs
  let cl := IxCK.Resource.oracleClassifier a.env (ctorShapesFast rd ctorShapesMap) modeCheckLimits.oracle
  let t7 ← log s!"ctorShapes(n={indRefs.size})" t6
  let rt ← match rd.runTable cl with
    | .ok rt => pure rt
    | .error e => return modeCheckVerdict a.env checked (IxCK.Resource.readFailure "the reading" e)
  let t8 ← log s!"runTable(n={rt.size})" t7
  let roleMap := buildRoleMap checked
  let defnRefs : Array IxCK.Resource.Ref := Id.run do
    let mut out : Array IxCK.Resource.Ref := Array.mkEmpty closure.size
    for k in closure do
      if let some c := checked.store k then
        match c.info with
        | .defn d => if d.kind == .defn && d.safety == .safe then out := out.push (.member k 0)
        | .muts ms =>
          for h : i in [0:ms.size] do
            if let .defn d := ms[i] then
              if d.kind == .defn && d.safety == .safe then out := out.push (.member k i)
        | _ => pure ()
    return out
  let caseShapeMap := mapOfKeys (IxCK.Resource.caseShape rd.s rt 16) defnRefs
  let caseOrTreeStep : IxCK.Resource.Ref → Option IxCK.Resource.CaseInfo := fun r' =>
    match cachedFn (IxCK.Resource.caseShape rd.s rt 16) caseShapeMap r' with
    | some k => some { k with inner := #[] }
    | none => IxCK.Resource.matchTree rd.s rt 16 r'
  let caseOrTreeMap := mapOfKeys caseOrTreeStep defnRefs
  let t9 ← log s!"caseMaps(defns={defnRefs.size})" t8
  let allRefs : Array IxCK.Resource.Ref := closure.flatMap fun k =>
    match checked.store k with
    | some c => IxCK.Resource.refsOf k c
    | none => #[]
  let nRefs := allRefs.size
  let nWorkers := 64
  let nextRef ← IO.mkRef 0
  let mut rTasks := Array.emptyWithCapacity nWorkers
  for _ in [0:nWorkers] do
    rTasks := rTasks.push (← IO.asTask (prio := .dedicated) do
      let tw0 ← IO.monoMsNow
      let constMapL := cloneHashMap constMap
      let blobMapL := cloneHashMap blobMap
      let checkedL : IxCK.Resource.Subject := { checked with store := (constMapL[·]?), blob := (blobMapL[·]?) }
      let rdL : IxCK.Resource.Reading :=
        { s := checkedL,
          cx := Ix.Kernel.Reader.contextWith (md := .anon) checkedL.store checkedL.blob checkedL.table records,
          closure := closure, walked := walked }
      let ctorShapesMapL := cloneHashMap ctorShapesMap
      let clL := IxCK.Resource.oracleClassifier a.env (ctorShapesFast rdL ctorShapesMapL) modeCheckLimits.oracle
      let roleMapL := cloneHashMap roleMap
      let caseShapeMapL := cloneHashMap caseShapeMap
      let caseOrTreeMapL := cloneHashMap caseOrTreeMap
      let mut out : Array (Nat × Except String (IxCK.Resource.Ref × IxCK.Resource.RunDef)) := #[]
      let mut slow : Array (Nat × Nat) := #[]
      for _ in [0:nRefs + 1] do
        let (lo, hi) ← nextRef.modifyGet fun cur =>
          if cur ≥ nRefs then ((nRefs, nRefs), cur)
          else
            let hi := Nat.min nRefs (cur + 16)
            ((cur, hi), hi)
        if lo ≥ hi then break
        for idx in [lo:hi] do
          let i := nRefs - 1 - idx
          let r := allRefs[i]!
          let tr0 ← IO.monoMsNow
          let res := (r, ·) <$> readDefFast rdL clL rt roleMapL caseShapeMapL caseOrTreeMapL r
          let dt := (← IO.monoMsNow) - tr0
          if dt ≥ 20 then slow := slow.push (dt, i)
          out := out.push (i, res)
      pure (out, slow, (← IO.monoMsNow) - tw0))
  let mut readRes : Array (Except String (IxCK.Resource.Ref × IxCK.Resource.RunDef)) :=
    Array.replicate nRefs (.error "unfilled")
  let mut rMinW := 1000000000
  let mut rMaxW := 0
  let mut rSumW := 0
  let mut rSlow : Array (Nat × Nat) := #[]
  for task in rTasks do
    let (arr, slow, dur) ← IO.ofExcept (← IO.wait task)
    if dur < rMinW then rMinW := dur
    if dur > rMaxW then rMaxW := dur
    rSumW := rSumW + dur
    for (i, res) in arr do readRes := readRes.set! i res
    for s in slow do rSlow := rSlow.push s
  let rTopSlow := (rSlow.qsort fun x y => x.1 > y.1).extract 0 5
  let defs ← match collectExceptPairs readRes.toList (Array.mkEmpty allRefs.size) with
    | .ok ds => pure ds
    | .error e => return modeCheckVerdict a.env checked (IxCK.Resource.readFailure "the reading" e)
  let t10 ← log s!"readDefFast(refs={allRefs.size},minW={rMinW}ms,maxW={rMaxW}ms,sumW={rSumW}ms,slow>=20ms={rSlow.size},top5={repr rTopSlow})" t9
  if let .error e := rd.rawRecursors cl defs then
    return modeCheckVerdict a.env checked (IxCK.Resource.readFailure "the reading" e)
  let t11 ← log "rawRecursors" t10
  let P : IxCK.Resource.Prog := { defs, nat := IxCK.Resource.roleRef? checked .nat }
  if nonDefault.isEmpty && checked.runTable.isEmpty then
    let _ ← log "checkBodies(skip)" t11
    return .ok ()
  let nonDefaultSet := hashSetOfArray nonDefault
  let rtBlocks := rt.foldl (fun s (f, _) => s.insert f.block) (Std.HashSet.emptyWithCapacity rt.size)
  let defsMap := buildAssocMap P.defs
  let touches (p : KAddr) : Bool :=
    nonDefaultSet.contains p || match checked.store p with
      | some pc => match pc.info with
        | .dPrj x => nonDefaultSet.contains x.block
        | .iPrj x => nonDefaultSet.contains x.block
        | .cPrj x => nonDefaultSet.contains x.block
        | .rPrj x => nonDefaultSet.contains x.block
        | _ => false
      | none => false
  let mut toCheck : Array IxCK.Resource.Ref := #[]
  for k in closure do
    let some c := checked.store k | continue
    if touches k || c.refs.any touches || rtBlocks.contains k then
      for r in IxCK.Resource.refsOf k c do toCheck := toCheck.push r
    else
      for r in IxCK.Resource.refsOf k c do
        if let some (.body _ _ _ _ t) := defsMap[r]? then
          if termTouchesNonDefaultSet nonDefaultSet t then toCheck := toCheck.push r
  let v := checkBodiesFast modeCheckLimits P defsMap toCheck.toList
  let _ ← log s!"checkBodies(n={toCheck.size})" t11
  return modeCheckVerdict a.env checked v

private theorem except_bind_congr {ε α β : Type} {x y : Except ε α} {k₁ k₂ : α → Except ε β}
    (hxy : x = y) (hk : ∀ a, x = .ok a → k₁ a = k₂ a) :
    x.bind k₁ = y.bind k₂ := by
  subst hxy
  cases x with
  | error _ => rfl
  | ok a => exact hk a rfl

@[csimp] theorem resourceModeCheckCore_eq_fast :
    @resourceModeCheckCore = @resourceModeCheckCoreFast := by
  funext table env constants blobs eqns
  unfold resourceModeCheckCore resourceModeCheckCoreFast
  have hwfEq :
      (forIn (m := Except Refusal) constants PUnit.unit fun x _ =>
        match x with
        | (a, c) => do
          (IxCK.Resource.recordWellFormed a c).mapError fun e =>
            { stage := .modeCheck, outcome := some .rejected,
              message := s!"malformed modes: {e}", record := some a }
          pure (ForInStep.yield PUnit.unit)) =
      exceptForM id (parMap 32 modeCheckWfEntry constants.toArray).toList := by
    rw [exceptForM_eq_parMap 32 modeCheckWfEntry constants]
    exact forIn_except_gen modeCheckWfEntry (fun ⟨a, c⟩ _ => by
      dsimp only [modeCheckWfEntry]
      cases IxCK.Resource.recordWellFormed a c with
      | error _ => rfl
      | ok u => cases u; rfl) constants
  have hwfOk : (forIn (m := Except Refusal) constants PUnit.unit fun x _ =>
        match x with
        | (a, c) => do
          (IxCK.Resource.recordWellFormed a c).mapError fun e =>
            { stage := .modeCheck, outcome := some .rejected,
              message := s!"malformed modes: {e}", record := some a }
          pure (ForInStep.yield PUnit.unit)) =
      exceptForM modeCheckWfEntry constants := by
    rw [hwfEq, exceptForM_eq_parMap 32 modeCheckWfEntry constants]
  apply except_bind_congr hwfEq
  intro u hwfLoop
  cases u
  rw [hwfOk] at hwfLoop
  have htierEq :
      (forIn (m := Except Refusal) (Ix.Kernel.Admission.partitionTier constants).2.toList PUnit.unit
        fun x _ => match x with | (_, a, c) => do checkTierRecordDefault a c; pure (ForInStep.yield PUnit.unit)) =
      exceptForM modeCheckTierEntry (Ix.Kernel.Admission.partitionTier constants).2.toList :=
    forIn_except_gen modeCheckTierEntry (fun ⟨_, a, c⟩ _ => by
      dsimp only [modeCheckTierEntry]
      cases checkTierRecordDefault a c with
      | error _ => rfl
      | ok u => cases u; rfl) (Ix.Kernel.Admission.partitionTier constants).2.toList
  apply except_bind_congr htierEq
  intro u2 _
  cases u2
  dsimp only
  have hcm : (fun (a : KAddr) => (constants.foldl (fun (m : Std.HashMap KAddr KConstant) (a, c) => m.insert a c)
        (Std.HashMap.emptyWithCapacity constants.length))[a]?) =
      (fun (a : KAddr) => (constants.foldl (fun (m : Std.HashMap KAddr KConstant) (a, c) => m.insert a c) {})[a]?) := by
    funext a
    exact foldl_insert_getElem?_eq constants _ _ (fun _ => by simp) a
  have hbm : (fun (a : KAddr) => (blobs.foldl (fun (m : Std.HashMap KAddr ByteArray) (a, b) => m.insert a b)
        (Std.HashMap.emptyWithCapacity blobs.length))[a]?) =
      (fun (a : KAddr) => (blobs.foldl (fun (m : Std.HashMap KAddr ByteArray) (a, b) => m.insert a b) {})[a]?) := by
    funext a
    exact foldl_insert_getElem?_eq blobs _ _ (fun _ => by simp) a
  have hwf : ∀ a c, (constants.foldl (fun (m : Std.HashMap KAddr KConstant) (a, c) => m.insert a c) {})[a]? = some c →
      IxCK.Resource.recordWellFormed a c = .ok () := by
    intro a c hget
    rcases foldl_insert_mem constants {} a c hget with hmem | hnil
    · have hok := exceptForM_ok_mem hwfLoop (a, c) hmem
      dsimp only [modeCheckWfEntry] at hok
      cases hr : IxCK.Resource.recordWellFormed a c with
      | error _ => simp [hr, Except.mapError] at hok
      | ok v => cases v; rfl
    · simp at hnil
  simp only [hcm, hbm]
  generalize hst : (fun (a : KAddr) => (constants.foldl (fun (m : Std.HashMap KAddr KConstant) (a, c) => m.insert a c) {})[a]?) = store
  generalize (fun (a : KAddr) => (blobs.foldl (fun (m : Std.HashMap KAddr ByteArray) (a, b) => m.insert a b) {})[a]?) = blob
  have hwf' : ∀ a c, store a = some c → IxCK.Resource.recordWellFormed a c = .ok () := by
    rw [← hst]; exact hwf
  let subject : IxCK.Resource.Subject :=
    { table, store, blob, seeds := (Ix.Kernel.Admission.partitionTier constants).1.map (·.1) }
  rw [modeCheckBodyFast_eq env subject eqns rfl hwf']
  apply except_mapError_bind_congr _ rfl
  intro _
  dsimp only [subject]
  generalize IxCK.Resource.check modeCheckLimits env
      { table, store, blob, seeds := (Ix.Kernel.Admission.partitionTier constants).1.map (·.1),
        runTable := runTableOf { table, store, blob, seeds := (Ix.Kernel.Admission.partitionTier constants).1.map (·.1) } eqns } = v
  cases v <;> rfl

/-- N5 resource-mode checking gate backed by `IxCK.Resource.check` (`resourceModeCheckCore` on
the accepted closure, its run table bound from `acc.eqns`). -/
def resourceModeCheck (acc : Accepted) : Except Refusal Unit :=
  resourceModeCheckCore acc.table acc.env acc.constants acc.blobs acc.eqns

/-- Default `N5` mode-checker hook (`resourceModeCheck`). -/
def defaultModeCheck : ModeCheckHook := resourceModeCheck

end IxCC.Src.KernelFront
