module

public import IxCK.Kernel.Cached.ExprNodes
public import IxCK.Kernel.Core

@[expose] public section

/-!
# The cached syntactic operations on `Expr`

The **executed** counterparts of the arena operations in
`IxCK/Kernel/IExpr.lean` — same clauses, same memo discipline, same
cutoffs; the mechanism differs only in where the derived data lives (a
field of the node instead of a parallel array indexed by the node's
arena position) and in how a rebuilt node is obtained (allocation
instead of a cons-table probe).

Two structural consequences of dropping the arena, both load-bearing
for the pilot's numbers:

* the scope and definedness walks' memos are keyed on `Expr` itself
  (`O(1)` hashing off the cached field, pointer-first equality), so
  shared sub-DAGs are still visited once — a `Std.HashMap Expr α`
  replaces the arena's `Std.HashMap EIdx α` one for one.  The
  SUBSTITUTION walks key theirs by address instead; see "The
  substitution walks" below;
* a cutoff (`bvarB ≤ d`, `fvarB ≤ d`, `!hasLP`) returns the node
  **itself**, so the result shares memory with the input and later
  pointer comparisons on it are `O(1)` — the analogue of the arena
  returning the same index.
-/

namespace Ix.Kernel.Expr

/-! ## Spines -/

/-- Prepend the spine arguments of `e` to `acc` (outermost last). -/
def getAppArgsAccC : Expr md → List (Expr md) → List (Expr md)
  | .app f a .., acc => getAppArgsAccC f (a :: acc)
  | _, acc => acc

/-- The arguments of an application spine, outermost last. -/
@[inline] def getAppArgsC (e : Expr md) : List (Expr md) := getAppArgsAccC e []

/-- The number of arguments in an application spine, without allocating. -/
def appSpineLen : Expr md → Nat → Nat
  | .app f _ .., n => appSpineLen f (n + 1)
  | _, n => n

/-- Fill an array of length `appSpineLen e 0` with the spine arguments of `e`,
walking from the outermost argument backward (no intermediate list). -/
def getAppArgsArrGo : Expr md → Nat → Array (Expr md) → Array (Expr md)
  | .app f a .., i + 1, acc => getAppArgsArrGo f i (acc.set! i a)
  | _, _, acc => acc

/-- The arguments of an application spine as an `Array`, outermost last,
in one exact-sized allocation without building an intermediate `List`. -/
@[inline] def getAppArgsArr (e : Expr md) : Array (Expr md) :=
  let n := appSpineLen e 0
  getAppArgsArrGo e n (Array.replicate n e)

/-- Apply `f` to the argument range `args[i:j]`. -/
@[specialize md] def mkAppRange (f : Expr md) (args : @& Array (Expr md)) (i j : Nat) : Expr md :=
  if h : i < j ∧ i < args.size then mkAppRange (mkApp f args[i]) args (i + 1) j else f
termination_by j - i

/-- Re-apply `v` to the argument spine of `e` without allocating a list or array. -/
@[specialize md] def reApplySpine (v : Expr md) : Expr md → Expr md
  | .app f a .. => mkApp (reApplySpine v f) a
  | _ => v

/-! ## The substitution walks (tasks #314, #316, #317)

ONE walk per operation — `instantiate1XP`, `instantiate1LiftXP`,
`instantiateListXP`, `instantiateRevXP`, `abstract1XP`,
`abstractRangeXP`, `instLevelParamsXP` — and ONE memo discipline.  The
design, as landed:

* **Memoise only what is shared.**  At every compound node past the
  cutoff the walk asks `withExclusive`
  (`IxCK/Kernel/Exclusive.lean`) whether the node is an EXCLUSIVE
  object — single-threaded, reference count 1.  An exclusive node
  cannot be reached twice, so it is rebuilt with the memo untouched:
  no key, no probe, no insert.  A shared node (count `> 1`,
  multi-threaded, or persistent — the installed environment) is
  probed and, on a miss, recorded after the rebuild.  The table is
  created at the first shared compound node (`none` until then); the
  root is never probed (it cannot be reached again within its own
  walk).  The official kernel's `replace_fn` caches exactly the
  `!is_likely_unshared(e)` nodes.
* **Key the memo by address and cursor.**  The key is the node's
  address, read by `withPtrAddr` (`Expr.withAddr`) at the top of the
  shared step, packed with the cursor into one `Nat` (`pkey`) — a
  scalar, no allocation, no structural hash.  The table is a
  `Std.HashMap` on that key.
* **Validate a hit by pointer identity.**  A probe that returns an
  entry is believed only after `Expr.ptrDec` (`withPtrEq`, the
  pointer comparison at runtime and the derived structural decision
  in the model) says the stored node IS the current one, and the
  cursors compare equal.  The address is therefore never trusted: a
  wrong key can only cost a rebuild, never a value.
* **Every entry is self-proving.**  A `PEnt` stores its node, its
  rebuild, its cursor and the proof `val = s node depth`.  So there is
  **no table invariant** — the table may be anything, may grow and may
  overwrite — and a validated hit yields the proof the walk's result
  type demands by rewriting along the two equalities.  This is the
  `BeqMap`/`EqPair`/`probeHit` shape of `Expr.beqGoX`, applied to the
  walks.
* **No cutoff.**  The walk is exact: it memoises every shared compound
  node it meets, for as long as the walk lasts, and nothing bounds the
  table.  The node budget of task #313 — a heuristic that stopped
  memoising after 256 nodes and restarted — is gone (task #317).

**The borrowed-parameter convention is a REQUIREMENT, not an
optimisation.**  The node is borrowed (`@&`) all the way down, and so
is the replacement.  An owned parameter is a reference of its own, and
the count `withExclusive` reads would then be "in-tree references
+ 1" — every child of a held root would answer shared, and the memo
would degenerate to the always-memoised walk.  Borrowed, the count is
the number of references INSIDE the term (plus the caller's at the
root, which is never asked), which is the question the memo exists to
answer.  **How this is checked**: by reading the generated C of every
walk (`.lake/build/ir/Ix/Kernel/Cached/ExprOpsC.c`) for a surviving
`lean_inc_ref` of the node before `lean_is_exclusive_obj` — the IR
audits of the task #314 and #316 records (DESIGN.md).  A change to
these walks that drops a `@&` or lets a `let`, a closure or a `Prod`
hold the node across the check is silently correct and measurably
slower; the audit is what catches it.

**Verification is intrinsic** (the `Expr.beqGoX` shape): a walk returns
a `Squash` of the rebuilt term with its proof of equality to the PLAIN
descent (`*P`, the reference — `Verify/Cached/OpsC.lean` proves each
`*P` equal to the specification) beside the memo, which is
unobservable.  The result is a `Subsingleton`, which is the obligation
`withExclusive` and `withPtrAddr` each ask of their continuation — so
the wrapper's theorem holds whatever the reference count and the
address are, by the primitives' contracts, never by a case analysis on
either.  Each walk's `enter*P` is the child step: the cutoff, the
compound test, then the exclusivity read; its `rec` argument is the
descent itself, inlined, so the recursive call is applied to the
subterm and termination is the walk's own.

Nothing here adds to the trust surface beyond the one allowlisted
escape: `withPtrAddr` and `withPtrEq` are `Init.Util`'s (and the tree
already relies on both, in `Expr.beqGoX` and `Name.beq`), and
`withExclusive` is `IxCK/Kernel/Exclusive.lean`'s — the walks' one
`unsafe`-implemented primitive, whose module docstring is the
justification `tests/trust-surface.sh` points at. -/

/-- The nodes a memo entry can save a descent of. -/
@[inline] def isCompound : Expr md → Bool
  | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. => true
  | _ => false

/-- The term of a walk's result (the quotient lifts: the term is fixed
by its subtype). -/
@[inline] def resTerm {c : Expr md} {M : Type} (s : Squash ({ r : (Expr md) // r = c } × M)) : Expr md :=
  Quotient.lift (fun p => p.1.1) (fun p q _ => by rw [p.1.2, q.1.2]) s

/-- What the term of a walk's result is: the value its subtype names.
Whatever the exclusivity reads and the addresses were along the
way. -/
theorem resTerm_eq {c : Expr md} {M : Type} (s : Squash ({ r : (Expr md) // r = c } × M)) :
    resTerm s = c := by
  induction s using Quotient.ind with
  | _ p => exact p.1.2

/-! ### The memo

The key is the node's ADDRESS packed with the cursor into one `Nat`
(`pkey`: addresses are 8-byte aligned, so `addr / 8`, then the cursor
modulo `2^16` in the low bits — pure register arithmetic, a tagged
scalar, no allocation and no structural hash), and the table is a
`Std.HashMap` on it under a MIXING hash (the address bits are dense;
`hash64` is what `Lean.Ptr` uses, and the identity hash of `Nat` would
cluster them after Std's fold — the intern table's lesson of task
#89).

A structural key `(e, c)` was what the walks used before task #316: a
`Prod` allocation per entry, the node's cached hash mixed with the
cursor, and a `beq` on every probe.  The C++ kernel's `replace_fn`
pays none of that — its cache is an `unordered_map` on the raw `expr`
pointer and the offset — and neither does this.

The price of the cheap key is that the key alone proves nothing, so
the entry does: `PEnt` stores its node, its rebuild, its cursor and
the proof, and `PEnt.hit` believes a probe only after the cursors
compare equal and `Expr.ptrDec` says the stored node IS the current
one.  A key collision (an address reused within one walk cannot happen
— every recorded node is held by its entry and the root by the caller
— but nothing here depends on that) fails validation and is a miss.
Hence **no table invariant at all**: the table may grow, rehash and
overwrite freely, and no lemma about it is needed.

`withPtrAddr`'s own obligation is discharged the same way the rest of
the section's are: the continuation of the address read is the whole
shared-node step and returns a `Squash`, so it is `Subsingleton.elim`
(`Expr.withAddr`).  The address may choose HOW the walk computes —
which slot, which entry is consulted — never WHAT. -/

/-- The packed key: the node's address over its 8-byte alignment,
then the cursor modulo `2^16` in the low bits.  Pure `UInt64` register
arithmetic; a tagged scalar as a `Nat` (addresses are below `2^47`).
In the model the address is `0` and the key is the cursor — the
tables never rely on the key: an entry validates itself. -/
@[inline] def pkey (addr : USize) (c : Nat) : Nat :=
  (addr.toUInt64 / 8 * 65536 + (UInt64.ofNat c &&& 65535)).toNat

/-- A memo entry: the node it was made for, its rebuild, the cursor,
and the proof — the entry is its own invariant. -/
structure PEnt (s : Expr md → Nat → Expr md) where
  node : Expr md
  val : Expr md
  depth : Nat
  eq : val = s node depth

/-- A validated hit: the cursor compares equal and the stored node IS
the current one (by pointer at runtime — `Expr.ptrDec` — structurally
in the model); then the entry's proof is the walk's. -/
@[inline] def PEnt.hit {s : Expr md → Nat → Expr md} {β : Sort u} (p : PEnt s) (e : Expr md) (c : Nat)
    (k : { r : (Expr md) // r = s e c } → β) (miss : Unit → β) : β :=
  if hd : p.depth = c then
    match Expr.ptrDec p.node e with
    | isTrue hn => k ⟨p.val, by rw [p.eq, hn, hd]⟩
    | isFalse _ => miss ()
  else miss ()

/-- The hash-map variant's key: the packed `Nat` under a MIXING hash —
the identity hash of `Nat` clusters dense address bits after Std's
fold (the intern table's lesson, task #89). -/
structure PKey where
  val : Nat

instance : BEq PKey := ⟨fun a b => a.val == b.val⟩
instance : Hashable PKey := ⟨fun k => hash64 (UInt64.ofNat k.val)⟩

/-- The hash-map table: the incumbent's `Std.HashMap`, keyed by the
packed address instead of the structural pair. -/
abbrev HTab (s : Expr md → Nat → Expr md) := Std.HashMap PKey (PEnt s)

/-- The pointer-keyed memo: absent until the first shared compound
node. -/
abbrev MemoXP (s : Expr md → Nat → Expr md) := Option (HTab s)

/-- A pointer-keyed walk's result: the term, fixed by its proof,
beside the memo. -/
abbrev ResXP (s : Expr md → Nat → Expr md) (e : Expr md) (c : Nat) :=
  { r : (Expr md) // r = s e c } × MemoXP s

/-- The record: the entry under its packed key, in the table or in a
fresh one. -/
@[inline] def MemoXP.insert {s : Expr md → Nat → Expr md} (memo : MemoXP s) (key : Nat)
    (p : PEnt s) : MemoXP s :=
  match memo with
  | none => some (({} : HTab s).insert ⟨key⟩ p)
  | some m => some (m.insert ⟨key⟩ p)

/-- The shared-node step over the pointer-keyed memo: the address
read, the probe, the validated hit — else the descent and the record
under the key read BEFORE the descent (the result is a `Squash`, so
the address is unobservable: `withAddr`). -/
@[inline] def MemoXP.shared {s : Expr md → Nat → Expr md} (memo : MemoXP s) (e : Expr md) (c : Nat)
    (rec : Unit → Squash (ResXP s e c)) : Squash (ResXP s e c) :=
  withAddr e fun addr =>
  let key := pkey addr c
  match memo with
  | none => Squash.lift (rec ()) fun (⟨r, hr⟩, memo) =>
      Squash.mk (⟨r, hr⟩, memo.insert key ⟨e, r, c, hr⟩)
  | some m =>
    match m[(⟨key⟩ : PKey)]? with
    | some p => p.hit e c (fun r => Squash.mk (r, memo)) fun _ =>
        Squash.lift (rec ()) fun (⟨r, hr⟩, memo) =>
          Squash.mk (⟨r, hr⟩, memo.insert key ⟨e, r, c, hr⟩)
    | none => Squash.lift (rec ()) fun (⟨r, hr⟩, memo) =>
        Squash.mk (⟨r, hr⟩, memo.insert key ⟨e, r, c, hr⟩)

/-- The cursor-free instance (`instLevelParams`): the cursored memo at
cursor `0`. -/
abbrev MemoXP0 (s : Expr md → Expr md) := MemoXP (fun e _ => s e)

abbrev ResXP0 (s : Expr md → Expr md) (e : Expr md) := { r : (Expr md) // r = s e } × MemoXP0 s

@[inline] def MemoXP0.shared {s : Expr md → Expr md} (memo : MemoXP0 s) (e : Expr md)
    (rec : Unit → Squash (ResXP0 s e)) : Squash (ResXP0 s e) :=
  MemoXP.shared (s := fun e _ => s e) memo e 0 rec

/-! ### `instantiate1LiftC` (task #214, P4)

The capture-avoiding substitution `Expr.instantiate1Lift` — the one
substitution on the direct install's executed path that once had no
memoised twin at all: `structProjBodies` runs it once per field over
the constructor telescope, turning a DAG-shared field type into an
unshared tree each time.  The twin is the section's walk, with the
`bvarB` cutoff (a node bounded at or below the cursor is returned
unchanged).  `instantiate1LiftC_spec`
(`IxCK/Kernel/Verify/Cached/OpsC.lean`) reads it as
`Expr.instantiate1Lift`. -/

/-- The plain descent of `instantiate1LiftC`: the reference
`instantiate1LiftXP` carries its own proof against. -/
def instantiate1LiftP (v : Expr md) (e : Expr md) (d : Nat) : Expr md :=
  if e.bvarB ≤ d then e else
  match e with
  | .bvar i .. =>
    if i = d then Expr.liftLooseBVars d 0 v else if i > d then Expr.mkBvar (i - 1) else e
  | .fvar .. | .sort .. | .const .. | .lit .. => e
  | .app f a .. => mkApp (instantiate1LiftP v f d) (instantiate1LiftP v a d)
  | .lam ty body m .. =>
    mkLam (instantiate1LiftP v ty d) (instantiate1LiftP v body (d + 1)) m
  | .forallE ty body m .. =>
    mkForallE (instantiate1LiftP v ty d) (instantiate1LiftP v body (d + 1)) m
  | .letE ty val body lmeta =>
    mkLetE (instantiate1LiftP v ty d) (instantiate1LiftP v val d)
      (instantiate1LiftP v body (d + 1)) lmeta
  | .proj sn i sub .. => mkProj sn i (instantiate1LiftP v sub d)

theorem instantiate1LiftP_cut {v e : Expr md} {d : Nat} (h : e.bvarB ≤ d) :
    instantiate1LiftP v e d = e := by
  rw [instantiate1LiftP.eq_def]; simp [h]

/-- The child step of `instantiate1LiftXP`: the cutoff, the compound
test, the exclusivity read. -/
@[inline] def enterLiftP (v : @& (Expr md)) (e : @& (Expr md)) (d : Nat)
    (memo : MemoXP (instantiate1LiftP v))
    (rec : (hcut : ¬ e.bvarB ≤ d) → Squash (ResXP (instantiate1LiftP v) e d)) :
    Squash (ResXP (instantiate1LiftP v) e d) :=
  if hcut : e.bvarB ≤ d then Squash.mk (⟨e, (instantiate1LiftP_cut hcut).symm⟩, memo)
  else if !isCompound e then rec hcut
  else withExcl e fun excl =>
    if excl then rec hcut else memo.shared e d fun _ => rec hcut

/-- The walk of `instantiate1LiftC`. -/
@[specialize md] def instantiate1LiftXP (v : @& (Expr md)) (memo : MemoXP (instantiate1LiftP v)) (e : @& (Expr md))
    (d : Nat) (hcut : ¬ e.bvarB ≤ d) : Squash (ResXP (instantiate1LiftP v) e d) :=
  match e with
  | .bvar i .. =>
    Squash.mk (⟨if i = d then Expr.liftLooseBVars d 0 v
        else if i > d then Expr.mkBvar (i - 1) else .bvar i,
      by rw [instantiate1LiftP]; simp [hcut]⟩, memo)
  | .fvar idx ty .. => Squash.mk (⟨.fvar idx ty, by rw [instantiate1LiftP]; simp [hcut]⟩, memo)
  | .sort u .. => Squash.mk (⟨.sort u, by rw [instantiate1LiftP]; simp [hcut]⟩, memo)
  | .const n us .. => Squash.mk (⟨.const n us, by rw [instantiate1LiftP]; simp [hcut]⟩, memo)
  | .lit l .. => Squash.mk (⟨.lit l, by rw [instantiate1LiftP]; simp [hcut]⟩, memo)
  | .app f a .. =>
    enterLiftP v f d memo (fun h => instantiate1LiftXP v memo f d h) |>.lift fun (⟨f', hf⟩, memo) =>
    enterLiftP v a d memo (fun h => instantiate1LiftXP v memo a d h) |>.lift fun (⟨a', ha⟩, memo) =>
    Squash.mk (⟨mkApp f' a', by rw [instantiate1LiftP]; simp [hcut, hf, ha, mkApp]⟩, memo)
  | .lam ty body m .. =>
    enterLiftP v ty d memo (fun h => instantiate1LiftXP v memo ty d h) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterLiftP v body (d + 1) memo (fun h => instantiate1LiftXP v memo body (d + 1) h) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLam ty' b' m, by rw [instantiate1LiftP]; simp [hcut, ht, hb, mkLam]⟩, memo)
  | .forallE ty body m .. =>
    enterLiftP v ty d memo (fun h => instantiate1LiftXP v memo ty d h) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterLiftP v body (d + 1) memo (fun h => instantiate1LiftXP v memo body (d + 1) h) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkForallE ty' b' m, by rw [instantiate1LiftP]; simp [hcut, ht, hb, mkForallE]⟩, memo)
  | .letE ty val body lmeta =>
    enterLiftP v ty d memo (fun h => instantiate1LiftXP v memo ty d h) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterLiftP v val d memo (fun h => instantiate1LiftXP v memo val d h) |>.lift fun (⟨v', hv⟩, memo) =>
    enterLiftP v body (d + 1) memo (fun h => instantiate1LiftXP v memo body (d + 1) h) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLetE ty' v' b' lmeta, by rw [instantiate1LiftP]; simp [hcut, ht, hv, hb, mkLetE]⟩, memo)
  | .proj sn i sub .. =>
    enterLiftP v sub d memo (fun h => instantiate1LiftXP v memo sub d h) |>.lift fun (⟨s', hs⟩, memo) =>
    Squash.mk (⟨mkProj sn i s', by rw [instantiate1LiftP]; simp [hcut, hs, mkProj]⟩, memo)

/-- The cached `Expr.instantiate1Lift`: the cutoff, then the walk. -/
@[specialize md] def instantiate1LiftC (e : @& (Expr md)) (v : Expr md) (d : Nat := 0) : Expr md :=
  if hcut : e.bvarB ≤ d then e else
  resTerm (instantiate1LiftXP v none e d hcut)

/-- The plain descent of `instantiate1C`: the reference the walk is
verified against (`instantiate1P_spec`, `Verify/Cached/OpsC.lean`, is
the equation to `Expr.instantiate1`). -/
def instantiate1P (v : Expr md) (e : Expr md) (d : Nat) : Expr md :=
  if e.bvarB ≤ d then e else
  match e with
  | .bvar i .. => if i = d then v else if i > d then Expr.mkBvar (i - 1) else e
  | .fvar .. | .sort .. | .const .. | .lit .. => e
  | .app f a .. => mkApp (instantiate1P v f d) (instantiate1P v a d)
  | .lam ty body m .. => mkLam (instantiate1P v ty d) (instantiate1P v body (d + 1)) m
  | .forallE ty body m .. =>
    mkForallE (instantiate1P v ty d) (instantiate1P v body (d + 1)) m
  | .letE ty val body lmeta =>
    mkLetE (instantiate1P v ty d) (instantiate1P v val d) (instantiate1P v body (d + 1)) lmeta
  | .proj sn i sub .. => mkProj sn i (instantiate1P v sub d)

theorem instantiate1P_cut {v e : Expr md} {d : Nat} (h : e.bvarB ≤ d) :
    instantiate1P v e d = e := by
  rw [instantiate1P.eq_def]; simp [h]

/-- The child step of `instantiate1XP`: the cutoff, the compound test,
the exclusivity read. -/
@[inline] def enter1P (v : @& (Expr md)) (e : @& (Expr md)) (d : Nat) (memo : MemoXP (instantiate1P v))
    (rec : (hcut : ¬ e.bvarB ≤ d) → Squash (ResXP (instantiate1P v) e d)) :
    Squash (ResXP (instantiate1P v) e d) :=
  if hcut : e.bvarB ≤ d then Squash.mk (⟨e, (instantiate1P_cut hcut).symm⟩, memo)
  else if !isCompound e then rec hcut
  else withExcl e fun excl =>
    if excl then rec hcut else memo.shared e d fun _ => rec hcut

/-- The walk of `instantiate1C` (the node is past the cutoff: the
wrapper and `enter1P` test it). -/
@[specialize md] def instantiate1XP (v : @& (Expr md)) (memo : MemoXP (instantiate1P v)) (e : @& (Expr md)) (d : Nat)
    (hcut : ¬ e.bvarB ≤ d) : Squash (ResXP (instantiate1P v) e d) :=
  match e with
  | .bvar i .. =>
    Squash.mk (⟨if i = d then v else if i > d then Expr.mkBvar (i - 1) else .bvar i,
      by rw [instantiate1P]; simp [hcut]⟩, memo)
  | .fvar idx ty .. => Squash.mk (⟨.fvar idx ty, by rw [instantiate1P]; simp [hcut]⟩, memo)
  | .sort u .. => Squash.mk (⟨.sort u, by rw [instantiate1P]; simp [hcut]⟩, memo)
  | .const n us .. => Squash.mk (⟨.const n us, by rw [instantiate1P]; simp [hcut]⟩, memo)
  | .lit l .. => Squash.mk (⟨.lit l, by rw [instantiate1P]; simp [hcut]⟩, memo)
  | .app f a .. =>
    enter1P v f d memo (fun h => instantiate1XP v memo f d h) |>.lift fun (⟨f', hf⟩, memo) =>
    enter1P v a d memo (fun h => instantiate1XP v memo a d h) |>.lift fun (⟨a', ha⟩, memo) =>
    Squash.mk (⟨mkApp f' a', by rw [instantiate1P]; simp [hcut, hf, ha, mkApp]⟩, memo)
  | .lam ty body m .. =>
    enter1P v ty d memo (fun h => instantiate1XP v memo ty d h) |>.lift fun (⟨ty', ht⟩, memo) =>
    enter1P v body (d + 1) memo (fun h => instantiate1XP v memo body (d + 1) h) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLam ty' b' m, by rw [instantiate1P]; simp [hcut, ht, hb, mkLam]⟩, memo)
  | .forallE ty body m .. =>
    enter1P v ty d memo (fun h => instantiate1XP v memo ty d h) |>.lift fun (⟨ty', ht⟩, memo) =>
    enter1P v body (d + 1) memo (fun h => instantiate1XP v memo body (d + 1) h) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkForallE ty' b' m, by rw [instantiate1P]; simp [hcut, ht, hb, mkForallE]⟩, memo)
  | .letE ty val body lmeta =>
    enter1P v ty d memo (fun h => instantiate1XP v memo ty d h) |>.lift fun (⟨ty', ht⟩, memo) =>
    enter1P v val d memo (fun h => instantiate1XP v memo val d h) |>.lift fun (⟨v', hv⟩, memo) =>
    enter1P v body (d + 1) memo (fun h => instantiate1XP v memo body (d + 1) h) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLetE ty' v' b' lmeta, by rw [instantiate1P]; simp [hcut, ht, hv, hb, mkLetE]⟩, memo)
  | .proj sn i sub .. =>
    enter1P v sub d memo (fun h => instantiate1XP v memo sub d h) |>.lift fun (⟨s', hs⟩, memo) =>
    Squash.mk (⟨mkProj sn i s', by rw [instantiate1P]; simp [hcut, hs, mkProj]⟩, memo)

/-- The cached `Expr.instantiate1`: the cutoff, then the walk. -/
@[specialize md] def instantiate1C (e : @& (Expr md)) (v : Expr md) (d : Nat := 0) : Expr md :=
  if hcut : e.bvarB ≤ d then e else
  resTerm (instantiate1XP v none e d hcut)

/-- The plain descent of `instantiateListC`: the reference
`instantiateListXP` carries its own proof against. -/
def instantiateListP (vs : Array (Expr md)) (e : Expr md) (k : Nat) (d : Nat) : Expr md :=
  if k = 0 then e
  else if e.bvarB ≤ d then e
  else
    match e with
    | .bvar i .. =>
      if i < d then e
      else if _h : i - d < k then
        if h : i - d < vs.size then
          let w := vs[i - d]
          if i - d = 0 || w.bvarB ≤ d then w
          else instantiateListP vs w (i - d) d
        else e
      else Expr.mkBvar (i - k)
    | .fvar .. | .sort .. | .const .. | .lit .. => e
    | .app f a .. => mkApp (instantiateListP vs f k d) (instantiateListP vs a k d)
    | .lam ty body m .. => mkLam (instantiateListP vs ty k d) (instantiateListP vs body k (d + 1)) m
    | .forallE ty body m .. =>
      mkForallE (instantiateListP vs ty k d) (instantiateListP vs body k (d + 1)) m
    | .letE ty val body lmeta =>
      mkLetE (instantiateListP vs ty k d) (instantiateListP vs val k d) (instantiateListP vs body k (d + 1)) lmeta
    | .proj sn i sub .. => mkProj sn i (instantiateListP vs sub k d)
termination_by (k, sizeOf e)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp +arith +decide)

theorem instantiateListP_cut {vs : Array (Expr md)} {e : Expr md} {k d : Nat} (h : e.bvarB ≤ d) :
    instantiateListP vs e k d = e := by
  rw [instantiateListP.eq_def]; simp [h]

/-- The type of the re-entry of `leafListP` (see `reentListP`): the walk at a
shorter live prefix `j` under a fresh memo, as a bare term. -/
abbrev ReentListP (vs : Array (Expr md)) (k d : Nat) : Type :=
  (j : Nat) → j < k → (w : Expr md) → ¬ j = 0 → ¬ w.bvarB ≤ d →
    { r : Expr md // r = instantiateListP vs w j d }

/-- The non-compound node of the bulk instantiation, past the cutoff: a bare
term, the memo is not involved (task #576).  Everything except re-entry is
inlined directly into the parent walk without allocating a `(term, memo)` pair. -/
@[inline] def leafListP (vs : @& Array (Expr md)) (k : Nat) (e : @& (Expr md)) (d : Nat)
    (hk : ¬ k = 0) (reent : ReentListP vs k d)
    (hcut : ¬ e.bvarB ≤ d) (hc : (!isCompound e) = true) :
    { r : Expr md // r = instantiateListP vs e k d } :=
  match e with
  | .bvar i .. =>
    if hi : i < d then ⟨.bvar i, by rw [instantiateListP.eq_def]; simp [hk, hcut, hi]⟩
    else if _h : i - d < k then
      if h : i - d < vs.size then
        let w := vs[i - d]
        if h0 : i - d = 0 || w.bvarB ≤ d then
          ⟨w, by rw [instantiateListP.eq_def]; simp [hk, hcut, hi, _h, h, w, h0]⟩
        else
          have h0' : ¬ i - d = 0 ∧ ¬ w.bvarB ≤ d := by
            simpa only [Bool.or_eq_true, decide_eq_true_eq, not_or] using h0
          match reent (i - d) _h w h0'.1 h0'.2 with
          | ⟨r, hr⟩ => ⟨r, by rw [instantiateListP.eq_def]; simp [hk, hcut, hi, _h, h, w, h0, hr]⟩
      else ⟨.bvar i, by rw [instantiateListP.eq_def]; simp [hk, hcut, hi, _h, h]⟩
    else ⟨Expr.mkBvar (i - k), by rw [instantiateListP.eq_def]; simp [hk, hcut, hi, _h]⟩
  | .fvar idx ty .. => ⟨.fvar idx ty, by rw [instantiateListP.eq_def]; simp [hk, hcut]⟩
  | .sort u .. => ⟨.sort u, by rw [instantiateListP.eq_def]; simp [hk, hcut]⟩
  | .const n us .. => ⟨.const n us, by rw [instantiateListP.eq_def]; simp [hk, hcut]⟩
  | .lit l .. => ⟨.lit l, by rw [instantiateListP.eq_def]; simp [hk, hcut]⟩
  | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. => absurd hc (by simp [isCompound])

/-- (Task #316/#576.) The child step of `instantiateListXP` (`k` is the parent's
live prefix): non-compound children are handled inline by `leafListP` with no
`(term, memo)` pair allocation. -/
@[inline] def enterListP (vs : @& Array (Expr md)) (e : @& (Expr md)) (k d : Nat) (hk : ¬ k = 0)
    (memo : MemoXP (fun e d => instantiateListP vs e k d))
    (reent : ReentListP vs k d)
    (rec : (hcut : ¬ e.bvarB ≤ d) → Squash (ResXP (fun e d => instantiateListP vs e k d) e d)) :
    Squash (ResXP (fun e d => instantiateListP vs e k d) e d) :=
  if hcut : e.bvarB ≤ d then Squash.mk (⟨e, (instantiateListP_cut hcut).symm⟩, memo)
  else if hc : !isCompound e then Squash.mk (leafListP vs k e d hk reent hcut hc, memo)
  else withExcl e fun excl =>
    if excl then rec hcut else memo.shared e d fun _ => rec hcut

mutual

/-- The re-entry of `leafListP`: the walk at the shorter live prefix `j`
under a fresh memo, which is dropped. -/
@[specialize md] def reentListP (vs : @& Array (Expr md)) (k d : Nat) (j : Nat) (_hj : j < k)
    (w : @& (Expr md)) (h0 : ¬ j = 0) (hw : ¬ w.bvarB ≤ d) :
    { r : Expr md // r = instantiateListP vs w j d } :=
  ⟨resTerm (instantiateListXP vs j none w d h0 hw), resTerm_eq _⟩
termination_by (j, sizeOf w + 1)
decreasing_by
  all_goals (apply Prod.Lex.right; omega)

/-- The walk of the bulk instantiation.  Non-compound nodes go through
`leafListP` without pair allocation; re-entry runs under a fresh memo via
`reentListP`. -/
@[specialize md] def instantiateListXP (vs : @& Array (Expr md)) (k : Nat)
    (memo : MemoXP (fun e d => instantiateListP vs e k d))
    (e : @& (Expr md)) (d : Nat) (hk : ¬ k = 0) (hcut : ¬ e.bvarB ≤ d) :
    Squash (ResXP (fun e d => instantiateListP vs e k d) e d) :=
  match e with
  | .app f a .. =>
    enterListP vs f k d hk memo (reentListP vs k d) (instantiateListXP vs k memo f d hk) |>.lift fun (⟨f', hf⟩, memo) =>
    enterListP vs a k d hk memo (reentListP vs k d) (instantiateListXP vs k memo a d hk) |>.lift fun (⟨a', ha⟩, memo) =>
    Squash.mk (⟨mkApp f' a', by dsimp only; rw [instantiateListP.eq_def]; simp [hk, hcut, hf, ha, mkApp]⟩, memo)
  | .lam ty body m .. =>
    enterListP vs ty k d hk memo (reentListP vs k d) (instantiateListXP vs k memo ty d hk) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterListP vs body k (d + 1) hk memo (reentListP vs k (d + 1)) (instantiateListXP vs k memo body (d + 1) hk) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLam ty' b' m, by dsimp only; rw [instantiateListP.eq_def]; simp [hk, hcut, ht, hb, mkLam]⟩, memo)
  | .forallE ty body m .. =>
    enterListP vs ty k d hk memo (reentListP vs k d) (instantiateListXP vs k memo ty d hk) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterListP vs body k (d + 1) hk memo (reentListP vs k (d + 1)) (instantiateListXP vs k memo body (d + 1) hk) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkForallE ty' b' m, by dsimp only; rw [instantiateListP.eq_def]; simp [hk, hcut, ht, hb, mkForallE]⟩, memo)
  | .letE ty val body lmeta =>
    enterListP vs ty k d hk memo (reentListP vs k d) (instantiateListXP vs k memo ty d hk) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterListP vs val k d hk memo (reentListP vs k d) (instantiateListXP vs k memo val d hk) |>.lift fun (⟨v', hv⟩, memo) =>
    enterListP vs body k (d + 1) hk memo (reentListP vs k (d + 1)) (instantiateListXP vs k memo body (d + 1) hk) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLetE ty' v' b' lmeta, by dsimp only; rw [instantiateListP.eq_def]; simp [hk, hcut, ht, hv, hb, mkLetE]⟩, memo)
  | .proj sn i sub .. =>
    enterListP vs sub k d hk memo (reentListP vs k d) (instantiateListXP vs k memo sub d hk) |>.lift fun (⟨s', hs⟩, memo) =>
    Squash.mk (⟨mkProj sn i s', by dsimp only; rw [instantiateListP.eq_def]; simp [hk, hcut, hs, mkProj]⟩, memo)
  | .bvar i => Squash.mk (leafListP vs k (.bvar i) d hk (reentListP vs k d) hcut rfl, memo)
  | .fvar idx ty => Squash.mk (leafListP vs k (.fvar idx ty) d hk (reentListP vs k d) hcut rfl, memo)
  | .sort u => Squash.mk (leafListP vs k (.sort u) d hk (reentListP vs k d) hcut rfl, memo)
  | .const n us => Squash.mk (leafListP vs k (.const n us) d hk (reentListP vs k d) hcut rfl, memo)
  | .lit l => Squash.mk (leafListP vs k (.lit l) d hk (reentListP vs k d) hcut rfl, memo)
termination_by (k, sizeOf e)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp +arith +decide)

end

/-- The cached `Expr.instantiateList` (bulk): the cutoff, then the walk. -/
@[specialize md] def instantiateListC (e : @& (Expr md)) (vs : List (Expr md)) (d : Nat := 0) : Expr md :=
  match vs with
  | [] => e
  | v :: vs' =>
    let a := (v :: vs').toArray
    if hcut : e.bvarB ≤ d then e
    else resTerm (instantiateListXP a a.size none e d (by simp [a]) hcut)

/-- The plain descent of `instantiateRevRange` (as `instantiateListP` on
the reversed prefix `vs[:n]`): the reference of `instantiateRevXP`. -/
def instantiateRevP (vs : Array (Expr md)) (n : Nat) (e : Expr md) (k : Nat) (d : Nat) : Expr md :=
  if k = 0 then e
  else if e.bvarB ≤ d then e
  else
    match e with
    | .bvar i .. =>
      if i < d then e
      else if _h : i - d < k then
        if h : i - d < n ∧ n ≤ vs.size then
          let w := vs[n - 1 - (i - d)]'(by omega)
          if i - d = 0 || w.bvarB ≤ d then w
          else instantiateRevP vs n w (i - d) d
        else e
      else Expr.mkBvar (i - k)
    | .fvar .. | .sort .. | .const .. | .lit .. => e
    | .app f a .. => mkApp (instantiateRevP vs n f k d) (instantiateRevP vs n a k d)
    | .lam ty body m .. => mkLam (instantiateRevP vs n ty k d) (instantiateRevP vs n body k (d + 1)) m
    | .forallE ty body m .. =>
      mkForallE (instantiateRevP vs n ty k d) (instantiateRevP vs n body k (d + 1)) m
    | .letE ty val body lmeta =>
      mkLetE (instantiateRevP vs n ty k d) (instantiateRevP vs n val k d) (instantiateRevP vs n body k (d + 1)) lmeta
    | .proj sn i sub .. => mkProj sn i (instantiateRevP vs n sub k d)
termination_by (k, sizeOf e)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp +arith +decide)

theorem instantiateRevP_cut {vs : Array (Expr md)} {n : Nat} {e : Expr md} {k d : Nat} (h : e.bvarB ≤ d) :
    instantiateRevP vs n e k d = e := by
  rw [instantiateRevP.eq_def]; simp [h]

/-- The type of the re-entry of `leafRevP` (see `reentRevP`): the walk at a
shorter live prefix `j` under a fresh memo, as a bare term. -/
abbrev ReentRevP (vs : Array (Expr md)) (n k d : Nat) : Type :=
  (j : Nat) → j < k → (w : Expr md) → ¬ j = 0 → ¬ w.bvarB ≤ d →
    { r : Expr md // r = instantiateRevP vs n w j d }

/-- The non-compound node of the reversed bulk instantiation, past the cutoff:
a bare term, the memo is not involved (task #576/#583). -/
@[inline] def leafRevP (vs : @& Array (Expr md)) (n k : Nat) (e : @& (Expr md)) (d : Nat)
    (hk : ¬ k = 0) (hn : n ≤ vs.size) (reent : ReentRevP vs n k d)
    (hcut : ¬ e.bvarB ≤ d) (hc : (!isCompound e) = true) :
    { r : Expr md // r = instantiateRevP vs n e k d } :=
  match e with
  | .bvar i .. =>
    if hi : i < d then ⟨.bvar i, by rw [instantiateRevP.eq_def]; simp [hk, hcut, hi]⟩
    else if _h : i - d < k then
      if h : i - d < n then
        let w := vs[n - 1 - (i - d)]'(by omega)
        if h0 : i - d = 0 || w.bvarB ≤ d then
          ⟨w, by rw [instantiateRevP.eq_def]; simp [hk, hcut, hi, _h, h, hn, w, h0]⟩
        else
          have h0' : ¬ i - d = 0 ∧ ¬ w.bvarB ≤ d := by
            simpa only [Bool.or_eq_true, decide_eq_true_eq, not_or] using h0
          match reent (i - d) _h w h0'.1 h0'.2 with
          | ⟨r, hr⟩ => ⟨r, by rw [instantiateRevP.eq_def]; simp [hk, hcut, hi, _h, h, hn, w, h0, hr]⟩
      else ⟨.bvar i, by rw [instantiateRevP.eq_def]; simp [hk, hcut, hi, _h, h]⟩
    else ⟨Expr.mkBvar (i - k), by rw [instantiateRevP.eq_def]; simp [hk, hcut, hi, _h]⟩
  | .fvar idx ty .. => ⟨.fvar idx ty, by rw [instantiateRevP.eq_def]; simp [hk, hcut]⟩
  | .sort u .. => ⟨.sort u, by rw [instantiateRevP.eq_def]; simp [hk, hcut]⟩
  | .const c us .. => ⟨.const c us, by rw [instantiateRevP.eq_def]; simp [hk, hcut]⟩
  | .lit l .. => ⟨.lit l, by rw [instantiateRevP.eq_def]; simp [hk, hcut]⟩
  | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. => absurd hc (by simp [isCompound])

/-- (Task #316/#576/#583.) The child step of `instantiateRevXP` (`k` is the
parent's live prefix, `n` the range end in `vs`). -/
@[inline] def enterRevP (vs : @& Array (Expr md)) (n : Nat) (e : @& (Expr md)) (k d : Nat)
    (hk : ¬ k = 0) (hn : n ≤ vs.size)
    (memo : MemoXP (fun e d => instantiateRevP vs n e k d))
    (reent : ReentRevP vs n k d)
    (rec : (hcut : ¬ e.bvarB ≤ d) → Squash (ResXP (fun e d => instantiateRevP vs n e k d) e d)) :
    Squash (ResXP (fun e d => instantiateRevP vs n e k d) e d) :=
  if hcut : e.bvarB ≤ d then Squash.mk (⟨e, (instantiateRevP_cut hcut).symm⟩, memo)
  else if hc : !isCompound e then Squash.mk (leafRevP vs n k e d hk hn reent hcut hc, memo)
  else withExcl e fun excl =>
    if excl then rec hcut else memo.shared e d fun _ => rec hcut

mutual

/-- The re-entry of `leafRevP`: the walk at the shorter live prefix `j`
under a fresh memo, which is dropped. -/
@[specialize md] def reentRevP (vs : @& Array (Expr md)) (n k d : Nat) (hn : n ≤ vs.size)
    (j : Nat) (_hj : j < k) (w : @& (Expr md)) (h0 : ¬ j = 0) (hw : ¬ w.bvarB ≤ d) :
    { r : Expr md // r = instantiateRevP vs n w j d } :=
  ⟨resTerm (instantiateRevXP vs n j none w d h0 hn hw), resTerm_eq _⟩
termination_by (j, sizeOf w + 1)
decreasing_by
  all_goals (apply Prod.Lex.right; omega)

/-- The walk of the bulk instantiation on a reversed array slice `vs[:n]`. -/
@[specialize md] def instantiateRevXP (vs : @& Array (Expr md)) (n k : Nat)
    (memo : MemoXP (fun e d => instantiateRevP vs n e k d))
    (e : @& (Expr md)) (d : Nat) (hk : ¬ k = 0) (hn : n ≤ vs.size) (hcut : ¬ e.bvarB ≤ d) :
    Squash (ResXP (fun e d => instantiateRevP vs n e k d) e d) :=
  match e with
  | .app f a .. =>
    enterRevP vs n f k d hk hn memo (reentRevP vs n k d hn) (instantiateRevXP vs n k memo f d hk hn) |>.lift fun (⟨f', hf⟩, memo) =>
    enterRevP vs n a k d hk hn memo (reentRevP vs n k d hn) (instantiateRevXP vs n k memo a d hk hn) |>.lift fun (⟨a', ha⟩, memo) =>
    Squash.mk (⟨mkApp f' a', by dsimp only; rw [instantiateRevP.eq_def]; simp [hk, hcut, hf, ha, mkApp]⟩, memo)
  | .lam ty body m .. =>
    enterRevP vs n ty k d hk hn memo (reentRevP vs n k d hn) (instantiateRevXP vs n k memo ty d hk hn) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterRevP vs n body k (d + 1) hk hn memo (reentRevP vs n k (d + 1) hn) (instantiateRevXP vs n k memo body (d + 1) hk hn) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLam ty' b' m, by dsimp only; rw [instantiateRevP.eq_def]; simp [hk, hcut, ht, hb, mkLam]⟩, memo)
  | .forallE ty body m .. =>
    enterRevP vs n ty k d hk hn memo (reentRevP vs n k d hn) (instantiateRevXP vs n k memo ty d hk hn) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterRevP vs n body k (d + 1) hk hn memo (reentRevP vs n k (d + 1) hn) (instantiateRevXP vs n k memo body (d + 1) hk hn) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkForallE ty' b' m, by dsimp only; rw [instantiateRevP.eq_def]; simp [hk, hcut, ht, hb, mkForallE]⟩, memo)
  | .letE ty val body lmeta =>
    enterRevP vs n ty k d hk hn memo (reentRevP vs n k d hn) (instantiateRevXP vs n k memo ty d hk hn) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterRevP vs n val k d hk hn memo (reentRevP vs n k d hn) (instantiateRevXP vs n k memo val d hk hn) |>.lift fun (⟨v', hv⟩, memo) =>
    enterRevP vs n body k (d + 1) hk hn memo (reentRevP vs n k (d + 1) hn) (instantiateRevXP vs n k memo body (d + 1) hk hn) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLetE ty' v' b' lmeta, by dsimp only; rw [instantiateRevP.eq_def]; simp [hk, hcut, ht, hv, hb, mkLetE]⟩, memo)
  | .proj sn i sub .. =>
    enterRevP vs n sub k d hk hn memo (reentRevP vs n k d hn) (instantiateRevXP vs n k memo sub d hk hn) |>.lift fun (⟨s', hs⟩, memo) =>
    Squash.mk (⟨mkProj sn i s', by dsimp only; rw [instantiateRevP.eq_def]; simp [hk, hcut, hs, mkProj]⟩, memo)
  | .bvar i => Squash.mk (leafRevP vs n k (.bvar i) d hk hn (reentRevP vs n k d hn) hcut rfl, memo)
  | .fvar idx ty => Squash.mk (leafRevP vs n k (.fvar idx ty) d hk hn (reentRevP vs n k d hn) hcut rfl, memo)
  | .sort u => Squash.mk (leafRevP vs n k (.sort u) d hk hn (reentRevP vs n k d hn) hcut rfl, memo)
  | .const c us => Squash.mk (leafRevP vs n k (.const c us) d hk hn (reentRevP vs n k d hn) hcut rfl, memo)
  | .lit l => Squash.mk (leafRevP vs n k (.lit l) d hk hn (reentRevP vs n k d hn) hcut rfl, memo)
termination_by (k, sizeOf e)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp +arith +decide)

end

/-- Bulk instantiation from the range `vs[s:n]` of an array, read from its end:
bound variable `j` below `n - s` becomes `vs[n - 1 - j]`, matching official's
`instantiate(e, n - s, vs.data() + s)` with zero intermediate array/list
allocation (task #583). `n` is clamped to `vs.size`, so `instantiateRevRange_spec`
needs no hypothesis. -/
@[specialize md] def instantiateRevRange (e : @& (Expr md)) (vs : @& Array (Expr md))
    (s n : Nat) (d : Nat := 0) : Expr md :=
  let n := min n vs.size
  if hk : n - s = 0 then e
  else if hcut : e.bvarB ≤ d then e
  else resTerm (instantiateRevXP vs n (n - s) none e d hk (Nat.min_le_right ..) hcut)

/-- Bulk instantiation on a reversed accumulator array: the whole array's range. -/
@[inline] def instantiateRev (e : @& (Expr md)) (vs : @& Array (Expr md)) (d : Nat := 0) : Expr md :=
  instantiateRevRange e vs 0 vs.size d

/-! ## Abstraction -/

/-- The plain descent of `abstract1C`: the reference of
`abstract1XP`. -/
def abstract1P (d : Nat) (e : Expr md) (k : Nat) : Expr md :=
  if e.fvarB ≤ d then e else
  match e with
  | .fvar idx .. => if idx = d then Expr.mkBvar k else e
  | .bvar .. | .sort .. | .const .. | .lit .. => e
  | .app f a .. => mkApp (abstract1P d f k) (abstract1P d a k)
  | .lam ty body m .. => mkLam (abstract1P d ty k) (abstract1P d body (k + 1)) m
  | .forallE ty body m .. => mkForallE (abstract1P d ty k) (abstract1P d body (k + 1)) m
  | .letE ty val body lmeta =>
    mkLetE (abstract1P d ty k) (abstract1P d val k) (abstract1P d body (k + 1)) lmeta
  | .proj sn i sub .. => mkProj sn i (abstract1P d sub k)

theorem abstract1P_cut {d : Nat} {e : Expr md} {k : Nat} (h : e.fvarB ≤ d) :
    abstract1P d e k = e := by
  rw [abstract1P.eq_def]; simp [h]

/-- (Task #316.) The child step of `abstract1XP`: the pointer-keyed twin of `enterAbs1`. -/
@[inline] def enterAbs1P (d : Nat) (e : @& (Expr md)) (k : Nat) (memo : (MemoXP (md := md)) (abstract1P d))
    (rec : (hcut : ¬ e.fvarB ≤ d) → Squash (ResXP (abstract1P d) e k)) :
    Squash (ResXP (abstract1P d) e k) :=
  if hcut : e.fvarB ≤ d then Squash.mk (⟨e, (abstract1P_cut hcut).symm⟩, memo)
  else if !isCompound e then rec hcut
  else withExcl e fun excl =>
    if excl then rec hcut else memo.shared e k fun _ => rec hcut

/-- The walk of `abstract1C`. -/
@[specialize md] def abstract1XP (d : Nat) (memo : (MemoXP (md := md)) (abstract1P d)) (e : @& (Expr md)) (k : Nat)
    (hcut : ¬ e.fvarB ≤ d) : Squash (ResXP (abstract1P d) e k) :=
  match e with
  | .fvar idx ty .. =>
    Squash.mk (⟨if idx = d then Expr.mkBvar k else .fvar idx ty,
      by rw [abstract1P]; simp [hcut]⟩, memo)
  | .bvar i .. => Squash.mk (⟨.bvar i, by rw [abstract1P]; simp [hcut]⟩, memo)
  | .sort u .. => Squash.mk (⟨.sort u, by rw [abstract1P]; simp [hcut]⟩, memo)
  | .const n us .. => Squash.mk (⟨.const n us, by rw [abstract1P]; simp [hcut]⟩, memo)
  | .lit l .. => Squash.mk (⟨.lit l, by rw [abstract1P]; simp [hcut]⟩, memo)
  | .app f a .. =>
    enterAbs1P d f k memo (fun h => abstract1XP d memo f k h) |>.lift fun (⟨f', hf⟩, memo) =>
    enterAbs1P d a k memo (fun h => abstract1XP d memo a k h) |>.lift fun (⟨a', ha⟩, memo) =>
    Squash.mk (⟨mkApp f' a', by rw [abstract1P]; simp [hcut, hf, ha, mkApp]⟩, memo)
  | .lam ty body m .. =>
    enterAbs1P d ty k memo (fun h => abstract1XP d memo ty k h) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterAbs1P d body (k + 1) memo (fun h => abstract1XP d memo body (k + 1) h) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLam ty' b' m, by rw [abstract1P]; simp [hcut, ht, hb, mkLam]⟩, memo)
  | .forallE ty body m .. =>
    enterAbs1P d ty k memo (fun h => abstract1XP d memo ty k h) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterAbs1P d body (k + 1) memo (fun h => abstract1XP d memo body (k + 1) h) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkForallE ty' b' m, by rw [abstract1P]; simp [hcut, ht, hb, mkForallE]⟩, memo)
  | .letE ty val body lmeta =>
    enterAbs1P d ty k memo (fun h => abstract1XP d memo ty k h) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterAbs1P d val k memo (fun h => abstract1XP d memo val k h) |>.lift fun (⟨v', hv⟩, memo) =>
    enterAbs1P d body (k + 1) memo (fun h => abstract1XP d memo body (k + 1) h) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLetE ty' v' b' lmeta, by rw [abstract1P]; simp [hcut, ht, hv, hb, mkLetE]⟩, memo)
  | .proj sn i sub .. =>
    enterAbs1P d sub k memo (fun h => abstract1XP d memo sub k h) |>.lift fun (⟨s', hs⟩, memo) =>
    Squash.mk (⟨mkProj sn i s', by rw [abstract1P]; simp [hcut, hs, mkProj]⟩, memo)

/-- The cached `Expr.abstract1`: the cutoff, then the walk. -/
@[specialize md] def abstract1C (e : @& (Expr md)) (d : Nat) (k : Nat := 0) : Expr md :=
  if hcut : e.fvarB ≤ d then e else
  resTerm (abstract1XP d none e k hcut)

/-- The plain descent of `abstractRangeC`: the reference of
`abstractRangeXP`. -/
def abstractRangeP (d k : Nat) (e : Expr md) (c : Nat) : Expr md :=
  if e.fvarB ≤ d then e else
  match e with
  | .fvar idx .. =>
    if d ≤ idx ∧ idx < d + k then Expr.mkBvar (c + (d + k - 1 - idx)) else e
  | .bvar .. | .sort .. | .const .. | .lit .. => e
  | .app f a .. => mkApp (abstractRangeP d k f c) (abstractRangeP d k a c)
  | .lam ty body m .. =>
    mkLam (abstractRangeP d k ty c) (abstractRangeP d k body (c + 1)) m
  | .forallE ty body m .. =>
    mkForallE (abstractRangeP d k ty c) (abstractRangeP d k body (c + 1)) m
  | .letE ty val body lmeta =>
    mkLetE (abstractRangeP d k ty c) (abstractRangeP d k val c)
      (abstractRangeP d k body (c + 1)) lmeta
  | .proj sn i sub .. => mkProj sn i (abstractRangeP d k sub c)

theorem abstractRangeP_cut {d k : Nat} {e : Expr md} {c : Nat} (h : e.fvarB ≤ d) :
    abstractRangeP d k e c = e := by
  rw [abstractRangeP.eq_def]; simp [h]

/-- Non-compound child of `abstractRangeXP` handled inline without pair allocation. -/
@[inline] def leafAbsRP (d k : Nat) (e : @& (Expr md)) (c : Nat)
    (hcut : ¬ e.fvarB ≤ d) (hc : (!isCompound e) = true) :
    { r : Expr md // r = abstractRangeP d k e c } :=
  match e with
  | .fvar idx ty .. =>
    ⟨if d ≤ idx ∧ idx < d + k then Expr.mkBvar (c + (d + k - 1 - idx)) else .fvar idx ty,
      by rw [abstractRangeP]; simp [hcut]⟩
  | .bvar i .. => ⟨.bvar i, by rw [abstractRangeP]; simp [hcut]⟩
  | .sort u .. => ⟨.sort u, by rw [abstractRangeP]; simp [hcut]⟩
  | .const n us .. => ⟨.const n us, by rw [abstractRangeP]; simp [hcut]⟩
  | .lit l .. => ⟨.lit l, by rw [abstractRangeP]; simp [hcut]⟩
  | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. => absurd hc (by simp [isCompound])

/-- (Task #316.) The child step of `abstractRangeXP`: the pointer-keyed twin of `enterAbsR`. -/
@[inline] def enterAbsRP (d k : Nat) (e : @& (Expr md)) (c : Nat) (memo : (MemoXP (md := md)) (abstractRangeP d k))
    (rec : (hcut : ¬ e.fvarB ≤ d) → Squash (ResXP (abstractRangeP d k) e c)) :
    Squash (ResXP (abstractRangeP d k) e c) :=
  if hcut : e.fvarB ≤ d then Squash.mk (⟨e, (abstractRangeP_cut hcut).symm⟩, memo)
  else if hc : !isCompound e then Squash.mk (leafAbsRP d k e c hcut hc, memo)
  else withExcl e fun excl =>
    if excl then rec hcut else memo.shared e c fun _ => rec hcut

/-- The walk of `abstractRangeC`. -/
@[specialize md] def abstractRangeXP (d k : Nat) (memo : (MemoXP (md := md)) (abstractRangeP d k)) (e : @& (Expr md)) (c : Nat)
    (hcut : ¬ e.fvarB ≤ d) : Squash (ResXP (abstractRangeP d k) e c) :=
  match e with
  | .app f a .. =>
    enterAbsRP d k f c memo (abstractRangeXP d k memo f c) |>.lift fun (⟨f', hf⟩, memo) =>
    enterAbsRP d k a c memo (abstractRangeXP d k memo a c) |>.lift fun (⟨a', ha⟩, memo) =>
    Squash.mk (⟨mkApp f' a', by rw [abstractRangeP]; simp [hcut, hf, ha, mkApp]⟩, memo)
  | .lam ty body m .. =>
    enterAbsRP d k ty c memo (abstractRangeXP d k memo ty c) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterAbsRP d k body (c + 1) memo (abstractRangeXP d k memo body (c + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLam ty' b' m, by rw [abstractRangeP]; simp [hcut, ht, hb, mkLam]⟩, memo)
  | .forallE ty body m .. =>
    enterAbsRP d k ty c memo (abstractRangeXP d k memo ty c) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterAbsRP d k body (c + 1) memo (abstractRangeXP d k memo body (c + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkForallE ty' b' m, by rw [abstractRangeP]; simp [hcut, ht, hb, mkForallE]⟩, memo)
  | .letE ty val body lmeta =>
    enterAbsRP d k ty c memo (abstractRangeXP d k memo ty c) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterAbsRP d k val c memo (abstractRangeXP d k memo val c) |>.lift fun (⟨v', hv⟩, memo) =>
    enterAbsRP d k body (c + 1) memo (abstractRangeXP d k memo body (c + 1)) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLetE ty' v' b' lmeta, by rw [abstractRangeP]; simp [hcut, ht, hv, hb, mkLetE]⟩, memo)
  | .proj sn i sub .. =>
    enterAbsRP d k sub c memo (abstractRangeXP d k memo sub c) |>.lift fun (⟨s', hs⟩, memo) =>
    Squash.mk (⟨mkProj sn i s', by rw [abstractRangeP]; simp [hcut, hs, mkProj]⟩, memo)
  | .fvar idx ty => Squash.mk (leafAbsRP d k (.fvar idx ty) c hcut rfl, memo)
  | .bvar i => Squash.mk (leafAbsRP d k (.bvar i) c hcut rfl, memo)
  | .sort u => Squash.mk (leafAbsRP d k (.sort u) c hcut rfl, memo)
  | .const n us => Squash.mk (leafAbsRP d k (.const n us) c hcut rfl, memo)
  | .lit l => Squash.mk (leafAbsRP d k (.lit l) c hcut rfl, memo)

/-- The cached `Expr.abstractRange` (`k = 0` is the identity and skips
the traversal, as in the arena): the cutoff, then the walk. -/
@[specialize md] def abstractRangeC (e : @& (Expr md)) (d k : Nat) (c : Nat := 0) : Expr md :=
  match k with
  | 0 => e
  | _ + 1 =>
    if hcut : e.fvarB ≤ d then e else
    resTerm (abstractRangeXP d k none e c hcut)

/-! ## Level instantiation -/

/-- A binder's metadata under a level substitution,
`{ m with pw := Level.substPW ks us m.pw }` (`BinderMeta.substPWC_eq`),
without allocating a new object where none is needed: `m` itself when its
datum has no parameter (`Level.substPW_eq_self`), `BinderMeta.withPw`
otherwise. -/
@[inline] def _root_.Ix.Kernel.BinderMeta.substPWC (ks : List LevelParam) (us : List Level)
    (m : BinderMeta) : BinderMeta :=
  if m.pw.hasParams then m.withPw (Level.substPW ks us m.pw) else m

theorem _root_.Ix.Kernel.BinderMeta.substPWC_eq (ks : List LevelParam) (us : List Level)
    (m : BinderMeta) : m.substPWC ks us = { m with pw := Level.substPW ks us m.pw } := by
  unfold BinderMeta.substPWC
  split
  · exact BinderMeta.withPw_eq _ _
  · next h => rw [Level.substPW_eq_self (Bool.not_eq_true _ ▸ h)]

/-- The plain descent of `instLevelParams`: the reference of
`instLevelParamsXP`. -/

def instLevelParamsP (ks : List LevelParam) (us : List Level) (e : Expr md) : Expr md :=
  if !e.hasLP then e else
  match e with
  | .bvar .. | .lit .. => e
  | .sort u .. => mkSort (Level.subst ks us u)
  | .const n vs .. => mkConst n (vs.map (Level.subst ks us))
  | .fvar idx ty .. => mkFVar idx (instLevelParamsP ks us ty)
  | .app f a .. => mkApp (instLevelParamsP ks us f) (instLevelParamsP ks us a)
  | .lam ty body m .. =>
    mkLam (instLevelParamsP ks us ty) (instLevelParamsP ks us body) (m.substPWC ks us)
  | .forallE ty body m .. =>
    mkForallE (instLevelParamsP ks us ty) (instLevelParamsP ks us body) (m.substPWC ks us)
  | .letE ty val body lmeta =>
    mkLetE (instLevelParamsP ks us ty) (instLevelParamsP ks us val)
      (instLevelParamsP ks us body) lmeta
  | .proj s i sub .. => mkProj s i (instLevelParamsP ks us sub)

theorem instLevelParamsP_cut {ks : List LevelParam} {us : List Level} {e : Expr md}
    (h : (!e.hasLP) = true) : instLevelParamsP ks us e = e := by
  rw [instLevelParamsP.eq_def]; simp [h]

/-- The child step of `instLevelParamsXP`: the cutoff, then the
exclusivity read on EVERY node past it — there is no compound test
here, since a `const` with level parameters is a `Level.subst` per
occurrence and worth recording. -/
@[inline] def enterLPP (ks : @& List LevelParam) (us : @& List Level) (e : @& (Expr md))
    (memo : (MemoXP0 (md := md)) (instLevelParamsP ks us))
    (rec : (hcut : ¬ (!e.hasLP) = true) → Squash (ResXP0 (instLevelParamsP ks us) e)) :
    Squash (ResXP0 (instLevelParamsP ks us) e) :=
  if hcut : (!e.hasLP) = true then Squash.mk (⟨e, (instLevelParamsP_cut hcut).symm⟩, memo)
  else withExcl e fun excl =>
    if excl then rec hcut else memo.shared e fun _ => rec hcut

/-- The walk of `instLevelParams`. -/
@[specialize md] def instLevelParamsXP (ks : @& List LevelParam) (us : @& List Level)
    (memo : (MemoXP0 (md := md)) (instLevelParamsP ks us)) (e : @& (Expr md)) (hcut : ¬ (!e.hasLP) = true) :
    Squash (ResXP0 (instLevelParamsP ks us) e) :=
  match e with
  | .bvar i .. => Squash.mk (⟨.bvar i, by rw [instLevelParamsP.eq_def, if_neg hcut]⟩, memo)
  | .lit l .. => Squash.mk (⟨.lit l, by rw [instLevelParamsP.eq_def, if_neg hcut]⟩, memo)
  | .sort u .. =>
    Squash.mk (⟨mkSort (Level.subst ks us u), by rw [instLevelParamsP.eq_def, if_neg hcut]⟩, memo)
  | .const n vs .. =>
    Squash.mk (⟨mkConst n (vs.map (Level.subst ks us)),
      by rw [instLevelParamsP.eq_def, if_neg hcut]⟩, memo)
  | .fvar idx ty .. =>
    enterLPP ks us ty memo (fun h => instLevelParamsXP ks us memo ty h) |>.lift fun (⟨t, ht⟩, memo) =>
    Squash.mk (⟨mkFVar idx t, by rw [instLevelParamsP.eq_def, if_neg hcut]; simp only [ht, mkFVar]⟩, memo)
  | .app f a .. =>
    enterLPP ks us f memo (fun h => instLevelParamsXP ks us memo f h) |>.lift fun (⟨f', hf⟩, memo) =>
    enterLPP ks us a memo (fun h => instLevelParamsXP ks us memo a h) |>.lift fun (⟨a', ha⟩, memo) =>
    Squash.mk (⟨mkApp f' a', by rw [instLevelParamsP.eq_def, if_neg hcut]; simp only [hf, ha, mkApp]⟩, memo)
  | .lam ty body m .. =>
    enterLPP ks us ty memo (fun h => instLevelParamsXP ks us memo ty h) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterLPP ks us body memo (fun h => instLevelParamsXP ks us memo body h) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLam ty' b' (m.substPWC ks us),
      by rw [instLevelParamsP.eq_def, if_neg hcut]; simp only [ht, hb, mkLam]⟩, memo)
  | .forallE ty body m .. =>
    enterLPP ks us ty memo (fun h => instLevelParamsXP ks us memo ty h) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterLPP ks us body memo (fun h => instLevelParamsXP ks us memo body h) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkForallE ty' b' (m.substPWC ks us),
      by rw [instLevelParamsP.eq_def, if_neg hcut]; simp only [ht, hb, mkForallE]⟩, memo)
  | .letE ty val body lmeta =>
    enterLPP ks us ty memo (fun h => instLevelParamsXP ks us memo ty h) |>.lift fun (⟨ty', ht⟩, memo) =>
    enterLPP ks us val memo (fun h => instLevelParamsXP ks us memo val h) |>.lift fun (⟨v', hv⟩, memo) =>
    enterLPP ks us body memo (fun h => instLevelParamsXP ks us memo body h) |>.lift fun (⟨b', hb⟩, memo) =>
    Squash.mk (⟨mkLetE ty' v' b' lmeta, by rw [instLevelParamsP.eq_def, if_neg hcut]; simp only [ht, hv, hb, mkLetE]⟩, memo)
  | .proj sn i sub .. =>
    enterLPP ks us sub memo (fun h => instLevelParamsXP ks us memo sub h) |>.lift fun (⟨s', hs⟩, memo) =>
    Squash.mk (⟨mkProj sn i s', by rw [instLevelParamsP.eq_def, if_neg hcut]; simp only [hs, mkProj]⟩, memo)

/-- The cached `Expr.instantiateLevelParams`: the cutoff, then the
walk. -/
@[specialize md] def instLevelParams (ks : List LevelParam) (us : List Level) (e : @& (Expr md)) : Expr md :=
  if hcut : (!e.hasLP) = true then e else
  resTerm (instLevelParamsXP ks us none e hcut)

/-- The cached `ProjEntry.typeAt`: the same two instantiations through
the memoized, **sharing-preserving** `instLevelParams` and
`instantiateListC` (`ProjEntry.typeAtI_eq`, `IxCK/Kernel/Verify/Cached/
OpsC.lean`, is the equation).

The executable `.proj` inference clause used to call the spec's
`ProjEntry.typeAt` directly — legitimate as a *value* (`Expr = Expr`)
but not as a *computation*: `Expr.instantiateList` is the unmemoized
tree walk, and its `bvar` arm re-traverses the replacement (`vs[j - d]`
under `vs.take (j - d)`), so every occurrence of the subject and of
every parameter in the field type came back as a fresh **tree copy**
of a term that was a DAG.  On a projection chain over a Mathlib
carrier (`(Classical.choice …).ColimitCocone.0.Cocone.0.CommRingCat.0`)
the copies nest, and at `AlgebraicGeometry.isAffine_of_isAffineOpen_basicOpen`
(subject tree 3.9 · 10⁸ nodes on a 3 106-node DAG) the copy alone is
the out-of-memory — DESIGN.md "The affine frontier". -/
@[specialize md] def _root_.Ix.Kernel.ProjEntry.typeAtI (entry : ProjEntry md) (us : List Level)
    (targs : List (Expr md)) (pe : Expr md) : Expr md :=
  instantiateRev (instLevelParams entry.levelParams us entry.body)
    (targs.toArray.push pe) 0

/-! ## The `Bool`-valued walks

The scope, definedness and resolution guards are the substitution
walks' design over a `Bool`, and the tree has ONE memo discipline for
every traversal memo in it (task #319; `Expr.beqGoX` is the third
instance).  Each guard used to create a `Std.HashMap` per call, keyed
STRUCTURALLY on the node (and, for the scope walk, the cursor), and
record EVERY node it decided — a probe that compared the stored node
with the query by `Expr.beq`, and an entry for every leaf.  Instead:

* **memoise only what is shared** — at every compound child past the
  cutoff, `withExclusive` (`IxCK/Kernel/Exclusive.lean`) on the
  node (borrowed); an exclusive node is descended with the memo
  untouched (no key, no probe, no insert), a shared one is probed and
  recorded on a miss.  A node with one reference cannot be reached
  again, so recording it is pure loss;
* **key by address and cursor** — `withPtrAddr` (`Expr.withAddr`) at
  the top of the shared step, packed with the cursor into one `Nat`
  (`pkey`), under the mixing hash of `PKey`.  No structural hash and
  no `Expr.beq` on any probe;
* **validate a hit by pointer identity** — `Expr.ptrDec` on the
  stored node against the current one, plus a cursor compare.  The
  address is never trusted: a wrong key can only cost a descent,
  never a value;
* **every entry is self-proving** — a `BEnt` carries its node, its
  cursor, its decision and the proof `val = s node depth`, so there
  is **no table invariant** and no lemma about the table at all;
* **no cutoff beyond the walk's own** (`fvarB`, `hasLP`, and none at
  all for `constsResolveFC`): every shared compound node the walk
  meets is memoised, for as long as the call lasts.

A walk's result is a `Squash` of `{ r : Bool // r = <the plain
descent> }` beside the memo — a `Subsingleton`, which is the
obligation `withExclusive` and `withPtrAddr` each ask of their
continuation — and the wrapper reads the decision off it with
`resBool`.  The plain descents (`*P`) carry the cutoff and are proved
equal to their `Ix.Kernel.Expr` specifications in
`IxCK/Kernel/Verify/Cached/{OpsC,GuardsC}.lean`.  **The borrowed
parameter is a requirement, not an optimisation**, for the reason the
substitution walks' section states.

The one walk of this file that is NOT of this shape is
`fvarLeavesGoC`, whose memo is a visited SET; its docstring says
why. -/

/-- The nodes a `Bool` memo entry can save a descent of: the compound
nodes, and `fvar` — every walk of this section descends into the
ANNOTATION, so the cached fvar range does not decide an `fvar` node. -/
@[inline] def isCompoundF : Expr md → Bool
  | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. | .fvar .. => true
  | _ => false

/-- A `Bool` memo entry: the node it was decided for, the cursor, the
decision, and the proof — the entry is its own invariant (`PEnt` with
`Bool` in place of the rebuilt term). -/
structure BEnt (s : Expr md → Nat → Bool) where
  node : Expr md
  depth : Nat
  val : Bool
  eq : val = s node depth

/-- A validated hit: the cursor compares equal and the stored node IS
the current one (by pointer at runtime — `Expr.ptrDec` — structurally
in the model); then the entry's proof is the walk's. -/
@[inline] def BEnt.hit {s : Expr md → Nat → Bool} {β : Sort u} (p : BEnt s) (e : Expr md) (c : Nat)
    (k : { r : Bool // r = s e c } → β) (miss : Unit → β) : β :=
  if hd : p.depth = c then
    match Expr.ptrDec p.node e with
    | isTrue hn => k ⟨p.val, by rw [p.eq, hn, hd]⟩
    | isFalse _ => miss ()
  else miss ()

/-- The `Bool` table: the packed address-and-cursor key under the
mixing hash of `PKey`. -/
abbrev BTab (s : Expr md → Nat → Bool) := Std.HashMap PKey (BEnt s)

/-- The pointer-keyed `Bool` memo: absent until the first shared
compound node. -/
abbrev MemoB (s : Expr md → Nat → Bool) := Option (BTab s)

/-- A `Bool` walk's result: the decision, fixed by its proof, beside
the memo. -/
abbrev ResB (s : Expr md → Nat → Bool) (e : Expr md) (c : Nat) :=
  { r : Bool // r = s e c } × MemoB s

/-- The record: the entry under its packed key, in the table or in a
fresh one. -/
@[inline] def MemoB.insert {s : Expr md → Nat → Bool} (memo : MemoB s) (key : Nat)
    (p : BEnt s) : MemoB s :=
  match memo with
  | none => some (({} : BTab s).insert ⟨key⟩ p)
  | some m => some (m.insert ⟨key⟩ p)

/-- The shared-node step over the pointer-keyed `Bool` memo: the
address read, the probe, the validated hit — else the descent and the
record under the key read BEFORE the descent (`MemoXP.shared`
verbatim, with `BEnt` for `PEnt`). -/
@[inline] def MemoB.shared {s : Expr md → Nat → Bool} (memo : MemoB s) (e : Expr md) (c : Nat)
    (rec : Unit → Squash (ResB s e c)) : Squash (ResB s e c) :=
  withAddr e fun addr =>
  let key := pkey addr c
  match memo with
  | none => Squash.lift (rec ()) fun (⟨r, hr⟩, memo) =>
      Squash.mk (⟨r, hr⟩, memo.insert key ⟨e, c, r, hr⟩)
  | some m =>
    match m[(⟨key⟩ : PKey)]? with
    | some p => p.hit e c (fun r => Squash.mk (r, memo)) fun _ =>
        Squash.lift (rec ()) fun (⟨r, hr⟩, memo) =>
          Squash.mk (⟨r, hr⟩, memo.insert key ⟨e, c, r, hr⟩)
    | none => Squash.lift (rec ()) fun (⟨r, hr⟩, memo) =>
        Squash.mk (⟨r, hr⟩, memo.insert key ⟨e, c, r, hr⟩)

/-- The cursor-free instance: the cursored `Bool` memo at cursor
`0`. -/
abbrev MemoB0 (s : Expr md → Bool) := MemoB (fun e _ => s e)

abbrev ResB0 (s : Expr md → Bool) (e : Expr md) := { r : Bool // r = s e } × MemoB0 s

@[inline] def MemoB0.shared {s : Expr md → Bool} (memo : MemoB0 s) (e : Expr md)
    (rec : Unit → Squash (ResB0 s e)) : Squash (ResB0 s e) :=
  MemoB.shared (s := fun e _ => s e) memo e 0 rec

/-- The decision of a `Bool` walk's result (the quotient lifts: the
decision is fixed by its subtype). -/
@[inline] def resBool {c : Bool} {M : Type} (s : Squash ({ r : Bool // r = c } × M)) : Bool :=
  Quotient.lift (fun p => p.1.1) (fun p q _ => by rw [p.1.2, q.1.2]) s

/-- What the decision of a `Bool` walk's result is: the value its
subtype names.  Whatever the exclusivity reads and the addresses were
along the way. -/
theorem resBool_eq {c : Bool} {M : Type} (s : Squash ({ r : Bool // r = c } × M)) :
    resBool s = c := by
  induction s using Quotient.ind with
  | _ p => exact p.1.2

/-! ## Scope queries -/

/-- The plain descent of `wscopedBC`: the reference the walk is
verified against (`wscopedBP_spec`, `IxCK/Kernel/Verify/Cached/OpsC.lean`,
is the equation to `Expr.wscopedB`).  The cursor is the node's second
argument, as it is for the substitution walks — it CHANGES at `fvar`,
where the annotation is entered at the variable's own index, so the
memo key must carry it. -/
def wscopedBP (e : Expr md) (d : Nat) : Bool :=
  if e.fvarB == 0 then true else
  match e with
  | .bvar .. | .sort .. | .const .. | .lit .. => true
  | .fvar idx ty .. => idx < d && wscopedBP ty idx
  | .app f a .. => wscopedBP f d && wscopedBP a d
  | .lam ty body _ .. | .forallE ty body _ .. => wscopedBP ty d && wscopedBP body d
  | .letE ty val body _ => wscopedBP ty d && wscopedBP val d && wscopedBP body d
  | .proj _ _ sub .. => wscopedBP sub d

theorem wscopedBP_cut {e : Expr md} {d : Nat} (h : (e.fvarB == 0) = true) :
    wscopedBP e d = true := by
  rw [wscopedBP.eq_def]; simp [h]

/-- The child step of `wscopedBXP`: the cutoff, the compound test, the
exclusivity read. -/
@[inline] def enterWSP (e : @& (Expr md)) (d : Nat) (memo : (MemoB (md := md)) wscopedBP)
    (rec : (hcut : (e.fvarB == 0) = false) → Squash (ResB wscopedBP e d)) :
    Squash (ResB wscopedBP e d) :=
  match hcut : e.fvarB == 0 with
  | true => Squash.mk (⟨true, (wscopedBP_cut hcut).symm⟩, memo)
  | false =>
    if !isCompoundF e then rec hcut
    else withExcl e fun excl =>
      if excl then rec hcut else memo.shared e d fun _ => rec hcut

/-- The walk of `wscopedBC` (the node is past the cutoff: the wrapper
and `enterWSP` test it). -/
@[specialize md] def wscopedBXP (memo : (MemoB (md := md)) wscopedBP) (e : @& (Expr md)) (d : Nat)
    (hcut : (e.fvarB == 0) = false) : Squash (ResB wscopedBP e d) :=
  match e with
  | .bvar .. => Squash.mk (⟨true, by rw [wscopedBP]; simp [hcut]⟩, memo)
  | .sort .. => Squash.mk (⟨true, by rw [wscopedBP]; simp [hcut]⟩, memo)
  | .const .. => Squash.mk (⟨true, by rw [wscopedBP]; simp [hcut]⟩, memo)
  | .lit .. => Squash.mk (⟨true, by rw [wscopedBP]; simp [hcut]⟩, memo)
  | .fvar idx ty .. =>
    if hidx : idx < d then
      enterWSP ty idx memo (fun h => wscopedBXP memo ty idx h)
        |>.lift fun (⟨rt, ht⟩, memo) =>
      Squash.mk (⟨rt, by rw [wscopedBP]; simp [hcut, hidx, ← ht]⟩, memo)
    else
      Squash.mk (⟨false, by rw [wscopedBP]; simp [hcut, hidx]⟩, memo)
  | .app f a .. =>
    enterWSP f d memo (fun h => wscopedBXP memo f d h) |>.lift fun (⟨rf, hf⟩, memo) =>
    match rf, hf with
    | true, hf =>
      enterWSP a d memo (fun h => wscopedBXP memo a d h) |>.lift fun (⟨ra, ha⟩, memo) =>
      Squash.mk (⟨ra, by rw [wscopedBP]; simp [hcut, ← hf, ← ha]⟩, memo)
    | false, hf =>
      Squash.mk (⟨false, by rw [wscopedBP]; simp [hcut, ← hf]⟩, memo)
  | .lam ty body _ .. =>
    enterWSP ty d memo (fun h => wscopedBXP memo ty d h) |>.lift fun (⟨rt, ht⟩, memo) =>
    match rt, ht with
    | true, ht =>
      enterWSP body d memo (fun h => wscopedBXP memo body d h)
        |>.lift fun (⟨rb, hb⟩, memo) =>
      Squash.mk (⟨rb, by rw [wscopedBP]; simp [hcut, ← ht, ← hb]⟩, memo)
    | false, ht =>
      Squash.mk (⟨false, by rw [wscopedBP]; simp [hcut, ← ht]⟩, memo)
  | .forallE ty body _ .. =>
    enterWSP ty d memo (fun h => wscopedBXP memo ty d h) |>.lift fun (⟨rt, ht⟩, memo) =>
    match rt, ht with
    | true, ht =>
      enterWSP body d memo (fun h => wscopedBXP memo body d h)
        |>.lift fun (⟨rb, hb⟩, memo) =>
      Squash.mk (⟨rb, by rw [wscopedBP]; simp [hcut, ← ht, ← hb]⟩, memo)
    | false, ht =>
      Squash.mk (⟨false, by rw [wscopedBP]; simp [hcut, ← ht]⟩, memo)
  | .letE ty val body lmeta =>
    enterWSP ty d memo (fun h => wscopedBXP memo ty d h) |>.lift fun (⟨rt, ht⟩, memo) =>
    match rt, ht with
    | true, ht =>
      enterWSP val d memo (fun h => wscopedBXP memo val d h)
        |>.lift fun (⟨rv, hv⟩, memo) =>
      match rv, hv with
      | true, hv =>
        enterWSP body d memo (fun h => wscopedBXP memo body d h)
          |>.lift fun (⟨rb, hb⟩, memo) =>
        Squash.mk (⟨rb, by rw [wscopedBP]; simp [hcut, ← ht, ← hv, ← hb]⟩, memo)
      | false, hv =>
        Squash.mk (⟨false, by rw [wscopedBP]; simp [hcut, ← ht, ← hv]⟩, memo)
    | false, ht =>
      Squash.mk (⟨false, by rw [wscopedBP]; simp [hcut, ← ht]⟩, memo)
  | .proj _ _ sub .. =>
    enterWSP sub d memo (fun h => wscopedBXP memo sub d h) |>.lift fun (⟨rs, hs⟩, memo) =>
    Squash.mk (⟨rs, by rw [wscopedBP]; simp [hcut, ← hs]⟩, memo)

/-- The cached `Expr.wscopedB d` (one memoized DAG walk): the cutoff,
then the walk. -/
@[specialize md] def wscopedBC (d : Nat) (e : Expr md) : Bool :=
  match hcut : e.fvarB == 0 with
  | true => true
  | false => resBool (wscopedBXP none e d hcut)

/-- Core of `fvarLeavesC` (memoized set accumulation).

**The one walk of the tree whose memo is not the `withExclusive`
idiom, and why** (task #319, which put that idiom in front of every
other traversal memo — the substitution walks, `Expr.beqGoX`, and the
`Bool`-valued walks above).  This memo is a visited SET, and its
entries are `Unit`: what an entry means is *"this node's leaves are
already in `acc`"* — a statement about the ACCUMULATOR, which changes
at every step, and about the walk's own descent path, not about the
node.  It is the verification's `SeenInv`
(`IxCK/Kernel/Verify/Cached/GuardsC.lean`): every key of `seen` either
has all its leaves in `acc` already or is *gray* (being processed).
An entry carrying no value cannot prove itself, so this memo needs a
table invariant — which is exactly what the idiom removes.

The self-proving alternative is an entry carrying the node's own leaf
list, `{ r : List (Nat × Expr) // r = Expr.fvarLeaves e }`, appended
at the parent.  That closes as a proof — it is the `Bool` walks'
shape with a list in place of the decision — but it is the wrong
ALGORITHM: `Expr.fvarLeaves` concatenates at every compound node
(`IxCK/Kernel/ExprOps.lean`), so a node's own list is the leaf
list of its TREE unfolding, and materialising one per entry is
precisely the blow-up the `seen` set exists to avoid (an `app e e`
ladder gives the root a list of `2^k` elements on `k` nodes; the
affine frontier's 3.9 · 10⁸-node unfolding of a 3 106-node DAG is the
real instance).  Weakening the subtype to a membership
characterization — all the one consumer, `leafMem`, needs — closes
just as easily and does not shrink the lists: siblings still
concatenate, and deduplicating at each node reintroduces a per-node
set, i.e. the table the entry was meant to replace.  So the
accumulator is the algorithm here, and the accumulator is what cannot
be carried in a type.  DESIGN.md, task #319, records this as the one
permitted exception and the open question behind it. -/
@[specialize md] def fvarLeavesGoC (acc : List (Nat × Expr md))
    (seen : Std.HashMap (Expr md) Unit) (e : Expr md) :
    List (Nat × Expr md) × Std.HashMap (Expr md) Unit :=
  if e.fvarB == 0 then (acc, seen) else
  match seen[e]? with
  | some _ => (acc, seen)
  | none =>
    let seen := seen.insert e ()
    match e with
    | .bvar .. | .sort .. | .const .. | .lit .. => (acc, seen)
    | .fvar idx ty .. => fvarLeavesGoC ((idx, ty) :: acc) seen ty
    | .app f a .. =>
      let (acc, seen) := fvarLeavesGoC acc seen f
      fvarLeavesGoC acc seen a
    | .lam ty body _ .. | .forallE ty body _ .. =>
      let (acc, seen) := fvarLeavesGoC acc seen ty
      fvarLeavesGoC acc seen body
    | .letE ty val body _ =>
      let (acc, seen) := fvarLeavesGoC acc seen ty
      let (acc, seen) := fvarLeavesGoC acc seen val
      fvarLeavesGoC acc seen body
    | .proj _ _ sub .. => fvarLeavesGoC acc seen sub

/-- The reachable `fvar` leaves (hereditarily through annotations). -/
@[specialize md] def fvarLeavesC (e : Expr md) : List (Nat × Expr md) :=
  (fvarLeavesGoC [] {} e).1

/-- Is `(idx, ty)` in the base leaf list?  Compares the annotation
with `Expr.beq` (pointer-first). -/
@[specialize md] def leafMem : List (Nat × Expr md) → Nat → Expr md → Bool
  | [], _, _ => false
  | (i, t) :: rest, idx, ty =>
    (i == idx && t == ty) || leafMem rest idx ty

/-- The plain descent of the leaf-subset walk: the reference the walk
is verified against (`leavesSubP_spec`,
`IxCK/Kernel/Verify/Cached/GuardsC.lean`, is the equation to the
`Expr`-level leaf-subset boolean).  `leafMem` is the membership
test (task #86). -/
def leavesSubP (bl : List (Nat × Expr md)) (e : Expr md) : Bool :=
  if e.fvarB == 0 then true else
  match e with
  | .bvar .. | .sort .. | .const .. | .lit .. => true
  | .fvar idx ty .. => leafMem bl idx ty && leavesSubP bl ty
  | .app f a .. => leavesSubP bl f && leavesSubP bl a
  | .lam ty body _ .. | .forallE ty body _ .. => leavesSubP bl ty && leavesSubP bl body
  | .letE ty val body _ =>
    leavesSubP bl ty && leavesSubP bl val && leavesSubP bl body
  | .proj _ _ sub .. => leavesSubP bl sub

theorem leavesSubP_cut {bl : List (Nat × Expr md)} {e : Expr md} (h : (e.fvarB == 0) = true) :
    leavesSubP bl e = true := by
  rw [leavesSubP.eq_def]; simp [h]

/-- The child step of `leavesSubXP`: the cutoff, the compound test,
the exclusivity read. -/
@[inline] def enterLSub (bl : @& List (Nat × Expr md)) (e : @& (Expr md))
    (memo : MemoB0 (leavesSubP bl))
    (rec : (hcut : (e.fvarB == 0) = false) → Squash (ResB0 (leavesSubP bl) e)) :
    Squash (ResB0 (leavesSubP bl) e) :=
  match hcut : e.fvarB == 0 with
  | true => Squash.mk (⟨true, (leavesSubP_cut hcut).symm⟩, memo)
  | false =>
    if !isCompoundF e then rec hcut
    else withExcl e fun excl =>
      if excl then rec hcut else memo.shared e fun _ => rec hcut

/-- The leaf-subset walk (the node is past the cutoff: `leavesSubC`
and `enterLSub` test it). -/
@[specialize md] def leavesSubXP (bl : @& List (Nat × Expr md)) (memo : MemoB0 (leavesSubP bl))
    (e : @& (Expr md)) (hcut : (e.fvarB == 0) = false) : Squash (ResB0 (leavesSubP bl) e) :=
  match e with
  | .bvar .. => Squash.mk (⟨true, by rw [leavesSubP]; simp [hcut]⟩, memo)
  | .sort .. => Squash.mk (⟨true, by rw [leavesSubP]; simp [hcut]⟩, memo)
  | .const .. => Squash.mk (⟨true, by rw [leavesSubP]; simp [hcut]⟩, memo)
  | .lit .. => Squash.mk (⟨true, by rw [leavesSubP]; simp [hcut]⟩, memo)
  | .fvar idx ty .. =>
    if hlm : leafMem bl idx ty = true then
      enterLSub bl ty memo (fun h => leavesSubXP bl memo ty h)
        |>.lift fun (⟨rt, ht⟩, memo) =>
      Squash.mk (⟨rt, by rw [leavesSubP]; simp [hcut, hlm, ← ht]⟩, memo)
    else
      Squash.mk (⟨false, by rw [leavesSubP]; simp [hcut, hlm]⟩, memo)
  | .app f a .. =>
    enterLSub bl f memo (fun h => leavesSubXP bl memo f h) |>.lift fun (⟨rf, hf⟩, memo) =>
    match rf, hf with
    | true, hf =>
      enterLSub bl a memo (fun h => leavesSubXP bl memo a h) |>.lift fun (⟨ra, ha⟩, memo) =>
      Squash.mk (⟨ra, by rw [leavesSubP]; simp [hcut, ← hf, ← ha]⟩, memo)
    | false, hf =>
      Squash.mk (⟨false, by rw [leavesSubP]; simp [hcut, ← hf]⟩, memo)
  | .lam ty body _ .. =>
    enterLSub bl ty memo (fun h => leavesSubXP bl memo ty h) |>.lift fun (⟨rt, ht⟩, memo) =>
    match rt, ht with
    | true, ht =>
      enterLSub bl body memo (fun h => leavesSubXP bl memo body h)
        |>.lift fun (⟨rb, hb⟩, memo) =>
      Squash.mk (⟨rb, by rw [leavesSubP]; simp [hcut, ← ht, ← hb]⟩, memo)
    | false, ht =>
      Squash.mk (⟨false, by rw [leavesSubP]; simp [hcut, ← ht]⟩, memo)
  | .forallE ty body _ .. =>
    enterLSub bl ty memo (fun h => leavesSubXP bl memo ty h) |>.lift fun (⟨rt, ht⟩, memo) =>
    match rt, ht with
    | true, ht =>
      enterLSub bl body memo (fun h => leavesSubXP bl memo body h)
        |>.lift fun (⟨rb, hb⟩, memo) =>
      Squash.mk (⟨rb, by rw [leavesSubP]; simp [hcut, ← ht, ← hb]⟩, memo)
    | false, ht =>
      Squash.mk (⟨false, by rw [leavesSubP]; simp [hcut, ← ht]⟩, memo)
  | .letE ty val body lmeta =>
    enterLSub bl ty memo (fun h => leavesSubXP bl memo ty h) |>.lift fun (⟨rt, ht⟩, memo) =>
    match rt, ht with
    | true, ht =>
      enterLSub bl val memo (fun h => leavesSubXP bl memo val h)
        |>.lift fun (⟨rv, hv⟩, memo) =>
      match rv, hv with
      | true, hv =>
        enterLSub bl body memo (fun h => leavesSubXP bl memo body h)
          |>.lift fun (⟨rb, hb⟩, memo) =>
        Squash.mk (⟨rb, by rw [leavesSubP]; simp [hcut, ← ht, ← hv, ← hb]⟩, memo)
      | false, hv =>
        Squash.mk (⟨false, by rw [leavesSubP]; simp [hcut, ← ht, ← hv]⟩, memo)
    | false, ht =>
      Squash.mk (⟨false, by rw [leavesSubP]; simp [hcut, ← ht]⟩, memo)
  | .proj _ _ sub .. =>
    enterLSub bl sub memo (fun h => leavesSubXP bl memo sub h) |>.lift fun (⟨rs, hs⟩, memo) =>
    Squash.mk (⟨rs, by rw [leavesSubP]; simp [hcut, ← hs]⟩, memo)

/-- The cached leaf-subset test: the cutoff, then the walk. -/
@[specialize md] def leavesSubC (bl : List (Nat × Expr md)) (e : Expr md) : Bool :=
  match hcut : e.fvarB == 0 with
  | true => true
  | false => resBool (leavesSubXP bl none e hcut)

/-- The fabrication leaf guard: every `fvar` leaf of `fab` is one of
`base` (short-circuits on `fvar`-free fabrications, `O(1)` off the
cached range). -/
@[specialize md] def leafGuard (fab base : Expr md) : Bool :=
  !fab.hasFvar || leavesSubC (fvarLeavesC base) fab

/-! ## Telescope operations -/

/-- The `instantiate1C` chain of `Expr.instSpine`. -/
@[specialize md] def instSpineChainC : List (Expr md) → Nat → Expr md → Expr md
  | [], _, e => e
  | a :: as, t, e => instSpineChainC as (t - 1) (instantiate1C e a t)

/-- The cached `Expr.instSpine` (bulk when the spine spans the
telescope context, the chain otherwise). -/
@[specialize md] def instSpineC (args : List (Expr md)) (t : Nat) (e : Expr md) : Expr md :=
  if args.length = t + 1 then instantiateRev e args.toArray 0
  else instSpineChainC args t e

/-- Core of `piResidual` (bulk form, task #50).

Not structural: the `bvar` arm re-enters on the same argument list with
the accumulator flushed.  Measure `(as.length, acc.length)` — the
`forallE` arm consumes an argument, the `bvar` arm keeps the arguments
and empties a nonempty accumulator. -/
@[specialize md] def piResidualAcc : List (Expr md) → Expr md → List (Expr md) → Option (Expr md)
  | acc, e, [] => some (instantiateListC e acc 0)
  | acc, e, a :: as =>
    match e with
    | .forallE _ b _ .. => piResidualAcc (a :: acc) b as
    | .bvar .. =>
      match acc with
      | [] => none
      | _ :: _ => piResidualAcc [] (instantiateListC e acc 0) (a :: as)
    | _ => none
termination_by acc _ as => (as.length, acc.length)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; simp +arith +decide)
    | (apply Prod.Lex.left; simp +arith +decide)

@[inherit_doc piResidualAcc, specialize md] def piResidual (e : Expr md) (args : List (Expr md)) : Option (Expr md) :=
  piResidualAcc [] e args

/-! ## Level-parameter definedness (the parsed-index driver's guard) -/

/-- The plain descent of `allLevelParamsDefinedC`: the reference the
walk is verified against (`allLevelParamsDefinedP_spec`,
`IxCK/Kernel/Verify/Cached/GuardsC.lean`, is the equation to
`Expr.allLevelParamsDefined`).  The cutoff: a node without a level
parameter is `true` without traversal. -/
def allLevelParamsDefinedP (params : List LevelParam) (e : Expr md) : Bool :=
  if e.hasLP then
    match e with
    | .bvar .. | .lit .. => true
    | .sort u .. => Level.allParamsDefined params u
    | .const _ us .. => us.all (Level.allParamsDefined params)
    | .fvar _ ty .. => allLevelParamsDefinedP params ty
    | .app f a .. =>
      allLevelParamsDefinedP params f && allLevelParamsDefinedP params a
    | .lam ty body m .. | .forallE ty body m .. =>
      allLevelParamsDefinedP params ty && allLevelParamsDefinedP params body
        && m.pw.paramsDefined params
    | .letE ty val body _ =>
      allLevelParamsDefinedP params ty && allLevelParamsDefinedP params val
        && allLevelParamsDefinedP params body
    | .proj _ _ sub .. => allLevelParamsDefinedP params sub
  else true

theorem allLevelParamsDefinedP_cut {params : List LevelParam} {e : Expr md}
    (h : ¬ e.hasLP = true) : allLevelParamsDefinedP params e = true := by
  rw [allLevelParamsDefinedP.eq_def]; simp [h]

/-- Non-compound child of `allLevelParamsDefinedXP` handled inline without pair allocation. -/
@[inline] def leafLPD (params : @& List LevelParam) (e : @& (Expr md))
    (hcut : e.hasLP = true) (hc : (!isCompoundF e) = true) :
    { r : Bool // r = allLevelParamsDefinedP params e } :=
  match e with
  | .bvar .. => ⟨true, by rw [allLevelParamsDefinedP]; simp [hcut]⟩
  | .lit .. => ⟨true, by rw [allLevelParamsDefinedP]; simp [hcut]⟩
  | .sort u .. => ⟨Level.allParamsDefined params u, by rw [allLevelParamsDefinedP]; simp [hcut]⟩
  | .const _ us .. =>
    ⟨us.all (Level.allParamsDefined params), by rw [allLevelParamsDefinedP]; simp [hcut]⟩
  | .fvar .. | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. =>
    absurd hc (by simp [isCompoundF])

/-- The child step of `allLevelParamsDefinedXP`: the cutoff, the
compound test, the exclusivity read. -/
@[inline] def enterLPD (params : @& List LevelParam) (e : @& (Expr md))
    (memo : (MemoB0 (md := md)) (allLevelParamsDefinedP params))
    (rec : (hcut : e.hasLP = true) →
      Squash (ResB0 (allLevelParamsDefinedP params) e)) :
    Squash (ResB0 (allLevelParamsDefinedP params) e) :=
  if hcut : e.hasLP = true then
    (if hc : !isCompoundF e then Squash.mk (leafLPD params e hcut hc, memo)
     else withExcl e fun excl =>
       if excl then rec hcut else memo.shared e fun _ => rec hcut)
  else Squash.mk (⟨true, (allLevelParamsDefinedP_cut hcut).symm⟩, memo)

/-- The walk of `allLevelParamsDefinedC` (the node is past the
cutoff: the wrapper and `enterLPD` test it). -/
@[specialize md] def allLevelParamsDefinedXP (params : @& List LevelParam)
    (memo : (MemoB0 (md := md)) (allLevelParamsDefinedP params)) (e : @& (Expr md))
    (hcut : e.hasLP = true) :
    Squash (ResB0 (allLevelParamsDefinedP params) e) :=
  match e with
  | .fvar _ ty .. =>
    enterLPD params ty memo (allLevelParamsDefinedXP params memo ty)
      |>.lift fun (⟨rt, ht⟩, memo) =>
    Squash.mk (⟨rt, by rw [allLevelParamsDefinedP]; simp [hcut, ← ht]⟩, memo)
  | .app f a .. =>
    enterLPD params f memo (allLevelParamsDefinedXP params memo f)
      |>.lift fun (⟨rf, hf⟩, memo) =>
    match rf, hf with
    | true, hf =>
      enterLPD params a memo (allLevelParamsDefinedXP params memo a)
        |>.lift fun (⟨ra, ha⟩, memo) =>
      Squash.mk (⟨ra, by rw [allLevelParamsDefinedP]; simp [hcut, ← hf, ← ha]⟩, memo)
    | false, hf =>
      Squash.mk (⟨false, by rw [allLevelParamsDefinedP]; simp [hcut, ← hf]⟩, memo)
  | .lam ty body m .. =>
    enterLPD params ty memo (allLevelParamsDefinedXP params memo ty)
      |>.lift fun (⟨rt, ht⟩, memo) =>
    match rt, ht with
    | true, ht =>
      enterLPD params body memo (allLevelParamsDefinedXP params memo body)
        |>.lift fun (⟨rb, hb⟩, memo) =>
      Squash.mk (⟨rb && m.pw.paramsDefined params,
        by rw [allLevelParamsDefinedP]; simp [hcut, ← ht, ← hb]⟩, memo)
    | false, ht =>
      Squash.mk (⟨false, by rw [allLevelParamsDefinedP]; simp [hcut, ← ht]⟩, memo)
  | .forallE ty body m .. =>
    enterLPD params ty memo (allLevelParamsDefinedXP params memo ty)
      |>.lift fun (⟨rt, ht⟩, memo) =>
    match rt, ht with
    | true, ht =>
      enterLPD params body memo (allLevelParamsDefinedXP params memo body)
        |>.lift fun (⟨rb, hb⟩, memo) =>
      Squash.mk (⟨rb && m.pw.paramsDefined params,
        by rw [allLevelParamsDefinedP]; simp [hcut, ← ht, ← hb]⟩, memo)
    | false, ht =>
      Squash.mk (⟨false, by rw [allLevelParamsDefinedP]; simp [hcut, ← ht]⟩, memo)
  | .letE ty val body lmeta =>
    enterLPD params ty memo (allLevelParamsDefinedXP params memo ty)
      |>.lift fun (⟨rt, ht⟩, memo) =>
    match rt, ht with
    | true, ht =>
      enterLPD params val memo (allLevelParamsDefinedXP params memo val)
        |>.lift fun (⟨rv, hv⟩, memo) =>
      match rv, hv with
      | true, hv =>
        enterLPD params body memo (allLevelParamsDefinedXP params memo body)
          |>.lift fun (⟨rb, hb⟩, memo) =>
        Squash.mk (⟨rb, by rw [allLevelParamsDefinedP]; simp [hcut, ← ht, ← hv, ← hb]⟩, memo)
      | false, hv =>
        Squash.mk (⟨false, by rw [allLevelParamsDefinedP]; simp [hcut, ← ht, ← hv]⟩, memo)
    | false, ht =>
      Squash.mk (⟨false, by rw [allLevelParamsDefinedP]; simp [hcut, ← ht]⟩, memo)
  | .proj _ _ sub .. =>
    enterLPD params sub memo (allLevelParamsDefinedXP params memo sub)
      |>.lift fun (⟨rs, hs⟩, memo) =>
    Squash.mk (⟨rs, by rw [allLevelParamsDefinedP]; simp [hcut, ← hs]⟩, memo)
  | .bvar i => Squash.mk (leafLPD params (.bvar i) hcut rfl, memo)
  | .lit l => Squash.mk (leafLPD params (.lit l) hcut rfl, memo)
  | .sort u => Squash.mk (leafLPD params (.sort u) hcut rfl, memo)
  | .const n us => Squash.mk (leafLPD params (.const n us) hcut rfl, memo)

/-- The cached `Expr.allLevelParamsDefined params` (one memoized DAG
walk): the cutoff, then the walk. -/
@[specialize md] def allLevelParamsDefinedC (params : List LevelParam) (e : Expr md) : Bool :=
  if hcut : e.hasLP = true then resBool (allLevelParamsDefinedXP params none e hcut)
  else true

end Ix.Kernel.Expr
