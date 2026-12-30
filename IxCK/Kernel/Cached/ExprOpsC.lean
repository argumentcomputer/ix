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
def appSpineLen : @& Expr md → Nat → Nat
  | .app f _ .., n => appSpineLen f (n + 1)
  | _, n => n

private theorem appSpineLen_add (e : Expr md) : ∀ n : Nat,
    appSpineLen e n = appSpineLen e 0 + n := by
  induction e with
  | app f a ihf _ =>
    intro n
    rw [appSpineLen, ihf (n + 1), appSpineLen, ihf 1]
    omega
  | _ => intro n; simp [appSpineLen]

/-- Mode-specialized persistent dummy expressions (`m_rc = 0`, zero atomic RC
operations in `Array.replicate`). -/
def dummyExprAnon : Expr .anon := .bvar 0
def dummyExprMeta : Expr .meta := .bvar 0
def dummyExprSource : Expr .source := .bvar 0

@[inline] def dummyExpr : {md : Mode} → Expr md
  | .anon => dummyExprAnon
  | .meta => dummyExprMeta
  | .source => dummyExprSource

/-- Fill an array of length `appSpineLen e 0` with the spine arguments of `e`,
walking from the outermost argument backward (no intermediate list). -/
def getAppArgsArrGo : Expr md → Nat → Array (Expr md) → Array (Expr md)
  | .app f a .., i + 1, acc => getAppArgsArrGo f i (acc.set! i a)
  | _, _, acc => acc

/-- Proof-indexed spine-argument filler: zero bounds checks, zero `Inhabited`
overhead, borrowed spine traversal. -/
def getAppArgsArrFastGo : (e : @& Expr md) → (i : Nat) → (acc : Array (Expr md)) →
    i ≤ acc.size → Array (Expr md)
  | .app f a .., i + 1, acc, h =>
    getAppArgsArrFastGo f i (acc.set i a (by omega)) (by rw [Array.size_set]; omega)
  | _, _, acc, _ => acc

private theorem getAppArgsArrFastGo_eq_go : ∀ (e : Expr md) (i : Nat)
    (acc1 acc2 : Array (Expr md)) (h1 : i ≤ acc1.size),
    i = appSpineLen e 0 → acc1.size = acc2.size → acc1.toList.drop i = acc2.toList.drop i →
    getAppArgsArrFastGo e i acc1 h1 = getAppArgsArrGo e i acc2
  | .app f a, i + 1, acc1, acc2, h1, hi, hsz, hdrop => by
    have hfl : i = appSpineLen f 0 := by
      rw [appSpineLen, appSpineLen_add] at hi; omega
    have hsz' : (acc1.set i a (by omega)).size = (acc2.set! i a).size := by
      simp [hsz]
    have hdrop' : (acc1.set i a (by omega)).toList.drop i = (acc2.set! i a).toList.drop i := by
      have hi2 : i < acc2.size := by omega
      rw [Array.set!_eq_setIfInBounds, Array.toList_set, Array.toList_setIfInBounds]
      have hlen1 : i < (acc1.toList.set i a).length := by simp; omega
      have hlen2 : i < (acc2.toList.set i a).length := by simp [hi2]
      rw [List.drop_eq_getElem_cons hlen1, List.drop_eq_getElem_cons hlen2]
      simp only [List.getElem_set_self, List.drop_set_of_lt (Nat.lt_succ_self i), hdrop]
    exact getAppArgsArrFastGo_eq_go f i _ _ _ hfl hsz' hdrop'
  | .app f a, 0, _, _, _, hi, _, _ => by
    rw [appSpineLen, appSpineLen_add] at hi; omega
  | .bvar _, i, acc1, acc2, _, hi, _, hdrop
  | .fvar .., i, acc1, acc2, _, hi, _, hdrop
  | .sort _, i, acc1, acc2, _, hi, _, hdrop
  | .const .., i, acc1, acc2, _, hi, _, hdrop
  | .lit _, i, acc1, acc2, _, hi, _, hdrop
  | .lam .., i, acc1, acc2, _, hi, _, hdrop
  | .forallE .., i, acc1, acc2, _, hi, _, hdrop
  | .letE .., i, acc1, acc2, _, hi, _, hdrop
  | .proj .., i, acc1, acc2, _, hi, _, hdrop => by
    have h0 : i = 0 := by simpa [appSpineLen] using hi
    subst h0
    simp only [getAppArgsArrFastGo, getAppArgsArrGo]
    exact Array.toList_inj.mp (by simpa using hdrop)

/-- The arguments of an application spine as an `Array`, outermost last,
in one exact-sized allocation without building an intermediate `List`. -/
def getAppArgsArr (e : Expr md) : Array (Expr md) :=
  let n := appSpineLen e 0
  getAppArgsArrGo e n (Array.replicate n e)

/-- Fast runtime implementation of `getAppArgsArr`: inline 0/1/2-arg fast paths,
persistent `dummyExpr` (zero atomic RC ops in `Array.replicate`), and proof-indexed
`Array.set` (zero bounds checks). Swapped in for `getAppArgsArr` via `@[csimp]`. -/
@[inline, specialize md] def getAppArgsArrFast (e : @& Expr md) : Array (Expr md) :=
  match e with
  | .app f a .. =>
    match f with
    | .app f2 a2 .. =>
      match f2 with
      | .app .. =>
        let n := appSpineLen f2 2
        getAppArgsArrFastGo e n (Array.replicate n dummyExpr) (by simp)
      | _ => #[a2, a]
    | _ => #[a]
  | _ => #[]

private theorem getAppArgsArrFast_eq (e : Expr md) :
    getAppArgsArrFast e = getAppArgsArr e := by
  cases e with
  | app f a =>
    cases f with
    | app f2 a2 =>
      cases f2 with
      | app f3 a3 =>
        have hn : appSpineLen (.app f3 a3) 2 = appSpineLen (.app (.app (.app f3 a3) a2) a) 0 := by
          simp only [appSpineLen]
        simp only [getAppArgsArrFast, getAppArgsArr, hn]
        exact getAppArgsArrFastGo_eq_go _ _ _ _ _ rfl (by simp) (by simp)
      | _ =>
        apply Array.toList_inj.mp
        simp [getAppArgsArrFast, getAppArgsArr, appSpineLen, getAppArgsArrGo,
          Array.toList_setIfInBounds]
    | _ =>
      simp [getAppArgsArrFast, getAppArgsArr, appSpineLen, getAppArgsArrGo]
  | _ =>
    simp [getAppArgsArrFast, getAppArgsArr, appSpineLen, getAppArgsArrGo]

@[csimp] theorem getAppArgsArr_eq_fast : @getAppArgsArr = @getAppArgsArrFast := by
  funext md e
  exact (getAppArgsArrFast_eq e).symm

/-- Single-pass spine-head and argument-array filler (proof-indexed `Array.set`). -/
def getAppFnArgsArrGo : (e : @& Expr md) → (i : Nat) → (acc : Array (Expr md)) →
    i ≤ acc.size → Expr md × Array (Expr md)
  | .app f a .., i + 1, acc, h =>
    getAppFnArgsArrGo f i (acc.set i a (by omega)) (by rw [Array.size_set]; omega)
  | e, _, acc, _ => (e, acc)

private theorem getAppFnArgsArrGo_eq : ∀ (e : Expr md) (i : Nat)
    (acc : Array (Expr md)) (h : i ≤ acc.size),
    i = appSpineLen e 0 →
    getAppFnArgsArrGo e i acc h = (e.getAppFn, getAppArgsArrFastGo e i acc h)
  | .app f a, i + 1, acc, h, hi => by
    have hfl : i = appSpineLen f 0 := by
      rw [appSpineLen, appSpineLen_add] at hi; omega
    exact getAppFnArgsArrGo_eq f i (acc.set i a (by omega)) _ hfl
  | .app f a, 0, _, _, hi => by
    rw [appSpineLen, appSpineLen_add] at hi; omega
  | .bvar _, _, _, _, _ | .fvar .., _, _, _, _ | .sort _, _, _, _, _
  | .const .., _, _, _, _ | .lit _, _, _, _, _ | .lam .., _, _, _, _
  | .forallE .., _, _, _, _ | .letE .., _, _, _, _ | .proj .., _, _, _, _ => rfl

/-- Extract the application head and argument array together without walking the
spine twice: 0/1/2-arg inline fast paths, persistent `dummyExpr`, proof-indexed `set`. -/
@[inline, specialize md] def getAppFnArgsArr (e : @& Expr md) : Expr md × Array (Expr md) :=
  match e with
  | .app f a .. =>
    match f with
    | .app f2 a2 .. =>
      match f2 with
      | .app .. =>
        let n := appSpineLen f2 2
        getAppFnArgsArrGo e n (Array.replicate n dummyExpr) (by simp)
      | _ => (f2, #[a2, a])
    | _ => (f, #[a])
  | _ => (e, #[])

theorem getAppFnArgsArr_eq (e : Expr md) :
    getAppFnArgsArr e = (e.getAppFn, e.getAppArgsArr) := by
  rw [← getAppArgsArrFast_eq]
  cases e with
  | app f a =>
    cases f with
    | app f2 a2 =>
      cases f2 with
      | app f3 a3 =>
        have hn : appSpineLen (.app f3 a3) 2 = appSpineLen (.app (.app (.app f3 a3) a2) a) 0 := by
          simp only [appSpineLen]
        simp only [getAppFnArgsArr, getAppArgsArrFast]
        exact getAppFnArgsArrGo_eq _ _ _ _ hn
      | _ => rfl
    | _ => rfl
  | _ => rfl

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

/-- Full-avalanche 64-bit hash of `(addr, c)` with uniform entropy in the low
bits for power-of-2 bitmask open addressing (`hkey.toUSize &&& mask`). -/
@[inline] def pkeyHash (addr : USize) (c : Nat) : UInt64 :=
  let x := (addr.toUInt64 >>> 3) ^^^ (UInt64.ofNat c * 0x9e3779b97f4a7c15)
  let x := x * 0xbf58476d1ce4e5b9
  x ^^^ (x >>> 32) ^^^ (x >>> 16)

theorem usize_land_le (a b : USize) : (a &&& b).toNat ≤ b.toNat := by
  rw [USize.toNat_and]
  exact Nat.and_le_right

theorem usize_size_ge : 2 ^ 32 ≤ USize.size := by
  rcases System.Platform.numBits_eq with h | h <;> simp [USize.size, h]

theorem usize_toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 32) : (USize.ofNat n).toNat = n := by
  have hs : n < USize.size := Nat.lt_of_lt_of_le h usize_size_ge
  exact USize.toNat_ofNat_of_lt hs

theorem usize_sub_one_lt {x : USize} (h : x ≠ 0) : (x - 1).toNat < x.toNat := by
  have hx : 0 < x.toNat := match Nat.eq_zero_or_pos x.toNat with
    | .inl h0 => absurd (USize.toNat_inj.mp (by simpa using h0)) h
    | .inr hp => hp
  have hlt := USize.toNat_lt_size x
  have h1 : (1 : USize).toNat = 1 := USize.toNat_one
  rw [USize.toNat_sub, h1]
  have hmod : (USize.size - 1 + x.toNat) % USize.size = x.toNat - 1 := by
    rw [show USize.size - 1 + x.toNat = (x.toNat - 1) + USize.size by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  omega

/-- One slot of the flat open-addressed substitution memo table:
either `.empty` (scalar tag, 0 allocations) or `.occ` holding the 64-bit hash key,
the input node, its rebuilt value, the cursor, and the self-proving equality.
Replaces `Option` + `PEnt` + `AssocList.cons` (3 heap objects → 1, 0 pointer chasing). -/
inductive FlatSlot (s : Expr md → Nat → Expr md) where
  | empty
  | occ (key : UInt64) (node val : Expr md) (depth : Nat) (eq : val = s node depth)

instance : Inhabited (FlatSlot s) := ⟨.empty⟩

/-- Flat open-addressed linear-probing memo table for substitution walks.
Starts at capacity 64, doubles at 50% load (`count ≥ mask >>> 1`), uses
proof-indexed `uget`/`uset` (zero bounds checks), and has no table invariant
beyond `hmask : mask.toNat + 1 = slots.size`. -/
structure FlatTab (s : Expr md → Nat → Expr md) where
  slots : Array (FlatSlot s)
  count : USize
  mask : USize
  hmask : mask.toNat + 1 = slots.size

/-- Initial flat table of capacity 16 containing one entry (zero probing). -/
@[inline] def FlatTab.singleton {s : Expr md → Nat → Expr md}
    (hkey : UInt64) (node val : Expr md) (c : Nat) (eq : val = s node c) : FlatTab s :=
  let slots : Array (FlatSlot s) := Array.replicate 16 .empty
  let idx : USize := hkey.toUSize &&& 15
  have h15 : (15 : USize).toNat = 15 := usize_toNat_ofNat_lt (by decide)
  have hlt : idx.toNat < slots.size := by
    have hle : idx.toNat ≤ (15 : USize).toNat := usize_land_le hkey.toUSize 15
    simp only [slots, Array.size_replicate, h15] at hle ⊢
    omega
  { slots := slots.uset idx (.occ hkey node val c eq) hlt
    count := 1
    mask := 15
    hmask := by simp [slots, Array.uset, h15] }

/-- Linear-probing slot lookup: returns the matching slot index `≤ mask`,
or `mask + 1` on miss. Zero allocations, unboxed `USize` loop. -/
def FlatTab.probeIdx {s : Expr md → Nat → Expr md}
    (slots : @& Array (FlatSlot s)) (mask : USize) (hmask : mask.toNat + 1 = slots.size)
    (hkey : UInt64) (c : Nat) (fuel : USize) (idx : USize) : USize :=
  if hf : fuel == 0 then mask + 1
  else
    let idx' := idx &&& mask
    have hlt : idx'.toNat < slots.size := by
      have : idx'.toNat ≤ mask.toNat := usize_land_le idx mask; omega
    match slots[idx']'hlt with
    | .empty => mask + 1
    | .occ k' _ _ depth _ =>
      if k' == hkey && depth == c then idx'
      else probeIdx slots mask hmask hkey c (fuel - 1) (idx' + 1)
termination_by fuel.toNat
decreasing_by
  exact usize_sub_one_lt (by intro h0; subst h0; simp at hf)

/-- Linear-probing in-place insertion into `slots`, preserving `slots.size`. -/
def FlatTab.putGo {s : Expr md → Nat → Expr md}
    (slots : Array (FlatSlot s)) (mask : USize) (hmask : mask.toNat + 1 = slots.size)
    (hkey : UInt64) (c : Nat) (slot : FlatSlot s) (fuel : USize) (idx : USize) :
    { a : Array (FlatSlot s) // a.size = slots.size } :=
  if hf : fuel == 0 then ⟨slots, rfl⟩
  else
    let idx' := idx &&& mask
    have hlt : idx'.toNat < slots.size := by
      have : idx'.toNat ≤ mask.toNat := usize_land_le idx mask; omega
    match slots[idx']'hlt with
    | .empty => ⟨slots.uset idx' slot hlt, by simp [Array.uset]⟩
    | .occ k' _ _ depth _ =>
      if k' == hkey && depth == c then
        ⟨slots.uset idx' slot hlt, by simp [Array.uset]⟩
      else
        putGo slots mask hmask hkey c slot (fuel - 1) (idx' + 1)
termination_by fuel.toNat
decreasing_by
  exact usize_sub_one_lt (by intro h0; subst h0; simp at hf)

/-- Rehash all occupied slots from `old` into `dst` (double capacity, zero `hash64`). -/
def FlatTab.rehashGo {s : Expr md → Nat → Expr md}
    (old : @& Array (FlatSlot s)) (i : Nat)
    (dst : Array (FlatSlot s)) (newMask : USize) (hmask : newMask.toNat + 1 = dst.size) :
    { a : Array (FlatSlot s) // a.size = dst.size } :=
  if h : i < old.size then
    match old[i]'h with
    | .empty => rehashGo old (i + 1) dst newMask hmask
    | slot@(.occ hkey _ _ depth _) =>
      let ⟨dst', hsz⟩ := putGo dst newMask hmask hkey depth slot (newMask + 1) hkey.toUSize
      let ⟨res, hsz2⟩ := rehashGo old (i + 1) dst' newMask (hsz ▸ hmask)
      ⟨res, hsz2.trans hsz⟩
  else ⟨dst, rfl⟩
termination_by old.size - i

/-- Insert into a flat table, doubling capacity at 50% load (`count ≥ mask >>> 1`). -/
def FlatTab.insert {s : Expr md → Nat → Expr md} (t : FlatTab s)
    (hkey : UInt64) (node val : Expr md) (c : Nat) (eq : val = s node c) : FlatTab s :=
  let ⟨slots, count, mask, hmask⟩ := t
  let slot := FlatSlot.occ hkey node val c eq
  if count ≥ (mask >>> 1) then
    if hcap : mask < 268435456 then
      let newCap := slots.size * 2
      have hmlt : mask.toNat < 268435456 := by
        have h1 := USize.lt_iff_toNat_lt.mp hcap
        have h2 : (268435456 : USize).toNat = 268435456 := usize_toNat_ofNat_lt (by decide)
        omega
      let newMask : USize := USize.ofNat (newCap - 1)
      have hnm : newMask.toNat + 1 = (Array.replicate newCap (.empty : FlatSlot s)).size := by
        have hlt2 : newCap - 1 < 2 ^ 32 := by omega
        rw [usize_toNat_ofNat_lt hlt2, Array.size_replicate]
        omega
      let ⟨dst, hdst⟩ := rehashGo slots 0 (Array.replicate newCap .empty) newMask hnm
      let ⟨dst2, hdst2⟩ := putGo dst newMask (hdst ▸ hnm) hkey c slot (newMask + 1) hkey.toUSize
      { slots := dst2, count := count + 1, mask := newMask, hmask := by rw [hdst2, hdst, hnm] }
    else
      let ⟨slots', hsz⟩ := putGo slots mask hmask hkey c slot (mask + 1) hkey.toUSize
      { slots := slots', count := count + 1, mask := mask, hmask := by rw [hsz, hmask] }
  else
    let ⟨slots', hsz⟩ := putGo slots mask hmask hkey c slot (mask + 1) hkey.toUSize
    { slots := slots', count := count + 1, mask := mask, hmask := by rw [hsz, hmask] }

/-- The flat open-addressed substitution memo table. -/
abbrev HTab (s : Expr md → Nat → Expr md) := FlatTab s

/-- The pointer-keyed memo: absent until the first shared compound
node. -/
abbrev MemoXP (s : Expr md → Nat → Expr md) := Option (HTab s)

/-- A pointer-keyed walk's result: the term, fixed by its proof,
beside the memo. -/
abbrev ResXP (s : Expr md → Nat → Expr md) (e : Expr md) (c : Nat) :=
  { r : (Expr md) // r = s e c } × MemoXP s

/-- Record an entry under its 64-bit hash key in the flat table (or create a
fresh 64-slot table on first shared node). -/
@[inline] def MemoXP.insertFlat {s : Expr md → Nat → Expr md} (memo : MemoXP s)
    (hkey : UInt64) (node val : Expr md) (c : Nat) (eq : val = s node c) : MemoXP s :=
  match memo with
  | none => some (FlatTab.singleton hkey node val c eq)
  | some m => some (m.insert hkey node val c eq)

/-- Compatibility wrapper for `MemoXP.insert`. -/
@[inline] def MemoXP.insert {s : Expr md → Nat → Expr md} (memo : MemoXP s) (key : Nat)
    (p : PEnt s) : MemoXP s :=
  memo.insertFlat (hash64 (UInt64.ofNat key)) p.node p.val p.depth p.eq

/-- The shared-node step over the flat open-addressed pointer-keyed memo:
the address read, the unboxed probe, the validated hit (reusing `memo` with
zero allocation) — else the descent and the record under the key read BEFORE
the descent (the result is a `Squash`, so the address is unobservable: `withAddr`). -/
@[inline] def MemoXP.shared {s : Expr md → Nat → Expr md} (memo : MemoXP s) (e : @& Expr md) (c : Nat)
    (rec : Unit → Squash (ResXP s e c)) : Squash (ResXP s e c) :=
  withAddr e fun addr =>
  let hkey := pkeyHash addr c
  match memo with
  | none => Squash.lift (rec ()) fun (⟨r, hr⟩, memo) =>
      Squash.mk (⟨r, hr⟩, memo.insertFlat hkey e r c hr)
  | some m =>
    let idx := FlatTab.probeIdx m.slots m.mask m.hmask hkey c (m.mask + 1) hkey.toUSize
    if hlt : idx ≤ m.mask then
      have hlt' : idx.toNat < m.slots.size := by
        have := USize.le_iff_toNat_le.mp hlt
        have := m.hmask
        omega
      match m.slots[idx]'hlt' with
      | .occ _ node val depth eq =>
        if hd : depth = c then
          match Expr.ptrDec node e with
          | isTrue hn => Squash.mk (⟨val, by rw [eq, hn, hd]⟩, memo)
          | isFalse _ =>
            Squash.lift (rec ()) fun (⟨r, hr⟩, memo) =>
              Squash.mk (⟨r, hr⟩, memo.insertFlat hkey e r c hr)
        else
          Squash.lift (rec ()) fun (⟨r, hr⟩, memo) =>
            Squash.mk (⟨r, hr⟩, memo.insertFlat hkey e r c hr)
      | .empty =>
        Squash.lift (rec ()) fun (⟨r, hr⟩, memo) =>
          Squash.mk (⟨r, hr⟩, memo.insertFlat hkey e r c hr)
    else
      Squash.lift (rec ()) fun (⟨r, hr⟩, memo) =>
        Squash.mk (⟨r, hr⟩, memo.insertFlat hkey e r c hr)

/-- The cursor-free instance (`instLevelParams`): the cursored memo at
cursor `0`. -/
abbrev MemoXP0 (s : Expr md → Expr md) := MemoXP (fun e _ => s e)

abbrev ResXP0 (s : Expr md → Expr md) (e : Expr md) := { r : (Expr md) // r = s e } × MemoXP0 s

@[inline] def MemoXP0.shared {s : Expr md → Expr md} (memo : MemoXP0 s) (e : @& Expr md)
    (rec : Unit → Squash (ResXP0 s e)) : Squash (ResXP0 s e) :=
  MemoXP.shared (s := fun e _ => s e) memo e 0 rec

/-! ### Bounded live-node size checkers (zero allocation, `@&` borrowed)

For small terms (`< 24` live compound nodes — the vast majority of kernel calls,
especially on persistent `FEnv` expressions where `withExcl` always answers `false`),
these O(24) unboxed register scans route directly to a bare-`Expr` / bare-`Bool`
`*Direct` traversal with zero `Memo`, zero `Prod`, zero `FlatTab`, and zero `withExcl`
overhead. Truly large terms or potential DAGs exhaust the budget in O(24) steps and
fall through to the exact memoized flat-table walks. -/

/-- Default compound-node budget for the zero-memo `*Direct` fast path. -/
def smallWalkBudget : UInt32 := 24

/-- Unboxed bounded live-node scan for bvar substitutions above cursor `d` (`d < 32700`).
Returns `> 0` iff fewer than `rem` live compound nodes are visited, `0` on exhaustion. -/
@[specialize md] def hasSmallLiveBVarU (e : @& Expr md) (d : UInt64) (rem : UInt32) : UInt32 :=
  if rem == 0 then 0
  else if bvarOfData e.data ≤ d then rem
  else match e with
    | .app f a .. =>
      let rem := hasSmallLiveBVarU f d (rem - 1)
      if rem == 0 then 0 else hasSmallLiveBVarU a d rem
    | .lam ty body _ .. | .forallE ty body _ .. =>
      let rem := hasSmallLiveBVarU ty d (rem - 1)
      if rem == 0 then 0 else hasSmallLiveBVarU body (d + 1) rem
    | .letE ty val body _ =>
      let rem := hasSmallLiveBVarU ty d (rem - 1)
      if rem == 0 then 0 else
      let rem := hasSmallLiveBVarU val d rem
      if rem == 0 then 0 else hasSmallLiveBVarU body (d + 1) rem
    | .proj _ _ sub .. => hasSmallLiveBVarU sub d (rem - 1)
    | _ => rem

/-- Bounded live-node checker for bvar substitutions (`> 0` iff `< rem` live compound nodes). -/
@[inline, specialize md] def hasSmallLiveBVar (e : @& Expr md) (d : Nat) (rem : Nat) : Nat :=
  if d < 32700 && rem < 4294967295 then
    (hasSmallLiveBVarU e (UInt64.ofNat d) (UInt32.ofNat rem)).toNat
  else 0

/-- Unboxed bounded live-node scan for fvar abstractions above level `d` (`d < 32767`). -/
@[specialize md] def hasSmallLiveFVarU (e : @& Expr md) (d : UInt64) (rem : UInt32) : UInt32 :=
  if rem == 0 then 0
  else if fvarOfData e.data ≤ d then rem
  else match e with
    | .app f a .. =>
      let rem := hasSmallLiveFVarU f d (rem - 1)
      if rem == 0 then 0 else hasSmallLiveFVarU a d rem
    | .lam ty body _ .. | .forallE ty body _ .. =>
      let rem := hasSmallLiveFVarU ty d (rem - 1)
      if rem == 0 then 0 else hasSmallLiveFVarU body d rem
    | .letE ty val body _ =>
      let rem := hasSmallLiveFVarU ty d (rem - 1)
      if rem == 0 then 0 else
      let rem := hasSmallLiveFVarU val d rem
      if rem == 0 then 0 else hasSmallLiveFVarU body d rem
    | .proj _ _ sub .. => hasSmallLiveFVarU sub d (rem - 1)
    | _ => rem

/-- Bounded live-node checker for fvar abstractions (`> 0` iff `< rem` live compound nodes). -/
@[inline, specialize md] def hasSmallLiveFVar (e : @& Expr md) (d : Nat) (rem : Nat) : Nat :=
  if d < 32767 && rem < 4294967295 then
    (hasSmallLiveFVarU e (UInt64.ofNat d) (UInt32.ofNat rem)).toNat
  else 0

/-- Unboxed bounded live-node scan for deep fvar walks (`wscopedB`, `leavesSub`:
cutoff `fvarB == 0`, descends into `.fvar` type annotations). -/
@[specialize md] def hasSmallLiveFVar0U (e : @& Expr md) (rem : UInt32) : UInt32 :=
  if rem == 0 then 0
  else if fvarOfData e.data == 0 then rem
  else match e with
    | .fvar _ ty .. => hasSmallLiveFVar0U ty (rem - 1)
    | .app f a .. =>
      let rem := hasSmallLiveFVar0U f (rem - 1)
      if rem == 0 then 0 else hasSmallLiveFVar0U a rem
    | .lam ty body _ .. | .forallE ty body _ .. =>
      let rem := hasSmallLiveFVar0U ty (rem - 1)
      if rem == 0 then 0 else hasSmallLiveFVar0U body rem
    | .letE ty val body _ =>
      let rem := hasSmallLiveFVar0U ty (rem - 1)
      if rem == 0 then 0 else
      let rem := hasSmallLiveFVar0U val rem
      if rem == 0 then 0 else hasSmallLiveFVar0U body rem
    | .proj _ _ sub .. => hasSmallLiveFVar0U sub (rem - 1)
    | _ => rem

/-- Unboxed bounded live-node scan for level-parameter walks (`instLevelParams`,
`allLevelParamsDefinedC`: cutoff `!e.hasLP`, descends into `.fvar` annotations). -/
@[specialize md] def hasSmallLiveLPU (e : @& Expr md) (rem : UInt32) : UInt32 :=
  if rem == 0 then 0
  else if !e.hasLP then rem
  else match e with
    | .const .. => rem - 1
    | .fvar _ ty .. => hasSmallLiveLPU ty (rem - 1)
    | .app f a .. =>
      let rem := hasSmallLiveLPU f (rem - 1)
      if rem == 0 then 0 else hasSmallLiveLPU a rem
    | .lam ty body _ .. | .forallE ty body _ .. =>
      let rem := hasSmallLiveLPU ty (rem - 1)
      if rem == 0 then 0 else hasSmallLiveLPU body rem
    | .letE ty val body _ =>
      let rem := hasSmallLiveLPU ty (rem - 1)
      if rem == 0 then 0 else
      let rem := hasSmallLiveLPU val rem
      if rem == 0 then 0 else hasSmallLiveLPU body rem
    | .proj _ _ sub .. => hasSmallLiveLPU sub (rem - 1)
    | _ => rem

/-- Bounded live-node checker for level-parameter walks (`> 0` iff `< rem` live nodes). -/
@[inline, specialize md] def hasSmallLiveLP (e : @& Expr md) (rem : Nat) : Nat :=
  if rem < 4294967295 then
    (hasSmallLiveLPU e (UInt32.ofNat rem)).toNat
  else 0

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

/-- Zero-memo, zero-`Prod` bare-`Expr` descent for small terms in `instantiate1LiftC`. -/
@[specialize md] def instantiate1LiftDirect (v : @& Expr md) (e : @& Expr md) (d : Nat) : Expr md :=
  if e.bvarB ≤ d then e else
  match e with
  | .bvar i .. =>
    if i = d then Expr.liftLooseBVars d 0 v else if i > d then Expr.mkBvar (i - 1) else e
  | .fvar .. | .sort .. | .const .. | .lit .. => e
  | .app f a .. => mkApp (instantiate1LiftDirect v f d) (instantiate1LiftDirect v a d)
  | .lam ty body m .. =>
    mkLam (instantiate1LiftDirect v ty d) (instantiate1LiftDirect v body (d + 1)) m
  | .forallE ty body m .. =>
    mkForallE (instantiate1LiftDirect v ty d) (instantiate1LiftDirect v body (d + 1)) m
  | .letE ty val body lmeta =>
    mkLetE (instantiate1LiftDirect v ty d) (instantiate1LiftDirect v val d)
      (instantiate1LiftDirect v body (d + 1)) lmeta
  | .proj sn i sub .. => mkProj sn i (instantiate1LiftDirect v sub d)

theorem instantiate1LiftDirect_eq (v : Expr md) : ∀ (e : Expr md) (d : Nat),
    instantiate1LiftDirect v e d = instantiate1LiftP v e d := by
  intro e
  induction e with
  | app f a ihf iha =>
    intro d; rw [instantiate1LiftDirect, instantiate1LiftP]; split
    · rfl
    · simp only [ihf, iha]
  | lam ty b m iht ihb =>
    intro d; rw [instantiate1LiftDirect, instantiate1LiftP]; split
    · rfl
    · simp only [iht, ihb]
  | forallE ty b m iht ihb =>
    intro d; rw [instantiate1LiftDirect, instantiate1LiftP]; split
    · rfl
    · simp only [iht, ihb]
  | letE ty val b l iht ihv ihb =>
    intro d; rw [instantiate1LiftDirect, instantiate1LiftP]; split
    · rfl
    · simp only [iht, ihv, ihb]
  | proj s i sub ih =>
    intro d; rw [instantiate1LiftDirect, instantiate1LiftP]; split
    · rfl
    · simp only [ih]
  | _ =>
    intro d; rw [instantiate1LiftDirect, instantiate1LiftP]

@[inline, specialize md] def instantiate1LiftDispatch (v : @& Expr md) (e : @& Expr md) (d : Nat)
    (hcut : ¬ e.bvarB ≤ d) : Expr md :=
  match e, hcut with
  | .bvar i .., _ =>
    if i = d then Expr.liftLooseBVars d 0 v else Expr.mkBvar (i - 1)
  | e, hcut =>
    if d < 32700 && hasSmallLiveBVarU e (UInt64.ofNat d) smallWalkBudget != 0 then
      instantiate1LiftDirect v e d
    else
      resTerm (instantiate1LiftXP v none e d hcut)

theorem instantiate1LiftDispatch_eq (v e : Expr md) (d : Nat) (hcut : ¬ e.bvarB ≤ d) :
    instantiate1LiftDispatch v e d hcut = instantiate1LiftP v e d := by
  cases e with
  | bvar i =>
    have hge : d ≤ i := by rw [bvarB_eq, bvarBound] at hcut; omega
    simp only [instantiate1LiftDispatch, instantiate1LiftP, hcut, ↓reduceIte]
    by_cases hid : i = d
    · simp [hid]
    · have hgt : i > d := by omega
      simp [hid, hgt]
  | _ =>
    dsimp only [instantiate1LiftDispatch]
    split
    · exact instantiate1LiftDirect_eq v _ d
    · exact resTerm_eq _

/-- The cached `Expr.instantiate1Lift`: cutoff, inline `.bvar`/small-tree fast path,
else flat-memoized DAG walk. -/
@[inline, specialize md] def instantiate1LiftC (e : @& (Expr md)) (v : @& Expr md) (d : Nat := 0) : Expr md :=
  if hcut : e.bvarB ≤ d then e else
  resTerm (M := Unit) (Squash.mk (⟨instantiate1LiftDispatch v e d hcut,
    instantiate1LiftDispatch_eq v e d hcut⟩, ()))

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

/-- Zero-memo, zero-`Prod` bare-`Expr` descent for small terms in `instantiate1C`. -/
@[specialize md] def instantiate1Direct (v : @& Expr md) (e : @& Expr md) (d : Nat) : Expr md :=
  if e.bvarB ≤ d then e else
  match e with
  | .bvar i .. => if i = d then v else if i > d then Expr.mkBvar (i - 1) else e
  | .fvar .. | .sort .. | .const .. | .lit .. => e
  | .app f a .. => mkApp (instantiate1Direct v f d) (instantiate1Direct v a d)
  | .lam ty body m .. => mkLam (instantiate1Direct v ty d) (instantiate1Direct v body (d + 1)) m
  | .forallE ty body m .. =>
    mkForallE (instantiate1Direct v ty d) (instantiate1Direct v body (d + 1)) m
  | .letE ty val body lmeta =>
    mkLetE (instantiate1Direct v ty d) (instantiate1Direct v val d)
      (instantiate1Direct v body (d + 1)) lmeta
  | .proj sn i sub .. => mkProj sn i (instantiate1Direct v sub d)

theorem instantiate1Direct_eq (v : Expr md) : ∀ (e : Expr md) (d : Nat),
    instantiate1Direct v e d = instantiate1P v e d := by
  intro e
  induction e with
  | app f a ihf iha =>
    intro d; rw [instantiate1Direct, instantiate1P]; split
    · rfl
    · simp only [ihf, iha]
  | lam ty b m iht ihb =>
    intro d; rw [instantiate1Direct, instantiate1P]; split
    · rfl
    · simp only [iht, ihb]
  | forallE ty b m iht ihb =>
    intro d; rw [instantiate1Direct, instantiate1P]; split
    · rfl
    · simp only [iht, ihb]
  | letE ty val b l iht ihv ihb =>
    intro d; rw [instantiate1Direct, instantiate1P]; split
    · rfl
    · simp only [iht, ihv, ihb]
  | proj s i sub ih =>
    intro d; rw [instantiate1Direct, instantiate1P]; split
    · rfl
    · simp only [ih]
  | _ =>
    intro d; rw [instantiate1Direct, instantiate1P]

@[inline, specialize md] def instantiate1Dispatch (v : @& Expr md) (e : @& Expr md) (d : Nat)
    (hcut : ¬ e.bvarB ≤ d) : Expr md :=
  match e, hcut with
  | .bvar i .., _ => if i = d then v else Expr.mkBvar (i - 1)
  | e, hcut =>
    if d < 32700 && hasSmallLiveBVarU e (UInt64.ofNat d) smallWalkBudget != 0 then
      instantiate1Direct v e d
    else
      resTerm (instantiate1XP v none e d hcut)

theorem instantiate1Dispatch_eq (v e : Expr md) (d : Nat) (hcut : ¬ e.bvarB ≤ d) :
    instantiate1Dispatch v e d hcut = instantiate1P v e d := by
  cases e with
  | bvar i =>
    have hge : d ≤ i := by rw [bvarB_eq, bvarBound] at hcut; omega
    simp only [instantiate1Dispatch, instantiate1P, hcut, ↓reduceIte]
    by_cases hid : i = d
    · simp [hid]
    · have hgt : i > d := by omega
      simp [hid, hgt]
  | _ =>
    dsimp only [instantiate1Dispatch]
    split
    · exact instantiate1Direct_eq v _ d
    · exact resTerm_eq _

/-- The cached `Expr.instantiate1`: cutoff, inline `.bvar`/small-tree fast path,
else flat-memoized DAG walk. -/
@[inline, specialize md] def instantiate1C (e : @& (Expr md)) (v : @& Expr md) (d : Nat := 0) : Expr md :=
  if hcut : e.bvarB ≤ d then e else
  resTerm (M := Unit) (Squash.mk (⟨instantiate1Dispatch v e d hcut,
    instantiate1Dispatch_eq v e d hcut⟩, ()))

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

mutual

/-- DAG-safe re-entry for `instantiateListDirect` at shorter live prefix `j < k`. -/
@[specialize md] def reentListDirect (vs : @& Array (Expr md)) (k d : Nat)
    (j : Nat) (_hj : j < k) (w : @& Expr md) (h0 : ¬ j = 0) (hw : ¬ w.bvarB ≤ d) : Expr md :=
  if d < 32700 && hasSmallLiveBVarU w (UInt64.ofNat d) smallWalkBudget != 0 then
    instantiateListDirect vs j w d h0
  else
    resTerm (instantiateListXP vs j none w d h0 hw)
termination_by (j, sizeOf w + 1)
decreasing_by
  all_goals (apply Prod.Lex.right; omega)

/-- Zero-memo, zero-`Prod` bare-`Expr` descent for small terms in `instantiateListC`. -/
@[specialize md] def instantiateListDirect (vs : @& Array (Expr md)) (k : Nat)
    (e : @& Expr md) (d : Nat) (hk : ¬ k = 0) : Expr md :=
  if e.bvarB ≤ d then e else
  match e with
  | .bvar i .. =>
    if i < d then e
    else if hlt : i - d < k then
      if h : i - d < vs.size then
        let w := vs[i - d]
        if h0 : i - d = 0 || w.bvarB ≤ d then w
        else
          have h0' : ¬ i - d = 0 ∧ ¬ w.bvarB ≤ d := by
            simpa only [Bool.or_eq_true, decide_eq_true_eq, not_or] using h0
          reentListDirect vs k d (i - d) hlt w h0'.1 h0'.2
      else e
    else Expr.mkBvar (i - k)
  | .fvar .. | .sort .. | .const .. | .lit .. => e
  | .app f a .. => mkApp (instantiateListDirect vs k f d hk) (instantiateListDirect vs k a d hk)
  | .lam ty body m .. =>
    mkLam (instantiateListDirect vs k ty d hk) (instantiateListDirect vs k body (d + 1) hk) m
  | .forallE ty body m .. =>
    mkForallE (instantiateListDirect vs k ty d hk) (instantiateListDirect vs k body (d + 1) hk) m
  | .letE ty val body lmeta =>
    mkLetE (instantiateListDirect vs k ty d hk) (instantiateListDirect vs k val d hk)
      (instantiateListDirect vs k body (d + 1) hk) lmeta
  | .proj sn i sub .. => mkProj sn i (instantiateListDirect vs k sub d hk)
termination_by (k, sizeOf e)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp +arith +decide)

end

theorem instantiateListDirect_eq (vs : Array (Expr md)) :
    ∀ (k : Nat) (e : Expr md) (d : Nat) (hk : ¬ k = 0),
      instantiateListDirect vs k e d hk = instantiateListP vs e k d := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihk =>
  intro e
  induction e with
  | bvar i =>
    intro d hk
    rw [instantiateListDirect.eq_def, instantiateListP.eq_def]
    simp only [hk, ↓reduceIte]
    split
    · rfl
    · split
      · rfl
      · split
        · rename_i hlt
          split
          · split
            · rfl
            · rename_i h0
              rw [reentListDirect.eq_def]
              split
              · exact ihk (i - d) hlt _ d _
              · exact resTerm_eq _
          · rfl
        · rfl
  | app f a ihf iha =>
    intro d hk
    rw [instantiateListDirect.eq_def, instantiateListP.eq_def]
    simp only [hk, ↓reduceIte]
    split
    · rfl
    · rw [ihf d hk, iha d hk]
  | lam ty b m iht ihb =>
    intro d hk
    rw [instantiateListDirect.eq_def, instantiateListP.eq_def]
    simp only [hk, ↓reduceIte]
    split
    · rfl
    · rw [iht d hk, ihb (d + 1) hk]
  | forallE ty b m iht ihb =>
    intro d hk
    rw [instantiateListDirect.eq_def, instantiateListP.eq_def]
    simp only [hk, ↓reduceIte]
    split
    · rfl
    · rw [iht d hk, ihb (d + 1) hk]
  | letE ty val b l iht ihv ihb =>
    intro d hk
    rw [instantiateListDirect.eq_def, instantiateListP.eq_def]
    simp only [hk, ↓reduceIte]
    split
    · rfl
    · rw [iht d hk, ihv d hk, ihb (d + 1) hk]
  | proj s i sub ih =>
    intro d hk
    rw [instantiateListDirect.eq_def, instantiateListP.eq_def]
    simp only [hk, ↓reduceIte]
    split
    · rfl
    · rw [ih d hk]
  | _ =>
    intro d hk
    rw [instantiateListDirect.eq_def, instantiateListP.eq_def]
    simp only [hk, ↓reduceIte]

@[inline, specialize md] def instantiateListDispatch (vs : @& Array (Expr md)) (k : Nat)
    (e : @& Expr md) (d : Nat) (hk : ¬ k = 0) (hcut : ¬ e.bvarB ≤ d) : Expr md :=
  if d < 32700 && hasSmallLiveBVarU e (UInt64.ofNat d) smallWalkBudget != 0 then
    instantiateListDirect vs k e d hk
  else
    resTerm (instantiateListXP vs k none e d hk hcut)

theorem instantiateListDispatch_eq (vs : Array (Expr md)) (k : Nat) (e : Expr md) (d : Nat)
    (hk : ¬ k = 0) (hcut : ¬ e.bvarB ≤ d) :
    instantiateListDispatch vs k e d hk hcut = instantiateListP vs e k d := by
  unfold instantiateListDispatch
  split
  · exact instantiateListDirect_eq vs k e d hk
  · exact resTerm_eq _

/-- The cached `Expr.instantiateList` (bulk): cutoff, small-tree direct fast path,
else flat-memoized DAG walk. -/
@[specialize md] def instantiateListC (e : @& (Expr md)) (vs : List (Expr md)) (d : Nat := 0) : Expr md :=
  match vs with
  | [] => e
  | v :: vs' =>
    let a := (v :: vs').toArray
    if hcut : e.bvarB ≤ d then e
    else resTerm (M := Unit) (Squash.mk (⟨instantiateListDispatch a a.size e d (by simp [a]) hcut,
      instantiateListDispatch_eq a a.size e d (by simp [a]) hcut⟩, ()))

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

mutual

/-- DAG-safe re-entry for `instantiateRevDirect` at shorter live prefix `j < k`. -/
@[specialize md] def reentRevDirect (vs : @& Array (Expr md)) (n k d : Nat) (hn : n ≤ vs.size)
    (j : Nat) (_hj : j < k) (w : @& Expr md) (h0 : ¬ j = 0) (hw : ¬ w.bvarB ≤ d) : Expr md :=
  if d < 32700 && hasSmallLiveBVarU w (UInt64.ofNat d) smallWalkBudget != 0 then
    instantiateRevDirect vs n j w d h0 hn
  else
    resTerm (instantiateRevXP vs n j none w d h0 hn hw)
termination_by (j, sizeOf w + 1)
decreasing_by
  all_goals (apply Prod.Lex.right; omega)

/-- Zero-memo, zero-`Prod` bare-`Expr` descent for small terms in `instantiateRevRange`. -/
@[specialize md] def instantiateRevDirect (vs : @& Array (Expr md)) (n k : Nat)
    (e : @& Expr md) (d : Nat) (hk : ¬ k = 0) (hn : n ≤ vs.size) : Expr md :=
  if e.bvarB ≤ d then e else
  match e with
  | .bvar i .. =>
    if i < d then e
    else if hlt : i - d < k then
      if hn' : i - d < n then
        let w := vs[n - 1 - (i - d)]'(by omega)
        if h0 : i - d = 0 || w.bvarB ≤ d then w
        else
          have h0' : ¬ i - d = 0 ∧ ¬ w.bvarB ≤ d := by
            simpa only [Bool.or_eq_true, decide_eq_true_eq, not_or] using h0
          reentRevDirect vs n k d hn (i - d) hlt w h0'.1 h0'.2
      else e
    else Expr.mkBvar (i - k)
  | .fvar .. | .sort .. | .const .. | .lit .. => e
  | .app f a .. =>
    mkApp (instantiateRevDirect vs n k f d hk hn) (instantiateRevDirect vs n k a d hk hn)
  | .lam ty body m .. =>
    mkLam (instantiateRevDirect vs n k ty d hk hn)
      (instantiateRevDirect vs n k body (d + 1) hk hn) m
  | .forallE ty body m .. =>
    mkForallE (instantiateRevDirect vs n k ty d hk hn)
      (instantiateRevDirect vs n k body (d + 1) hk hn) m
  | .letE ty val body lmeta =>
    mkLetE (instantiateRevDirect vs n k ty d hk hn)
      (instantiateRevDirect vs n k val d hk hn)
      (instantiateRevDirect vs n k body (d + 1) hk hn) lmeta
  | .proj sn i sub .. => mkProj sn i (instantiateRevDirect vs n k sub d hk hn)
termination_by (k, sizeOf e)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp +arith +decide)

end

theorem instantiateRevDirect_eq (vs : Array (Expr md)) (n : Nat) (hn : n ≤ vs.size) :
    ∀ (k : Nat) (e : Expr md) (d : Nat) (hk : ¬ k = 0),
      instantiateRevDirect vs n k e d hk hn = instantiateRevP vs n e k d := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihk =>
  intro e
  induction e with
  | bvar i =>
    intro d hk
    rw [instantiateRevDirect.eq_def, instantiateRevP.eq_def]
    simp only [hk, ↓reduceIte]
    split
    · rfl
    · split
      · rfl
      · split
        · rename_i hlt
          split
          · rename_i hn'
            simp only [hn', hn, and_self, ↓reduceDIte]
            split
            · rfl
            · rw [reentRevDirect.eq_def]
              split
              · exact ihk (i - d) hlt _ d _
              · exact resTerm_eq _
          · rename_i hn'
            simp only [hn', false_and, ↓reduceDIte]
        · rfl
  | app f a ihf iha =>
    intro d hk
    rw [instantiateRevDirect.eq_def, instantiateRevP.eq_def]
    simp only [hk, ↓reduceIte]
    split
    · rfl
    · rw [ihf d hk, iha d hk]
  | lam ty b m iht ihb =>
    intro d hk
    rw [instantiateRevDirect.eq_def, instantiateRevP.eq_def]
    simp only [hk, ↓reduceIte]
    split
    · rfl
    · rw [iht d hk, ihb (d + 1) hk]
  | forallE ty b m iht ihb =>
    intro d hk
    rw [instantiateRevDirect.eq_def, instantiateRevP.eq_def]
    simp only [hk, ↓reduceIte]
    split
    · rfl
    · rw [iht d hk, ihb (d + 1) hk]
  | letE ty val b l iht ihv ihb =>
    intro d hk
    rw [instantiateRevDirect.eq_def, instantiateRevP.eq_def]
    simp only [hk, ↓reduceIte]
    split
    · rfl
    · rw [iht d hk, ihv d hk, ihb (d + 1) hk]
  | proj s i sub ih =>
    intro d hk
    rw [instantiateRevDirect.eq_def, instantiateRevP.eq_def]
    simp only [hk, ↓reduceIte]
    split
    · rfl
    · rw [ih d hk]
  | _ =>
    intro d hk
    rw [instantiateRevDirect.eq_def, instantiateRevP.eq_def]
    simp only [hk, ↓reduceIte]

theorem reentRevDirect_eq (vs : Array (Expr md)) (n k d : Nat) (hn : n ≤ vs.size)
    (j : Nat) (hj : j < k) (w : Expr md) (h0 : ¬ j = 0) (hw : ¬ w.bvarB ≤ d) :
    reentRevDirect vs n k d hn j hj w h0 hw = instantiateRevP vs n w j d := by
  rw [reentRevDirect.eq_def]
  split
  · exact instantiateRevDirect_eq vs n hn j w d h0
  · exact resTerm_eq _

/-- Inline `.bvar`/small-tree dispatch for `instantiateRevRange`: handles bare
`.bvar j` in a handful of instructions without any call or dead branches, routes
`< 24`-node terms to `instantiateRevDirect`, and falls through to flat-memoized
`instantiateRevXP` only on genuinely large terms / potential DAGs. -/
@[inline, specialize md] def instantiateRevDispatch (vs : @& Array (Expr md)) (n k : Nat)
    (e : @& Expr md) (d : Nat) (hk : ¬ k = 0) (hn : n ≤ vs.size) (hkn : k ≤ n)
    (hcut : ¬ e.bvarB ≤ d) : Expr md :=
  match e, hcut with
  | .bvar i .., _ =>
    if hlt : i - d < k then
      let w := vs[n - 1 - (i - d)]'(by omega)
      if h0 : i - d = 0 || w.bvarB ≤ d then w
      else
        have h0' : ¬ i - d = 0 ∧ ¬ w.bvarB ≤ d := by
          simpa only [Bool.or_eq_true, decide_eq_true_eq, not_or] using h0
        reentRevDirect vs n k d hn (i - d) hlt w h0'.1 h0'.2
    else Expr.mkBvar (i - k)
  | e, hcut =>
    if d < 32700 && hasSmallLiveBVarU e (UInt64.ofNat d) smallWalkBudget != 0 then
      instantiateRevDirect vs n k e d hk hn
    else
      resTerm (instantiateRevXP vs n k none e d hk hn hcut)

theorem instantiateRevDispatch_eq (vs : Array (Expr md)) (n k : Nat)
    (e : Expr md) (d : Nat) (hk : ¬ k = 0) (hn : n ≤ vs.size) (hkn : k ≤ n)
    (hcut : ¬ e.bvarB ≤ d) :
    instantiateRevDispatch vs n k e d hk hn hkn hcut = instantiateRevP vs n e k d := by
  cases e with
  | bvar i =>
    have hi : ¬ i < d := by rw [bvarB_eq, bvarBound] at hcut; omega
    rw [instantiateRevDispatch, instantiateRevP.eq_def]
    simp only [hk, hcut, hi, ↓reduceIte]
    split
    · rename_i hlt
      have hn' : i - d < n := Nat.lt_of_lt_of_le hlt hkn
      simp only [hn', hn, and_self, ↓reduceDIte]
      split
      · rfl
      · exact reentRevDirect_eq vs n k d hn _ hlt _ _ _
    · rfl
  | _ =>
    dsimp only [instantiateRevDispatch]
    split
    · exact instantiateRevDirect_eq vs n hn k _ d hk
    · exact resTerm_eq _

/-- Bulk instantiation from the range `vs[s:n]` of an array, read from its end:
bound variable `j` below `n - s` becomes `vs[n - 1 - j]`, matching official's
`instantiate(e, n - s, vs.data() + s)` with zero intermediate array/list
allocation (task #583). `n` is clamped to `vs.size`, so `instantiateRevRange_spec`
needs no hypothesis. -/
@[inline, specialize md] def instantiateRevRange (e : @& (Expr md)) (vs : @& Array (Expr md))
    (s n : Nat) (d : Nat := 0) : Expr md :=
  let n := min n vs.size
  if hk : n - s = 0 then e
  else if hcut : e.bvarB ≤ d then e
  else resTerm (M := Unit) (Squash.mk
    (⟨instantiateRevDispatch vs n (n - s) e d hk (Nat.min_le_right ..) (Nat.sub_le ..) hcut,
      instantiateRevDispatch_eq vs n (n - s) e d hk (Nat.min_le_right ..) (Nat.sub_le ..) hcut⟩,
      ()))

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

/-- Zero-memo, zero-`Prod` bare-`Expr` descent for small terms in `abstract1C`. -/
@[specialize md] def abstract1Direct (d : Nat) (e : @& Expr md) (k : Nat) : Expr md :=
  if e.fvarB ≤ d then e else
  match e with
  | .fvar idx .. => if idx = d then Expr.mkBvar k else e
  | .bvar .. | .sort .. | .const .. | .lit .. => e
  | .app f a .. => mkApp (abstract1Direct d f k) (abstract1Direct d a k)
  | .lam ty body m .. => mkLam (abstract1Direct d ty k) (abstract1Direct d body (k + 1)) m
  | .forallE ty body m .. =>
    mkForallE (abstract1Direct d ty k) (abstract1Direct d body (k + 1)) m
  | .letE ty val body lmeta =>
    mkLetE (abstract1Direct d ty k) (abstract1Direct d val k)
      (abstract1Direct d body (k + 1)) lmeta
  | .proj sn i sub .. => mkProj sn i (abstract1Direct d sub k)

theorem abstract1Direct_eq (d : Nat) : ∀ (e : Expr md) (k : Nat),
    abstract1Direct d e k = abstract1P d e k := by
  intro e
  induction e with
  | app f a ihf iha =>
    intro k; rw [abstract1Direct, abstract1P]; split
    · rfl
    · simp only [ihf, iha]
  | lam ty b m iht ihb =>
    intro k; rw [abstract1Direct, abstract1P]; split
    · rfl
    · simp only [iht, ihb]
  | forallE ty b m iht ihb =>
    intro k; rw [abstract1Direct, abstract1P]; split
    · rfl
    · simp only [iht, ihb]
  | letE ty val b l iht ihv ihb =>
    intro k; rw [abstract1Direct, abstract1P]; split
    · rfl
    · simp only [iht, ihv, ihb]
  | proj s i sub ih =>
    intro k; rw [abstract1Direct, abstract1P]; split
    · rfl
    · simp only [ih]
  | _ =>
    intro k; rw [abstract1Direct, abstract1P]

@[inline, specialize md] def abstract1Dispatch (d : Nat) (e : @& Expr md) (k : Nat)
    (hcut : ¬ e.fvarB ≤ d) : Expr md :=
  match e, hcut with
  | e@(.fvar idx ..), _ => if idx = d then Expr.mkBvar k else e
  | e, hcut =>
    if d < 32767 && hasSmallLiveFVarU e (UInt64.ofNat d) smallWalkBudget != 0 then
      abstract1Direct d e k
    else
      resTerm (abstract1XP d none e k hcut)

theorem abstract1Dispatch_eq (d : Nat) (e : Expr md) (k : Nat) (hcut : ¬ e.fvarB ≤ d) :
    abstract1Dispatch d e k hcut = abstract1P d e k := by
  cases e with
  | fvar idx ty =>
    simp only [abstract1Dispatch, abstract1P, hcut, ↓reduceIte]
  | _ =>
    dsimp only [abstract1Dispatch]
    split
    · exact abstract1Direct_eq d _ k
    · exact resTerm_eq _

/-- The cached `Expr.abstract1`: cutoff, inline `.fvar`/small-tree fast path,
else flat-memoized DAG walk. -/
@[inline, specialize md] def abstract1C (e : @& (Expr md)) (d : Nat) (k : Nat := 0) : Expr md :=
  if hcut : e.fvarB ≤ d then e else
  resTerm (M := Unit) (Squash.mk (⟨abstract1Dispatch d e k hcut,
    abstract1Dispatch_eq d e k hcut⟩, ()))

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

/-- Zero-memo, zero-`Prod` bare-`Expr` descent for small terms in `abstractRangeC`. -/
@[specialize md] def abstractRangeDirect (d k : Nat) (e : @& Expr md) (c : Nat) : Expr md :=
  if e.fvarB ≤ d then e else
  match e with
  | .fvar idx .. =>
    if d ≤ idx ∧ idx < d + k then Expr.mkBvar (c + (d + k - 1 - idx)) else e
  | .bvar .. | .sort .. | .const .. | .lit .. => e
  | .app f a .. => mkApp (abstractRangeDirect d k f c) (abstractRangeDirect d k a c)
  | .lam ty body m .. =>
    mkLam (abstractRangeDirect d k ty c) (abstractRangeDirect d k body (c + 1)) m
  | .forallE ty body m .. =>
    mkForallE (abstractRangeDirect d k ty c) (abstractRangeDirect d k body (c + 1)) m
  | .letE ty val body lmeta =>
    mkLetE (abstractRangeDirect d k ty c) (abstractRangeDirect d k val c)
      (abstractRangeDirect d k body (c + 1)) lmeta
  | .proj sn i sub .. => mkProj sn i (abstractRangeDirect d k sub c)

theorem abstractRangeDirect_eq (d k : Nat) : ∀ (e : Expr md) (c : Nat),
    abstractRangeDirect d k e c = abstractRangeP d k e c := by
  intro e
  induction e with
  | app f a ihf iha =>
    intro c; rw [abstractRangeDirect, abstractRangeP]; split
    · rfl
    · simp only [ihf, iha]
  | lam ty b m iht ihb =>
    intro c; rw [abstractRangeDirect, abstractRangeP]; split
    · rfl
    · simp only [iht, ihb]
  | forallE ty b m iht ihb =>
    intro c; rw [abstractRangeDirect, abstractRangeP]; split
    · rfl
    · simp only [iht, ihb]
  | letE ty val b l iht ihv ihb =>
    intro c; rw [abstractRangeDirect, abstractRangeP]; split
    · rfl
    · simp only [iht, ihv, ihb]
  | proj s i sub ih =>
    intro c; rw [abstractRangeDirect, abstractRangeP]; split
    · rfl
    · simp only [ih]
  | _ =>
    intro c; rw [abstractRangeDirect, abstractRangeP]

@[inline, specialize md] def abstractRangeDispatch (d k : Nat) (e : @& Expr md) (c : Nat)
    (hcut : ¬ e.fvarB ≤ d) : Expr md :=
  match e, hcut with
  | e@(.fvar idx ..), _ =>
    if d ≤ idx ∧ idx < d + k then Expr.mkBvar (c + (d + k - 1 - idx)) else e
  | e, hcut =>
    if d < 32767 && hasSmallLiveFVarU e (UInt64.ofNat d) smallWalkBudget != 0 then
      abstractRangeDirect d k e c
    else
      resTerm (abstractRangeXP d k none e c hcut)

theorem abstractRangeDispatch_eq (d k : Nat) (e : Expr md) (c : Nat) (hcut : ¬ e.fvarB ≤ d) :
    abstractRangeDispatch d k e c hcut = abstractRangeP d k e c := by
  cases e with
  | fvar idx ty =>
    simp only [abstractRangeDispatch, abstractRangeP, hcut, ↓reduceIte]
  | _ =>
    dsimp only [abstractRangeDispatch]
    split
    · exact abstractRangeDirect_eq d k _ c
    · exact resTerm_eq _

/-- The cached `Expr.abstractRange` (`k = 0` is the identity and skips
the traversal, as in the arena): cutoff, inline `.fvar`/small-tree fast path,
else flat-memoized DAG walk. -/
@[inline, specialize md] def abstractRangeC (e : @& (Expr md)) (d k : Nat) (c : Nat := 0) : Expr md :=
  match k with
  | 0 => e
  | _ + 1 =>
    if hcut : e.fvarB ≤ d then e else
    resTerm (M := Unit) (Squash.mk (⟨abstractRangeDispatch d k e c hcut,
      abstractRangeDispatch_eq d k e c hcut⟩, ()))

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

/-- Recursive worker for `isIdLevelSubst`. -/
def isIdLevelSubstGo : @& List LevelParam → @& List Level → Bool
  | [], _ | _, [] => true
  | k :: ks, .param p :: us => k == p && isIdLevelSubstGo ks us
  | _, _ => false

/-- True when substituting `us` for `ks` is the identity on every level parameter
(handles `[]`, `[0] ↦ [.param 0]`, `[0, 1] ↦ [.param 0, .param 1]`, etc. in O(k)
without touching the expression). -/
@[inline] def isIdLevelSubst : @& List LevelParam → @& List Level → Bool
  | [], _ | _, [] => true
  | [k], [.param p] => k == p
  | k :: ks, .param p :: us => k == p && isIdLevelSubstGo ks us
  | _, _ => false

private theorem isIdLevelSubst_eq_go : ∀ ks us, isIdLevelSubst ks us = isIdLevelSubstGo ks us
  | [], _ => rfl
  | _ :: _, [] => rfl
  | [k], [.param p] => by simp [isIdLevelSubst, isIdLevelSubstGo]
  | [k], .zero :: _ | [k], .succ _ :: _ | [k], .max .. :: _ | [k], .imax .. :: _ => rfl
  | [k], .param _ :: _ :: _ => rfl
  | _ :: _ :: _, u :: vs => by cases u <;> cases vs <;> rfl

private theorem subst_go_of_isIdLevelSubstGo : ∀ ks us,
    isIdLevelSubstGo ks us = true → ∀ n, Level.subst.go ks us n = .param n
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | k :: ks, .param p :: us, h, n => by
    simp only [isIdLevelSubstGo, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hkp, hrest⟩ := h
    rw [Level.subst.go]
    split
    · subst hkp; rename_i hkn; subst hkn; rfl
    · exact subst_go_of_isIdLevelSubstGo ks us hrest n
  | _ :: _, .zero :: _, h, _ | _ :: _, .succ _ :: _, h, _
  | _ :: _, .max .. :: _, h, _ | _ :: _, .imax .. :: _, h, _ => Bool.noConfusion h

private theorem level_subst_of_isIdLevelSubst {ks : List LevelParam} {us : List Level}
    (h : isIdLevelSubst ks us = true) : ∀ u : Level, Level.subst ks us u = u
  | .zero => rfl
  | .succ a => by rw [Level.subst, level_subst_of_isIdLevelSubst h a]
  | .max a b => by
    rw [Level.subst, level_subst_of_isIdLevelSubst h a, level_subst_of_isIdLevelSubst h b]
  | .imax a b => by
    rw [Level.subst, level_subst_of_isIdLevelSubst h a, level_subst_of_isIdLevelSubst h b]
  | .param n => subst_go_of_isIdLevelSubstGo ks us (isIdLevelSubst_eq_go ks us ▸ h) n

private theorem binderMeta_substPWC_of_isIdLevelSubst {ks : List LevelParam} {us : List Level}
    (h : isIdLevelSubst ks us = true) (m : BinderMeta) : m.substPWC ks us = m := by
  rw [BinderMeta.substPWC_eq]
  have hgo : ∀ n, Level.subst.go ks us n = .param n :=
    subst_go_of_isIdLevelSubstGo ks us (isIdLevelSubst_eq_go ks us ▸ h)
  have hpw : Level.substPW ks us m.pw = m.pw := by
    unfold Level.substPW
    have hfn : (fun n => Level.zeronessOf (Level.subst.go ks us n)) =
        (fun n => PropWhen.ifAllZero [n]) := by
      funext n; rw [hgo n]; rfl
    rw [hfn, PropWhen.bindZ_unit]
  rw [hpw]

/-- Identity level substitution leaves `instLevelParamsP` unchanged. -/
theorem instLevelParamsP_of_isIdLevelSubst {ks : List LevelParam} {us : List Level}
    (h : isIdLevelSubst ks us = true) : ∀ (e : Expr md), instLevelParamsP ks us e = e := by
  intro e
  induction e with
  | sort u =>
    rw [instLevelParamsP]; split
    · rfl
    · simp only [mkSort, level_subst_of_isIdLevelSubst h]
  | const n vs =>
    rw [instLevelParamsP]; split
    · rfl
    · simp only [mkConst, List.map_id'' (level_subst_of_isIdLevelSubst h)]
  | fvar idx ty iht =>
    rw [instLevelParamsP]; split
    · rfl
    · simp only [mkFVar, iht]
  | app f a ihf iha =>
    rw [instLevelParamsP]; split
    · rfl
    · simp only [mkApp, ihf, iha]
  | lam ty b m iht ihb =>
    rw [instLevelParamsP]; split
    · rfl
    · simp only [mkLam, iht, ihb, binderMeta_substPWC_of_isIdLevelSubst h]
  | forallE ty b m iht ihb =>
    rw [instLevelParamsP]; split
    · rfl
    · simp only [mkForallE, iht, ihb, binderMeta_substPWC_of_isIdLevelSubst h]
  | letE ty val b l iht ihv ihb =>
    rw [instLevelParamsP]; split
    · rfl
    · simp only [mkLetE, iht, ihv, ihb]
  | proj s i sub ih =>
    rw [instLevelParamsP]; split
    · rfl
    · simp only [mkProj, ih]
  | _ =>
    rw [instLevelParamsP]; split <;> rfl

/-- Zero-memo, zero-`Prod` bare-`Expr` descent for small terms in `instLevelParams`. -/
@[specialize md] def instLevelParamsDirect (ks : @& List LevelParam) (us : @& List Level)
    (e : @& Expr md) : Expr md :=
  if !e.hasLP then e else
  match e with
  | .bvar .. | .lit .. => e
  | .sort u .. => mkSort (Level.subst ks us u)
  | .const n vs .. => mkConst n (vs.map (Level.subst ks us))
  | .fvar idx ty .. => mkFVar idx (instLevelParamsDirect ks us ty)
  | .app f a .. => mkApp (instLevelParamsDirect ks us f) (instLevelParamsDirect ks us a)
  | .lam ty body m .. =>
    mkLam (instLevelParamsDirect ks us ty) (instLevelParamsDirect ks us body) (m.substPWC ks us)
  | .forallE ty body m .. =>
    mkForallE (instLevelParamsDirect ks us ty) (instLevelParamsDirect ks us body) (m.substPWC ks us)
  | .letE ty val body lmeta =>
    mkLetE (instLevelParamsDirect ks us ty) (instLevelParamsDirect ks us val)
      (instLevelParamsDirect ks us body) lmeta
  | .proj s i sub .. => mkProj s i (instLevelParamsDirect ks us sub)

theorem instLevelParamsDirect_eq (ks : List LevelParam) (us : List Level) : ∀ (e : Expr md),
    instLevelParamsDirect ks us e = instLevelParamsP ks us e := by
  intro e
  induction e with
  | fvar idx ty iht =>
    rw [instLevelParamsDirect, instLevelParamsP]; split
    · rfl
    · simp only [iht]
  | app f a ihf iha =>
    rw [instLevelParamsDirect, instLevelParamsP]; split
    · rfl
    · simp only [ihf, iha]
  | lam ty b m iht ihb =>
    rw [instLevelParamsDirect, instLevelParamsP]; split
    · rfl
    · simp only [iht, ihb]
  | forallE ty b m iht ihb =>
    rw [instLevelParamsDirect, instLevelParamsP]; split
    · rfl
    · simp only [iht, ihb]
  | letE ty val b l iht ihv ihb =>
    rw [instLevelParamsDirect, instLevelParamsP]; split
    · rfl
    · simp only [iht, ihv, ihb]
  | proj s i sub ih =>
    rw [instLevelParamsDirect, instLevelParamsP]; split
    · rfl
    · simp only [ih]
  | _ =>
    rw [instLevelParamsDirect, instLevelParamsP]

@[inline, specialize md] def instLevelParamsDispatch (ks : @& List LevelParam) (us : @& List Level)
    (e : @& Expr md) (hcut : ¬ (!e.hasLP) = true) : Expr md :=
  if isIdLevelSubst ks us then e
  else if hasSmallLiveLPU e smallWalkBudget != 0 then
    instLevelParamsDirect ks us e
  else
    resTerm (instLevelParamsXP ks us none e hcut)

theorem instLevelParamsDispatch_eq (ks : List LevelParam) (us : List Level) (e : Expr md)
    (hcut : ¬ (!e.hasLP) = true) :
    instLevelParamsDispatch ks us e hcut = instLevelParamsP ks us e := by
  unfold instLevelParamsDispatch
  split
  · rename_i hId
    exact (instLevelParamsP_of_isIdLevelSubst hId e).symm
  · split
    · exact instLevelParamsDirect_eq ks us e
    · exact resTerm_eq _

/-- The cached `Expr.instantiateLevelParams`: cutoff, O(k) identity-substitution
short-circuit, small-tree direct fast path, else flat-memoized DAG walk. -/
@[inline, specialize md] def instLevelParams (ks : @& List LevelParam) (us : @& List Level)
    (e : @& (Expr md)) : Expr md :=
  if hcut : (!e.hasLP) = true then e else
  resTerm (M := Unit) (Squash.mk (⟨instLevelParamsDispatch ks us e hcut,
    instLevelParamsDispatch_eq ks us e hcut⟩, ()))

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

/-- One slot of the flat open-addressed `Bool` memo table (replaces
`Option` + `BEnt` + `AssocList.cons`). -/
inductive FlatBSlot (s : Expr md → Nat → Bool) where
  | empty
  | occ (key : UInt64) (node : Expr md) (depth : Nat) (val : Bool) (eq : val = s node depth)

instance : Inhabited (FlatBSlot s) := ⟨.empty⟩

/-- Flat open-addressed linear-probing table for general `Bool` walks (used by
`MemoB` / `MemoB0`, including `constsResolveFC` in `StateC.lean`). -/
structure FlatBTab (s : Expr md → Nat → Bool) where
  slots : Array (FlatBSlot s)
  count : USize
  mask : USize
  hmask : mask.toNat + 1 = slots.size

@[inline] def FlatBTab.singleton {s : Expr md → Nat → Bool}
    (hkey : UInt64) (node : Expr md) (c : Nat) (val : Bool) (eq : val = s node c) : FlatBTab s :=
  let slots : Array (FlatBSlot s) := Array.replicate 16 .empty
  let idx : USize := hkey.toUSize &&& 15
  have h15 : (15 : USize).toNat = 15 := usize_toNat_ofNat_lt (by decide)
  have hlt : idx.toNat < slots.size := by
    have hle : idx.toNat ≤ (15 : USize).toNat := usize_land_le hkey.toUSize 15
    simp only [slots, Array.size_replicate, h15] at hle ⊢
    omega
  { slots := slots.uset idx (.occ hkey node c val eq) hlt
    count := 1
    mask := 15
    hmask := by simp [slots, Array.uset, h15] }

def FlatBTab.probeIdx {s : Expr md → Nat → Bool}
    (slots : @& Array (FlatBSlot s)) (mask : USize) (hmask : mask.toNat + 1 = slots.size)
    (hkey : UInt64) (c : Nat) (fuel : USize) (idx : USize) : USize :=
  if hf : fuel == 0 then mask + 1
  else
    let idx' := idx &&& mask
    have hlt : idx'.toNat < slots.size := by
      have : idx'.toNat ≤ mask.toNat := usize_land_le idx mask; omega
    match slots[idx']'hlt with
    | .empty => mask + 1
    | .occ k' _ depth _ _ =>
      if k' == hkey && depth == c then idx'
      else probeIdx slots mask hmask hkey c (fuel - 1) (idx' + 1)
termination_by fuel.toNat
decreasing_by
  exact usize_sub_one_lt (by intro h0; subst h0; simp at hf)

def FlatBTab.putGo {s : Expr md → Nat → Bool}
    (slots : Array (FlatBSlot s)) (mask : USize) (hmask : mask.toNat + 1 = slots.size)
    (hkey : UInt64) (c : Nat) (slot : FlatBSlot s) (fuel : USize) (idx : USize) :
    { a : Array (FlatBSlot s) // a.size = slots.size } :=
  if hf : fuel == 0 then ⟨slots, rfl⟩
  else
    let idx' := idx &&& mask
    have hlt : idx'.toNat < slots.size := by
      have : idx'.toNat ≤ mask.toNat := usize_land_le idx mask; omega
    match slots[idx']'hlt with
    | .empty => ⟨slots.uset idx' slot hlt, by simp [Array.uset]⟩
    | .occ k' _ depth _ _ =>
      if k' == hkey && depth == c then
        ⟨slots.uset idx' slot hlt, by simp [Array.uset]⟩
      else
        putGo slots mask hmask hkey c slot (fuel - 1) (idx' + 1)
termination_by fuel.toNat
decreasing_by
  exact usize_sub_one_lt (by intro h0; subst h0; simp at hf)

def FlatBTab.rehashGo {s : Expr md → Nat → Bool}
    (old : @& Array (FlatBSlot s)) (i : Nat)
    (dst : Array (FlatBSlot s)) (newMask : USize) (hmask : newMask.toNat + 1 = dst.size) :
    { a : Array (FlatBSlot s) // a.size = dst.size } :=
  if h : i < old.size then
    match old[i]'h with
    | .empty => rehashGo old (i + 1) dst newMask hmask
    | slot@(.occ hkey _ depth _ _) =>
      let ⟨dst', hsz⟩ := putGo dst newMask hmask hkey depth slot (newMask + 1) hkey.toUSize
      let ⟨res, hsz2⟩ := rehashGo old (i + 1) dst' newMask (hsz ▸ hmask)
      ⟨res, hsz2.trans hsz⟩
  else ⟨dst, rfl⟩
termination_by old.size - i

def FlatBTab.insert {s : Expr md → Nat → Bool} (t : FlatBTab s)
    (hkey : UInt64) (node : Expr md) (c : Nat) (val : Bool) (eq : val = s node c) : FlatBTab s :=
  let ⟨slots, count, mask, hmask⟩ := t
  let slot := FlatBSlot.occ hkey node c val eq
  if count ≥ (mask >>> 1) then
    if hcap : mask < 268435456 then
      let newCap := slots.size * 2
      have hmlt : mask.toNat < 268435456 := by
        have h1 := USize.lt_iff_toNat_lt.mp hcap
        have h2 : (268435456 : USize).toNat = 268435456 := usize_toNat_ofNat_lt (by decide)
        omega
      let newMask : USize := USize.ofNat (newCap - 1)
      have hnm : newMask.toNat + 1 = (Array.replicate newCap (.empty : FlatBSlot s)).size := by
        have hlt2 : newCap - 1 < 2 ^ 32 := by omega
        rw [usize_toNat_ofNat_lt hlt2, Array.size_replicate]
        omega
      let ⟨dst, hdst⟩ := rehashGo slots 0 (Array.replicate newCap .empty) newMask hnm
      let ⟨dst2, hdst2⟩ := putGo dst newMask (hdst ▸ hnm) hkey c slot (newMask + 1) hkey.toUSize
      { slots := dst2, count := count + 1, mask := newMask, hmask := by rw [hdst2, hdst, hnm] }
    else
      let ⟨slots', hsz⟩ := putGo slots mask hmask hkey c slot (mask + 1) hkey.toUSize
      { slots := slots', count := count + 1, mask := mask, hmask := by rw [hsz, hmask] }
  else
    let ⟨slots', hsz⟩ := putGo slots mask hmask hkey c slot (mask + 1) hkey.toUSize
    { slots := slots', count := count + 1, mask := mask, hmask := by rw [hsz, hmask] }

/-- The flat open-addressed `Bool` table. -/
abbrev BTab (s : Expr md → Nat → Bool) := FlatBTab s

/-- The pointer-keyed `Bool` memo: absent until the first shared
compound node. -/
abbrev MemoB (s : Expr md → Nat → Bool) := Option (BTab s)

/-- A `Bool` walk's result: the decision, fixed by its proof, beside
the memo. -/
abbrev ResB (s : Expr md → Nat → Bool) (e : Expr md) (c : Nat) :=
  { r : Bool // r = s e c } × MemoB s

@[inline] def MemoB.insertFlat {s : Expr md → Nat → Bool} (memo : MemoB s)
    (hkey : UInt64) (node : Expr md) (c : Nat) (val : Bool) (eq : val = s node c) : MemoB s :=
  match memo with
  | none => some (FlatBTab.singleton hkey node c val eq)
  | some m => some (m.insert hkey node c val eq)

/-- Compatibility wrapper for `MemoB.insert`. -/
@[inline] def MemoB.insert {s : Expr md → Nat → Bool} (memo : MemoB s) (key : Nat)
    (p : BEnt s) : MemoB s :=
  memo.insertFlat (hash64 (UInt64.ofNat key)) p.node p.depth p.val p.eq

/-- The shared-node step over the flat open-addressed `Bool` memo. -/
@[inline] def MemoB.shared {s : Expr md → Nat → Bool} (memo : MemoB s) (e : @& Expr md) (c : Nat)
    (rec : Unit → Squash (ResB s e c)) : Squash (ResB s e c) :=
  withAddr e fun addr =>
  let hkey := pkeyHash addr c
  match memo with
  | none => Squash.lift (rec ()) fun (⟨r, hr⟩, memo) =>
      Squash.mk (⟨r, hr⟩, memo.insertFlat hkey e c r hr)
  | some m =>
    let idx := FlatBTab.probeIdx m.slots m.mask m.hmask hkey c (m.mask + 1) hkey.toUSize
    if hlt : idx ≤ m.mask then
      have hlt' : idx.toNat < m.slots.size := by
        have := USize.le_iff_toNat_le.mp hlt
        have := m.hmask
        omega
      match m.slots[idx]'hlt' with
      | .occ _ node depth val eq =>
        if hd : depth = c then
          match Expr.ptrDec node e with
          | isTrue hn => Squash.mk (⟨val, by rw [eq, hn, hd]⟩, memo)
          | isFalse _ =>
            Squash.lift (rec ()) fun (⟨r, hr⟩, memo) =>
              Squash.mk (⟨r, hr⟩, memo.insertFlat hkey e c r hr)
        else
          Squash.lift (rec ()) fun (⟨r, hr⟩, memo) =>
            Squash.mk (⟨r, hr⟩, memo.insertFlat hkey e c r hr)
      | .empty =>
        Squash.lift (rec ()) fun (⟨r, hr⟩, memo) =>
          Squash.mk (⟨r, hr⟩, memo.insertFlat hkey e c r hr)
    else
      Squash.lift (rec ()) fun (⟨r, hr⟩, memo) =>
        Squash.mk (⟨r, hr⟩, memo.insertFlat hkey e c r hr)

/-- The cursor-free instance: the cursored `Bool` memo at cursor
`0`. -/
abbrev MemoB0 (s : Expr md → Bool) := MemoB (fun e _ => s e)

abbrev ResB0 (s : Expr md → Bool) (e : Expr md) := { r : Bool // r = s e } × MemoB0 s

@[inline] def MemoB0.shared {s : Expr md → Bool} (memo : MemoB0 s) (e : @& Expr md)
    (rec : Unit → Squash (ResB0 s e)) : Squash (ResB0 s e) :=
  MemoB.shared (s := fun e _ => s e) memo e 0 rec

/-! ### Zero-`Prod` `BoolSt` + `FlatTrueTab` for conjunctive `Bool` walks

For conjunctive walks (`allLevelParamsDefined`, `wscopedB`, `leavesSub`),
any `false` result immediately short-circuits the entire walk, so the memo
only ever records `true` entries (`FlatTrueSlot`), and the walk returns
`BoolSt` (`.fail | .empty | .tab t`) directly — eliminating the `(Bool, Memo)`
`Prod` allocation on every recursive step! -/

/-- One slot of the flat open-addressed table of proved-`true` nodes
(no `val : Bool` field, no `Option`, no `AssocList.cons`). -/
inductive FlatTrueSlot (s : Expr md → Nat → Bool) where
  | empty
  | occ (key : UInt64) (node : Expr md) (depth : Nat) (eq : s node depth = true)

instance : Inhabited (FlatTrueSlot s) := ⟨.empty⟩

/-- Flat open-addressed table of proved-`true` nodes. -/
structure FlatTrueTab (s : Expr md → Nat → Bool) where
  slots : Array (FlatTrueSlot s)
  count : USize
  mask : USize
  hmask : mask.toNat + 1 = slots.size

@[inline] def FlatTrueTab.singleton {s : Expr md → Nat → Bool}
    (hkey : UInt64) (node : Expr md) (c : Nat) (eq : s node c = true) : FlatTrueTab s :=
  let slots : Array (FlatTrueSlot s) := Array.replicate 16 .empty
  let idx : USize := hkey.toUSize &&& 15
  have h15 : (15 : USize).toNat = 15 := usize_toNat_ofNat_lt (by decide)
  have hlt : idx.toNat < slots.size := by
    have hle : idx.toNat ≤ (15 : USize).toNat := usize_land_le hkey.toUSize 15
    simp only [slots, Array.size_replicate, h15] at hle ⊢
    omega
  { slots := slots.uset idx (.occ hkey node c eq) hlt
    count := 1
    mask := 15
    hmask := by simp [slots, Array.uset, h15] }

def FlatTrueTab.probeIdx {s : Expr md → Nat → Bool}
    (slots : @& Array (FlatTrueSlot s)) (mask : USize) (hmask : mask.toNat + 1 = slots.size)
    (hkey : UInt64) (c : Nat) (fuel : USize) (idx : USize) : USize :=
  if hf : fuel == 0 then mask + 1
  else
    let idx' := idx &&& mask
    have hlt : idx'.toNat < slots.size := by
      have : idx'.toNat ≤ mask.toNat := usize_land_le idx mask; omega
    match slots[idx']'hlt with
    | .empty => mask + 1
    | .occ k' _ depth _ =>
      if k' == hkey && depth == c then idx'
      else probeIdx slots mask hmask hkey c (fuel - 1) (idx' + 1)
termination_by fuel.toNat
decreasing_by
  exact usize_sub_one_lt (by intro h0; subst h0; simp at hf)

def FlatTrueTab.putGo {s : Expr md → Nat → Bool}
    (slots : Array (FlatTrueSlot s)) (mask : USize) (hmask : mask.toNat + 1 = slots.size)
    (hkey : UInt64) (c : Nat) (slot : FlatTrueSlot s) (fuel : USize) (idx : USize) :
    { a : Array (FlatTrueSlot s) // a.size = slots.size } :=
  if hf : fuel == 0 then ⟨slots, rfl⟩
  else
    let idx' := idx &&& mask
    have hlt : idx'.toNat < slots.size := by
      have : idx'.toNat ≤ mask.toNat := usize_land_le idx mask; omega
    match slots[idx']'hlt with
    | .empty => ⟨slots.uset idx' slot hlt, by simp [Array.uset]⟩
    | .occ k' _ depth _ =>
      if k' == hkey && depth == c then
        ⟨slots.uset idx' slot hlt, by simp [Array.uset]⟩
      else
        putGo slots mask hmask hkey c slot (fuel - 1) (idx' + 1)
termination_by fuel.toNat
decreasing_by
  exact usize_sub_one_lt (by intro h0; subst h0; simp at hf)

def FlatTrueTab.rehashGo {s : Expr md → Nat → Bool}
    (old : @& Array (FlatTrueSlot s)) (i : Nat)
    (dst : Array (FlatTrueSlot s)) (newMask : USize) (hmask : newMask.toNat + 1 = dst.size) :
    { a : Array (FlatTrueSlot s) // a.size = dst.size } :=
  if h : i < old.size then
    match old[i]'h with
    | .empty => rehashGo old (i + 1) dst newMask hmask
    | slot@(.occ hkey _ depth _) =>
      let ⟨dst', hsz⟩ := putGo dst newMask hmask hkey depth slot (newMask + 1) hkey.toUSize
      let ⟨res, hsz2⟩ := rehashGo old (i + 1) dst' newMask (hsz ▸ hmask)
      ⟨res, hsz2.trans hsz⟩
  else ⟨dst, rfl⟩
termination_by old.size - i

def FlatTrueTab.insert {s : Expr md → Nat → Bool} (t : FlatTrueTab s)
    (hkey : UInt64) (node : Expr md) (c : Nat) (eq : s node c = true) : FlatTrueTab s :=
  let ⟨slots, count, mask, hmask⟩ := t
  let slot := FlatTrueSlot.occ hkey node c eq
  if count ≥ (mask >>> 1) then
    if hcap : mask < 268435456 then
      let newCap := slots.size * 2
      have hmlt : mask.toNat < 268435456 := by
        have h1 := USize.lt_iff_toNat_lt.mp hcap
        have h2 : (268435456 : USize).toNat = 268435456 := usize_toNat_ofNat_lt (by decide)
        omega
      let newMask : USize := USize.ofNat (newCap - 1)
      have hnm : newMask.toNat + 1 = (Array.replicate newCap (.empty : FlatTrueSlot s)).size := by
        have hlt2 : newCap - 1 < 2 ^ 32 := by omega
        rw [usize_toNat_ofNat_lt hlt2, Array.size_replicate]
        omega
      let ⟨dst, hdst⟩ := rehashGo slots 0 (Array.replicate newCap .empty) newMask hnm
      let ⟨dst2, hdst2⟩ := putGo dst newMask (hdst ▸ hnm) hkey c slot (newMask + 1) hkey.toUSize
      { slots := dst2, count := count + 1, mask := newMask, hmask := by rw [hdst2, hdst, hnm] }
    else
      let ⟨slots', hsz⟩ := putGo slots mask hmask hkey c slot (mask + 1) hkey.toUSize
      { slots := slots', count := count + 1, mask := mask, hmask := by rw [hsz, hmask] }
  else
    let ⟨slots', hsz⟩ := putGo slots mask hmask hkey c slot (mask + 1) hkey.toUSize
    { slots := slots', count := count + 1, mask := mask, hmask := by rw [hsz, hmask] }

/-- Input memo state for conjunctive `BoolSt` walks: either unallocated (`.empty`,
scalar `0`) or holding a flat open-addressed table of proved-`true` nodes. -/
inductive TrueMemo (s : Expr md → Nat → Bool) where
  | empty
  | tab (t : FlatTrueTab s)

/-- Zero-`Prod` state+result for conjunctive `Bool`-valued DAG walks:
- `.fail`: `s e c = false` (scalar tag `0`, short-circuits immediately)
- `.empty`: `s e c = true` with no table allocated yet (scalar tag `1`)
- `.tab t`: `s e c = true` with flat table `t` (reused in place via Lean's reset/reuse) -/
inductive BoolSt (s : Expr md → Nat → Bool) (e : Expr md) (c : Nat) where
  | fail (h : s e c = false)
  | empty (h : s e c = true)
  | tab (t : FlatTrueTab s) (h : s e c = true)

@[inline] def BoolSt.ofMemo {s : Expr md → Nat → Bool} {e : Expr md} {c : Nat}
    (memo : TrueMemo s) (h : s e c = true) : BoolSt s e c :=
  match memo with
  | .empty => .empty h
  | .tab t => .tab t h

@[inline] def BoolSt.andThen {s : Expr md → Nat → Bool}
    {e₁ e₂ : Expr md} {c₁ c₂ : Nat}
    (m : Squash (BoolSt s e₁ c₁))
    (onFail : s e₁ c₁ = false → s e₂ c₂ = false)
    (onTrue : s e₁ c₁ = true → TrueMemo s → Squash (BoolSt s e₂ c₂)) :
    Squash (BoolSt s e₂ c₂) :=
  m.lift fun
    | .fail h => Squash.mk (.fail (onFail h))
    | .empty h => onTrue h .empty
    | .tab t h => onTrue h (.tab t)

@[inline] def BoolSt.map {s : Expr md → Nat → Bool}
    {e₁ e₂ : Expr md} {c₁ c₂ : Nat}
    (m : Squash (BoolSt s e₁ c₁))
    (onFail : s e₁ c₁ = false → s e₂ c₂ = false)
    (onTrue : s e₁ c₁ = true → s e₂ c₂ = true) :
    Squash (BoolSt s e₂ c₂) :=
  m.lift fun
    | .fail h => Squash.mk (.fail (onFail h))
    | .empty h => Squash.mk (.empty (onTrue h))
    | .tab t h => Squash.mk (.tab t (onTrue h))

/-- Shared-node step over `TrueMemo`/`BoolSt`: on `.fail`, drops the table immediately
without inserting; on `true`, records the node in `FlatTrueTab`. -/
@[inline] def TrueMemo.shared {s : Expr md → Nat → Bool}
    (memo : TrueMemo s) (e : @& Expr md) (c : Nat)
    (rec : Unit → Squash (BoolSt s e c)) : Squash (BoolSt s e c) :=
  withAddr e fun addr =>
  let hkey := pkeyHash addr c
  match memo with
  | .empty =>
    Squash.lift (rec ()) fun
      | .fail hf => Squash.mk (.fail hf)
      | .empty ht => Squash.mk (.tab (FlatTrueTab.singleton hkey e c ht) ht)
      | .tab t ht => Squash.mk (.tab (t.insert hkey e c ht) ht)
  | .tab t =>
    let idx := FlatTrueTab.probeIdx t.slots t.mask t.hmask hkey c (t.mask + 1) hkey.toUSize
    if hlt : idx ≤ t.mask then
      have hlt' : idx.toNat < t.slots.size := by
        have := USize.le_iff_toNat_le.mp hlt
        have := t.hmask
        omega
      match t.slots[idx]'hlt' with
      | .occ _ node depth eq =>
        if hd : depth = c then
          match Expr.ptrDec node e with
          | isTrue hn => Squash.mk (.tab t (by rw [← hn, ← hd, eq]))
          | isFalse _ =>
            Squash.lift (rec ()) fun
              | .fail hf => Squash.mk (.fail hf)
              | .empty ht => Squash.mk (.tab (FlatTrueTab.singleton hkey e c ht) ht)
              | .tab t' ht => Squash.mk (.tab (t'.insert hkey e c ht) ht)
        else
          Squash.lift (rec ()) fun
            | .fail hf => Squash.mk (.fail hf)
            | .empty ht => Squash.mk (.tab (FlatTrueTab.singleton hkey e c ht) ht)
            | .tab t' ht => Squash.mk (.tab (t'.insert hkey e c ht) ht)
      | .empty =>
        Squash.lift (rec ()) fun
          | .fail hf => Squash.mk (.fail hf)
          | .empty ht => Squash.mk (.tab (FlatTrueTab.singleton hkey e c ht) ht)
          | .tab t' ht => Squash.mk (.tab (t'.insert hkey e c ht) ht)
    else
      Squash.lift (rec ()) fun
        | .fail hf => Squash.mk (.fail hf)
        | .empty ht => Squash.mk (.tab (FlatTrueTab.singleton hkey e c ht) ht)
        | .tab t' ht => Squash.mk (.tab (t'.insert hkey e c ht) ht)

/-- Extract the boolean decision from a `BoolSt` walk. -/
@[inline] def resBoolSt {s : Expr md → Nat → Bool} {e : Expr md} {c : Nat}
    (st : Squash (BoolSt s e c)) : Bool :=
  Quotient.lift (fun
    | .fail _ => false
    | .empty _ => true
    | .tab _ _ => true)
    (fun p q _ => by
      rcases p with h1 | h1 | ⟨_, h1⟩ <;> rcases q with h2 | h2 | ⟨_, h2⟩ <;>
        first | rfl | exact absurd (h1.symm.trans h2) (by decide)) st

theorem resBoolSt_eq {s : Expr md → Nat → Bool} {e : Expr md} {c : Nat}
    (st : Squash (BoolSt s e c)) : resBoolSt st = s e c := by
  induction st using Quotient.ind with
  | _ p =>
    cases p with
    | fail h => exact h.symm
    | empty h => exact h.symm
    | tab _ h => exact h.symm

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

/-- Zero-memo, zero-`Prod` bare-`Bool` descent for small terms in `wscopedBC`. -/
@[specialize md] def wscopedBDirect (e : @& Expr md) (d : Nat) : Bool :=
  if e.fvarB == 0 then true else
  match e with
  | .bvar .. | .sort .. | .const .. | .lit .. => true
  | .fvar idx ty .. => idx < d && wscopedBDirect ty idx
  | .app f a .. => wscopedBDirect f d && wscopedBDirect a d
  | .lam ty body _ .. | .forallE ty body _ .. => wscopedBDirect ty d && wscopedBDirect body d
  | .letE ty val body _ => wscopedBDirect ty d && wscopedBDirect val d && wscopedBDirect body d
  | .proj _ _ sub .. => wscopedBDirect sub d

theorem wscopedBDirect_eq : ∀ (e : Expr md) (d : Nat), wscopedBDirect e d = wscopedBP e d := by
  intro e
  induction e with
  | fvar idx ty iht =>
    intro d; rw [wscopedBDirect, wscopedBP]; split
    · rfl
    · simp only [iht]
  | app f a ihf iha =>
    intro d; rw [wscopedBDirect, wscopedBP]; split
    · rfl
    · simp only [ihf, iha]
  | lam ty b m iht ihb =>
    intro d; rw [wscopedBDirect, wscopedBP]; split
    · rfl
    · simp only [iht, ihb]
  | forallE ty b m iht ihb =>
    intro d; rw [wscopedBDirect, wscopedBP]; split
    · rfl
    · simp only [iht, ihb]
  | letE ty val b l iht ihv ihb =>
    intro d; rw [wscopedBDirect, wscopedBP]; split
    · rfl
    · simp only [iht, ihv, ihb]
  | proj s i sub ih =>
    intro d; rw [wscopedBDirect, wscopedBP]; split
    · rfl
    · simp only [ih]
  | _ =>
    intro d; rw [wscopedBDirect, wscopedBP]

/-- Child step of `wscopedBSt`: zero-`Prod` `BoolSt` + `FlatTrueTab`. -/
@[inline] def enterWSSt (e : @& Expr md) (d : Nat) (memo : TrueMemo (md := md) wscopedBP)
    (rec : (hcut : (e.fvarB == 0) = false) → Squash (BoolSt wscopedBP e d)) :
    Squash (BoolSt wscopedBP e d) :=
  match hcut : e.fvarB == 0 with
  | true => Squash.mk (BoolSt.ofMemo memo (wscopedBP_cut hcut))
  | false =>
    if !isCompoundF e then rec hcut
    else withExcl e fun excl =>
      if excl then rec hcut else memo.shared e d fun _ => rec hcut

/-- Zero-`Prod` `BoolSt` DAG walk for `wscopedBC`. -/
@[specialize md] def wscopedBSt (memo : TrueMemo (md := md) wscopedBP) (e : @& Expr md) (d : Nat)
    (hcut : (e.fvarB == 0) = false) : Squash (BoolSt wscopedBP e d) :=
  match e with
  | .bvar .. => Squash.mk (BoolSt.ofMemo memo (by rw [wscopedBP]; simp [hcut]))
  | .sort .. => Squash.mk (BoolSt.ofMemo memo (by rw [wscopedBP]; simp [hcut]))
  | .const .. => Squash.mk (BoolSt.ofMemo memo (by rw [wscopedBP]; simp [hcut]))
  | .lit .. => Squash.mk (BoolSt.ofMemo memo (by rw [wscopedBP]; simp [hcut]))
  | .fvar idx ty .. =>
    if hidx : idx < d then
      BoolSt.map (enterWSSt ty idx memo (wscopedBSt memo ty idx))
        (fun ht => by rw [wscopedBP]; simp [hcut, hidx, ht])
        (fun ht => by rw [wscopedBP]; simp [hcut, hidx, ht])
    else
      Squash.mk (.fail (by rw [wscopedBP]; simp [hcut, hidx]))
  | .app f a .. =>
    BoolSt.andThen (enterWSSt f d memo (wscopedBSt memo f d))
      (fun hf => by rw [wscopedBP]; simp [hcut, hf])
      fun hf memo =>
    BoolSt.map (enterWSSt a d memo (wscopedBSt memo a d))
      (fun ha => by rw [wscopedBP]; simp [hcut, hf, ha])
      (fun ha => by rw [wscopedBP]; simp [hcut, hf, ha])
  | .lam ty body _ .. =>
    BoolSt.andThen (enterWSSt ty d memo (wscopedBSt memo ty d))
      (fun ht => by rw [wscopedBP]; simp [hcut, ht])
      fun ht memo =>
    BoolSt.map (enterWSSt body d memo (wscopedBSt memo body d))
      (fun hb => by rw [wscopedBP]; simp [hcut, ht, hb])
      (fun hb => by rw [wscopedBP]; simp [hcut, ht, hb])
  | .forallE ty body _ .. =>
    BoolSt.andThen (enterWSSt ty d memo (wscopedBSt memo ty d))
      (fun ht => by rw [wscopedBP]; simp [hcut, ht])
      fun ht memo =>
    BoolSt.map (enterWSSt body d memo (wscopedBSt memo body d))
      (fun hb => by rw [wscopedBP]; simp [hcut, ht, hb])
      (fun hb => by rw [wscopedBP]; simp [hcut, ht, hb])
  | .letE ty val body _ =>
    BoolSt.andThen (enterWSSt ty d memo (wscopedBSt memo ty d))
      (fun ht => by rw [wscopedBP]; simp [hcut, ht])
      fun ht memo =>
    BoolSt.andThen (enterWSSt val d memo (wscopedBSt memo val d))
      (fun hv => by rw [wscopedBP]; simp [hcut, ht, hv])
      fun hv memo =>
    BoolSt.map (enterWSSt body d memo (wscopedBSt memo body d))
      (fun hb => by rw [wscopedBP]; simp [hcut, ht, hv, hb])
      (fun hb => by rw [wscopedBP]; simp [hcut, ht, hv, hb])
  | .proj _ _ sub .. =>
    BoolSt.map (enterWSSt sub d memo (wscopedBSt memo sub d))
      (fun hs => by rw [wscopedBP]; simp [hcut, hs])
      (fun hs => by rw [wscopedBP]; simp [hcut, hs])

@[inline, specialize md] def wscopedBDispatch (e : @& Expr md) (d : Nat)
    (hcut : (e.fvarB == 0) = false) : Bool :=
  if hasSmallLiveFVar0U e smallWalkBudget != 0 then
    wscopedBDirect e d
  else
    resBoolSt (wscopedBSt .empty e d hcut)

theorem wscopedBDispatch_eq (e : Expr md) (d : Nat) (hcut : (e.fvarB == 0) = false) :
    wscopedBDispatch e d hcut = wscopedBP e d := by
  unfold wscopedBDispatch
  split
  · exact wscopedBDirect_eq e d
  · exact resBoolSt_eq _

/-- The cached `Expr.wscopedB d`: cutoff, small-tree direct fast path,
else zero-`Prod` `BoolSt` DAG walk. -/
@[specialize md] def wscopedBC (d : Nat) (e : @& Expr md) : Bool :=
  match hcut : e.fvarB == 0 with
  | true => true
  | false => resBool (M := Unit) (Squash.mk (⟨wscopedBDispatch e d hcut,
      wscopedBDispatch_eq e d hcut⟩, ()))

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

/-- Zero-memo, zero-`Prod` bare-`Bool` descent for small terms in `leavesSubC`. -/
@[specialize md] def leavesSubDirect (bl : @& List (Nat × Expr md)) (e : @& Expr md) : Bool :=
  if e.fvarB == 0 then true else
  match e with
  | .bvar .. | .sort .. | .const .. | .lit .. => true
  | .fvar idx ty .. => leafMem bl idx ty && leavesSubDirect bl ty
  | .app f a .. => leavesSubDirect bl f && leavesSubDirect bl a
  | .lam ty body _ .. | .forallE ty body _ .. =>
    leavesSubDirect bl ty && leavesSubDirect bl body
  | .letE ty val body _ =>
    leavesSubDirect bl ty && leavesSubDirect bl val && leavesSubDirect bl body
  | .proj _ _ sub .. => leavesSubDirect bl sub

theorem leavesSubDirect_eq (bl : List (Nat × Expr md)) : ∀ (e : Expr md),
    leavesSubDirect bl e = leavesSubP bl e := by
  intro e
  induction e with
  | fvar idx ty iht =>
    rw [leavesSubDirect, leavesSubP]; split
    · rfl
    · simp only [iht]
  | app f a ihf iha =>
    rw [leavesSubDirect, leavesSubP]; split
    · rfl
    · simp only [ihf, iha]
  | lam ty b m iht ihb =>
    rw [leavesSubDirect, leavesSubP]; split
    · rfl
    · simp only [iht, ihb]
  | forallE ty b m iht ihb =>
    rw [leavesSubDirect, leavesSubP]; split
    · rfl
    · simp only [iht, ihb]
  | letE ty val b l iht ihv ihb =>
    rw [leavesSubDirect, leavesSubP]; split
    · rfl
    · simp only [iht, ihv, ihb]
  | proj s i sub ih =>
    rw [leavesSubDirect, leavesSubP]; split
    · rfl
    · simp only [ih]
  | _ =>
    rw [leavesSubDirect, leavesSubP]

/-- Child step of `leavesSubSt`: zero-`Prod` `BoolSt` + `FlatTrueTab`. -/
@[inline] def enterLSubSt (bl : @& List (Nat × Expr md)) (e : @& Expr md)
    (memo : TrueMemo (fun e _ => leavesSubP bl e))
    (rec : (hcut : (e.fvarB == 0) = false) →
      Squash (BoolSt (fun e _ => leavesSubP bl e) e 0)) :
    Squash (BoolSt (fun e _ => leavesSubP bl e) e 0) :=
  match hcut : e.fvarB == 0 with
  | true => Squash.mk (BoolSt.ofMemo memo (leavesSubP_cut hcut))
  | false =>
    if !isCompoundF e then rec hcut
    else withExcl e fun excl =>
      if excl then rec hcut else memo.shared e 0 fun _ => rec hcut

/-- Zero-`Prod` `BoolSt` DAG walk for `leavesSubC`. -/
@[specialize md] def leavesSubSt (bl : @& List (Nat × Expr md))
    (memo : TrueMemo (fun e _ => leavesSubP bl e)) (e : @& Expr md)
    (hcut : (e.fvarB == 0) = false) :
    Squash (BoolSt (fun e _ => leavesSubP bl e) e 0) :=
  match e with
  | .bvar .. => Squash.mk (BoolSt.ofMemo memo (by rw [leavesSubP]; simp [hcut]))
  | .sort .. => Squash.mk (BoolSt.ofMemo memo (by rw [leavesSubP]; simp [hcut]))
  | .const .. => Squash.mk (BoolSt.ofMemo memo (by rw [leavesSubP]; simp [hcut]))
  | .lit .. => Squash.mk (BoolSt.ofMemo memo (by rw [leavesSubP]; simp [hcut]))
  | .fvar idx ty .. =>
    if hlm : leafMem bl idx ty = true then
      BoolSt.map (enterLSubSt bl ty memo (leavesSubSt bl memo ty))
        (fun ht => by rw [leavesSubP]; simp [hcut, hlm, ht])
        (fun ht => by rw [leavesSubP]; simp [hcut, hlm, ht])
    else
      Squash.mk (.fail (by rw [leavesSubP]; simp [hcut, hlm]))
  | .app f a .. =>
    BoolSt.andThen (enterLSubSt bl f memo (leavesSubSt bl memo f))
      (fun hf => by rw [leavesSubP]; simp [hcut, hf])
      fun hf memo =>
    BoolSt.map (enterLSubSt bl a memo (leavesSubSt bl memo a))
      (fun ha => by rw [leavesSubP]; simp [hcut, hf, ha])
      (fun ha => by rw [leavesSubP]; simp [hcut, hf, ha])
  | .lam ty body _ .. =>
    BoolSt.andThen (enterLSubSt bl ty memo (leavesSubSt bl memo ty))
      (fun ht => by rw [leavesSubP]; simp [hcut, ht])
      fun ht memo =>
    BoolSt.map (enterLSubSt bl body memo (leavesSubSt bl memo body))
      (fun hb => by rw [leavesSubP]; simp [hcut, ht, hb])
      (fun hb => by rw [leavesSubP]; simp [hcut, ht, hb])
  | .forallE ty body _ .. =>
    BoolSt.andThen (enterLSubSt bl ty memo (leavesSubSt bl memo ty))
      (fun ht => by rw [leavesSubP]; simp [hcut, ht])
      fun ht memo =>
    BoolSt.map (enterLSubSt bl body memo (leavesSubSt bl memo body))
      (fun hb => by rw [leavesSubP]; simp [hcut, ht, hb])
      (fun hb => by rw [leavesSubP]; simp [hcut, ht, hb])
  | .letE ty val body _ =>
    BoolSt.andThen (enterLSubSt bl ty memo (leavesSubSt bl memo ty))
      (fun ht => by rw [leavesSubP]; simp [hcut, ht])
      fun ht memo =>
    BoolSt.andThen (enterLSubSt bl val memo (leavesSubSt bl memo val))
      (fun hv => by rw [leavesSubP]; simp [hcut, ht, hv])
      fun hv memo =>
    BoolSt.map (enterLSubSt bl body memo (leavesSubSt bl memo body))
      (fun hb => by rw [leavesSubP]; simp [hcut, ht, hv, hb])
      (fun hb => by rw [leavesSubP]; simp [hcut, ht, hv, hb])
  | .proj _ _ sub .. =>
    BoolSt.map (enterLSubSt bl sub memo (leavesSubSt bl memo sub))
      (fun hs => by rw [leavesSubP]; simp [hcut, hs])
      (fun hs => by rw [leavesSubP]; simp [hcut, hs])

@[inline, specialize md] def leavesSubDispatch (bl : @& List (Nat × Expr md)) (e : @& Expr md)
    (hcut : (e.fvarB == 0) = false) : Bool :=
  if hasSmallLiveFVar0U e smallWalkBudget != 0 then
    leavesSubDirect bl e
  else
    resBoolSt (leavesSubSt bl .empty e hcut)

theorem leavesSubDispatch_eq (bl : List (Nat × Expr md)) (e : Expr md)
    (hcut : (e.fvarB == 0) = false) :
    leavesSubDispatch bl e hcut = leavesSubP bl e := by
  unfold leavesSubDispatch
  split
  · exact leavesSubDirect_eq bl e
  · exact resBoolSt_eq _

/-- The cached leaf-subset test: cutoff, small-tree direct fast path,
else zero-`Prod` `BoolSt` DAG walk. -/
@[specialize md] def leavesSubC (bl : @& List (Nat × Expr md)) (e : @& Expr md) : Bool :=
  match hcut : e.fvarB == 0 with
  | true => true
  | false => resBool (M := Unit) (Squash.mk (⟨leavesSubDispatch bl e hcut,
      leavesSubDispatch_eq bl e hcut⟩, ()))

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

/-- Check whether `ps = [i, i + 1, ..., i + len - 1]`, returning `some (i + len)` if so.
In particular `paramsRangeLen? params 0 = some k` iff `params = [0, 1, ..., k - 1]`
(true for 100% of `.anon` declarations). -/
def paramsRangeLen? : @& List LevelParam → Nat → Option Nat
  | [], k => some k
  | p :: ps, k => if p == k then paramsRangeLen? ps (k + 1) else none

/-- Boolean check that `ps = [i, i + 1, ..., i + ps.length - 1]`. -/
@[inline] def paramsIsRange (ps : @& List LevelParam) (i : Nat) : Bool :=
  (paramsRangeLen? ps i).isSome

private theorem paramsRangeLen?_le : ∀ (ps : List LevelParam) (lo hi : Nat),
    paramsRangeLen? ps lo = some hi → lo ≤ hi
  | [], lo, hi, h => by simp [paramsRangeLen?] at h; omega
  | p :: ps, lo, hi, h => by
    rw [paramsRangeLen?] at h
    split at h
    · have := paramsRangeLen?_le ps (lo + 1) hi h; omega
    · cases h

private theorem paramsRangeLen?_mem : ∀ (ps : List LevelParam) (lo hi : Nat),
    paramsRangeLen? ps lo = some hi →
    ∀ (p : Nat), ps.contains p = decide (lo ≤ p ∧ p < hi)
  | [], lo, hi, h, p => by
    simp only [paramsRangeLen?, Option.some.injEq] at h
    subst h
    simp
  | a :: ps, lo, hi, h, p => by
    rw [paramsRangeLen?] at h
    split at h
    · rename_i heq
      have halo : a = lo := by simpa using heq
      subst halo
      have hle := paramsRangeLen?_le ps (a + 1) hi h
      have ih := paramsRangeLen?_mem ps (a + 1) hi h p
      rw [List.contains_cons, ih]
      by_cases hpa : p = a
      · subst hpa
        have hlt : p < hi := by omega
        simp [hlt]
      · have hpa' : (p == a) = false := by simpa [beq_eq_false_iff_ne] using hpa
        rw [hpa', Bool.false_or]
        by_cases hlt : a + 1 ≤ p ∧ p < hi
        · have hlt' : a ≤ p ∧ p < hi := ⟨Nat.le_of_succ_le hlt.1, hlt.2⟩
          simp [hlt, hlt']
        · have hlt' : ¬ (a ≤ p ∧ p < hi) := fun ⟨h1, h2⟩ =>
            hlt ⟨Nat.lt_of_le_of_ne h1 (Ne.symm hpa), h2⟩
          simp [hlt, hlt']
    · cases h

private theorem paramsRangeLen?_zero_contains {params : List LevelParam} {k : Nat}
    (h : paramsRangeLen? params 0 = some k) (p : LevelParam) :
    params.contains p = decide (p < k) := by
  rw [paramsRangeLen?_mem params 0 k h p]
  simp

private theorem allParamsDefined_of_not_hasParamData (params : List LevelParam) :
    ∀ u : Level, u.hasParamData = false → Level.allParamsDefined params u = true
  | .zero, _ => rfl
  | .param _, h => Bool.noConfusion h
  | .succ a, h => allParamsDefined_of_not_hasParamData params a h
  | .max a b, h => by
    have hab : a.hasParamData = false ∧ b.hasParamData = false := by
      simpa [Level.hasParamData] using h
    simp only [Level.allParamsDefined,
      allParamsDefined_of_not_hasParamData params a hab.1,
      allParamsDefined_of_not_hasParamData params b hab.2, Bool.and_self]
  | .imax a b, h => by
    have hab : a.hasParamData = false ∧ b.hasParamData = false := by
      simpa [Level.hasParamData] using h
    simp only [Level.allParamsDefined,
      allParamsDefined_of_not_hasParamData params a hab.1,
      allParamsDefined_of_not_hasParamData params b hab.2, Bool.and_self]

/-- O(1)-per-parameter level definedness when `params = [0, 1, ..., k - 1]`,
with an O(1) `!u.hasParamData` cutoff for closed ground levels. -/
def levelAllParamsLt (k : Nat) (u : @& Level) : Bool :=
  if !u.hasParamData then true else
  match u with
  | .zero => true
  | .succ a => levelAllParamsLt k a
  | .max a b | .imax a b => levelAllParamsLt k a && levelAllParamsLt k b
  | .param n => decide (n < k)

theorem levelAllParamsLt_eq {params : List LevelParam} {k : Nat}
    (h : paramsRangeLen? params 0 = some k) :
    ∀ u : Level, levelAllParamsLt k u = Level.allParamsDefined params u
  | .zero => rfl
  | .param n => by
    simp only [levelAllParamsLt, Level.hasParamData, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, Level.allParamsDefined, paramsRangeLen?_zero_contains h]
  | .succ a => by
    rw [levelAllParamsLt]
    split
    · rename_i hnp
      exact (allParamsDefined_of_not_hasParamData params (.succ a) (by simpa using hnp)).symm
    · rw [Level.allParamsDefined, levelAllParamsLt_eq h a]
  | .max a b => by
    rw [levelAllParamsLt]
    split
    · rename_i hnp
      exact (allParamsDefined_of_not_hasParamData params (.max a b) (by simpa using hnp)).symm
    · rw [Level.allParamsDefined, levelAllParamsLt_eq h a, levelAllParamsLt_eq h b]
  | .imax a b => by
    rw [levelAllParamsLt]
    split
    · rename_i hnp
      exact (allParamsDefined_of_not_hasParamData params (.imax a b) (by simpa using hnp)).symm
    · rw [Level.allParamsDefined, levelAllParamsLt_eq h a, levelAllParamsLt_eq h b]

/-- Zero-closure list check for `levelAllParamsLt`. -/
def levelsAllParamsLt (k : Nat) : @& List Level → Bool
  | [] => true
  | u :: us => levelAllParamsLt k u && levelsAllParamsLt k us

theorem levelsAllParamsLt_eq {params : List LevelParam} {k : Nat}
    (h : paramsRangeLen? params 0 = some k) :
    ∀ us : List Level, levelsAllParamsLt k us = us.all (Level.allParamsDefined params)
  | [] => rfl
  | u :: us => by
    rw [levelsAllParamsLt, List.all_cons, levelAllParamsLt_eq h u, levelsAllParamsLt_eq h us]

/-- General level definedness with O(1) `!u.hasParamData` cutoff. -/
def levelAllParamsDef (params : @& List LevelParam) (u : @& Level) : Bool :=
  if !u.hasParamData then true else
  match u with
  | .zero => true
  | .succ a => levelAllParamsDef params a
  | .max a b | .imax a b => levelAllParamsDef params a && levelAllParamsDef params b
  | .param n => params.contains n

theorem levelAllParamsDef_eq (params : List LevelParam) :
    ∀ u : Level, levelAllParamsDef params u = Level.allParamsDefined params u
  | .zero => rfl
  | .param n => by simp [levelAllParamsDef, Level.hasParamData, Level.allParamsDefined]
  | .succ a => by
    rw [levelAllParamsDef]; split
    · rename_i hnp
      exact (allParamsDefined_of_not_hasParamData params (.succ a) (by simpa using hnp)).symm
    · rw [Level.allParamsDefined, levelAllParamsDef_eq params a]
  | .max a b => by
    rw [levelAllParamsDef]; split
    · rename_i hnp
      exact (allParamsDefined_of_not_hasParamData params (.max a b) (by simpa using hnp)).symm
    · rw [Level.allParamsDefined, levelAllParamsDef_eq params a, levelAllParamsDef_eq params b]
  | .imax a b => by
    rw [levelAllParamsDef]; split
    · rename_i hnp
      exact (allParamsDefined_of_not_hasParamData params (.imax a b) (by simpa using hnp)).symm
    · rw [Level.allParamsDefined, levelAllParamsDef_eq params a, levelAllParamsDef_eq params b]

/-- Zero-closure list check for `levelAllParamsDef`. -/
def levelsAllParamsDef (params : @& List LevelParam) : @& List Level → Bool
  | [] => true
  | u :: us => levelAllParamsDef params u && levelsAllParamsDef params us

theorem levelsAllParamsDef_eq (params : List LevelParam) :
    ∀ us : List Level, levelsAllParamsDef params us = us.all (Level.allParamsDefined params)
  | [] => rfl
  | u :: us => by
    rw [levelsAllParamsDef, List.all_cons, levelAllParamsDef_eq params u,
      levelsAllParamsDef_eq params us]

private theorem pw_paramsDefined_of_not_hasParams (params : List LevelParam) (pw : PropWhen)
    (h : pw.hasParams = false) : pw.paramsDefined params = true := by
  revert h
  refine pw.casesZ (motive := fun w => w.hasParams = false → w.paramsDefined params = true)
    (fun _ => by simp) (fun ps h => ?_)
  rw [PropWhen.hasParams_ifAllZero] at h
  have he : ps = [] := List.isEmpty_iff.mp (by simpa using h)
  subst he; simp

@[inline] def pwParamsDefinedFast (params : @& List LevelParam) (pw : @& PropWhen) : Bool :=
  if !pw.hasParams then true else pw.paramsDefined params

theorem pwParamsDefinedFast_eq (params : List LevelParam) (pw : PropWhen) :
    pwParamsDefinedFast params pw = pw.paramsDefined params := by
  unfold pwParamsDefinedFast
  cases h : pw.hasParams
  · simp [pw_paramsDefined_of_not_hasParams params pw h]
  · simp

/-- Zero-memo, zero-`Prod` bare-`Bool` descent for small terms when `params = [0..k-1]`. -/
@[specialize md] def allLevelParamsDefinedLtDirect (params : @& List LevelParam) (k : Nat)
    (e : @& Expr md) : Bool :=
  if e.hasLP then
    match e with
    | .bvar .. | .lit .. => true
    | .sort u .. => levelAllParamsLt k u
    | .const _ us .. => levelsAllParamsLt k us
    | .fvar _ ty .. => allLevelParamsDefinedLtDirect params k ty
    | .app f a .. =>
      allLevelParamsDefinedLtDirect params k f && allLevelParamsDefinedLtDirect params k a
    | .lam ty body m .. | .forallE ty body m .. =>
      allLevelParamsDefinedLtDirect params k ty && allLevelParamsDefinedLtDirect params k body
        && pwParamsDefinedFast params m.pw
    | .letE ty val body _ =>
      allLevelParamsDefinedLtDirect params k ty && allLevelParamsDefinedLtDirect params k val
        && allLevelParamsDefinedLtDirect params k body
    | .proj _ _ sub .. => allLevelParamsDefinedLtDirect params k sub
  else true

theorem allLevelParamsDefinedLtDirect_eq {params : List LevelParam} {k : Nat}
    (h : paramsRangeLen? params 0 = some k) :
    ∀ (e : Expr md), allLevelParamsDefinedLtDirect params k e = allLevelParamsDefinedP params e := by
  intro e
  induction e with
  | sort u =>
    rw [allLevelParamsDefinedLtDirect, allLevelParamsDefinedP]; split
    · exact levelAllParamsLt_eq h u
    · rfl
  | const _ us =>
    rw [allLevelParamsDefinedLtDirect, allLevelParamsDefinedP]; split
    · exact levelsAllParamsLt_eq h us
    · rfl
  | fvar _ ty iht =>
    rw [allLevelParamsDefinedLtDirect, allLevelParamsDefinedP]; split
    · exact iht
    · rfl
  | app f a ihf iha =>
    rw [allLevelParamsDefinedLtDirect, allLevelParamsDefinedP]; split
    · rw [ihf, iha]
    · rfl
  | lam ty b m iht ihb =>
    rw [allLevelParamsDefinedLtDirect, allLevelParamsDefinedP]; split
    · rw [iht, ihb, pwParamsDefinedFast_eq]
    · rfl
  | forallE ty b m iht ihb =>
    rw [allLevelParamsDefinedLtDirect, allLevelParamsDefinedP]; split
    · rw [iht, ihb, pwParamsDefinedFast_eq]
    · rfl
  | letE ty val b _ iht ihv ihb =>
    rw [allLevelParamsDefinedLtDirect, allLevelParamsDefinedP]; split
    · rw [iht, ihv, ihb]
    · rfl
  | proj _ _ sub ih =>
    rw [allLevelParamsDefinedLtDirect, allLevelParamsDefinedP]; split
    · exact ih
    · rfl
  | _ =>
    rw [allLevelParamsDefinedLtDirect, allLevelParamsDefinedP]

/-- Zero-memo, zero-`Prod` bare-`Bool` descent for small terms (general `params`). -/
@[specialize md] def allLevelParamsDefinedDirect (params : @& List LevelParam)
    (e : @& Expr md) : Bool :=
  if e.hasLP then
    match e with
    | .bvar .. | .lit .. => true
    | .sort u .. => levelAllParamsDef params u
    | .const _ us .. => levelsAllParamsDef params us
    | .fvar _ ty .. => allLevelParamsDefinedDirect params ty
    | .app f a .. =>
      allLevelParamsDefinedDirect params f && allLevelParamsDefinedDirect params a
    | .lam ty body m .. | .forallE ty body m .. =>
      allLevelParamsDefinedDirect params ty && allLevelParamsDefinedDirect params body
        && pwParamsDefinedFast params m.pw
    | .letE ty val body _ =>
      allLevelParamsDefinedDirect params ty && allLevelParamsDefinedDirect params val
        && allLevelParamsDefinedDirect params body
    | .proj _ _ sub .. => allLevelParamsDefinedDirect params sub
  else true

theorem allLevelParamsDefinedDirect_eq (params : List LevelParam) :
    ∀ (e : Expr md), allLevelParamsDefinedDirect params e = allLevelParamsDefinedP params e := by
  intro e
  induction e with
  | sort u =>
    rw [allLevelParamsDefinedDirect, allLevelParamsDefinedP]; split
    · exact levelAllParamsDef_eq params u
    · rfl
  | const _ us =>
    rw [allLevelParamsDefinedDirect, allLevelParamsDefinedP]; split
    · exact levelsAllParamsDef_eq params us
    · rfl
  | fvar _ ty iht =>
    rw [allLevelParamsDefinedDirect, allLevelParamsDefinedP]; split
    · exact iht
    · rfl
  | app f a ihf iha =>
    rw [allLevelParamsDefinedDirect, allLevelParamsDefinedP]; split
    · rw [ihf, iha]
    · rfl
  | lam ty b m iht ihb =>
    rw [allLevelParamsDefinedDirect, allLevelParamsDefinedP]; split
    · rw [iht, ihb, pwParamsDefinedFast_eq]
    · rfl
  | forallE ty b m iht ihb =>
    rw [allLevelParamsDefinedDirect, allLevelParamsDefinedP]; split
    · rw [iht, ihb, pwParamsDefinedFast_eq]
    · rfl
  | letE ty val b _ iht ihv ihb =>
    rw [allLevelParamsDefinedDirect, allLevelParamsDefinedP]; split
    · rw [iht, ihv, ihb]
    · rfl
  | proj _ _ sub ih =>
    rw [allLevelParamsDefinedDirect, allLevelParamsDefinedP]; split
    · exact ih
    · rfl
  | _ =>
    rw [allLevelParamsDefinedDirect, allLevelParamsDefinedP]

/-- Non-compound child of `allLevelParamsDefinedLtSt` using O(1) `n < k`. -/
@[inline] def leafLPDLt (params : @& List LevelParam) (k : Nat)
    (hrange : paramsRangeLen? params 0 = some k) (e : @& Expr md)
    (hcut : e.hasLP = true) (hc : (!isCompoundF e) = true) :
    { r : Bool // r = allLevelParamsDefinedP params e } :=
  match e with
  | .bvar .. => ⟨true, by rw [allLevelParamsDefinedP]; simp [hcut]⟩
  | .lit .. => ⟨true, by rw [allLevelParamsDefinedP]; simp [hcut]⟩
  | .sort u .. =>
    ⟨levelAllParamsLt k u, by rw [allLevelParamsDefinedP]; simp [hcut, levelAllParamsLt_eq hrange]⟩
  | .const _ us .. =>
    ⟨levelsAllParamsLt k us, by rw [allLevelParamsDefinedP]; simp [hcut, levelsAllParamsLt_eq hrange]⟩
  | .fvar .. | .app .. | .lam .. | .forallE .. | .letE .. | .proj .. =>
    absurd hc (by simp [isCompoundF])

@[inline] def enterLPDLtSt (params : @& List LevelParam) (k : Nat)
    (hrange : paramsRangeLen? params 0 = some k) (e : @& Expr md)
    (memo : TrueMemo (md := md) (fun e _ => allLevelParamsDefinedP params e))
    (rec : (hcut : e.hasLP = true) →
      Squash (BoolSt (fun e _ => allLevelParamsDefinedP params e) e 0)) :
    Squash (BoolSt (fun e _ => allLevelParamsDefinedP params e) e 0) :=
  if hcut : e.hasLP = true then
    if hc : !isCompoundF e then
      match leafLPDLt params k hrange e hcut hc with
      | ⟨true, hr⟩ => Squash.mk (BoolSt.ofMemo memo hr.symm)
      | ⟨false, hr⟩ => Squash.mk (.fail hr.symm)
    else withExcl e fun excl =>
      if excl then rec hcut else memo.shared e 0 fun _ => rec hcut
  else Squash.mk (BoolSt.ofMemo memo (allLevelParamsDefinedP_cut hcut))

/-- Zero-`Prod` `BoolSt` DAG walk for `allLevelParamsDefinedC` when `params = [0..k-1]`. -/
@[specialize md] def allLevelParamsDefinedLtSt (params : @& List LevelParam) (k : Nat)
    (hrange : paramsRangeLen? params 0 = some k)
    (memo : TrueMemo (md := md) (fun e _ => allLevelParamsDefinedP params e)) (e : @& Expr md)
    (hcut : e.hasLP = true) :
    Squash (BoolSt (fun e _ => allLevelParamsDefinedP params e) e 0) :=
  match e with
  | .fvar _ ty .. =>
    BoolSt.map (enterLPDLtSt params k hrange ty memo (allLevelParamsDefinedLtSt params k hrange memo ty))
      (fun ht => by rw [allLevelParamsDefinedP]; simp [hcut, ht])
      (fun ht => by rw [allLevelParamsDefinedP]; simp [hcut, ht])
  | .app f a .. =>
    BoolSt.andThen (enterLPDLtSt params k hrange f memo (allLevelParamsDefinedLtSt params k hrange memo f))
      (fun hf => by rw [allLevelParamsDefinedP]; simp [hcut, hf])
      fun hf memo =>
    BoolSt.map (enterLPDLtSt params k hrange a memo (allLevelParamsDefinedLtSt params k hrange memo a))
      (fun ha => by rw [allLevelParamsDefinedP]; simp [hcut, hf, ha])
      (fun ha => by rw [allLevelParamsDefinedP]; simp [hcut, hf, ha])
  | .lam ty body m .. =>
    BoolSt.andThen (enterLPDLtSt params k hrange ty memo (allLevelParamsDefinedLtSt params k hrange memo ty))
      (fun ht => by rw [allLevelParamsDefinedP]; simp [hcut, ht])
      fun ht memo =>
    BoolSt.andThen (enterLPDLtSt params k hrange body memo (allLevelParamsDefinedLtSt params k hrange memo body))
      (fun hb => by rw [allLevelParamsDefinedP]; simp [hcut, ht, hb])
      fun hb memo =>
    if hpw : pwParamsDefinedFast params m.pw = true then
      Squash.mk (BoolSt.ofMemo memo (by
        rw [allLevelParamsDefinedP]; simp [hcut, ht, hb, ← pwParamsDefinedFast_eq, hpw]))
    else
      Squash.mk (.fail (by
        have hf : pwParamsDefinedFast params m.pw = false := Bool.eq_false_iff.mpr hpw
        rw [allLevelParamsDefinedP]; simp [hcut, ht, hb, ← pwParamsDefinedFast_eq, hf]))
  | .forallE ty body m .. =>
    BoolSt.andThen (enterLPDLtSt params k hrange ty memo (allLevelParamsDefinedLtSt params k hrange memo ty))
      (fun ht => by rw [allLevelParamsDefinedP]; simp [hcut, ht])
      fun ht memo =>
    BoolSt.andThen (enterLPDLtSt params k hrange body memo (allLevelParamsDefinedLtSt params k hrange memo body))
      (fun hb => by rw [allLevelParamsDefinedP]; simp [hcut, ht, hb])
      fun hb memo =>
    if hpw : pwParamsDefinedFast params m.pw = true then
      Squash.mk (BoolSt.ofMemo memo (by
        rw [allLevelParamsDefinedP]; simp [hcut, ht, hb, ← pwParamsDefinedFast_eq, hpw]))
    else
      Squash.mk (.fail (by
        have hf : pwParamsDefinedFast params m.pw = false := Bool.eq_false_iff.mpr hpw
        rw [allLevelParamsDefinedP]; simp [hcut, ht, hb, ← pwParamsDefinedFast_eq, hf]))
  | .letE ty val body _ =>
    BoolSt.andThen (enterLPDLtSt params k hrange ty memo (allLevelParamsDefinedLtSt params k hrange memo ty))
      (fun ht => by rw [allLevelParamsDefinedP]; simp [hcut, ht])
      fun ht memo =>
    BoolSt.andThen (enterLPDLtSt params k hrange val memo (allLevelParamsDefinedLtSt params k hrange memo val))
      (fun hv => by rw [allLevelParamsDefinedP]; simp [hcut, ht, hv])
      fun hv memo =>
    BoolSt.map (enterLPDLtSt params k hrange body memo (allLevelParamsDefinedLtSt params k hrange memo body))
      (fun hb => by rw [allLevelParamsDefinedP]; simp [hcut, ht, hv, hb])
      (fun hb => by rw [allLevelParamsDefinedP]; simp [hcut, ht, hv, hb])
  | .proj _ _ sub .. =>
    BoolSt.map (enterLPDLtSt params k hrange sub memo (allLevelParamsDefinedLtSt params k hrange memo sub))
      (fun hs => by rw [allLevelParamsDefinedP]; simp [hcut, hs])
      (fun hs => by rw [allLevelParamsDefinedP]; simp [hcut, hs])
  | .bvar i =>
    match leafLPDLt params k hrange (.bvar i) hcut rfl with
    | ⟨true, hr⟩ => Squash.mk (BoolSt.ofMemo memo hr.symm)
    | ⟨false, hr⟩ => Squash.mk (.fail hr.symm)
  | .lit l =>
    match leafLPDLt params k hrange (.lit l) hcut rfl with
    | ⟨true, hr⟩ => Squash.mk (BoolSt.ofMemo memo hr.symm)
    | ⟨false, hr⟩ => Squash.mk (.fail hr.symm)
  | .sort u =>
    match leafLPDLt params k hrange (.sort u) hcut rfl with
    | ⟨true, hr⟩ => Squash.mk (BoolSt.ofMemo memo hr.symm)
    | ⟨false, hr⟩ => Squash.mk (.fail hr.symm)
  | .const n us =>
    match leafLPDLt params k hrange (.const n us) hcut rfl with
    | ⟨true, hr⟩ => Squash.mk (BoolSt.ofMemo memo hr.symm)
    | ⟨false, hr⟩ => Squash.mk (.fail hr.symm)

@[inline] def enterLPDSt (params : @& List LevelParam) (e : @& Expr md)
    (memo : TrueMemo (md := md) (fun e _ => allLevelParamsDefinedP params e))
    (rec : (hcut : e.hasLP = true) →
      Squash (BoolSt (fun e _ => allLevelParamsDefinedP params e) e 0)) :
    Squash (BoolSt (fun e _ => allLevelParamsDefinedP params e) e 0) :=
  if hcut : e.hasLP = true then
    if hc : !isCompoundF e then
      match leafLPD params e hcut hc with
      | ⟨true, hr⟩ => Squash.mk (BoolSt.ofMemo memo hr.symm)
      | ⟨false, hr⟩ => Squash.mk (.fail hr.symm)
    else withExcl e fun excl =>
      if excl then rec hcut else memo.shared e 0 fun _ => rec hcut
  else Squash.mk (BoolSt.ofMemo memo (allLevelParamsDefinedP_cut hcut))

/-- Zero-`Prod` `BoolSt` DAG walk for `allLevelParamsDefinedC` (general `params`). -/
@[specialize md] def allLevelParamsDefinedSt (params : @& List LevelParam)
    (memo : TrueMemo (md := md) (fun e _ => allLevelParamsDefinedP params e)) (e : @& Expr md)
    (hcut : e.hasLP = true) :
    Squash (BoolSt (fun e _ => allLevelParamsDefinedP params e) e 0) :=
  match e with
  | .fvar _ ty .. =>
    BoolSt.map (enterLPDSt params ty memo (allLevelParamsDefinedSt params memo ty))
      (fun ht => by rw [allLevelParamsDefinedP]; simp [hcut, ht])
      (fun ht => by rw [allLevelParamsDefinedP]; simp [hcut, ht])
  | .app f a .. =>
    BoolSt.andThen (enterLPDSt params f memo (allLevelParamsDefinedSt params memo f))
      (fun hf => by rw [allLevelParamsDefinedP]; simp [hcut, hf])
      fun hf memo =>
    BoolSt.map (enterLPDSt params a memo (allLevelParamsDefinedSt params memo a))
      (fun ha => by rw [allLevelParamsDefinedP]; simp [hcut, hf, ha])
      (fun ha => by rw [allLevelParamsDefinedP]; simp [hcut, hf, ha])
  | .lam ty body m .. =>
    BoolSt.andThen (enterLPDSt params ty memo (allLevelParamsDefinedSt params memo ty))
      (fun ht => by rw [allLevelParamsDefinedP]; simp [hcut, ht])
      fun ht memo =>
    BoolSt.andThen (enterLPDSt params body memo (allLevelParamsDefinedSt params memo body))
      (fun hb => by rw [allLevelParamsDefinedP]; simp [hcut, ht, hb])
      fun hb memo =>
    if hpw : pwParamsDefinedFast params m.pw = true then
      Squash.mk (BoolSt.ofMemo memo (by
        rw [allLevelParamsDefinedP]; simp [hcut, ht, hb, ← pwParamsDefinedFast_eq, hpw]))
    else
      Squash.mk (.fail (by
        have hf : pwParamsDefinedFast params m.pw = false := Bool.eq_false_iff.mpr hpw
        rw [allLevelParamsDefinedP]; simp [hcut, ht, hb, ← pwParamsDefinedFast_eq, hf]))
  | .forallE ty body m .. =>
    BoolSt.andThen (enterLPDSt params ty memo (allLevelParamsDefinedSt params memo ty))
      (fun ht => by rw [allLevelParamsDefinedP]; simp [hcut, ht])
      fun ht memo =>
    BoolSt.andThen (enterLPDSt params body memo (allLevelParamsDefinedSt params memo body))
      (fun hb => by rw [allLevelParamsDefinedP]; simp [hcut, ht, hb])
      fun hb memo =>
    if hpw : pwParamsDefinedFast params m.pw = true then
      Squash.mk (BoolSt.ofMemo memo (by
        rw [allLevelParamsDefinedP]; simp [hcut, ht, hb, ← pwParamsDefinedFast_eq, hpw]))
    else
      Squash.mk (.fail (by
        have hf : pwParamsDefinedFast params m.pw = false := Bool.eq_false_iff.mpr hpw
        rw [allLevelParamsDefinedP]; simp [hcut, ht, hb, ← pwParamsDefinedFast_eq, hf]))
  | .letE ty val body _ =>
    BoolSt.andThen (enterLPDSt params ty memo (allLevelParamsDefinedSt params memo ty))
      (fun ht => by rw [allLevelParamsDefinedP]; simp [hcut, ht])
      fun ht memo =>
    BoolSt.andThen (enterLPDSt params val memo (allLevelParamsDefinedSt params memo val))
      (fun hv => by rw [allLevelParamsDefinedP]; simp [hcut, ht, hv])
      fun hv memo =>
    BoolSt.map (enterLPDSt params body memo (allLevelParamsDefinedSt params memo body))
      (fun hb => by rw [allLevelParamsDefinedP]; simp [hcut, ht, hv, hb])
      (fun hb => by rw [allLevelParamsDefinedP]; simp [hcut, ht, hv, hb])
  | .proj _ _ sub .. =>
    BoolSt.map (enterLPDSt params sub memo (allLevelParamsDefinedSt params memo sub))
      (fun hs => by rw [allLevelParamsDefinedP]; simp [hcut, hs])
      (fun hs => by rw [allLevelParamsDefinedP]; simp [hcut, hs])
  | .bvar i =>
    match leafLPD params (.bvar i) hcut rfl with
    | ⟨true, hr⟩ => Squash.mk (BoolSt.ofMemo memo hr.symm)
    | ⟨false, hr⟩ => Squash.mk (.fail hr.symm)
  | .lit l =>
    match leafLPD params (.lit l) hcut rfl with
    | ⟨true, hr⟩ => Squash.mk (BoolSt.ofMemo memo hr.symm)
    | ⟨false, hr⟩ => Squash.mk (.fail hr.symm)
  | .sort u =>
    match leafLPD params (.sort u) hcut rfl with
    | ⟨true, hr⟩ => Squash.mk (BoolSt.ofMemo memo hr.symm)
    | ⟨false, hr⟩ => Squash.mk (.fail hr.symm)
  | .const n us =>
    match leafLPD params (.const n us) hcut rfl with
    | ⟨true, hr⟩ => Squash.mk (BoolSt.ofMemo memo hr.symm)
    | ⟨false, hr⟩ => Squash.mk (.fail hr.symm)

@[inline, specialize md] def allLevelParamsDefinedDispatch (params : @& List LevelParam)
    (e : @& Expr md) (hcut : e.hasLP = true) : Bool :=
  match hrange : paramsRangeLen? params 0 with
  | some k =>
    if hasSmallLiveLPU e smallWalkBudget != 0 then
      allLevelParamsDefinedLtDirect params k e
    else
      resBoolSt (allLevelParamsDefinedLtSt params k hrange .empty e hcut)
  | none =>
    if hasSmallLiveLPU e smallWalkBudget != 0 then
      allLevelParamsDefinedDirect params e
    else
      resBoolSt (allLevelParamsDefinedSt params .empty e hcut)

theorem allLevelParamsDefinedDispatch_eq (params : List LevelParam) (e : Expr md)
    (hcut : e.hasLP = true) :
    allLevelParamsDefinedDispatch params e hcut = allLevelParamsDefinedP params e := by
  unfold allLevelParamsDefinedDispatch
  split
  · rename_i k hrange
    split
    · exact allLevelParamsDefinedLtDirect_eq hrange e
    · exact resBoolSt_eq _
  · split
    · exact allLevelParamsDefinedDirect_eq params e
    · exact resBoolSt_eq _

/-- The cached `Expr.allLevelParamsDefined params`: cutoff, O(1) `[0..k-1]` range
fast path, small-tree direct fast path, else zero-`Prod` `BoolSt` DAG walk. -/
@[specialize md] def allLevelParamsDefinedC (params : @& List LevelParam) (e : @& Expr md) : Bool :=
  if hcut : e.hasLP = true then
    resBool (M := Unit) (Squash.mk (⟨allLevelParamsDefinedDispatch params e hcut,
      allLevelParamsDefinedDispatch_eq params e hcut⟩, ()))
  else true

end Ix.Kernel.Expr
