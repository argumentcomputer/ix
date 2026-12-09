import IxCC.Rt.Proof.Lang
import IxCC.Rt.BigNat.LeafCell
import IxCC.Rt.Rc.Proof.AllocBump

/-!
# A call of a lowered entry on `Nat` inputs of any size (`Rt.Loaded.callBig`)

`Loaded.call` answers `natOverflow` when an input is at or above `2^63`: such a natural has no
tagged word. In the big-`Nat` mode such a natural is a counted leaf cell on the region's heap
(`BigNat.NatLeafCell`: a `.packed .w64` array cell of its canonical limbs), so the root ABI places
those inputs before the entry runs:

* `cx_init` runs as in `Loaded.call`;
* each input below `2^63` is its tagged word (`natWord`); each other input is a fresh leaf cell
  bump-allocated in the region, in the least size class that holds its limbs, with one reference
  (`placeLeaf`); a region without room for it answers `.resource .heap`;
* the entry runs on those words, and its result is read back with `Nat`s of any size
  (`Entry.observeBig`).

On inputs that all have a tagged word nothing is placed, and a call that `Loaded.call` answers with
an observation is answered with the same one (`Loaded.callBig_of_call`). -/

set_option autoImplicit false

namespace IxCC.Rt

open IxCC.Lir (Word)
open IxCC.Sem (Result ClockMono Obs)
open IxCC.Rt.Rc (classFor classBytes)
open IxCC.Rt.Rc.Array (ElemKind wordArrayWords)
open IxCC.Rt.Rc.Procs (bumpAddress limitAddress)

/-- The words `ws`, stored as consecutive 64-bit words from `base + 8 * k`. -/
def storeWordsFrom (m : X86.Memory) (base : Word) : Nat → List Word → X86.Memory
  | _, [] => m
  | k, w :: ws => storeWordsFrom (m.write .w64 (base + UInt64.ofNat (8 * k)) w) base (k + 1) ws

/-- The canonical limbs of a natural. -/
def natLimbs (n : Nat) : List Word := (IxCC.BigNat.ofNat n).toList

/-- The size class of a leaf cell of `k` limbs: the least class holding its header, size and
capacity words and the limbs. -/
def leafClass (k : Nat) : Option Nat := classFor (wordArrayWords k)

/-- The words of a leaf cell in class `cls` holding `limbs`, with one reference: the dynamic header
of a `.packed .w64` array cell, the size, the class's capacity, then the limbs. -/
def leafCellWords (cls : Nat) (limbs : List Word) : List Word :=
  (ElemKind.packed .w64).header cls 1 :: UInt64.ofNat limbs.length ::
    UInt64.ofNat ((ElemKind.packed .w64).capOfClass cls) :: limbs

/-- The leaf cell of `n`, placed at the bump pointer of the region whose context word is `ctx`:
its address and the memory with the cell written and the bump pointer advanced by the class's
bytes. `none` when no class holds the limbs or the region has no room below its limit. -/
def placeLeaf (ctx : Word) (m : X86.Memory) (n : Nat) : Option (Word × X86.Memory) :=
  let limbs := natLimbs n
  match leafClass limbs.length with
  | none => none
  | some cls =>
    let bump := m.read .w64 (bumpAddress ctx)
    let limit := m.read .w64 (limitAddress ctx)
    if bump.toNat + classBytes cls ≤ limit.toNat then
      some (bump, storeWordsFrom
        (m.write .w64 (bumpAddress ctx) (bump + UInt64.ofNat (classBytes cls))) bump 0
        (leafCellWords cls limbs))
    else none

/-- An input's word: its tagged word below `2^63` (memory unchanged), its placed leaf cell above. -/
def placeNatArg (ctx : Word) (m : X86.Memory) (n : Nat) : Option (Word × X86.Memory) :=
  match natWord n with
  | some w => some (w, m)
  | none => placeLeaf ctx m n

/-- The inputs' words, placed left to right. -/
def placeNatArgs (ctx : Word) : X86.Memory → List Nat → Option (List Word × X86.Memory)
  | m, [] => some ([], m)
  | m, n :: ns =>
    match placeNatArg ctx m n with
    | none => none
    | some (w, m') =>
      match placeNatArgs ctx m' ns with
      | none => none
      | some (ws, m'') => some (w :: ws, m'')

/-- Inputs that all have tagged words are their words, and nothing is placed. -/
theorem placeNatArgs_of_natWords (ctx : Word) (m : X86.Memory) :
    ∀ {ns : List Nat} {ws : List Word}, natWords ns = some ws → placeNatArgs ctx m ns = some (ws, m)
  | [], ws, h => by
    simp only [natWords, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; rfl
  | n :: ns, ws, h => by
    simp only [natWords, List.mapM_cons, Option.pure_def, Option.bind_eq_bind] at h
    cases hn : natWord n with
    | none => simp [hn] at h
    | some w =>
      cases hns : ns.mapM natWord with
      | none => simp [hn, hns] at h
      | some ws' =>
        simp only [hn, hns, Option.bind_some, Option.some.injEq] at h
        subst h
        have ih := placeNatArgs_of_natWords ctx m (ns := ns) (ws := ws') hns
        simp [placeNatArgs, placeNatArg, hn, ih]

/-- A call of an entry on exactly its arguments, `Nat`s of any size (see the module note). -/
def Loaded.callBig (S : Loaded) (e : Entry) (ns : List Nat) (k : Nat) : Result (Option Obs) :=
  (Lir.eval { S.program with main := S.init } k [S.model.size, S.model.budget] S.model.mem
      S.model.ctx).bind fun r =>
    match placeNatArgs S.model.ctx r.2 ns with
    | none => .resource .heap
    | some (ws, m) =>
      (Lir.eval { S.program with main := e.fn } k ws m S.model.ctx).map
        fun r' => e.observeBig S.model.fuel r'.1 r'.2

/-- A run of entry `i.1` on the `Nat` inputs `i.2` of any size, applied as Anf applies a root. -/
def Loaded.runBig (S : Loaded) (i : Nat × List Nat) (k : Nat) : Result (Option Obs) :=
  match S.entries[i.1]? with
  | some e => Sem.entryRun e.params none (S.callBig e) i.2 k
  | none => .stuck

theorem Loaded.callBig_mono (S : Loaded) (e : Entry) (ns : List Nat) : ClockMono (S.callBig e ns) := by
  unfold Loaded.callBig
  refine ClockMono.bind (Lir.eval_mono _ _ _ _) fun r => ?_
  cases placeNatArgs S.model.ctx r.2 ns with
  | none => exact ClockMono.const _
  | some p =>
    obtain ⟨ws, m⟩ := p
    exact ClockMono.bind (Lir.eval_mono _ _ _ _) fun _ => ClockMono.const _

theorem Loaded.runBig_mono (S : Loaded) (i : Nat × List Nat) : ClockMono (S.runBig i) := by
  unfold Loaded.runBig
  split
  · exact Sem.entryRun_mono (fun ns => S.callBig_mono _ ns) _
  · exact ClockMono.const _

/-- On inputs below `2^63`, `callBig` is `call` with the result read back with `Nat`s of any size;
so an observation `call` gives is the one `callBig` gives. -/
theorem Loaded.callBig_of_call {S : Loaded} {e : Entry} {ns : List Nat} {k : Nat} {o : Obs}
    (h : S.call e ns k = .ok (some o)) : S.callBig e ns k = .ok (some o) := by
  unfold Loaded.call at h
  unfold Loaded.callBig
  cases hw : natWords ns with
  | none => simp [hw] at h
  | some ws =>
    simp only [hw] at h
    cases hi : Lir.eval { S.program with main := S.init } k [S.model.size, S.model.budget]
        S.model.mem S.model.ctx with
    | ok r =>
      simp only [hi, Result.bind] at h ⊢
      rw [placeNatArgs_of_natWords S.model.ctx r.2 hw]
      simp only
      cases he : Lir.eval { S.program with main := e.fn } k ws r.2 S.model.ctx with
      | ok r' =>
        simp only [he, Result.map, Result.bind, Result.ok.injEq] at h ⊢
        rw [Entry.observeBig_of_observe h]
      | timeout => simp [he, Result.map, Result.bind] at h
      | resource _ => simp [he, Result.map, Result.bind] at h
      | stuck => simp [he, Result.map, Result.bind] at h
      | trap => simp [he, Result.map, Result.bind] at h
    | timeout => simp [hi, Result.bind] at h
    | resource _ => simp [hi, Result.bind] at h
    | stuck => simp [hi, Result.bind] at h
    | trap => simp [hi, Result.bind] at h

end IxCC.Rt
