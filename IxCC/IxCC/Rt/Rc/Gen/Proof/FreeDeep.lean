import IxCC.Rt.Rc.Gen.FreeDeep
import IxCC.Rt.Rc.FreeLeaf
import IxCC.Rt.Rc.Gen.Proof.FrameReleaseEntry
import IxCC.Rt.Rc.Gen.Proof.FramePointScalar
import IxCC.Rt.Rc.Gen.Proof.AdvanceDetailed
import IxCC.Rt.Rc.Gen.Proof.AdvanceDispatch
import IxCC.Rt.Rc.Gen.Proof.ImmediateStep
import IxCC.Rt.Rc.Proof.SuccessTransport

/-! # Whole-operation proofs for count-free `freeDeep` and `freeLeaf` on `Gen.ReleaseInvariant`

Proves:
* `freeDeep_caller_complete_frame`: calling `Rt.Rc.Gen.freeDeep` on any deeply unique value
  (`PureUniqueTokens heap [value]`, where every reachable heap cell is `.live 1 .dyn`) executes
  exact `Own.Rc.dropAll heap [value]`, preserves `Gen.ReleaseInvariant` and `ProtectedFrame`,
  and returns cleanly to any ambient caller — never reading, testing, or decrementing any live
  cell's refcount word.
* `freeLeaf_caller_complete_frame`: calling `Rt.Rc.Gen.freeLeaf` on any immediate or unique leaf
  cell (`∀ l, value = .loc l → ∃ b, heap.cell? l = some (.live 1 .dyn b) ∧ ∀ k, refsIn k b.fields = 0`)
  executes exact `Own.Rc.dropAll heap [value]`, preserves `Gen.ReleaseInvariant` and
  `ProtectedFrame`, and returns `[1]` directly in `0` internal charges. -/

set_option autoImplicit false
namespace IxCC.Rt.Rc.Gen

variable {nc : Bool}
open IxCC.Rt.Rc.Procs
open IxCC.Rt.Proof
open Lir
open IxCC.Own IxCC.Own.Rc

/-! ## Section 1: Local heap reachability and `PureUniqueTokens` -/

/-- Location `k` is reachable from value `v` by zero or more live-cell field edges in `heap`. -/
inductive HeapReach (heap : Heap nc) (v : RVal) : Nat → Prop where
  | root {l : Nat} (hv : v = .loc l) : HeapReach heap v l
  | step {l rc : Nat} {m : OMode} {b : Body} {k : Nat}
      (hr : HeapReach heap v l)
      (hc : heap.cell? l = some (.live rc m b))
      (hm : .loc k ∈ b.fields) : HeapReach heap v k

theorem HeapReach.step_field {heap : Heap nc} {l rc : Nat} {m : OMode} {b : Body} {u : RVal} {k : Nat}
    (hc : heap.cell? l = some (.live rc m b)) (hm : u ∈ b.fields)
    (hr : HeapReach heap u k) : HeapReach heap (.loc l) k := by
  induction hr with
  | root hu => subst hu; exact .step (.root rfl) hc hm
  | step _ hcell hmem ih => exact .step ih hcell hmem

/-- Every heap cell reachable from any token in `tokens` is `.live 1 .dyn`. -/
def PureUniqueTokens (heap : Heap nc) (tokens : List RVal) : Prop :=
  ∀ u ∈ tokens, ∀ k, HeapReach heap u k → ∃ b, heap.cell? k = some (.live 1 .dyn b)

private theorem refsIn_zero_not_mem {l : Nat} : ∀ {xs : List RVal}, refsIn l xs = 0 → .loc l ∉ xs
  | [], _, h => by cases h
  | x :: xs, hz, hm => by
    simp only [refsIn] at hz
    rcases List.mem_cons.mp hm with rfl | hm'
    · simp at hz
    · split at hz
      · omega
      · exact refsIn_zero_not_mem (by omega) hm'

private theorem total_ge_getElem (f : Cell → Nat) :
    ∀ (cs : List Cell) {p : Nat} {c : Cell}, cs[p]? = some c → f c ≤ total f cs
  | [], _, _, h => by simp at h
  | c0 :: cs, 0, c, h => by simp at h; subst h; simp [total]
  | c0 :: cs, p + 1, c, h => by
    have ih := total_ge_getElem f cs (by simpa using h)
    simp [total]; omega

private theorem refsIn_fields_le_edgeCount {heap : Heap nc} {p rc : Nat} {m : OMode} {b : Body}
    (hc : heap.cell? p = some (.live rc m b)) (k : Nat) :
    refsIn k b.fields ≤ edgeCount heap k := by
  have hget : heap.cells.toList[p]? = some (.live rc m b) := by
    simpa [Heap.cell?] using hc
  have h := total_ge_getElem (fieldRefs k) heap.cells.toList hget
  simpa [edgeCount, fieldRefs] using h

private theorem heapReach_after_kill {heap : Heap nc} {l : Nat} {b : Body}
    (hc : heap.cell? l = some (.live 1 .dyn b))
    (hedges : ∀ p rc' m' b', heap.cell? p = some (.live rc' m' b') → .loc l ∉ b'.fields)
    {u : RVal} (hne : u ≠ .loc l) {k : Nat}
    (hr : HeapReach (setCell heap l .dead) u k) :
    k ≠ l ∧ HeapReach heap u k := by
  have hl : l < heap.size := (Array.getElem?_eq_some_iff.mp hc).1
  induction hr with
  | root hv =>
    refine ⟨fun hkl => hne (by subst hkl; exact hv), .root hv⟩
  | @step p rc' m' b' q _ hcp hmq ih =>
    obtain ⟨hpne, hrp⟩ := ih
    have hcp0 : heap.cell? p = some (.live rc' m' b') := by
      rw [setCell_cell heap l .dead hl p, ite_eq_right (Ne.symm hpne)] at hcp
      exact hcp
    have hqne : q ≠ l := fun hql => hedges p rc' m' b' hcp0 (hql ▸ hmq)
    exact ⟨hqne, .step hrp hcp0 hmq⟩

private theorem refsIn_pos_of_mem {l : Nat} : ∀ {xs : List RVal}, .loc l ∈ xs → 0 < refsIn l xs
  | [], h => by cases h
  | x :: xs, hm => by
    simp only [refsIn]
    rcases List.mem_cons.mp hm with rfl | hm'
    · simp; omega
    · have := refsIn_pos_of_mem hm'; split <;> omega

private theorem unique_no_heap_edges {heap : Heap nc} {external : Nat → Nat} {rest : List RVal}
    {l : Nat} {b : Body}
    (hc : heap.cell? l = some (.live 1 .dyn b))
    (hb : Balance heap external (.loc l :: rest)) :
    (∀ p rc' m' b', heap.cell? p = some (.live rc' m' b') → .loc l ∉ b'.fields) ∧
    .loc l ∉ rest := by
  obtain ⟨_, hrest0, hedge0⟩ := unique_has_no_survivor hc hb
  refine ⟨?_, refsIn_zero_not_mem hrest0⟩
  intro p rc' m' b' hcp hm
  have hle := refsIn_fields_le_edgeCount hcp l
  have hpos := refsIn_pos_of_mem hm
  omega

/-- Freeing a `.live 1 .dyn` root preserves `PureUniqueTokens` on `b.fields ++ rest`. -/
theorem PureUniqueTokens.after_free {heap : Heap nc} {external : Nat → Nat} {rest : List RVal}
    {l : Nat} {b : Body}
    (hc : heap.cell? l = some (.live 1 .dyn b))
    (hb : Balance heap external (.loc l :: rest))
    (hp : PureUniqueTokens heap (.loc l :: rest)) :
    PureUniqueTokens (setCell heap l .dead) (b.fields ++ rest) := by
  have hl : l < heap.size := (Array.getElem?_eq_some_iff.mp hc).1
  obtain ⟨hedges, hnotRest⟩ := unique_no_heap_edges hc hb
  intro u hu k hr
  rcases List.mem_append.mp hu with huf | hur
  · have hune : u ≠ .loc l := fun he => hedges l 1 .dyn b hc (he ▸ huf)
    obtain ⟨hkne, hr0⟩ := heapReach_after_kill hc hedges hune hr
    obtain ⟨bk, hck⟩ := hp (.loc l) List.mem_cons_self k (HeapReach.step_field hc huf hr0)
    exact ⟨bk, by rw [setCell_cell heap l .dead hl k, ite_eq_right (Ne.symm hkne)]; exact hck⟩
  · have hune : u ≠ .loc l := fun he => hnotRest (he ▸ hur)
    obtain ⟨hkne, hr0⟩ := heapReach_after_kill hc hedges hune hr
    obtain ⟨bk, hck⟩ := hp u (List.mem_cons_of_mem _ hur) k hr0
    exact ⟨bk, by rw [setCell_cell heap l .dead hl k, ite_eq_right (Ne.symm hkne)]; exact hck⟩

/-! ## Section 2: Local `freeDeep` execution lemmas -/

def freeDeepProgram : Program := { funcs := #[freeDeep], main := 0 }

def freeDeepState (mem : X86.Memory) (context : Word) (env : Env) (label pos : Nat) : State :=
  { mem, ctx := context, stack := [{ fn := 0, label, pos, env }] }

theorem freeDeep_call_free : CallFree freeDeep := by
  simp [CallFree, freeDeep]

private theorem freeDeep_initial (mem : X86.Memory) (context word : Word) :
    State.initial freeDeepProgram [word] mem context =
      some (freeDeepState mem context (decEnv word) 0 0) := by
  simp [State.initial, Lir.enter, freeDeepProgram, freeDeepState, freeDeep, Lir.bindParams, decEnv]

private theorem freeDeep_entry (mem : X86.Memory) (context word : Word) :
    step freeDeepProgram (freeDeepState mem context (decEnv word) 0 0) =
      .next (freeDeepState mem context (decDispatchEnv word) 1 0) false := by
  simp [step, freeDeepProgram, freeDeepState, freeDeep, v, i, to, Arg.eval, evalArgs,
    takeEdge, bindParams, decEnv, decDispatchEnv]

private theorem freeDeep_done (mem : X86.Memory) (context : Word) (env : Env) (h0 : env[8]? = some 0) :
    Sem.Reaches (semStep freeDeepProgram) (freeDeepState mem context env 3 0) 0 (.ok ([], mem)) := by
  apply Sem.Reaches.free (s' := freeDeepState mem context env 7 0)
  · apply semStep_next.mpr
    simp [step, freeDeepProgram, freeDeepState, freeDeep, v, i, to, Arg.eval, evalArgs,
      takeEdge, bindParams, h0, Cond.holds]
  · apply Sem.Reaches.final
    have last : semStep freeDeepProgram (freeDeepState mem context env 7 0) = .done ([], mem) := by
      apply semStep_done.mpr
      simp [step, freeDeepProgram, freeDeepState, freeDeep, evalArgs]
    rw [last]
    exact .done

private theorem freeDeep_immediate_step (mem : X86.Memory) (context word pred : Word) (env : Env)
    (h1 : env[1]? = some word) (h2 : env[2]? = some pred) (htag : word &&& 1 = 1) :
    Sem.Star (semStep freeDeepProgram) (freeDeepState mem context env 1 0) 0
      (freeDeepState mem context (env.insert 8 pred) 3 0) := by
  apply Sem.Star.free (s' := freeDeepState mem context (env.insert 8 pred) 3 0)
  · apply semStep_next.mpr
    simp [step, freeDeepProgram, freeDeepState, freeDeep, v, i, to, Arg.eval, evalArgs,
      takeEdge, bindParams, h1, h2, Cond.holds, htag]
  exact .refl _

private theorem freeDeep_scan_branch (mem : X86.Memory) (context address : Word) (env : Env) (scan : Nat)
    (hsmall : scan < 256)
    (ha : env[1]? = some address)
    (hptr : Cond.holds .tnz .w64 address 1 = false)
    (hscan : loadWord mem .w8 .zero address = some (UInt64.ofNat scan)) :
    Sem.Star (semStep freeDeepProgram) (freeDeepState mem context env 1 0) 0
      (freeDeepState mem context (env.insert 5 (UInt64.ofNat scan)) (if scan = 0 then 8 else 9) 0) := by
  let e1 := env.insert 5 (UInt64.ofNat scan)
  have h5 : e1[5]? = some (UInt64.ofNat scan) := by simp only [e1, Std.HashMap.getElem?_insert]; rfl
  apply Sem.Star.free (s' := freeDeepState mem context env 2 0)
  · apply semStep_next.mpr
    simp [step, freeDeepProgram, freeDeepState, freeDeep, v, i, to, Arg.eval, evalArgs,
      takeEdge, bindParams, ha, hptr]
  apply Sem.Star.free (s' := freeDeepState mem context e1 2 1)
  · apply semStep_next.mpr
    simp [step, freeDeepProgram, freeDeepState, freeDeep, cellAddr, Stmt.exec, Rhs.eval,
      Addr.eval, dispWord, ha, hscan, e1]
  apply Sem.Star.free (s' := freeDeepState mem context e1 (if scan = 0 then 8 else 9) 0)
  · apply semStep_next.mpr
    by_cases hs : scan = 0
    · subst hs
      simp [step, freeDeepProgram, freeDeepState, freeDeep, v, i, to, Arg.eval, evalArgs, takeEdge,
        bindParams, h5, Cond.holds, truncate_w64]
    · have hne : UInt64.ofNat scan ≠ 0 := by
        intro he
        have := congrArg UInt64.toNat he
        rw [UInt64.toNat_ofNat'] at this
        simp at this
        omega
      simp [step, freeDeepProgram, freeDeepState, freeDeep, v, i, to, Arg.eval, evalArgs, takeEdge,
        bindParams, h5, Cond.holds, truncate_w64, hs, hne]
  exact .refl _

private theorem freeDeep_unique_detach (mem : X86.Memory) (context address predecessor child : Word)
    (env : Env) (scan : Nat) (hpos : 0 < scan) (hsmall : scan < 256)
    (ha : env[1]? = some address) (hp : env[2]? = some predecessor)
    (hptr : Cond.holds .tnz .w64 address 1 = false)
    (hscan : loadWord mem .w8 .zero address = some (UInt64.ofNat scan))
    (hchild : loadWord mem .w64 .zero (address + 8) = some child)
    (hwlink : ∀ j < 8, mem.writable ((address + 8) + UInt64.ofNat j) = true)
    (hwcount : ∀ j < 4, mem.writable ((address + 4) + UInt64.ofNat j) = true) :
    Sem.Star (semStep freeDeepProgram) (freeDeepState mem context env 1 0) 1
      (freeDeepState (detachParent mem address predecessor scan) context
        (((detachEnv env scan child).insert 1 child).insert 2 address) 1 0) := by
  have hbranch := freeDeep_scan_branch mem context address env scan hsmall ha hptr hscan
  simp only [show scan ≠ 0 by omega, ↓reduceIte] at hbranch
  let e1 := env.insert 5 (UInt64.ofNat scan)
  let e2 := e1.insert 6 child
  let e3 := detachEnv env scan child
  let m1 := mem.write .w64 (address + 8) predecessor
  let m2 := detachParent mem address predecessor scan
  have ha1 : e1[1]? = some address := by
    simp only [e1, Std.HashMap.getElem?_insert]; change env[1]? = some address; exact ha
  have ha3 : e3[1]? = some address := by
    simp only [e3, detachEnv, Std.HashMap.getElem?_insert]; change env[1]? = some address; exact ha
  have hp3 : e3[2]? = some predecessor := by
    simp only [e3, detachEnv, Std.HashMap.getElem?_insert]; change env[2]? = some predecessor; exact hp
  have hc3 : e3[6]? = some child := by simp only [e3, detachEnv, Std.HashMap.getElem?_insert]; rfl
  have hs : X86.Width.w64.truncate (UInt64.ofNat scan - 1) = UInt64.ofNat (scan - 1) :=
    detach_count hpos hsmall
  have hs' : UInt64.ofNat scan - 1 = UInt64.ofNat (scan - 1) := by simpa using hs
  have he3 : e2.insert 7 (UInt64.ofNat scan - 1) = e3 := by rw [hs']; rfl
  have hw1 := write?_ok (w := .w64) (v := predecessor) hwlink
  have hw2 : m1.write? .w32 (address + 4) (UInt64.ofNat (scan - 1)) = .ok m2 := by
    apply write?_ok
    intro j hj
    simpa [m1, X86.Memory.write] using hwcount j (by simpa [X86.Width.bytes] using hj)
  suffices rest : Sem.Star (semStep freeDeepProgram) (freeDeepState mem context e1 9 0) 1
      (freeDeepState m2 context ((e3.insert 1 child).insert 2 address) 1 0) by
    simpa using hbranch.trans rest
  apply Sem.Star.free (s' := freeDeepState mem context e2 9 1)
  · apply semStep_next.mpr
    simp [step, freeDeepProgram, freeDeepState, freeDeep, cellAddr, Stmt.exec, Rhs.eval,
      Addr.eval, dispWord, ha1, hchild, e2, e1]
  apply Sem.Star.free (s' := freeDeepState mem context e3 9 2)
  · apply semStep_next.mpr
    have h5 : e2[5]? = some (UInt64.ofNat scan) := by simp only [e2, e1, Std.HashMap.getElem?_insert]; rfl
    simp [step, freeDeepProgram, freeDeepState, freeDeep, v, i, Stmt.exec, Rhs.eval,
      Arg.eval, BinOp.eval, h5, he3]
  apply Sem.Star.free (s' := freeDeepState m1 context e3 9 3)
  · apply semStep_next.mpr
    simp [step, freeDeepProgram, freeDeepState, freeDeep, v, cellAddr, Stmt.exec,
      Addr.eval, Arg.eval, dispWord, ha3, hp3, hw1, m1]
  apply Sem.Star.free (s' := freeDeepState m2 context e3 9 4)
  · apply semStep_next.mpr
    have h7 : e3[7]? = some (UInt64.ofNat (scan - 1)) := by simp [e3, detachEnv]
    simp [step, freeDeepProgram, freeDeepState, freeDeep, v, cellAddr, Stmt.exec,
      Addr.eval, Arg.eval, dispWord, ha3, h7, hw2]
  apply Sem.Star.charge (s' := freeDeepState m2 context ((e3.insert 1 child).insert 2 address) 1 0)
  · apply semStep_next.mpr
    simp [step, freeDeepProgram, freeDeepState, freeDeep, v, to, Arg.eval, evalArgs,
      takeEdge, bindParams, hc3, ha3]
  exact .refl _

private theorem freeDeep_scalar_recycle (mem : X86.Memory) (context address predecessor cls oldHead : Word)
    (env : Env) (ha : env[1]? = some address) (hp : env[2]? = some predecessor)
    (hptr : Cond.holds .tnz .w64 address 1 = false)
    (hscan : loadWord mem .w8 .zero address = some 0)
    (hc : loadWord mem .w8 .zero (address + 1) = some cls)
    (hh : loadWord mem .w64 .zero (freeHeadAddress context cls) = some oldHead)
    (hwa : ∀ j < 8, mem.writable (address + UInt64.ofNat j) = true)
    (hwh : ∀ j < 8, mem.writable (freeHeadAddress context cls + UInt64.ofNat j) = true) :
    Sem.Star (semStep freeDeepProgram) (freeDeepState mem context env 1 0) 1
      (freeDeepState (recycleParent mem context cls address oldHead) context
        ((((env.insert 5 0).insert 17 cls).insert 18 oldHead).insert 8 predecessor) 3 0) := by
  have hbranch := freeDeep_scan_branch mem context address env 0 (by decide) ha hptr (by simpa using hscan)
  simp only [↓reduceIte] at hbranch
  let e0 := env.insert 5 (UInt64.ofNat 0)
  let e1 := e0.insert 17 cls
  let e2 := e1.insert 18 oldHead
  let m1 := mem.write .w64 address oldHead
  let m2 := recycleParent mem context cls address oldHead
  have ha0 : e0[1]? = some address := by
    simp only [e0, Std.HashMap.getElem?_insert]; change env[1]? = some address; exact ha
  have hc1 : e1[17]? = some cls := by simp only [e1, Std.HashMap.getElem?_insert]; rfl
  have hc2 : e2[17]? = some cls := by simp only [e2, e1, Std.HashMap.getElem?_insert]; rfl
  have ha2 : e2[1]? = some address := by
    simp only [e2, e1, e0, Std.HashMap.getElem?_insert]; change env[1]? = some address; exact ha
  have hp2 : e2[2]? = some predecessor := by
    simp only [e2, e1, e0, Std.HashMap.getElem?_insert]; change env[2]? = some predecessor; exact hp
  have hh2 : e2[18]? = some oldHead := by simp only [e2, Std.HashMap.getElem?_insert]; rfl
  have hh' : loadWord mem .w64 .zero (context + cls * 8) = some oldHead := hh
  have hw1 := write?_ok (w := .w64) (v := oldHead) hwa
  have hw2 : m1.write? .w64 (context + cls * 8) address = .ok m2 := by
    apply write?_ok (w := .w64)
    simpa [m1, X86.Memory.write, X86.Width.bytes, freeHeadAddress] using hwh
  have he0 : (env.insert 5 0) = e0 := rfl
  rw [he0]
  suffices rest : Sem.Star (semStep freeDeepProgram) (freeDeepState mem context e0 8 0) 1
      (freeDeepState m2 context (e2.insert 8 predecessor) 3 0) by
    simpa using hbranch.trans rest
  apply Sem.Star.free (s' := freeDeepState mem context e1 8 1)
  · apply semStep_next.mpr
    simp [step, freeDeepProgram, freeDeepState, freeDeep, cellAddr, Stmt.exec, Rhs.eval,
      Addr.eval, dispWord, ha0, hc, e1]
  apply Sem.Star.free (s' := freeDeepState mem context e2 8 2)
  · apply semStep_next.mpr
    simp [step, freeDeepProgram, freeDeepState, freeDeep, Stmt.exec, Rhs.eval,
      Addr.eval, dispWord, X86.Scale.word, hc1, hh', e2]
  apply Sem.Star.free (s' := freeDeepState m1 context e2 8 3)
  · apply semStep_next.mpr
    simp [step, freeDeepProgram, freeDeepState, freeDeep, cellAddr, v, Stmt.exec,
      Addr.eval, Arg.eval, dispWord, ha2, hh2, hw1, m1]
  apply Sem.Star.free (s' := freeDeepState m2 context e2 8 4)
  · apply semStep_next.mpr
    simp [step, freeDeepProgram, freeDeepState, freeDeep, v, Stmt.exec,
      Addr.eval, Arg.eval, dispWord, X86.Scale.word, ha2, hc2, hw2]
  apply Sem.Star.charge (s' := freeDeepState m2 context (e2.insert 8 predecessor) 3 0)
  · apply semStep_next.mpr
    simp [step, freeDeepProgram, freeDeepState, freeDeep, v, to, Arg.eval, evalArgs,
      takeEdge, bindParams, hp2]
  exact .refl _

private theorem freeDeep_advance_dispatch
    {cmax} {heap : Own.Heap nc} {addresses mem external frame tail context base bump limit slots lists}
    (h : ReleaseInvariant cmax heap addresses mem external none (frame :: tail)
      context base bump limit slots lists)
    (env : Env) (ha : env[8]? = some frame.address) :
    Sem.Star (semStep freeDeepProgram) (freeDeepState mem context env 3 0) 0
      (freeDeepState mem context
        ((env.insert 9 (UInt64.ofNat (frame.original.ctor.nobj - frame.visited))).insert 10
          (UInt64.ofNat frame.original.ctor.nobj))
        (if frame.visited = frame.original.ctor.nobj then 6 else 5) 0) := by
  let remaining := UInt64.ofNat (frame.original.ctor.nobj - frame.visited)
  let cls := UInt64.ofNat frame.original.ctor.nobj
  let e1 := env.insert 9 remaining
  let e2 := e1.insert 10 cls
  have hnonzero := h.cursor_nonzero frame (by simp)
  have hloads := h.cursor_loads
  have ha1 : e1[8]? = some frame.address := by
    simp only [e1, Std.HashMap.getElem?_insert]; change env[8]? = some frame.address; exact ha
  have hr2 : e2[9]? = some remaining := by
    simp only [e2, e1, Std.HashMap.getElem?_insert]; rfl
  apply Sem.Star.free (s' := freeDeepState mem context env 4 0)
  · apply semStep_next.mpr
    simp [step, freeDeepProgram, freeDeepState, freeDeep, v, i, to, Arg.eval, evalArgs,
      takeEdge, bindParams, ha, Cond.holds, hnonzero]
  apply Sem.Star.free (s' := freeDeepState mem context e1 4 1)
  · apply semStep_next.mpr
    simp [step, freeDeepProgram, freeDeepState, freeDeep, cellAddr, Stmt.exec, Rhs.eval,
      Addr.eval, dispWord, ha, hloads.1, remaining, e1]
  apply Sem.Star.free (s' := freeDeepState mem context e2 4 2)
  · apply semStep_next.mpr
    simp [step, freeDeepProgram, freeDeepState, freeDeep, cellAddr, Stmt.exec, Rhs.eval,
      Addr.eval, dispWord, ha1, hloads.2.1, cls, e2]
  by_cases he : frame.visited = frame.original.ctor.nobj
  · have hz : remaining = 0 := by simp [remaining, he]
    rw [ite_eq_left he]
    apply Sem.Star.free (s' := freeDeepState mem context e2 6 0)
    · apply semStep_next.mpr
      simp [step, freeDeepProgram, freeDeepState, freeDeep, v, i, to, Arg.eval, evalArgs,
        takeEdge, bindParams, hr2, hz, Cond.holds]
    exact .refl _
  · have hn : remaining ≠ 0 := by
      intro hz
      have hv := h.cursors.2.1.visited_le
      have hs := (classOf_lt h.cursors.2.1.layout).2.1
      have ht := congrArg UInt64.toNat hz
      rw [show remaining.toNat = frame.original.ctor.nobj - frame.visited from
        toNat_ofNat_lt (by omega)] at ht
      change frame.original.ctor.nobj - frame.visited = 0 at ht
      omega
    rw [ite_eq_right he]
    apply Sem.Star.free (s' := freeDeepState mem context e2 5 0)
    · apply semStep_next.mpr
      simp [step, freeDeepProgram, freeDeepState, freeDeep, v, i, to, Arg.eval, evalArgs,
        takeEdge, bindParams, hr2, hn, Cond.holds]
    exact .refl _

private theorem freeDeep_finished_parent_recycle
    (mem : X86.Memory) (context cls address predecessor oldHead : Word)
    (env : Env) (ha : env[8]? = some address)
    (hc : loadWord mem .w8 .zero (address + 1) = some cls)
    (hp : loadWord mem .w64 .zero (address + 8) = some predecessor)
    (hh : loadWord mem .w64 .zero (freeHeadAddress context cls) = some oldHead)
    (hwa : ∀ j < 8, mem.writable (address + UInt64.ofNat j) = true)
    (hwh : ∀ j < 8, mem.writable (freeHeadAddress context cls + UInt64.ofNat j) = true) :
    Sem.Star (semStep freeDeepProgram) (freeDeepState mem context env 6 0) 1
      (freeDeepState (recycleParent mem context cls address oldHead) context
        ((((env.insert 11 cls).insert 15 predecessor).insert 16 oldHead).insert 8 predecessor) 3 0) := by
  let e0 := env.insert 11 cls
  let e1 := e0.insert 15 predecessor
  let e2 := e1.insert 16 oldHead
  let m1 := mem.write .w64 address oldHead
  let m2 := recycleParent mem context cls address oldHead
  have ha0 : e0[8]? = some address := by
    simp only [e0, Std.HashMap.getElem?_insert]; change env[8]? = some address; exact ha
  have hc1 : e1[11]? = some cls := by simp only [e1, e0, Std.HashMap.getElem?_insert]; rfl
  have hc2 : e2[11]? = some cls := by simp only [e2, e1, e0, Std.HashMap.getElem?_insert]; rfl
  have ha2 : e2[8]? = some address := by
    simp only [e2, e1, e0, Std.HashMap.getElem?_insert]; change env[8]? = some address; exact ha
  have hp2 : e2[15]? = some predecessor := by simp only [e2, e1, Std.HashMap.getElem?_insert]; rfl
  have hh2 : e2[16]? = some oldHead := by simp only [e2, Std.HashMap.getElem?_insert]; rfl
  have hh' : loadWord mem .w64 .zero (context + cls * 8) = some oldHead := hh
  have hw1 := write?_ok (w := .w64) (v := oldHead) hwa
  have hw2 : m1.write? .w64 (context + cls * 8) address = .ok m2 := by
    apply write?_ok (w := .w64)
    simpa [m1, X86.Memory.write, X86.Width.bytes, freeHeadAddress] using hwh
  apply Sem.Star.free (s' := freeDeepState mem context e0 6 1)
  · apply semStep_next.mpr
    simp [step, freeDeepProgram, freeDeepState, freeDeep, cellAddr, Stmt.exec, Rhs.eval,
      Addr.eval, dispWord, ha, hc, e0]
  apply Sem.Star.free (s' := freeDeepState mem context e1 6 2)
  · apply semStep_next.mpr
    simp [step, freeDeepProgram, freeDeepState, freeDeep, cellAddr, Stmt.exec, Rhs.eval,
      Addr.eval, dispWord, ha0, hp, e1]
  apply Sem.Star.free (s' := freeDeepState mem context e2 6 3)
  · apply semStep_next.mpr
    simp [step, freeDeepProgram, freeDeepState, freeDeep, Stmt.exec, Rhs.eval,
      Addr.eval, dispWord, X86.Scale.word, hc1, hh', e2]
  apply Sem.Star.free (s' := freeDeepState m1 context e2 6 4)
  · apply semStep_next.mpr
    simp [step, freeDeepProgram, freeDeepState, freeDeep, cellAddr, v, Stmt.exec,
      Addr.eval, Arg.eval, dispWord, ha2, hh2, hw1, m1]
  apply Sem.Star.free (s' := freeDeepState m2 context e2 6 5)
  · apply semStep_next.mpr
    simp [step, freeDeepProgram, freeDeepState, freeDeep, v, Stmt.exec,
      Addr.eval, Arg.eval, dispWord, X86.Scale.word, ha2, hc2, hw2]
  apply Sem.Star.charge (s' := freeDeepState m2 context (e2.insert 8 predecessor) 3 0)
  · apply semStep_next.mpr
    simp [step, freeDeepProgram, freeDeepState, freeDeep, v, to, Arg.eval, evalArgs,
      takeEdge, bindParams, hp2]
  exact .refl _

private theorem freeDeep_resume_child (mem : X86.Memory) (context address scan remaining child : Word)
    (env : Env) (ha : env[8]? = some address) (hc : env[10]? = some scan)
    (hr : env[9]? = some remaining)
    (hchild : loadWord mem .w64 .zero ((address + (scan - remaining) * 8) + 8) = some child)
    (hwrite : ∀ j < 4, mem.writable ((address + 4) + UInt64.ofNat j) = true) :
    Sem.Star (semStep freeDeepProgram) (freeDeepState mem context env 5 0) 1
      (freeDeepState (resumeParent mem address remaining) context
        (((resumeEnv env scan remaining child).insert 1 child).insert 2 address) 1 0) := by
  let idx := scan - remaining
  let e1 := env.insert 12 idx
  let e2 := e1.insert 13 child
  let e3 := resumeEnv env scan remaining child
  let m1 := resumeParent mem address remaining
  have ha1 : e1[8]? = some address := by
    simp only [e1, Std.HashMap.getElem?_insert]; change env[8]? = some address; exact ha
  have hi1 : e1[12]? = some idx := by simp only [e1, Std.HashMap.getElem?_insert]; rfl
  have hr2 : e2[9]? = some remaining := by
    simp only [e2, e1, Std.HashMap.getElem?_insert]; change env[9]? = some remaining; exact hr
  have ha3 : e3[8]? = some address := by
    simp only [e3, resumeEnv, Std.HashMap.getElem?_insert]; change env[8]? = some address; exact ha
  have hc3 : e3[13]? = some child := by simp only [e3, resumeEnv, Std.HashMap.getElem?_insert]; rfl
  have h14 : e3[14]? = some (remaining - 1) := by simp only [e3, resumeEnv, Std.HashMap.getElem?_insert]; rfl
  have hw := write?_ok (w := .w32) (v := remaining - 1)
    (fun j hj => hwrite j (by simpa [X86.Width.bytes] using hj))
  apply Sem.Star.free (s' := freeDeepState mem context e1 5 1)
  · apply semStep_next.mpr
    simp [step, freeDeepProgram, freeDeepState, freeDeep, v, Stmt.exec, Rhs.eval,
      Arg.eval, BinOp.eval, hc, hr, truncate_w64, e1, idx]
  apply Sem.Star.free (s' := freeDeepState mem context e2 5 2)
  · apply semStep_next.mpr
    simp [step, freeDeepProgram, freeDeepState, freeDeep, Stmt.exec, Rhs.eval,
      Addr.eval, dispWord, X86.Scale.word, ha1, hi1, hchild, e2, idx]
  apply Sem.Star.free (s' := freeDeepState mem context e3 5 3)
  · apply semStep_next.mpr
    simp [step, freeDeepProgram, freeDeepState, freeDeep, v, i, Stmt.exec, Rhs.eval,
      Arg.eval, BinOp.eval, hr2, truncate_w64, e3, resumeEnv, e2, e1, idx]
  apply Sem.Star.free (s' := freeDeepState m1 context e3 5 4)
  · apply semStep_next.mpr
    simp [step, freeDeepProgram, freeDeepState, freeDeep, v, cellAddr, Stmt.exec,
      Addr.eval, Arg.eval, dispWord, ha3, h14, hw, m1, resumeParent, storeCount]
  apply Sem.Star.charge (s' := freeDeepState m1 context ((e3.insert 1 child).insert 2 address) 1 0)
  · apply semStep_next.mpr
    simp [step, freeDeepProgram, freeDeepState, freeDeep, v, to, Arg.eval, evalArgs,
      takeEdge, bindParams, hc3, ha3]
  exact .refl _

/-! ## Section 3: Cutpoint invariant and termination loop for `freeDeep` -/

private def DeepPointState (p : ReleasePoint nc) (context : Word) : State :=
  freeDeepState p.mem context p.env (if p.current.isSome then 1 else 3) 0

private def DeepPointValid (p : ReleasePoint nc) (cmax : Nat) (addresses : AddressMap)
    (external : Nat → Nat) (context base bump limit : Word) : Prop :=
  p.Valid cmax addresses external context base bump limit ∧
  PureUniqueTokens p.heap (p.current.toList ++ cursorTokens p.frames)

private def DeepPointMove (cmax : Nat) (addresses : AddressMap) (external : Nat → Nat)
    (context base bump limit : Word) (before after : ReleasePoint nc) : Prop :=
  DeepPointValid after cmax addresses external context base bump limit ∧
  ReleaseLess after.rank before.rank ∧
  (∃ charges, Sem.Star (semStep freeDeepProgram) (DeepPointState before context) charges
    (DeepPointState after context)) ∧
  ∃ lits, ScalarTokens lits ∧
  (match before.current with
   | some value => releaseOne before.heap value (cursorTokens before.frames) =
       some (after.heap, lits ++ after.current.toList ++ cursorTokens after.frames)
   | none => after.heap = before.heap ∧
       lits ++ after.current.toList ++ cursorTokens after.frames = cursorTokens before.frames)

private theorem deepPointMove_dropAll_eq {cmax addresses external context base bump limit}
    {before after : ReleasePoint nc}
    (h : DeepPointMove cmax addresses external context base bump limit before after) :
    dropAll before.heap (before.current.toList ++ cursorTokens before.frames) =
      dropAll after.heap (after.current.toList ++ cursorTokens after.frames) := by
  obtain ⟨lits, hl, hs⟩ := h.2.2.2
  cases hc : before.current with
  | none =>
    simp only [hc] at hs
    simp only [Option.toList_none, List.nil_append]
    rw [← hs.2, hs.1, List.append_assoc, dropAll_scalars hl]
  | some value =>
    simp only [hc] at hs
    simp only [Option.toList_some, List.cons_append, List.nil_append]
    rw [dropAll, hs]
    simp only
    rw [List.append_assoc, dropAll_scalars hl]

private theorem deepPoint_progress {cmax} {p : ReleasePoint nc}
    {addresses external context base bump limit}
    (hp : DeepPointValid p cmax addresses external context base bump limit) :
    (p.current = none ∧ p.frames = []) ∨
    ∃ next, DeepPointMove cmax addresses external context base bump limit p next ∧
      ProtectedFrame p.mem next.mem context base bump := by
  obtain ⟨⟨hi, hr⟩, hpu⟩ := hp
  cases hc : p.current with
  | some value =>
    cases hv : value with
    | loc location =>
      subst hv
      have hpuLoc : ∃ body, p.heap.cell? location = some (.live 1 .dyn body) :=
        hpu (.loc location) (by simp [hc]) location (.root rfl)
      obtain ⟨body, hcell⟩ := hpuLoc
      have hi' : ReleaseInvariant cmax p.heap addresses p.mem external (some (.loc location)) p.frames
          context base bump limit p.slots p.lists := by simpa only [hc] using hi
      have hr' : ∃ word, valueWord addresses (.loc location) = some word ∧
          p.env[1]? = some word ∧ p.env[2]? = some (cursorHead p.frames) := by
        simpa only [hc] using hr
      obtain ⟨address, ha, h1, h2⟩ := hr'
      obtain ⟨_, a, ham, cell⟩ := hi'.live.cell location 1 .dyn body hcell
      have hae : a = address := by
        change addresses location = some address at ha
        rw [ha] at ham; exact (Option.some.inj ham).symm
      subst a
      have hpuAfter : PureUniqueTokens (setCell p.heap location .dead)
          (body.fields ++ cursorTokens p.frames) :=
        PureUniqueTokens.after_free hcell (by simpa using hi'.balance) (by simpa [hc] using hpu)
      rcases Nat.eq_zero_or_pos body.ctor.nobj with hz | hpos
      · -- 0 scanned fields: recycle immediately via block 8
        obtain ⟨parent, hm, hpa, hcls, hiNext, hscal⟩ := hi'.scalar_complete hcell hz
        have hpa' : parent.address = address := by
          change addresses location = some address at ha
          rw [ha] at hpa; exact (Option.some.inj hpa).symm
        have vp := hi'.partition.valid parent hm
        let oldHead := (p.lists parent.cls).headD 0
        have hhead := hi'.free_heads parent.cls vp.1 vp.2.1
        have hload : loadWord p.mem .w64 .zero (freeHeadAddress context (UInt64.ofNat parent.cls)) =
            some oldHead := by simp only [loadWord, hhead.read64]; rfl
        have hbytes := cell.bytes
        have hrun := freeDeep_scalar_recycle p.mem context address (cursorHead p.frames)
          (UInt64.ofNat parent.cls) oldHead p.env h1 h2 cell.pointer_branch
          (by simpa [hz] using cell.scan_load) (by simpa [hcls] using cell.class_load) hload
          (fun j hj => cell.writable j (by omega)) (hi'.head_writable parent.cls vp.1 vp.2.1)
        let next : ReleasePoint nc := { p with
          heap := setCell p.heap location .dead
          mem := recycleParent p.mem context (UInt64.ofNat parent.cls) address oldHead
          current := none
          slots := recycleSlots parent.address p.slots
          lists := pushFree p.lists parent.cls parent.address
          env := ((((p.env.insert 5 0).insert 17 (UInt64.ofNat parent.cls)).insert 18 oldHead).insert 8
            (cursorHead p.frames)) }
        right
        refine ⟨next, ⟨⟨⟨by simpa only [next, hpa'] using hiNext, ?_⟩, ?_⟩, ?_, ⟨1, ?_⟩,
          ⟨body.fields, hscal, by simp [releaseOne, hcell, next, hc]⟩⟩,
          by simpa only [next, hpa'] using hi'.recycle_protected hm oldHead⟩
        · simp only [next, Std.HashMap.getElem?_insert]; rfl
        · intro u hu k hrk
          exact hpuAfter u (List.mem_append.mpr (Or.inr (by simpa [next] using hu))) k hrk
        · change ReleaseLess (cutpointRank next.heap none next.frames) (cutpointRank p.heap p.current p.frames)
          rw [hc]; exact Prod.Lex.left _ _ (mass_free_lt hcell)
        · simpa only [DeepPointState, hc, next, Option.isSome_some, ite_true, Option.isSome_none,
            Bool.false_eq_true, ite_false] using hrun
      · -- scanned fields > 0: detach first field via block 9
        have hlen : 0 < body.fields.length := by have := cell.arity; omega
        cases hf : body.fields with
        | nil => rw [hf] at hlen; simp at hlen
        | cons child suffix =>
          obtain ⟨parent, hm, hiNext⟩ := hi'.detach_complete hcell ha hpos hf
          obtain ⟨word, hv, hw⟩ := cell.first_child hpos (child := child) (by simp [hf])
          have hwlink : ∀ j < 8, p.mem.writable ((address + 8) + UInt64.ofNat j) = true := by
            intro j hj
            have hrw := cell.writable (8 + j) (by have := cell.bytes; omega)
            have he : (address + 8) + UInt64.ofNat j = address + UInt64.ofNat (8 + j) := by
              rw [UInt64.ofNat_add]; simp [UInt64.add_assoc]
            simpa only [he] using hrw
          have hrun := freeDeep_unique_detach p.mem context address (cursorHead p.frames) word p.env
            body.ctor.nobj hpos (classOf_lt cell.layout).2.1 h1 h2 cell.pointer_branch
            cell.scan_load hw hwlink cell.count_writable
          let next : ReleasePoint nc := { p with
            heap := setCell p.heap location .dead
            mem := detachParent p.mem address (cursorHead p.frames) body.ctor.nobj
            current := some child
            frames := detachFrame location address body p.mem :: p.frames
            slots := advanceSlots parent.address location suffix (cursorHead p.frames) p.slots
            env := (((detachEnv p.env body.ctor.nobj word).insert 1 word).insert 2 address) }
          have hrelease : releaseOne p.heap (.loc location) (cursorTokens p.frames) =
              some (next.heap, next.current.toList ++ cursorTokens next.frames) := by
            simp [releaseOne, hcell, next, cursorTokens, detachFrame, CursorFrame.suffix,
              flattenPending, hf]
          right
          refine ⟨next, ⟨⟨⟨hiNext, word, hv, ?_, ?_⟩, ?_⟩, ?_, ⟨1, ?_⟩,
            ⟨[], noScalars, by simpa only [hc, List.nil_append] using hrelease⟩⟩,
            hi'.detach_protected hcell ha (cursorHead p.frames)⟩
          · simp only [next, Std.HashMap.getElem?_insert]; rfl
          · simp only [next, Std.HashMap.getElem?_insert, cursorHead, detachFrame]; rfl
          · have htok : next.current.toList ++ cursorTokens next.frames =
                body.fields ++ cursorTokens p.frames := by
              simp [next, cursorTokens, detachFrame, CursorFrame.suffix, flattenPending, hf]
            rw [htok]; exact hpuAfter
          · change ReleaseLess (cutpointRank next.heap next.current next.frames)
              (cutpointRank p.heap p.current p.frames)
            rw [hc]; exact cutpoint_release_decreases hrelease
          · simpa only [DeepPointState, hc, next, Option.isSome_some, ite_true] using hrun
    | lit _ | ctor0 _ | erased =>
      -- Immediate value: skip via block 1 -> block 3 in 0 charges
      have hnonloc : ∀ l, value ≠ .loc l := fun l h => by rw [hv] at h; cases h
      have hi' : ReleaseInvariant cmax p.heap addresses p.mem external (some value) p.frames
          context base bump limit p.slots p.lists := by simpa only [hc] using hi
      have hr' : ∃ word, valueWord addresses value = some word ∧
          p.env[1]? = some word ∧ p.env[2]? = some (cursorHead p.frames) := by
        simpa only [hc] using hr
      obtain ⟨word, hw, h1, h2⟩ := hr'
      have htag := valueWord_immediate_tag hw hnonloc
      have hstep := freeDeep_immediate_step p.mem context word (cursorHead p.frames) p.env h1 h2 htag
      let next : ReleasePoint nc := { p with
        current := none
        env := p.env.insert 8 (cursorHead p.frames) }
      have hrelease : releaseOne p.heap value (cursorTokens p.frames) =
          some (p.heap, cursorTokens p.frames) := by
        rw [hv]; cases value <;> simp [releaseOne] at *
      right
      refine ⟨next, ⟨⟨⟨hi'.consume_immediate hnonloc, ?_⟩, ?_⟩, ?_, ⟨0, ?_⟩,
        ⟨[], noScalars, by simpa only [hc, next, Option.toList_none, List.nil_append] using hrelease⟩⟩,
        .refl _ _ _ _⟩
      · simp only [next, Std.HashMap.getElem?_insert]; rfl
      · intro u hu k hrk
        exact hpu u (by rw [hc]; exact List.mem_cons_of_mem _ (by simpa [next] using hu)) k hrk
      · change ReleaseLess (cutpointRank p.heap none p.frames) (cutpointRank p.heap p.current p.frames)
        rw [hc]
        exact cutpoint_release_decreases (by simpa [Option.toList_none, List.nil_append] using hrelease)
      · simpa only [DeepPointState, hc, next, Option.isSome_some, ite_true, Option.isSome_none,
          Bool.false_eq_true, ite_false] using hstep
  | none =>
    cases hf : p.frames with
    | nil => exact Or.inl ⟨rfl, rfl⟩
    | cons top tail =>
      have hi' : ReleaseInvariant cmax p.heap addresses p.mem external none (top :: tail)
          context base bump limit p.slots p.lists := by simpa only [hc, hf] using hi
      have hr' : p.env[8]? = some top.address := by simpa only [hc, hf, cursorHead] using hr
      let scan := UInt64.ofNat top.original.ctor.nobj
      let remaining := UInt64.ofNat (top.original.ctor.nobj - top.visited)
      let env := (p.env.insert 9 remaining).insert 10 scan
      have h8 : env[8]? = some top.address := by
        simp only [env, Std.HashMap.getElem?_insert]; exact hr'
      have h9 : env[9]? = some remaining := by simp only [env, Std.HashMap.getElem?_insert]; rfl
      have h10 : env[10]? = some scan := by simp only [env, Std.HashMap.getElem?_insert]; rfl
      have hdisp := freeDeep_advance_dispatch hi' p.env hr'
      by_cases hv : top.visited = top.original.ctor.nobj
      · -- Finished parent: recycle via block 6
        have hdisp' : Sem.Star (semStep freeDeepProgram) (freeDeepState p.mem context p.env 3 0) 0
            (freeDeepState p.mem context env 6 0) := by
          simpa only [hv, ↓reduceIte, env, remaining, scan] using hdisp
        obtain ⟨parent, hm, ha, hcls, hiNext⟩ := hi'.recycle_complete_details hv
        have vp := hi'.partition.valid parent hm
        have hpred : loadWord p.mem .w64 .zero (parent.address + 8) = some (cursorHead tail) := by
          rw [ha]; simp only [loadWord, hi'.cursors.2.1.link.read64]
        have hhead := hi'.free_heads parent.cls vp.1 vp.2.1
        have hload : loadWord p.mem .w64 .zero (freeHeadAddress context (UInt64.ofNat parent.cls)) =
            some ((p.lists parent.cls).headD 0) := by simp only [loadWord, hhead.read64]
        have hwrite : ∀ j < 8, p.mem.writable (parent.address + UInt64.ofNat j) = true := by
          intro j hj
          rw [ha]
          apply (hi'.cursor_access top (by simp) j ?_).2
          have := hi'.cursor_bytes (frame := top) (by simp)
          omega
        have hstep := freeDeep_finished_parent_recycle p.mem context (UInt64.ofNat parent.cls)
          parent.address (cursorHead tail) ((p.lists parent.cls).headD 0) env
          (by simpa only [ha] using h8)
          (by simpa only [ha, hcls] using hi'.cursor_loads.2.2) hpred hload hwrite
          (hi'.head_writable parent.cls vp.1 vp.2.1)
        let next : ReleasePoint nc := { p with
          mem := recycleParent p.mem context (UInt64.ofNat parent.cls) parent.address
            ((p.lists parent.cls).headD 0)
          frames := tail
          slots := recycleSlots parent.address p.slots
          lists := pushFree p.lists parent.cls parent.address
          env := ((((env.insert 11 (UInt64.ofNat parent.cls)).insert 15 (cursorHead tail)).insert
            16 ((p.lists parent.cls).headD 0)).insert 8 (cursorHead tail)) }
        right
        refine ⟨next, ⟨⟨⟨by simpa only [next, hc] using hiNext, ?_⟩, ?_⟩, ?_, ⟨1, ?_⟩,
          ⟨top.suffix, hi'.cursors.2.1.suffix_scalars hv, ?_⟩⟩,
          hi'.recycle_protected hm ((p.lists parent.cls).headD 0)⟩
        · simp only [next, hc, Std.HashMap.getElem?_insert]; rfl
        · intro u hu k hrk
          have hmem : u ∈ p.current.toList ++ cursorTokens p.frames := by
            simp only [hc, hf, Option.toList_none, List.nil_append, cursorTokens]
            exact List.mem_append.mpr (Or.inr (by simpa [next, hc, cursorTokens] using hu))
          exact hpu u hmem k hrk
        · simpa only [ReleasePoint.rank, next, hc, hf] using cutpoint_pop_decreases p.heap top tail
        · have hs := hdisp'.trans hstep
          simpa only [DeepPointState, hc, next, Option.isSome_none, Bool.false_eq_true, ite_false,
            Nat.zero_add] using hs
        · simp only [hc]; refine ⟨rfl, ?_⟩
          simp [next, hc, hf, cursorTokens, flattenPending]
      · -- Remaining fields: resume via block 5
        have hlt : top.visited < top.original.ctor.nobj := by
          have := hi'.cursors.2.1.visited_le; omega
        have hlen : top.visited < top.original.fields.length := by
          have := hi'.cursors.2.1.arity; omega
        have hdisp' : Sem.Star (semStep freeDeepProgram) (freeDeepState p.mem context p.env 3 0) 0
            (freeDeepState p.mem context env 5 0) := by
          simpa only [hv, ↓reduceIte, env, remaining, scan] using hdisp
        have hget : top.original.fields[top.visited]? = some top.original.fields[top.visited] :=
          List.getElem?_eq_getElem hlen
        obtain ⟨word, hw, hload⟩ := hi'.cursors.2.1.next_child hlt hget
        have hbytes := hi'.cursors.2.1.bytes
        have hwrite : ∀ j < 4, p.mem.writable ((top.address + 4) + UInt64.ofNat j) = true := by
          intro j hj
          rw [cell_offset4]
          exact (hi'.cursor_access top (by simp) (4 + j) (by omega)).2
        have hstep := freeDeep_resume_child p.mem context top.address scan remaining word env
          h8 h10 h9 hload hwrite
        obtain ⟨parent, hm, ha, _, hiNext⟩ := hi'.advance_complete_details hlt hlen
        let next : ReleasePoint nc := { p with
          mem := resumeParent p.mem top.address remaining
          current := some top.original.fields[top.visited]
          frames := advanceFrame top :: tail
          slots := advanceSlots parent.address top.location (advanceFrame top).suffix (cursorHead tail) p.slots
          env := ((resumeEnv env scan remaining word).insert 1 word).insert 2 top.address }
        right
        refine ⟨next, ⟨⟨⟨by simpa only [next, remaining, ha] using hiNext, word, hw, ?_, ?_⟩, ?_⟩,
          ?_, ⟨1, ?_⟩, ⟨[], noScalars, ?_⟩⟩,
          by simpa only [next, ha] using hi'.advance_protected hm remaining⟩
        · simp only [next, Std.HashMap.getElem?_insert]; rfl
        · simp only [next, Std.HashMap.getElem?_insert, cursorHead, advanceFrame]; rfl
        · have htok := cursorTokens_advance top tail hlen
          intro u hu k hrk
          have hmem : u ∈ p.current.toList ++ cursorTokens p.frames := by
            simp only [hc, hf, Option.toList_none, List.nil_append, htok]
            simpa only [next, Option.toList_some, List.cons_append, List.nil_append] using hu
          exact hpu u hmem k hrk
        · simpa only [ReleasePoint.rank, next, hc, hf] using cutpoint_resume_decreases p.heap top tail hlen
        · simpa only [DeepPointState, hc, next, Option.isSome_none, Bool.false_eq_true, ite_false,
            Option.isSome_some, ite_true, Nat.zero_add] using hdisp'.trans hstep
        · simp only [hc]
          exact ⟨rfl, by simpa only [next, hf, Option.toList_some, List.cons_append, List.nil_append] using
            (cursorTokens_advance top tail hlen).symm⟩

private theorem deepPoint_reaches_empty (p : ReleasePoint nc)
    {cmax addresses external context base bump limit}
    (hp : DeepPointValid p cmax addresses external context base bump limit) :
    ∃ final : ReleasePoint nc, ∃ charges,
      DeepPointValid final cmax addresses external context base bump limit ∧
      final.current = none ∧ final.frames = [] ∧
      dropAll p.heap (p.current.toList ++ cursorTokens p.frames) = some final.heap ∧
      Sem.Star (semStep freeDeepProgram) (DeepPointState p context) charges (DeepPointState final context) ∧
      ProtectedFrame p.mem final.mem context base bump := by
  rcases deepPoint_progress hp with ⟨hc, hf⟩ | ⟨next, hn, hframe⟩
  · exact ⟨p, 0, hp, hc, hf, by simp [hc, hf, cursorTokens, flattenPending, dropAll],
      .refl _, .refl _ _ _ _⟩
  · obtain ⟨final, laterCharges, hf, hc, hframes, hheap, hlater, hframe'⟩ :=
      deepPoint_reaches_empty next hn.1
    obtain ⟨charges, hsteps⟩ := hn.2.2.1
    exact ⟨final, charges + laterCharges, hf, hc, hframes,
      (deepPointMove_dropAll_eq hn).trans hheap, hsteps.trans hlater, hframe.trans hframe'⟩
termination_by p.rank
decreasing_by exact hn.2.1

/-- Whole-operation local entry theorem for `Rt.Rc.Gen.freeDeep`. -/
theorem freeDeep_entry_complete_frame
    {cmax} {heap : Own.Heap nc} {addresses mem external value context base bump limit slots lists}
    (h : ReleaseInvariant cmax heap addresses mem
      (fun location => external location + refsIn location [value]) none []
      context base bump limit slots lists)
    (word : Word) (hw : valueWord addresses value = some word)
    (hpu : PureUniqueTokens heap [value]) :
    ∃ heap' mem' slots' lists' clock,
      dropAll heap [value] = some heap' ∧
      ReleaseInvariant cmax heap' addresses mem' external none [] context base bump limit slots' lists' ∧
      eval freeDeepProgram clock [word] mem context = .ok ([], mem') ∧
      ProtectedFrame mem mem' context base bump := by
  let p : ReleasePoint nc := {
    heap, mem, current := some value, frames := [], slots, lists
    env := decDispatchEnv word }
  have hp : DeepPointValid p cmax addresses external context base bump limit := by
    refine ⟨⟨h.begin_release, word, hw, ?_, ?_⟩, ?_⟩
    · simp only [p, decDispatchEnv, Std.HashMap.getElem?_insert]; rfl
    · simp only [p, decDispatchEnv, cursorHead, Std.HashMap.getElem?_insert]; rfl
    · simpa [p, cursorTokens, flattenPending] using hpu
  obtain ⟨final, charges, hv, hc, hf, hheap, hpath, hframe⟩ := deepPoint_reaches_empty p hp
  have hzero : final.env[8]? = some 0 := by simpa only [hc, hf, cursorHead] using hv.1.2
  have hdone : Sem.Reaches (semStep freeDeepProgram) (DeepPointState final context) 0 (.ok ([], final.mem)) := by
    simpa [DeepPointState, hc] using freeDeep_done final.mem context final.env hzero
  have hr : Sem.Reaches (semStep freeDeepProgram) (DeepPointState p context) charges (.ok ([], final.mem)) := by
    simpa using Sem.Reaches.star hpath hdone
  have hinit := freeDeep_initial mem context word
  have hentry : Sem.Star (semStep freeDeepProgram)
      (freeDeepState mem context (decEnv word) 0 0) 0 (DeepPointState p context) := by
    apply Sem.Star.free
    · apply semStep_next.mpr
      simpa [p, DeepPointState] using freeDeep_entry mem context word
    · exact .refl _
  refine ⟨final.heap, final.mem, final.slots, final.lists, charges, ?_, ?_, ?_, hframe⟩
  · simpa [p, cursorTokens, flattenPending] using hheap
  · simpa only [hc, hf] using hv.1.1
  · exact (runs_eval hinit).eq (by simpa using Sem.Reaches.star hentry hr)

/-- **Ambient caller theorem for `Rt.Rc.Gen.freeDeep`**: embedded at any function index `fn` above
any suspended caller stack, `freeDeep` performs exact `Own.Rc.dropAll heap [value]`, preserves
`Gen.ReleaseInvariant` and `ProtectedFrame`, and returns cleanly to the caller — never reading,
testing, or modifying any live cell's refcount word. -/
theorem freeDeep_caller_complete_frame
    {cmax} {heap : Own.Heap nc} {addresses mem external value context base bump limit slots lists}
    (h : ReleaseInvariant cmax heap addresses mem
      (fun location => external location + refsIn location [value]) none []
      context base bump limit slots lists)
    (word : Word) (hw : valueWord addresses value = some word)
    (hpu : PureUniqueTokens heap [value])
    (P : Program) (fn : Nat) (hfn : P.funcs[fn]? = some freeDeep)
    (caller : Frame) (callers : List Frame) (hdsts : caller.dsts = []) :
    ∃ heap' mem' slots' lists' charges,
      dropAll heap [value] = some heap' ∧
      ReleaseInvariant cmax heap' addresses mem' external none [] context base bump limit slots' lists' ∧
      Sem.Star (semStep P)
        { mem, ctx := context, stack := { fn, label := 0, pos := 0, env := decEnv word } :: caller :: callers }
        charges { mem := mem', ctx := context, stack := caller :: callers } ∧
      ProtectedFrame mem mem' context base bump := by
  obtain ⟨heap', mem', slots', lists', clock, hs, hi, heval, hframe⟩ :=
    freeDeep_entry_complete_frame h word hw hpu
  have hinit := freeDeep_initial mem context word
  have hrun := (runs_eval hinit) clock
  dsimp only at hrun
  rw [heval] at hrun
  let frame : Frame := { fn := 0, label := 0, pos := 0, env := decEnv word }
  have hlocal : Sem.Reaches (semStep (localProgram freeDeep)) (localState mem context frame) clock (.ok ([], mem')) := by
    simpa only [localProgram, freeDeepProgram, localState, freeDeepState, frame] using hrun
  obtain ⟨charges, _, hsteps⟩ := local_success_transport freeDeep freeDeep_call_free P fn hfn mem context frame
    rfl caller callers (env := caller.env) hlocal (by simp [hdsts, bindParams])
  refine ⟨heap', mem', slots', lists', charges, hs, hi, ?_, hframe⟩
  have hc : { caller with env := caller.env, dsts := [] } = caller := by
    cases caller with
    | mk f l p e ds =>
      change ds = [] at hdsts; subst ds; rfl
  simpa only [ambientState, frame, hc] using hsteps

/-! ## Section 4: Count-free direct leaf/slot release (`Rt.Rc.Gen.freeLeaf`) on `Gen.ReleaseInvariant` -/

def freeLeafProgram : Program := { funcs := #[freeLeaf], main := 0 }

def freeLeafState (mem : X86.Memory) (context : Word) (env : Env) (label pos : Nat) : State :=
  { mem, ctx := context, stack := [{ fn := 0, label, pos, env }] }

theorem freeLeaf_call_free : CallFree freeLeaf := by
  simp [CallFree, freeLeaf]

private theorem dropAll_no_locs {heap : Heap nc} :
    ∀ {xs : List RVal}, (∀ k, refsIn k xs = 0) → dropAll heap xs = some heap
  | [], _ => by simp [dropAll]
  | x :: xs, hz => by
    have hx : ∀ l, x ≠ .loc l := fun l he => by
      have h1 := hz l; rw [he] at h1; simp [refsIn] at h1
    have hxs : ∀ k, refsIn k xs = 0 := fun k => by
      have h1 := hz k; simp [refsIn, hx k] at h1; exact h1
    have hrel : releaseOne heap x xs = some (heap, xs) := by
      cases x with
      | loc l => exact absurd rfl (hx l)
      | lit _ | ctor0 _ | erased => rfl
    rw [dropAll, hrel]; exact dropAll_no_locs hxs

/-- Recycling a unique live leaf cell (all fields non-loc, e.g. a reset shell or scalar leaf)
preserves `Gen.ReleaseInvariant` with zero field scanning. -/
theorem ReleaseInvariant.leaf_complete
    {cmax} {heap : Own.Heap nc} {addresses mem external location context base bump limit slots lists}
    (h : ReleaseInvariant cmax heap addresses mem external (some (.loc location)) []
      context base bump limit slots lists)
    {body} (hcell : heap.cell? location = some (.live 1 .dyn body))
    (hleaf : ∀ k, refsIn k body.fields = 0) :
    ∃ parent ∈ slots, addresses location = some parent.address ∧ parent.cls = classOf body.ctor ∧
      ReleaseInvariant cmax (setCell heap location .dead) addresses
        (recycleParent mem context (UInt64.ofNat parent.cls) parent.address ((lists parent.cls).headD 0))
        external none [] context base bump limit (recycleSlots parent.address slots)
        (pushFree lists parent.cls parent.address) := by
  obtain ⟨_, address, haddress, cell⟩ := h.live.cell location 1 .dyn body hcell
  obtain ⟨parent, hp, hk⟩ := h.partition.placed location 1 body hcell
  obtain ⟨r, b, hc, had, hcls⟩ := h.partition.live parent hp location hk
  rw [hcell] at hc
  have heq : r = 1 ∧ b = body := by simpa using hc.symm
  obtain ⟨hr, hb⟩ := heq
  subst r; subst b
  have hpa : parent.address = address := by
    rw [haddress] at had; exact (Option.some.inj had).symm
  have hbal : Balance heap external [.loc location] := by
    simpa [cursorTokens, flattenPending] using h.balance
  have hedges := (unique_has_no_survivor hcell hbal).2.2
  have vp := h.partition.valid parent hp
  have hbytes := cell.bytes
  have hnf := live_ne_free hk
  have hread : ∀ j < 8, mem.readable (parent.address + UInt64.ofNat j) = true := by
    intro j hj; rw [hpa]; exact cell.readable j (by omega)
  let oldHead := (lists parent.cls).headD 0
  let after := recycleParent mem context (UInt64.ofNat parent.cls) parent.address oldHead
  have hother : ∀ slot ∈ slots, slot ≠ parent →
      ObjectFrame mem after slot.address (8 * classWords slot.cls) :=
    fun slot hs hne => h.recycle_slot_frame hp hs hne oldHead
  refine ⟨parent, hp, by rw [hpa]; exact haddress, hcls, {
    balance := ?_
    live := ?_
    partition := h.partition.kill_free hp hk hcell
    cursors := trivial
    cursor_distinct := List.nodup_nil
    cursor_nonzero := fun _ hm => nomatch hm
    cursor_layout := fun _ hm => nomatch hm
    cursor_access := fun _ hm => nomatch hm
    cursor_class := fun _ hm => nomatch hm
    cursor_scan := fun _ hm => nomatch hm
    cursors_placed := fun _ _ _ he => by simp at he
    pending_exact := ?_
    free_exact := h.recycle_free_exact hp
    free_distinct := h.recycle_distinct hp hnf
    free_placed := fun _ _ hm => h.recycle_free_placed hp hnf hm
    free_chains := h.recycle_chains hp hnf hread
    free_heads := fun _ hl hu => h.recycle_heads hp oldHead hl hu
    head_writable := fun cls hl hu j hj => by
      simpa [after, recycleParent, X86.Memory.write] using h.head_writable cls hl hu j hj
    head_fit := h.head_fit
    context_fit := h.context_fit
    head_disjoint := fun cls hl hu slot hm => by
      obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hm
      have hs := h.head_disjoint cls hl hu old hold
      by_cases he : old.address = parent.address <;> simpa [he] using hs }⟩
  · have hb' := balance_free hcell hbal
    intro k
    have hk' := hb' k
    simp only [List.append_nil, Option.toList_none, List.nil_append, cursorTokens,
      hleaf k] at hk' ⊢
    exact hk'
  · apply h.live.kill hcell hedges
    intro loc r b a hne hold hmapping
    obtain ⟨slot, hs, hks⟩ := h.partition.placed loc r b hold
    obtain ⟨r', b', hc', had', hcls'⟩ := h.partition.live slot hs loc hks
    rw [hold] at hc'
    have hbb : b' = b := by cases hc'; rfl
    subst b'
    have hsa : slot.address = a := by rw [hmapping] at had'; exact (Option.some.inj had').symm
    have hne' : slot ≠ parent := by
      intro eq; subst slot; rw [hk] at hks; cases hks; exact hne rfl
    simpa only [hsa, hcls', cellBytesOf] using hother slot hs hne'
  · intro slot hm loc suffix pred
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hm
    by_cases he : old.address = parent.address
    · simp only [he, ite_true]
      constructor
      · intro hx; cases hx
      · rintro ⟨_, _, _, heq, _⟩; simp at heq
    · simpa only [he, ite_false] using h.pending_exact old hold loc suffix pred

/-- **Ambient caller theorem for `Rt.Rc.Gen.freeLeaf`** on the plain-RC heap: recycles an
immediate or unique leaf cell (including every `.dropSlot` reset shell!) directly onto its class's
free list without reading any count word or scanning any fields, returning `[1]` in `0` internal
charges. -/
theorem freeLeaf_caller_complete_frame
    {cmax} {heap : Own.Heap nc} {addresses mem external value context base bump limit slots lists}
    (h : ReleaseInvariant cmax heap addresses mem
      (fun location => external location + refsIn location [value]) none []
      context base bump limit slots lists)
    (word : Word) (hw : valueWord addresses value = some word)
    (hleaf : ∀ l, value = .loc l → ∃ body, heap.cell? l = some (.live 1 .dyn body) ∧
      ∀ k, refsIn k body.fields = 0)
    (P : Program) (fn : Nat) (hfn : P.funcs[fn]? = some freeLeaf)
    (caller : Frame) (callers : List Frame) {dummy : Nat} (hdsts : caller.dsts = [dummy]) :
    ∃ heap' mem' slots' lists',
      dropAll heap [value] = some heap' ∧
      ReleaseInvariant cmax heap' addresses mem' external none [] context base bump limit slots' lists' ∧
      Sem.Star (semStep P)
        { mem, ctx := context, stack := { fn, label := 0, pos := 0, env := decEnv word } :: caller :: callers }
        0 { mem := mem', ctx := context,
            stack := { caller with env := caller.env.insert dummy 1, dsts := [] } :: callers } ∧
      ProtectedFrame mem mem' context base bump := by
  have hstart := h.begin_release
  let frame : Frame := { fn := 0, label := 0, pos := 0, env := decEnv word }
  have hbind : bindParams caller.env caller.dsts [1] = some (caller.env.insert dummy 1) := by
    simp [hdsts, bindParams]
  by_cases hloc : ∃ l, value = .loc l
  · obtain ⟨l, rfl⟩ := hloc
    obtain ⟨body, hcell, hzero⟩ := hleaf l rfl
    obtain ⟨_, a, ha, cell⟩ := hstart.live.cell l 1 .dyn body hcell
    have hwa : word = a := by simp only [valueWord] at hw; exact Option.some.inj (hw.symm.trans ha)
    subst hwa
    obtain ⟨parent, hm, hpa, hcls, hiNext⟩ := hstart.leaf_complete hcell hzero
    have hpa' : parent.address = word := by
      rw [ha] at hpa; exact (Option.some.inj hpa).symm
    have vp := hstart.partition.valid parent hm
    let oldHead := (lists parent.cls).headD 0
    let clsWord := UInt64.ofNat parent.cls
    let e0 := decEnv word
    let e1 := e0.insert 1 clsWord
    let e2 := e1.insert 2 oldHead
    let m1 := mem.write .w64 word oldHead
    let m2 := recycleParent mem context clsWord word oldHead
    have h0 : e0[0]? = some word := by simp [e0, decEnv]
    have hc1 : e1[1]? = some clsWord := by simp only [e1, Std.HashMap.getElem?_insert]; rfl
    have hc2 : e2[1]? = some clsWord := by simp only [e2, e1, Std.HashMap.getElem?_insert]; rfl
    have ha2 : e2[0]? = some word := by
      simp only [e2, e1, Std.HashMap.getElem?_insert]; exact h0
    have hh2 : e2[2]? = some oldHead := by simp only [e2, Std.HashMap.getElem?_insert]; rfl
    have hclsLoad : loadWord mem .w8 .zero (word + 1) = some clsWord := by
      simpa [clsWord, hcls] using cell.class_load
    have hhead : loadWord mem .w64 .zero (context + clsWord * 8) = some oldHead := by
      have hh := (hstart.free_heads parent.cls vp.1 vp.2.1).read64
      unfold freeHeadAddress at hh
      simp only [oldHead, clsWord, loadWord, hh]
    have hbytes := cell.bytes
    have hw1 := write?_ok (w := .w64) (v := oldHead)
      (fun j hj => cell.writable j (by simp [X86.Width.bytes] at hj; omega))
    have hw2 : m1.write? .w64 (context + clsWord * 8) word = .ok m2 := by
      apply write?_ok (w := .w64)
      simpa [m1, X86.Memory.write, X86.Width.bytes, freeHeadAddress, clsWord] using
        hstart.head_writable parent.cls vp.1 vp.2.1
    have hlocal : Sem.Reaches (semStep (localProgram freeLeaf)) (localState mem context frame) 0
        (.ok ([1], m2)) := by
      have hstar : Sem.Star (semStep (localProgram freeLeaf)) (localState mem context frame) 0
          (freeLeafState m2 context e2 1 4) := by
        apply Sem.Star.free (s' := freeLeafState mem context e0 1 0)
        · apply semStep_next.mpr
          simp [step, localProgram, localState, freeLeafState, freeLeaf, v, i, to, Arg.eval, evalArgs,
            takeEdge, bindParams, frame, e0, h0, cell.pointer_branch]
        apply Sem.Star.free (s' := freeLeafState mem context e1 1 1)
        · apply semStep_next.mpr
          simp [step, localProgram, freeLeafState, freeLeaf, cellAddr, Stmt.exec, Rhs.eval,
            Addr.eval, dispWord, h0, hclsLoad, e1]
        apply Sem.Star.free (s' := freeLeafState mem context e2 1 2)
        · apply semStep_next.mpr
          simp [step, localProgram, freeLeafState, freeLeaf, Stmt.exec, Rhs.eval,
            Addr.eval, dispWord, X86.Scale.word, hc1, hhead, e2]
        apply Sem.Star.free (s' := freeLeafState m1 context e2 1 3)
        · apply semStep_next.mpr
          simp [step, localProgram, freeLeafState, freeLeaf, cellAddr, v, Stmt.exec,
            Addr.eval, Arg.eval, dispWord, ha2, hh2, hw1, m1]
        apply Sem.Star.free (s' := freeLeafState m2 context e2 1 4)
        · apply semStep_next.mpr
          simp [step, localProgram, freeLeafState, freeLeaf, v, Stmt.exec,
            Addr.eval, Arg.eval, dispWord, X86.Scale.word, ha2, hc2, hw2]
        exact .refl _
      apply Sem.Reaches.star hstar
      apply Sem.Reaches.final
      have last : semStep (localProgram freeLeaf) (freeLeafState m2 context e2 1 4) = .done ([1], m2) := by
        apply semStep_done.mpr
        simp [step, localProgram, freeLeafState, freeLeaf, i, evalArgs, Arg.eval]
      rw [last]; exact .done
    obtain ⟨charges, hle, hsteps⟩ := local_success_transport freeLeaf freeLeaf_call_free P fn hfn
      mem context frame rfl caller callers hlocal hbind
    have hch0 : charges = 0 := Nat.eq_zero_of_le_zero hle
    subst hch0
    have hdrop : dropAll heap [.loc l] = some (setCell heap l .dead) := by
      have hrel : releaseOne heap (.loc l) [] = some (setCell heap l .dead, body.fields) := by
        simp [releaseOne, hcell]
      rw [dropAll, hrel]
      exact dropAll_no_locs hzero
    refine ⟨setCell heap l .dead, m2, recycleSlots parent.address slots,
      pushFree lists parent.cls parent.address, hdrop,
      by simpa only [hpa', clsWord, oldHead, m2] using hiNext,
      by simpa only [ambientState, frame] using hsteps,
      by simpa only [hpa', clsWord, oldHead, m2] using hstart.recycle_protected hm oldHead⟩
  · have hnonloc : ∀ l, value ≠ .loc l := fun l he => hloc ⟨l, he⟩
    have htag := valueWord_immediate_tag hw hnonloc
    have h0 : (decEnv word)[0]? = some word := by simp [decEnv]
    have hlocal : Sem.Reaches (semStep (localProgram freeLeaf)) (localState mem context frame) 0
        (.ok ([1], mem)) := by
      have hstar : Sem.Star (semStep (localProgram freeLeaf)) (localState mem context frame) 0
          (freeLeafState mem context (decEnv word) 2 0) :=
        Sem.Star.free (semStep_next.mpr (by
          simp [step, localProgram, localState, freeLeafState, freeLeaf, v, i, to, Arg.eval, evalArgs,
            takeEdge, bindParams, frame, h0, Cond.holds, htag])) (.refl _)
      apply Sem.Reaches.star hstar
      apply Sem.Reaches.final
      have last : semStep (localProgram freeLeaf) (freeLeafState mem context (decEnv word) 2 0) = .done ([1], mem) := by
        apply semStep_done.mpr
        simp [step, localProgram, freeLeafState, freeLeaf, i, evalArgs, Arg.eval]
      rw [last]; exact .done
    obtain ⟨charges, hle, hsteps⟩ := local_success_transport freeLeaf freeLeaf_call_free P fn hfn
      mem context frame rfl caller callers hlocal hbind
    have hch0 : charges = 0 := Nat.eq_zero_of_le_zero hle
    subst hch0
    have hdrop : dropAll heap [value] = some heap := by
      cases value with
      | loc l => exact absurd rfl (hnonloc l)
      | lit _ | ctor0 _ | erased => simp [dropAll, releaseOne]
    exact ⟨heap, mem, slots, lists, hdrop, hstart.consume_immediate hnonloc,
      by simpa only [ambientState, frame] using hsteps, .refl _ _ _ _⟩

end IxCC.Rt.Rc.Gen
