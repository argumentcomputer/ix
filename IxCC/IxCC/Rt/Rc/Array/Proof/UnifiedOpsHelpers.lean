import IxCC.Rt.Rc.Array.Proof.UnifiedBasic
import IxCC.Rt.Rc.Array.Proof.ArrKinds
import IxCC.Rt.Rc.Array.Wrappers
import IxCC.Own.Plain.Proof.Owned.Array

/-! # Helpers for Certified RC Array Wrappers (`IxCC.Rt.Rc.Array.Proof.UnifiedOpsHelpers`)

Provides the common structures, algebraic heap equalities, saturation-failure lemmas, and
unified call specifications (`extract_boxed_unified`, `copySlice_boxed_unified`) shared by
the 10 tagged-ABI array wrapper proofs in `UnifiedOps.lean`. -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Array

variable {nc : Bool}

open Lir
open IxCC.Own (RVal Heap Body OMode Cell)
open IxCC.Own.Rc (Balance refsIn dynCount setCell dropAll releaseOne CanDup HeapOk BodyOk
  edgeCount reuseCell)
open IxCC.Rt.Proof (WordAt ListRel addr_toNat write?_ok read?_ok wordAt_write64)
open IxCC.Rt.Rc (maxClass classBytes classWords maxCount)
open IxCC.Rt.Rc.Procs (AddressMap valueWord v i to cellAddr storeCount Slot SlotKind)
open IxCC.X86 (Memory)
open Ops

/-! ## Section 1: Program Table & Wrapper Outcome Contracts -/

/-- All static-kind `.boxed` + `.packed .w8`/`.w16`/`.w32`/`.w64` underlying `Ops.*` procedures,
`Gen.decArr`, `Procs.inc`, and the static-kind array wrapper procedures installed in a LIR
program `P`. -/
structure ArrWrapperOk (P : Program) (t : ArrStaticFns)
    (wrapId : ElemKind → Src.ArrOp → Option FunId) (ll : ListLayout := {}) : Prop where
  fns : FnsOk P t.boxed.ops .boxed
  dec : P.funcs[t.boxed.ops.dec]? = some Gen.decArr
  size : P.funcs[t.boxed.size]? = some Ops.size
  get : P.funcs[t.boxed.get]? = some (Ops.get .boxed)
  set : P.funcs[t.boxed.set]? = some (Ops.set t.boxed.ops .boxed)
  push : P.funcs[t.boxed.push]? = some (Ops.push t.boxed.ops .boxed)
  pop : P.funcs[t.boxed.pop]? = some (Ops.pop t.boxed.ops .boxed)
  extract : P.funcs[t.boxed.extract]? = some (Ops.extract t.boxed.ops .boxed)
  copySlice : P.funcs[t.boxed.copySlice]? = some (Ops.copySlice t.boxed.ops .boxed)
  ofList : P.funcs[t.boxed.ofList]? = some (Ops.ofList t.boxed.ops .boxed)
  consCell : P.funcs[t.boxed.consCell]? = some (Ops.allocCell ListLayout.consCls ll.consHeader)
  toList : P.funcs[t.boxed.toList]? = some (Ops.toList t.boxed.ops .boxed t.boxed.consCell ll.nilWord)
  packedFns : ∀ pw, FnsOk P (t.packed pw).ops (.packed pw)
  packedDec : ∀ pw, (t.packed pw).ops.dec = t.boxed.ops.dec
  packedGet : ∀ pw, P.funcs[(t.packed pw).get]? = some (Ops.get (.packed pw))
  packedSet : ∀ pw, P.funcs[(t.packed pw).set]? = some (Ops.set (t.packed pw).ops (.packed pw))
  packedPush : ∀ pw, P.funcs[(t.packed pw).push]? = some (Ops.push (t.packed pw).ops (.packed pw))
  packedPop : ∀ pw, P.funcs[(t.packed pw).pop]? = some (Ops.pop (t.packed pw).ops (.packed pw))
  packedExtract : ∀ pw, P.funcs[(t.packed pw).extract]? = some (Ops.extract (t.packed pw).ops (.packed pw))
  packedCopySlice : ∀ pw, P.funcs[(t.packed pw).copySlice]? = some (Ops.copySlice (t.packed pw).ops (.packed pw))
  packedOfList : ∀ pw, P.funcs[(t.packed pw).ofList]? = some (Ops.ofList (t.packed pw).ops (.packed pw))
  packedToList : ∀ pw, P.funcs[(t.packed pw).toList]? =
    some (Ops.toList (t.packed pw).ops (.packed pw) t.boxed.consCell ll.nilWord)
  wrapperBoxed : ∀ op, supportedArrOp op = true →
    ∃ fn wf, wrapId .boxed op = some fn ∧ arrOpWrapperFunc t.boxed ll op = some wf ∧ P.funcs[fn]? = some wf
  wrapperPacked : ∀ (pw : X86.Width) (op : Src.ArrOp),
    match op with
    | .empty => wrapId (.packed pw) .empty = wrapId .boxed .empty
    | .size => wrapId (.packed pw) .size = wrapId .boxed .size
    | .toLimbs => pw = .w64 → ∃ fn, wrapId (.packed .w64) .toLimbs = some fn ∧
        P.funcs[fn]? = some (wrapToLimbs (t.forKind (.packed .w64)))
    | .ofLimbs => True
    | _ => ∃ fn wf, wrapId (.packed pw) op = some fn ∧
        packedOpWrapperFunc (t.forKind (.packed pw)) (.packed pw) ll op = some wf ∧
        P.funcs[fn]? = some wf

/-- Return value relation for a static-kind array wrapper result:
* `none`: tagged machine word `valueWord addresses res = some w`;
* `some pw`: raw packed `pw`-bit scalar `arrElemRel addresses (.packed pw) res w`. -/
def ArrResRel (addresses : AddressMap) (retW : Option X86.Width) (res : RVal) (w : Word) : Prop :=
  match retW with
  | none => valueWord addresses res = some w
  | some pw => arrElemRel addresses (.packed pw) res w

/-- Whether a static-kind array operation `op` at kind `k` returns a raw packed element. -/
def arrOpRetWidth (k : ElemKind) (op : Src.ArrOp) : Option X86.Width :=
  match k, op with
  | .packed pw, .get => some pw
  | _, _ => none

/-- Post-state kind guarantee for a returned array value (`res = .loc l'` implies `LiveArrKind`). -/
def ArrResKindOk (op : Src.ArrOp) (k : ElemKind) (addresses' : AddressMap) (mem' : Memory)
    (res : RVal) : Prop :=
  match op, res with
  | .replicate, .loc l | .set, .loc l | .push, .loc l | .pop, .loc l
  | .append, .loc l | .extract, .loc l | .copySlice, .loc l | .ofList, .loc l
  | .toLimbs, .loc l =>
    LiveArrKind addresses' mem' l k
  | _, _ => True

/-- The resources a static-kind wrapper for `op` at kind `k` on the operands `vs` may stop with:
`.heap` always, and `.natOverflow` only for `toList` of a `.packed .w64` array holding a natural
from `2^63` on, which the packed procedure cannot tag as an immediate. -/
def ArrStopOk (op : Src.ArrOp) (k : ElemKind) (H : Heap nc) (vs : List RVal)
    (r : Sem.Resource) : Prop :=
  r = .heap ∨ (r = .natOverflow ∧ op = .toList ∧ k = .packed .w64 ∧
    ∃ a qs n, vs = [a] ∧ a.asArr H = some qs ∧ RVal.lit (.nat n) ∈ qs ∧ 2 ^ 63 ≤ n)

/-- With every element of a `toList` operand of kind `.packed .w64` a natural below `2^63`, the
only resource a wrapper may stop with is `.heap`. -/
theorem ArrStopOk.eq_heap {op : Src.ArrOp} {k : ElemKind} {H : Heap nc} {vs : List RVal}
    {r : Sem.Resource} (hr : ArrStopOk op k H vs r)
    (hbelow : op = .toList → k = .packed .w64 → ∀ a qs, vs = [a] → a.asArr H = some qs →
      ∀ q ∈ qs, ∃ n, n < 2 ^ 63 ∧ q = .lit (.nat n)) :
    r = .heap := by
  rcases hr with hr | ⟨_, hop, hk, a, qs, n, hvs, has, hmem, hn⟩
  · exact hr
  · obtain ⟨m, hm, hq⟩ := hbelow hop hk a qs hvs has _ hmem
    cases hq
    omega

/-- Generalized outcome of calling a static-kind wrapper procedure on the operands `vs` when
`Own.Plain.evalArr H op vs lc = .ok (res, H')`:
either returns `resW` matching `ArrResRel` in an updated `UnifiedAllocatorReady` heap preserving
all prior `addresses`/`LiveArrKind`, keeping every reserved slot of the entry slot list `slots`,
and giving the result array kind `k`, OR halts with a resource stop allowed by `ArrStopOk`. -/
def ArrCallOutcomeK (P : Program) (fn : FunId) (entryEnv : Env) (k : ElemKind) (op : Src.ArrOp)
    (H H' : Heap nc) (res : RVal) (addresses : AddressMap) (mem : Memory)
    (external' : Nat → Nat) (context base _bump limit : Word) (slots : List Slot)
    (vs : List RVal) : Prop :=
  (∃ (resW : Word) (mem' : Memory) (bump' : Word) (addresses' : AddressMap) (slots' : List Slot)
      (lists' : Nat → List Word) (charges : Nat),
    Returns1 P fn entryEnv mem context charges resW mem' ∧
    UnifiedAllocatorReady H' addresses' mem' external' context base bump' limit slots' lists' ∧
    ReservedKept slots slots' ∧
    ArrResRel addresses' (arrOpRetWidth k op) res resW ∧
    (∀ l, l < H.size → addresses' l = addresses l) ∧
    ArrKindsPreserved H H' addresses addresses' mem mem' ∧
    ArrResKindOk op k addresses' mem' res ∧
    mem'.readable = mem.readable ∧
    mem'.writable = mem.writable) ∨
  (∃ r : Sem.Resource, ArrStopOk op k H vs r ∧ ∀ rest : List Frame, ∃ c : Nat, ∀ clock : Nat,
    Sem.Reaches (semStep P)
      (State.mk mem context ({ fn, label := 0, pos := 0, env := entryEnv } :: rest))
      (clock + c) (.resource r))

theorem ArrCallOutcomeK.of_heap {P : Program} {fn : FunId} {entryEnv : Env}
    {k : ElemKind} {op : Src.ArrOp} {H H' : Heap nc} {res : RVal}
    {addresses : AddressMap} {mem : Memory} {external' : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {vs : List RVal}
    (h : ∀ rest : List Frame, ∃ c : Nat, ∀ clock : Nat,
      Sem.Reaches (semStep P)
        (State.mk mem context ({ fn, label := 0, pos := 0, env := entryEnv } :: rest))
        (clock + c) (.resource .heap)) :
    ArrCallOutcomeK P fn entryEnv k op H H' res addresses mem external' context base bump limit
      slots vs :=
  Or.inr ⟨.heap, .inl rfl, h⟩

theorem TagPreserved.to_arrKindsPreserved {H H' : Heap nc} {addresses addresses' : AddressMap}
    {mem mem' : Memory}
    (haddr : ∀ l, l < H.size → addresses' l = addresses l)
    (htag : LiveTagPreserved H' addresses mem mem') :
    ArrKindsPreserved H H' addresses addresses' mem mem' := by
  intro l refs mode body k hl hc' ⟨addr, ha, hload⟩
  refine ⟨addr, (haddr l hl).trans ha, ?_⟩
  rw [htag l refs mode body addr hc' ha, hload]

theorem memFrame_arrKindsPreserved_of_live {H H' : Heap nc} {addresses addresses' : AddressMap}
    {mem mem' : Memory} {external : Nat → Nat} {context base bump limit : Word}
    {slots : List Slot} {lists : Nat → List Word} {t : Nat → Prop}
    (hready : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (haddr : ∀ l, l < H.size → addresses' l = addresses l)
    (hf : MemFrame mem mem' t)
    (hlive : ∀ l refs mode body, l < H.size → H'.cell? l = some (.live refs mode body) →
      ∃ r0 m0 b0, H.cell? l = some (.live r0 m0 b0))
    (hout : ∀ (slot : Slot) (l : Nat), slot ∈ slots → slot.kind = .live l →
      (∃ refs mode body, H'.cell? l = some (.live refs mode body)) →
      ∀ x, slot.address.toNat + 2 ≤ x → x < slot.address.toNat + 4 → ¬ t x) :
    ArrKindsPreserved H H' addresses addresses' mem mem' := by
  intro l refs mode body k hl hc' ⟨addr, ha, hload⟩
  obtain ⟨r0, m0, b0, hc0⟩ := hlive l refs mode body hl hc'
  obtain ⟨_, slot, hsm, hsk, hsa, hlc⟩ := hready.idle.live_slot hc0
  rw [hsa] at ha; cases ha
  have hfit : slot.address.toNat + 4 ≤ 2 ^ 64 := by
    have := hlc.fit; have := hlc.classBytes_ge_16; omega
  refine ⟨slot.address, (haddr l hl).trans hsa, ?_⟩
  rw [memFrame_loadTag_eq hf hfit (hout slot l hsm hsk ⟨refs, mode, body, hc'⟩), hload]

/-- An `AllocStep` fresh-cell write (`AllocBytes ∨ CellBytes b cls'`) preserves `LiveArrKind`
on every pre-existing live cell `< H.size`! -/
theorem UnifiedAllocatorReady.allocStep_arrKindsPreserved
    {H H' : Heap nc} {addresses : AddressMap} {mem mem' : Memory} {external : Nat → Nat}
    {context base bump bump' limit : Word} {slots : List Slot} {lists lists' : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    {cls : Nat} {b : Word}
    (hstep : AllocStep bump lists cls b bump' lists')
    (hpost : MemFrame mem mem' (fun y => AllocBytes context lists y ∨ CellBytes b cls y))
    (hlive : ∀ l refs mode body, l < H.size → H'.cell? l = some (.live refs mode body) →
      ∃ r0 m0 b0, H.cell? l = some (.live r0 m0 b0)) :
    ArrKindsPreserved H H' addresses (placeAddr addresses H.size b) mem mem' := by
  refine memFrame_arrKindsPreserved_of_live h
    (fun l hl => by simp [placeAddr, Nat.ne_of_lt hl]) hpost hlive ?_
  intro slot l hsm hsk _ x hx1 hx2 ht
  have halloc := h.idle.slot_allocated hsm (by rw [hsk]; intro hc; cases hc)
  have h16 := h.idle.slot_bytes_pos hsm
  rcases ht with hal | hcb
  · exact halloc.not_allocBytes h.toArrayAllocator x (by omega) (by omega) hal
  · obtain ⟨hcb1, hcb2⟩ := hcb
    have hdisj : slot.address.toNat + classBytes slot.cls ≤ b.toNat ∨
        b.toNat + classBytes cls ≤ slot.address.toNat := by
      rcases hstep with ⟨hhead, _, rfl⟩ | ⟨_, rfl, rfl, rfl⟩
      · obtain ⟨sb, hsbM, rfl, rfl, hsbFree⟩ :=
          h.idle.free_placed cls b (by rw [hhead]; exact List.mem_cons_self)
        obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hsm
        obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem hsbM
        have hneIdx : i1 ≠ i2 := by intro e; subst e; rw [hsbFree] at hsk; cases hsk
        exact h.idle.slot_disjoint i1 i2 slots[i1] slots[i2]
          (List.getElem?_eq_getElem hi1) (List.getElem?_eq_getElem hi2) hneIdx
      · left; exact (h.idle.slot_valid slot hsm).2.2.2.2.2
    rcases hdisj with hd | hd <;> omega

/-- Tokens produced as fresh results by `op` (`[res]` for `.fresh _`, `[]` for `.imm`/`.borrowed`). -/
def arrResTokens (op : Src.ArrOp) (res : RVal) : List RVal :=
  match (Own.Plain.arrSig op).result with
  | .fresh _ => [res]
  | _ => []

/-- Post-operation external root counts after an array primitive `op` returns `res`. -/
def arrNextExternal (external : Nat → Nat) (op : Src.ArrOp) (vs : List RVal) (res : RVal) :
    Nat → Nat :=
  fun k =>
    external k - refsIn k (Own.Plain.consumedVals (Own.Plain.arrSig op).args vs) +
      refsIn k (arrResTokens op res)

/-- Outcome of calling a wrapper procedure when `Own.Plain.evalArr H op vs = .ok (res, H')`:
either it returns a word representing `res` in an updated `UnifiedAllocatorReady` heap
(extending `addresses` only at locations `≥ H.size` and keeping every reserved slot of the entry
slot list `slots`), OR it halts with `.resource .heap`
(capacity overflow, arena OOM, or refcount saturation). -/
def ArrCallOutcome (P : Program) (fn : FunId) (entryEnv : Env)
    (H H' : Heap nc) (res : RVal) (addresses : AddressMap) (mem : Memory)
    (external' : Nat → Nat) (context base _bump limit : Word) (slots : List Slot) : Prop :=
  (∃ (resW : Word) (mem' : Memory) (bump' : Word) (addresses' : AddressMap) (slots' : List Slot)
      (lists' : Nat → List Word) (charges : Nat),
    Returns1 P fn entryEnv mem context charges resW mem' ∧
    UnifiedAllocatorReady H' addresses' mem' external' context base bump' limit slots' lists' ∧
    ReservedKept slots slots' ∧
    valueWord addresses' res = some resW ∧
    (∀ l, l < H.size → addresses' l = addresses l) ∧
    mem'.readable = mem.readable ∧
    mem'.writable = mem.writable) ∨
  (∀ rest : List Frame, ∃ c : Nat, ∀ clock : Nat,
    Sem.Reaches (semStep P)
      (State.mk mem context ({ fn, label := 0, pos := 0, env := entryEnv } :: rest))
      (clock + c) (.resource .heap))

/-- Outcome of calling a wrapper procedure when `Own.Plain.evalArr H op vs = .trap`. -/
def ArrTrapOutcome (P : Program) (fn : FunId) (entryEnv : Env)
    (mem : Memory) (context : Word) : Prop :=
  ∀ rest : List Frame, ∃ c : Nat, ∀ clock : Nat,
    Sem.Reaches (semStep P)
      (State.mk mem context ({ fn, label := 0, pos := 0, env := entryEnv } :: rest))
      (clock + c) .trap

/-- Helper: build an `ArrCallOutcome` from a `.resource .heap` trace at `clock + c`. -/
theorem ArrCallOutcome.of_resource {P : Program} {fn : FunId} {entryEnv : Env}
    {H H' : Heap nc} {res : RVal} {addresses : AddressMap} {mem : Memory}
    {external' : Nat → Nat} {context base bump limit : Word} {slots : List Slot}
    (h : ∀ rest : List Frame, ∃ c : Nat, ∀ clock : Nat,
      Sem.Reaches (semStep P)
        (State.mk mem context ({ fn, label := 0, pos := 0, env := entryEnv } :: rest))
        (clock + c) (.resource .heap)) :
    ArrCallOutcome P fn entryEnv H H' res addresses mem external' context base bump limit slots :=
  Or.inr h

/-- Helper: `reaches_trap_blk` at block `lbl`, `pos = 0`. -/
theorem reaches_trap_blk {p : Program} {fn lbl : Nat} {f : Func} {blk : Block}
    {env : Env} {mem : Memory} {ctx : Word} {rest : List Frame} {clock : Nat}
    (hf : p.funcs[fn]? = some f) (hb : f.blocks[lbl]? = some blk)
    (hpos : blk.body.size = 0) (hterm : blk.term = .trap) :
    Sem.Reaches (semStep p)
      (State.mk mem ctx ({ fn, label := lbl, pos := 0, env } :: rest)) clock .trap :=
  reaches_trap hf hb (by omega) hterm

/-- Helper: lift a callee's `Returns1` to a caller `Sem.Star` with explicit `c'`. -/
theorem star_call1_wrap {p : Program} {fn lbl pos : Nat} {f gFunc : Func} {blk : Block}
    {d : VReg} {g : FunId} {args : List Arg} {vals : List Word} {env calleeEnv : Env}
    {mem mem' : Memory} {ctx res : Word} {rest : List Frame} {c c' c'' : Nat} {endS : State}
    (hf : p.funcs[fn]? = some f) (hb : f.blocks[lbl]? = some blk)
    (hpos : pos < blk.body.size) (hst : blk.body[pos]'hpos = .call [d] g args)
    (hargs : evalArgs env args = some vals) (hg : p.funcs[g]? = some gFunc)
    (hbind : bindParams {} gFunc.params vals = some calleeEnv)
    (hret : Returns1 p g calleeEnv mem ctx c res mem')
    (hrest : Sem.Star (semStep p)
      (State.mk mem' ctx ({ fn, label := lbl, pos := pos + 1, env := env.insert d res } :: rest))
      c' endS)
    (hc : c'' = c + 1 + c') :
    Sem.Star (semStep p) (State.mk mem ctx ({ fn, label := lbl, pos, env } :: rest)) c'' endS :=
  star_call1_eq hf hb hpos hst hargs hg hbind hret hrest (by omega)

/-- Helper: `Returns2` call inside a wrapper body. -/
theorem star_call2_wrap {p : Program} {fn lbl pos : Nat} {f gFunc : Func} {blk : Block}
    {d1 d2 : VReg} {g : FunId} {args : List Arg} {vals : List Word} {env calleeEnv : Env}
    {mem mem' : Memory} {ctx r1 r2 : Word} {rest : List Frame} {c c' c'' : Nat} {endS : State}
    (hf : p.funcs[fn]? = some f) (hb : f.blocks[lbl]? = some blk)
    (hpos : pos < blk.body.size) (hst : blk.body[pos]'hpos = .call [d1, d2] g args)
    (hargs : evalArgs env args = some vals) (hg : p.funcs[g]? = some gFunc)
    (hbind : bindParams {} gFunc.params vals = some calleeEnv)
    (hret : Returns2 p g calleeEnv mem ctx c r1 r2 mem')
    (hrest : Sem.Star (semStep p)
      (State.mk mem' ctx (Frame.mk fn lbl (pos + 1)
        ((env.insert d1 r1).insert d2 r2) [] :: rest))
      c' endS)
    (hc : c'' = c + 1 + c') :
    Sem.Star (semStep p) (State.mk mem ctx ({ fn, label := lbl, pos, env } :: rest)) c'' endS := by
  subst hc
  have h1 := step_call (mem := mem) (context := ctx) hf hb hpos hst hargs hg hbind (rest := rest)
  have h2 := hret { fn, label := lbl, pos := pos + 1, env, dsts := [d1, d2] } rest d1 d2 rfl
  have hcomb := Sem.Star.charge h1 h2
  have h3 := Sem.Star.trans hcomb hrest
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h3

/-- Helper: bind environment matching `bindParams {} params ws`. -/
def env2 (a b : Word) : Env := (({} : Env).insert 0 a).insert 1 b
def env3 (a b c : Word) : Env := ((({} : Env).insert 0 a).insert 1 b).insert 2 c
def env5 (a b c d e : Word) : Env :=
  ((((({} : Env).insert 0 a).insert 1 b).insert 2 c).insert 3 d).insert 4 e

/-! ## Section 2: Array Value Extraction & Disjointness Helpers -/

/-- From `a.asArr H = some fs` in a `UnifiedAllocatorReady` heap, either `a` is the empty
array immediate (`fs = []`, `w = 1`, odd), OR `a = .loc l` backed by a live dynamic `ArrCell`
of some supported kind `k` (`SupportedKind k`) with `0 < fs.length`, `w = slot.address` (even),
and `ListRel (arrElemRel addresses k) fs xs`. -/
theorem arrCell_of_asArr
    {H : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {a : RVal} {w : Word} {fs : List RVal}
    (hc0 : ∀ c, a = .ctor0 c → c.key = .arr → c = Fir.arrInfo 0)
    (hw : valueWord addresses a = some w) (has : a.asArr H = some fs) :
    (a = .ctor0 (Fir.arrInfo 0) ∧ fs = [] ∧ w = 1 ∧ Cond.holds .tnz .w64 w 1 = true) ∨
    (∃ (l refs cap : Nat) (k : ElemKind) (body : Body) (slot : Slot) (xs : List Word),
      SupportedKind k ∧
      a = .loc l ∧
      H.cell? l = some (.live refs .dyn body) ∧
      body.ctor = Fir.arrInfo body.fields.length ∧
      fs = body.fields ∧
      0 < fs.length ∧
      slot ∈ slots ∧
      slot.kind = .live l ∧
      addresses l = some slot.address ∧
      w = slot.address ∧
      Cond.holds .tnz .w64 w 1 = false ∧
      ArrCell mem slot.address refs slot.cls cap k xs ∧
      ListRel (arrElemRel addresses k) fs xs) := by
  cases a with
  | lit _ | erased => simp [RVal.asArr] at has
  | ctor0 c =>
    simp only [RVal.asArr] at has
    split at has
    · next hc =>
      cases has
      have hce := hc0 c rfl hc
      subst hce
      have hw1 : w = 1 := Option.some.inj (hw.symm.trans (valueWord_emptyArr addresses))
      exact Or.inl ⟨rfl, rfl, hw1, by rw [hw1]; decide⟩
    · cases has
  | loc l =>
    rw [RVal.asArr_loc] at has
    split at has
    · next refs mode body hcl =>
      split at has
      · next hctor =>
        simp only [Option.some.injEq] at has
        subst has
        obtain ⟨rfl, slot, hsm, hsk, ha, hcell⟩ := h.idle.live_slot hcl
        have hweq : w = slot.address := Option.some.inj (hw.symm.trans ha)
        cases hcell with
        | ctor hne _ _ => exact absurd hctor.1 hne
        | nat n hb _ _ hlc hnc =>
          subst hb hnc
          have hge := hlc.ge
          simp [Own.natCellAt, Own.natCell?, Own.natBody, hge] at hctor
        | arr hctorEq hne k hk cap xs hac hrel =>
          have heven : Cond.holds .tnz .w64 slot.address 1 = false := by
            have h0 : slot.address &&& 1 = 0 := by
              apply UInt64.toNat_inj.mp
              rw [UInt64.toNat_and, show (UInt64.toNat 1) = 2 ^ 1 - 1 from rfl,
                Nat.and_two_pow_sub_one_eq_mod, show (UInt64.toNat 0) = 0 from rfl]
              have hal := hac.shell.aligned; omega
            simp [Cond.holds, X86.Width.truncate, X86.Width.mask, h0]
          exact Or.inr ⟨l, refs, cap, k, body, slot, xs, hk, rfl, hcl, hctorEq, rfl, hne,
            hsm, hsk, ha, hweq, by rw [hweq]; exact heven, hac, hrel⟩
      · cases has
    · cases has

/-- Every element of an array in a `UnifiedAllocatorReady` heap has `CanDup H u` and live
dynamic children. -/
theorem UnifiedAllocatorReady.arr_elems_canDup
    {H : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H) {a : RVal} {fs : List RVal} (has : a.asArr H = some fs) :
    ∀ u ∈ fs, CanDup H u ∧ (∀ child, u = .loc child → ∃ cr cb, H.cell? child = some (.live cr .dyn cb)) := by
  intro u hu
  cases a with
  | lit _ | erased => simp [RVal.asArr] at has
  | ctor0 c =>
    simp only [RVal.asArr] at has
    split at has
    · cases has; cases hu
    · cases has
  | loc l =>
    rw [RVal.asArr_loc] at has
    split at has
    · next refs mode body hcl =>
      split at has
      · cases has
        obtain ⟨rfl, _, _, _, _, _⟩ := h.idle.live_slot hcl
        cases u with
        | lit _ | ctor0 _ | erased => exact ⟨trivial, fun _ hc => by cases hc⟩
        | loc child =>
          obtain ⟨cr, cb, hch⟩ := h.idle.fields_live l refs body child hcl hu
          have hpos := (hHok child cr .dyn cb hch).2.1
          exact ⟨by simp [CanDup, dynCount, hch]; exact hpos,
            fun c hc => by cases hc; exact ⟨cr, cb, hch⟩⟩
      · cases has
    · cases has

/-- Any `CountWords ws` lies strictly outside `[s.address + 8, s.address + classBytes s.cls)` for
EVERY slot `s ∈ slots` — even if `s`'s own pointer appears in `ws`! -/
theorem UnifiedAllocatorReady.listRel_countWords_apart_plus8
    {H : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    {vs : List RVal} {ws : List Word}
    (hrel : ListRel (fun v w => valueWord addresses v = some w) vs ws)
    (hdup : ∀ v ∈ vs, CanDup H v)
    {s : Slot} (hs : s ∈ slots) :
    ∀ x, CountWords ws x → ¬ (s.address.toNat + 8 ≤ x ∧ x < s.address.toNat + classBytes s.cls) := by
  intro x ⟨w, hw, hptr, hx1, hx2⟩ ⟨hlo, hhi⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
  have hjv : j < vs.length := by rw [listRel_len hrel]; exact hj
  have hvw := listRel_get hrel j hjv hj
  obtain ⟨_, _, _, slot, _, _, hsm, _, hsa, _⟩ :=
    h.val_word_ptr_fit hvw (hdup _ (List.getElem_mem hjv)) hptr
  rw [← hsa] at hx1 hx2
  by_cases heq : slot.address = s.address
  · rw [heq] at hx2; omega
  · have h8 := h.idle.slot_bytes_pos hsm
    rcases h.idle.slot_disjoint_of_ne hsm hs heq with hd | hd <;> omega

/-- List-level `ListRel` preservation under `take`, `drop`, `append`, `set`, `dropLast`, `replicate`. -/
theorem listRel_take {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : ListRel R xs ys) (n : Nat) : ListRel R (xs.take n) (ys.take n) := by
  induction h generalizing n with
  | nil => simp; exact .nil
  | cons h0 _ ih =>
    cases n with
    | zero => simp; exact .nil
    | succ k => simp; exact .cons h0 (ih k)

theorem listRel_drop {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : ListRel R xs ys) (n : Nat) : ListRel R (xs.drop n) (ys.drop n) := by
  induction h generalizing n with
  | nil => simp; exact .nil
  | cons h0 hrest ih =>
    cases n with
    | zero => exact .cons h0 hrest
    | succ k => simp; exact ih k

theorem listRel_append {α β : Type} {R : α → β → Prop} {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h1 : ListRel R xs₁ ys₁) (h2 : ListRel R xs₂ ys₂) :
    ListRel R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h1 with
  | nil => exact h2
  | cons h0 _ ih => exact .cons h0 ih

theorem listRel_set {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : ListRel R xs ys) {i : Nat} {a : α} {b : β} (hab : R a b) :
    ListRel R (xs.set i a) (ys.set i b) := by
  induction h generalizing i with
  | nil => simp; exact .nil
  | cons h0 hrest ih =>
    cases i with
    | zero => exact .cons hab hrest
    | succ k => exact .cons h0 (ih (i := k))

theorem listRel_dropLast {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : ListRel R xs ys) : ListRel R xs.dropLast ys.dropLast := by
  rw [List.dropLast_eq_take, List.dropLast_eq_take, listRel_len h]
  exact listRel_take h _

theorem listRel_replicate {α β : Type} {R : α → β → Prop} {a : α} {b : β}
    (hab : R a b) (n : Nat) : ListRel R (List.replicate n a) (List.replicate n b) := by
  induction n with
  | zero => exact .nil
  | succ k ih => exact .cons hab ih

theorem listRel_extractList {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : ListRel R xs ys) (start stop : Nat) :
    ListRel R (Src.ArraySpec.extractList xs start stop) (Src.ArraySpec.extractList ys start stop) := by
  unfold Src.ArraySpec.extractList
  rw [listRel_len h]
  exact listRel_take (listRel_drop h start) _

theorem listRel_copySliceList {α β : Type} {R : α → β → Prop}
    {ys₁ zs₁ : List α} {ys₂ zs₂ : List β}
    (hy : ListRel R ys₁ ys₂) (hz : ListRel R zs₁ zs₂) (sOff dOff len : Nat) :
    ListRel R (Src.ArraySpec.copySliceList ys₁ sOff zs₁ dOff len)
      (Src.ArraySpec.copySliceList ys₂ sOff zs₂ dOff len) := by
  unfold Src.ArraySpec.copySliceList
  rw [listRel_len hy, listRel_len hz]
  exact listRel_append (listRel_append (listRel_extractList hz _ _) (listRel_extractList hy _ _))
    (listRel_extractList hz _ _)

/-! ## Section 3: Algebraic Heap Equalities & List Identities -/

theorem copySliceList_empty_dst {α : Type} (ys : List α) (sOff dOff len : Nat) :
    Src.ArraySpec.copySliceList ys sOff [] dOff len =
      Src.ArraySpec.extractList ys sOff (sOff + len) := by
  unfold Src.ArraySpec.copySliceList Src.ArraySpec.extractList
  simp

theorem copySliceList_empty_src {α : Type} (zs : List α) (sOff dOff len : Nat) :
    Src.ArraySpec.copySliceList [] sOff zs dOff len = zs := by
  unfold Src.ArraySpec.copySliceList Src.ArraySpec.extractList
  simp only [List.length_nil, Nat.zero_sub, Nat.min_zero, Nat.add_zero, List.drop_zero,
    List.take_zero, List.append_nil, Nat.min_self]
  have h1 : min dOff zs.length ≤ zs.length := Nat.min_le_right _ _
  have h2 : zs.take (min dOff zs.length) = zs.take dOff := by
    rw [List.take_eq_take_iff]; simp
  have h3 : (zs.drop dOff).take (zs.length - dOff) = zs.drop dOff := by
    apply List.take_of_length_le; simp
  rw [Nat.sub_zero, h2, h3, List.take_append_drop]

theorem copySliceList_append {α : Type} (a b : List α) :
    Src.ArraySpec.copySliceList b 0 a a.length b.length = a ++ b := by
  unfold Src.ArraySpec.copySliceList Src.ArraySpec.extractList
  simp [show a.length - (a.length + b.length) = 0 by omega]

theorem extractList_all {α : Type} (xs : List α) :
    Src.ArraySpec.extractList xs 0 xs.length = xs := by
  simp [Src.ArraySpec.extractList]

/-- `Own.Rc.inc H v 1` explicitly updates `cell? k` by adding `refsIn k [v]` to dynamic live counts. -/
theorem inc1_cell_exact {H H' : Heap nc} {v : RVal} (h : Own.Rc.inc H v 1 = some H')
    (hHok : HeapOk H) :
    H'.size = H.size ∧
    ∀ k, H'.cell? k = match H.cell? k with
      | some (.live rc .dyn b) => some (.live (rc + refsIn k [v]) .dyn b)
      | c => c := by
  cases v with
  | lit _ | ctor0 _ | erased =>
    cases h
    refine ⟨rfl, fun k => ?_⟩
    cases hc : H.cell? k with
    | none => rfl
    | some c => cases c with
      | dead => rfl
      | live rc m b => cases m <;> simp [refsIn]
  | loc l =>
    simp only [Own.Rc.inc, Own.Rc.changeCount] at h
    split at h
    · next rc b hc =>
      split at h
      · cases h
      · simp only [bind, Option.bind] at h
        have hlt : l < H.size := Own.Proof.cell?_some hc
        split at h
        · cases h
        · cases h
          refine ⟨Own.Rc.setCell_size H l _, fun k => ?_⟩
          rw [Own.Rc.setCell_cell H l _ hlt k]
          by_cases hk : l = k
          · subst hk; simp [hc, refsIn]
          · simp only [hk, ↓reduceIte]
            cases hc2 : H.cell? k with
            | none => rfl
            | some c => cases c with
              | dead => rfl
              | live r m bd =>
                have hne : ¬ RVal.loc l = RVal.loc k := fun e => by cases e; exact hk rfl
                cases m <;> simp [refsIn, hne]
    · next rc b hc =>
      cases h
      have := (hHok l rc .static b hc).1
      cases this
    · cases h

/-- `Own.Plain.incList H us = some H₁` explicitly characterizes every cell of `H₁`:
size is unchanged, and every live dynamic cell `k` has its count increased by `refsIn k us`. -/
theorem incList_cell_exact : ∀ {us : List RVal} {H H₁ : Heap nc},
    Own.Plain.incList H us = some H₁ → HeapOk H →
    H₁.size = H.size ∧
    ∀ k, H₁.cell? k = match H.cell? k with
      | some (.live rc .dyn b) => some (.live (rc + refsIn k us) .dyn b)
      | c => c
  | [], H, H₁, h, _ => by
    cases h
    refine ⟨rfl, fun k => ?_⟩
    cases hc : H.cell? k with
    | none => rfl
    | some c => cases c with
      | dead => rfl
      | live rc m b => cases m <;> simp [refsIn]
  | u :: us, H, H₁, h, hHok => by
    simp only [Own.Plain.incList] at h
    cases h1 : Own.Rc.inc H u 1 with
    | none => simp [h1] at h
    | some Hm =>
      simp only [h1, bind, Option.bind] at h
      obtain ⟨hsz1, hc1⟩ := inc1_cell_exact h1 hHok
      have hHokm : HeapOk Hm := by
        intro loc r m b hcl
        rw [hc1 loc] at hcl
        cases hc0 : H.cell? loc with
        | none => simp [hc0] at hcl
        | some c => cases c with
          | dead => simp [hc0] at hcl
          | live r0 m0 b0 =>
            cases m0 with
            | static =>
              simp [hc0] at hcl; rcases hcl with ⟨rfl, rfl, rfl⟩
              exact hHok loc r0 .static b0 hc0
            | dyn =>
              simp [hc0] at hcl; rcases hcl with ⟨rfl, rfl, rfl⟩
              have := hHok loc r0 .dyn b0 hc0
              exact ⟨rfl, by omega, this.2.2⟩
      obtain ⟨hsz2, hc2⟩ := incList_cell_exact h hHokm
      refine ⟨hsz2.trans hsz1, fun k => ?_⟩
      rw [hc2 k, hc1 k]
      cases hc0 : H.cell? k with
      | none => rfl
      | some c => cases c with
        | dead => rfl
        | live rc m b =>
          cases m with
          | static => rfl
          | dyn => simp [refsIn, Nat.add_assoc]

/-- Two heaps with equal `cell?` at every index and equal `size` are equal (`=`). -/
theorem heap_ext {H₁ H₂ : Heap nc} (hsz : H₁.size = H₂.size) (hcell : ∀ k, H₁.cell? k = H₂.cell? k) :
    H₁ = H₂ := by
  cases H₁ with | mk c1 =>
  cases H₂ with | mk c2 =>
  congr 1
  apply Array.ext
  · exact hsz
  · intro i hi1 hi2
    have := hcell i
    simp only [Own.Heap.cell?, Array.getElem?_eq_getElem hi1, Array.getElem?_eq_getElem hi2,
      Option.some.injEq] at this
    exact this

/-- `dropAll H (.loc l :: rest)` on a shared dynamic cell `refs > 1` simply decrements `l` by 1. -/
theorem dropAll_shared_cons {H : Heap nc} {l refs : Nat} {body : Body} {rest : List RVal}
    (hc : H.cell? l = some (.live refs .dyn body)) (hsh : 1 < refs) :
    dropAll H (.loc l :: rest) = dropAll (setCell H l (.live (refs - 1) .dyn body)) rest := by
  have hrel : releaseOne H (.loc l) rest = some (setCell H l (.live (refs - 1) .dyn body), rest) := by
    match refs, hc, hsh with
    | 0, _, h => omega
    | 1, _, h => omega
    | r + 2, hc, _ => simp [releaseOne, hc]
  rw [dropAll, hrel]

/-- `dropAll H [.loc l]` on a shared dynamic cell `refs > 1` simply decrements `l` by 1. -/
theorem dropAll_shared_loc {H : Heap nc} {l refs : Nat} {body : Body}
    (hc : H.cell? l = some (.live refs .dyn body)) (hsh : 1 < refs) :
    dropAll H [.loc l] = some (setCell H l (.live (refs - 1) .dyn body)) := by
  rw [dropAll_shared_cons hc hsh, dropAll]

/-- `dropAll H (v :: rest)` on any non-location value skips `v`. -/
theorem dropAll_nonloc_cons {H : Heap nc} {v : RVal} {rest : List RVal} (hnl : ∀ l, v ≠ .loc l) :
    dropAll H (v :: rest) = dropAll H rest := by
  cases v with
  | loc l => exact absurd rfl (hnl l)
  | lit a =>
    have hrel : releaseOne H (.lit a) rest = some (H, rest) := rfl
    rw [dropAll, hrel]
  | ctor0 c =>
    have hrel : releaseOne H (.ctor0 c) rest = some (H, rest) := rfl
    rw [dropAll, hrel]
  | erased =>
    have hrel : releaseOne H .erased rest = some (H, rest) := rfl
    rw [dropAll, hrel]

/-- `dropAll H [v]` on any non-location value is `some H`. -/
theorem dropAll_nonloc {H : Heap nc} {v : RVal} (hnl : ∀ l, v ≠ .loc l) :
    dropAll H [v] = some H := by
  rw [dropAll_nonloc_cons hnl, dropAll]

/-- Helper: out-of-bounds lookup on an allocated heap is `none`. -/
theorem alloc_cell_none {H : Heap nc} {b : Body} {k : Nat} (hk : H.size + 1 ≤ k) :
    (H.alloc .rc b).2.cell? k = none := by
  have hsz : (H.alloc .rc b).2.size = H.size + 1 := Own.Proof.alloc_size .rc H b
  exact Array.getElem?_eq_none (by unfold Own.Heap.size at hsz hk; omega)

/-- `Own.Plain.incList` distributes over list append. -/
theorem incList_append (H : Heap nc) (xs ys : List RVal) :
    Own.Plain.incList H (xs ++ ys) = (Own.Plain.incList H xs).bind (fun H₁ => Own.Plain.incList H₁ ys) := by
  induction xs generalizing H with
  | nil => simp [Own.Plain.incList]
  | cons x xs ih =>
    simp only [List.cons_append, Own.Plain.incList]
    cases Own.Rc.inc H x 1 with
    | none => rfl
    | some Hm => exact ih Hm

/-- Helper: `dropAll` on a single value `v` after incrementing `v` by `+1` restores the cell count!
Specifically, if `H₁` comes from `incList H (v :: rest)` and `H₀` comes from `incList H rest`,
then `dropAll (H₁.alloc .rc body).2 [v] = some (H₀.alloc .rc body).2`! -/
theorem dropAll_cancel_inc_alloc {H H₀ H₁ : Heap nc} {v : RVal} {rest : List RVal} {body : Body}
    (hHok : HeapOk H)
    (hi0 : Own.Plain.incList H rest = some H₀)
    (hi1 : Own.Plain.incList H (v :: rest) = some H₁) :
    dropAll (H₁.alloc .rc body).2 [v] = some (H₀.alloc .rc body).2 := by
  obtain ⟨hsz0, hc0⟩ := incList_cell_exact hi0 hHok
  obtain ⟨hsz1, hc1⟩ := incList_cell_exact hi1 hHok
  cases v with
  | lit _ | ctor0 _ | erased =>
    rw [dropAll_nonloc (fun _ hc => by cases hc)]
    congr 1
    apply heap_ext
    · rw [Own.Proof.alloc_size, Own.Proof.alloc_size, hsz1, hsz0]
    · intro k
      by_cases hk : k = H.size
      · subst hk
        rw [show H.size = H₁.size from hsz1.symm, Own.Proof.alloc_cell]
        rw [show H₁.size = H₀.size from hsz1.trans hsz0.symm, Own.Proof.alloc_cell]
      · by_cases hlt : k < H.size
        · rw [(Own.Proof.Ext.alloc .rc H₁ body).2 k (by omega),
            (Own.Proof.Ext.alloc .rc H₀ body).2 k (by omega), hc1 k, hc0 k]
          cases hck : H.cell? k with
          | none => rfl
          | some c => cases c with
            | dead => rfl
            | live rc m b => cases m <;> simp [refsIn]
        · rw [alloc_cell_none (by omega), alloc_cell_none (by omega)]
  | loc l =>
    -- Since `inc H (.loc l) 1` succeeded inside `incList H (.loc l :: rest)`, `H.cell? l` is live dyn!
    simp only [Own.Plain.incList] at hi1
    cases hinc : Own.Rc.inc H (.loc l) 1 with
    | none => simp [hinc] at hi1
    | some Hm =>
      have hlLive : ∃ rc b, H.cell? l = some (.live rc .dyn b) ∧ 0 < rc := by
        simp only [Own.Rc.inc, Own.Rc.changeCount] at hinc
        split at hinc
        · next rc b hcl =>
          split at hinc
          · cases hinc
          · exact ⟨rc, b, hcl, (hHok l rc .dyn b hcl).2.1⟩
        · next rc b hcl => exact absurd (hHok l rc .static b hcl).1 (by decide)
        · cases hinc
      obtain ⟨rc, b, hcl, hpos⟩ := hlLive
      have hlLt : l < H.size := Own.Proof.cell?_some hcl
      have hcl1 : (H₁.alloc .rc body).2.cell? l =
          some (.live (rc + (1 + refsIn l rest)) .dyn b) := by
        rw [(Own.Proof.Ext.alloc .rc H₁ body).2 l (by omega), hc1 l, hcl]
        simp [refsIn]
      rw [dropAll_shared_loc hcl1 (by omega)]
      congr 1
      apply heap_ext
      · rw [Own.Rc.setCell_size, Own.Proof.alloc_size, Own.Proof.alloc_size, hsz1, hsz0]
      · intro k
        have hlLt' : l < (H₁.alloc .rc body).2.size := by rw [Own.Proof.alloc_size]; omega
        rw [Own.Rc.setCell_cell _ l _ hlLt' k]
        by_cases hlk : l = k
        · subst hlk
          simp only [↓reduceIte]
          rw [(Own.Proof.Ext.alloc .rc H₀ body).2 l (by omega), hc0 l, hcl]
          congr 2; omega
        · simp only [hlk, ↓reduceIte]
          by_cases hk : k = H.size
          · subst hk
            rw [show H.size = H₁.size from hsz1.symm, Own.Proof.alloc_cell]
            rw [show H₁.size = H₀.size from hsz1.trans hsz0.symm, Own.Proof.alloc_cell]
          · by_cases hlt : k < H.size
            · rw [(Own.Proof.Ext.alloc .rc H₁ body).2 k (by omega),
                (Own.Proof.Ext.alloc .rc H₀ body).2 k (by omega), hc1 k, hc0 k]
              cases hck : H.cell? k with
              | none => rfl
              | some c => cases c with
                | dead => rfl
                | live r m bd =>
                  have hne : ¬ RVal.loc l = RVal.loc k := fun e => by cases e; exact hlk rfl
                  cases m <;> simp [refsIn, hne]
            · rw [alloc_cell_none (by omega), alloc_cell_none (by omega)]

/-- Algebraic equality for shared `push`: incrementing `fs` + allocating `fs ++ [v]` + decrementing
shared `l` yields the EXACT same heap as `placeCopy H .push [.loc l, v] (fs ++ [v])`! -/
theorem push_shared_heap_eq {H H₁ H₂ : Heap nc} {l refs : Nat} {bodyA : Body} {v : RVal}
    (hHok : HeapOk H) (hcl : H.cell? l = some (.live refs .dyn bodyA)) (hsh : 1 < refs)
    (hi1 : Own.Plain.incList H bodyA.fields = some H₁)
    (hplace : Own.Plain.placeCopy H .push [.loc l, v] (bodyA.fields ++ [v]) = .ok (.loc H.size, H₂)) :
    setCell (H₁.alloc .rc (Own.Plain.arrBody (bodyA.fields ++ [v]))).2 l (.live (refs - 1) .dyn bodyA) = H₂ := by
  unfold Own.Plain.placeCopy at hplace
  cases hiP : Own.Plain.incList H (bodyA.fields ++ [v]) with
  | none => simp [hiP] at hplace
  | some HP =>
    simp only [hiP, Own.Plain.consumedVals, Own.Plain.arrSig] at hplace
    cases hd : dropAll (HP.alloc .rc (Own.Plain.arrBody (bodyA.fields ++ [v]))).2 [.loc l, v] with
    | none => simp [hd, Sem.Result.ofOption] at hplace
    | some H₃ =>
      simp only [hd, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
      obtain ⟨_, rfl⟩ := hplace
      -- Compare `dropAll (HP.alloc ...) [.loc l, v]` directly with `setCell (H₁.alloc ...) l (refs - 1)`!
      obtain ⟨hsz1, hc1⟩ := incList_cell_exact hi1 hHok
      obtain ⟨hszP, hcP⟩ := incList_cell_exact hiP hHok
      have hlLt : l < H.size := Own.Proof.cell?_some hcl
      have hlNoSelf : refsIn l bodyA.fields = 0 := by
        apply Own.Plain.refsIn_zero_of_avoid
        intro u hu heq
        subst heq
        have := (hHok l refs .dyn bodyA hcl).2.2.2.2 l hu
        omega
      -- First step of `dropAll [.loc l, v]`: `l` has count `refs + refsIn l [v] ≥ 2`, so it decrements by 1!
      have hclP : (HP.alloc .rc (Own.Plain.arrBody (bodyA.fields ++ [v]))).2.cell? l =
          some (.live (refs + refsIn l [v]) .dyn bodyA) := by
        rw [(Own.Proof.Ext.alloc .rc HP _).2 l (by omega), hcP l, hcl]
        simp [Own.Rc.refsIn_append, hlNoSelf]
      have hd1 := dropAll_shared_cons (rest := [v]) hclP (by omega)
      -- Second step: drop `[v]` from `setCell (HP.alloc ...) l (refs + refsIn l [v] - 1)`!
      let Hmid := setCell (HP.alloc .rc (Own.Plain.arrBody (bodyA.fields ++ [v]))).2 l
        (.live (refs + refsIn l [v] - 1) .dyn bodyA)
      have hd2 : dropAll Hmid [v] =
          some (setCell (H₁.alloc .rc (Own.Plain.arrBody (bodyA.fields ++ [v]))).2 l
            (.live (refs - 1) .dyn bodyA)) := by
        by_cases hnl : ∀ lv, v ≠ RVal.loc lv
        · rw [dropAll_nonloc hnl]
          congr 1
          have hrv0 : ∀ k, refsIn k [v] = 0 := fun k => by
            cases v with
            | loc lv => exact absurd rfl (hnl lv)
            | lit _ | ctor0 _ | erased => simp [refsIn]
          apply heap_ext
          · simp [Hmid, Own.Rc.setCell_size, Own.Proof.alloc_size, hszP, hsz1]
          · intro k
            have hlP' : l < (HP.alloc .rc (Own.Plain.arrBody (bodyA.fields ++ [v]))).2.size := by
              rw [Own.Proof.alloc_size]; omega
            have hl1' : l < (H₁.alloc .rc (Own.Plain.arrBody (bodyA.fields ++ [v]))).2.size := by
              rw [Own.Proof.alloc_size]; omega
            simp only [Hmid]
            rw [Own.Rc.setCell_cell _ l _ hlP' k, Own.Rc.setCell_cell _ l _ hl1' k]
            by_cases hlk : l = k
            · subst hlk; simp [hrv0]
            · simp only [hlk, ↓reduceIte]
              by_cases hk : k = H.size
              · subst hk
                rw [show H.size = HP.size from hszP.symm, Own.Proof.alloc_cell]
                rw [show HP.size = H₁.size from hszP.trans hsz1.symm, Own.Proof.alloc_cell]
              · by_cases hlt : k < H.size
                · rw [(Own.Proof.Ext.alloc .rc HP _).2 k (by omega),
                    (Own.Proof.Ext.alloc .rc H₁ _).2 k (by omega), hcP k, hc1 k]
                  cases hck : H.cell? k with
                  | none => rfl
                  | some c => cases c with
                    | dead => rfl
                    | live r m bd => cases m <;> simp [Own.Rc.refsIn_append, hrv0]
                · rw [alloc_cell_none (by omega), alloc_cell_none (by omega)]
        · have hloc : ∃ lv, v = RVal.loc lv := by
            cases v with
            | loc lv => exact ⟨lv, rfl⟩
            | lit _ => exact absurd (fun _ hc => by cases hc) hnl
            | ctor0 _ => exact absurd (fun _ hc => by cases hc) hnl
            | erased => exact absurd (fun _ hc => by cases hc) hnl
          obtain ⟨lv, rfl⟩ := hloc
          have hlvLive : ∃ rv bv, H.cell? lv = some (.live rv .dyn bv) ∧ 0 < rv := by
            have := incList_append H bodyA.fields [.loc lv]
            rw [hi1] at this; simp only [Option.bind_some] at this
            rw [this] at hiP
            simp only [Own.Plain.incList] at hiP
            cases hinc : Own.Rc.inc H₁ (.loc lv) 1 with
            | none => simp [hinc] at hiP
            | some _ =>
              simp only [Own.Rc.inc, Own.Rc.changeCount] at hinc
              split at hinc
              · next r1 b1 hc1lv =>
                split at hinc
                · cases hinc
                · rw [hc1 lv] at hc1lv
                  cases hclv : H.cell? lv with
                  | none => simp [hclv] at hc1lv
                  | some c => cases c with
                    | dead => simp [hclv] at hc1lv
                    | live r0 m0 b0 =>
                      cases m0 with
                      | static => simp [hclv] at hc1lv
                      | dyn => exact ⟨r0, b0, rfl, (hHok lv r0 .dyn b0 hclv).2.1⟩
              · next r1 b1 hc1lv =>
                rw [hc1 lv] at hc1lv
                cases hclv : H.cell? lv with
                | none => simp [hclv] at hc1lv
                | some c => cases c with
                  | dead => simp [hclv] at hc1lv
                  | live r0 m0 b0 =>
                    cases m0 with
                    | static => exact absurd (hHok lv r0 .static b0 hclv).1 (by decide)
                    | dyn => simp [hclv] at hc1lv
              · cases hinc
          obtain ⟨rv, bv, hclv, hrvPos⟩ := hlvLive
          have hlvLt : lv < H.size := Own.Proof.cell?_some hclv
          have hlP' : l < (HP.alloc .rc (Own.Plain.arrBody (bodyA.fields ++ [.loc lv]))).2.size := by
            rw [Own.Proof.alloc_size]; omega
          have hmidLv : Hmid.cell? lv =
              some (.live (if l = lv then refs else rv + refsIn lv bodyA.fields + 1) .dyn
                (if l = lv then bodyA else bv)) := by
            simp only [Hmid]
            rw [Own.Rc.setCell_cell _ l _ hlP' lv]
            by_cases hllv : l = lv
            · subst hllv; simp [refsIn]
            · simp only [hllv, ↓reduceIte]
              rw [(Own.Proof.Ext.alloc .rc HP _).2 lv (by omega), hcP lv, hclv]
              simp [Own.Rc.refsIn_append, refsIn, Nat.add_assoc]
          have hgt1 : 1 < (if l = lv then refs else rv + refsIn lv bodyA.fields + 1) := by
            split <;> omega
          rw [dropAll_shared_loc hmidLv hgt1]
          congr 1
          apply heap_ext
          · simp [Hmid, Own.Rc.setCell_size, Own.Proof.alloc_size, hszP, hsz1]
          · intro k
            have hlvP' : lv < Hmid.size := by simp [Hmid, Own.Rc.setCell_size, Own.Proof.alloc_size]; omega
            have hl1' : l < (H₁.alloc .rc (Own.Plain.arrBody (bodyA.fields ++ [.loc lv]))).2.size := by
              rw [Own.Proof.alloc_size]; omega
            rw [Own.Rc.setCell_cell Hmid lv _ hlvP' k, Own.Rc.setCell_cell _ l _ hl1' k]
            by_cases hlv : lv = k
            · subst hlv
              simp only [↓reduceIte]
              by_cases hlk : l = lv
              · subst hlk; simp
              · simp only [hlk, ↓reduceIte]
                rw [(Own.Proof.Ext.alloc .rc H₁ _).2 lv (by omega), hc1 lv, hclv]
                simp only []; congr 2
            · simp only [hlv, ↓reduceIte]
              simp only [Hmid]
              rw [Own.Rc.setCell_cell _ l _ hlP' k]
              by_cases hlk : l = k
              · subst hlk
                have hne : ¬ RVal.loc lv = RVal.loc l := fun e => by cases e; exact hlv rfl
                simp [refsIn, hne]
              · simp only [hlk, ↓reduceIte]
                by_cases hk : k = H.size
                · subst hk
                  rw [show H.size = HP.size from hszP.symm, Own.Proof.alloc_cell]
                  rw [show HP.size = H₁.size from hszP.trans hsz1.symm, Own.Proof.alloc_cell]
                · by_cases hlt : k < H.size
                  · rw [(Own.Proof.Ext.alloc .rc HP _).2 k (by omega),
                      (Own.Proof.Ext.alloc .rc H₁ _).2 k (by omega), hcP k, hc1 k]
                    cases hck : H.cell? k with
                    | none => rfl
                    | some c => cases c with
                      | dead => rfl
                      | live r m bd =>
                        have hne : ¬ RVal.loc lv = RVal.loc k := fun e => by cases e; exact hlv rfl
                        cases m <;> simp [Own.Rc.refsIn_append, refsIn, hne]
                  · rw [alloc_cell_none (by omega), alloc_cell_none (by omega)]
      rw [hd1, hd2] at hd
      exact Option.some.inj hd

/-- Algebraic equality for shared `pop`: incrementing `fs.dropLast` + allocating `fs.dropLast` +
decrementing shared `l` yields the EXACT same heap as `placeCopy H .pop [.loc l] fs.dropLast`! -/
theorem pop_shared_heap_eq {H H₁ H₂ : Heap nc} {l refs : Nat} {bodyA : Body}
    (hHok : HeapOk H) (hcl : H.cell? l = some (.live refs .dyn bodyA)) (hsh : 1 < refs)
    (hi1 : Own.Plain.incList H bodyA.fields.dropLast = some H₁)
    (hplace : Own.Plain.placeCopy H .pop [.loc l] bodyA.fields.dropLast = .ok (.loc H.size, H₂)) :
    setCell (H₁.alloc .rc (Own.Plain.arrBody bodyA.fields.dropLast)).2 l (.live (refs - 1) .dyn bodyA) = H₂ := by
  unfold Own.Plain.placeCopy at hplace
  simp only [hi1, Own.Plain.consumedVals, Own.Plain.arrSig] at hplace
  obtain ⟨hsz1, hc1⟩ := incList_cell_exact hi1 hHok
  have hlLt : l < H.size := Own.Proof.cell?_some hcl
  have hlNoSelf : refsIn l bodyA.fields.dropLast = 0 := by
    apply Own.Plain.refsIn_zero_of_avoid
    intro u hu heq
    subst heq
    rw [List.dropLast_eq_take] at hu
    have hmem : RVal.loc l ∈ bodyA.fields := List.mem_of_mem_take hu
    have := (hHok l refs .dyn bodyA hcl).2.2.2.2 l hmem
    omega
  have hcl1 : (H₁.alloc .rc (Own.Plain.arrBody bodyA.fields.dropLast)).2.cell? l =
      some (.live refs .dyn bodyA) := by
    rw [(Own.Proof.Ext.alloc .rc H₁ _).2 l (by omega), hc1 l, hcl]
    simp [hlNoSelf]
  have hd := dropAll_shared_loc hcl1 hsh
  rw [hd] at hplace
  simp only [Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
  exact hplace.2

/-- Algebraic equality for shared `set`: incrementing all `fs` + allocating `fs.set j v` +
decrementing shared `l` + dropping `fs[j]` yields the EXACT same heap as
`placeCopy H .set [.loc l, .lit (.nat j), v] (fs.set j v)`! -/
theorem set_shared_heap_eq {H H₁ H₂ H₃ : Heap nc} {l refs j : Nat} {bodyA : Body} {v : RVal}
    (hHok : HeapOk H) (hcl : H.cell? l = some (.live refs .dyn bodyA)) (hsh : 1 < refs)
    (hj : j < bodyA.fields.length)
    (hi1 : Own.Plain.incList H bodyA.fields = some H₁)
    (hdropOld : dropAll
      (setCell (H₁.alloc .rc (Own.Plain.arrBody (bodyA.fields.set j v))).2 l (.live (refs - 1) .dyn bodyA))
      [bodyA.fields[j]] = some H₂)
    (hplace : Own.Plain.placeCopy H .set [.loc l, .lit (.nat j), v] (bodyA.fields.set j v) =
      .ok (.loc H.size, H₃)) :
    H₂ = H₃ := by
  -- Both `H₂` and `H₃` only modify refcounts of existing dynamic cells (never killing any cell!)
  -- and append the exact same body `arrBody (bodyA.fields.set j v)` at `H.size`, with identical net count deltas!
  unfold Own.Plain.placeCopy at hplace
  cases hiP : Own.Plain.incList H (bodyA.fields.set j v) with
  | none => simp [hiP] at hplace
  | some HP =>
    simp only [hiP, Own.Plain.consumedVals, Own.Plain.arrSig] at hplace
    cases hdP : dropAll (HP.alloc .rc (Own.Plain.arrBody (bodyA.fields.set j v))).2 [.loc l, v] with
    | none => simp [hdP, Sem.Result.ofOption] at hplace
    | some H₃' =>
      simp only [hdP, Option.map_some, Sem.Result.ofOption, Sem.Result.ok.injEq, Prod.mk.injEq] at hplace
      obtain ⟨_, rfl⟩ := hplace
      obtain ⟨hsz1, hc1⟩ := incList_cell_exact hi1 hHok
      obtain ⟨hszP, hcP⟩ := incList_cell_exact hiP hHok
      have hlLt : l < H.size := Own.Proof.cell?_some hcl
      have hlNoSelf : refsIn l bodyA.fields = 0 := by
        apply Own.Plain.refsIn_zero_of_avoid
        intro u hu heq; subst heq
        have := (hHok l refs .dyn bodyA hcl).2.2.2.2 l hu; omega
      have hsetRefs : ∀ k, refsIn k (bodyA.fields.set j v) + refsIn k [bodyA.fields[j]] =
          refsIn k bodyA.fields + refsIn k [v] := by
        intro k
        exact Own.Plain.refsIn_set k v (List.getElem?_eq_getElem hj)
      -- Characterize `H₂` explicitly!
      let Hw := setCell (H₁.alloc .rc (Own.Plain.arrBody (bodyA.fields.set j v))).2 l
        (.live (refs - 1) .dyn bodyA)
      have hl1' : l < (H₁.alloc .rc (Own.Plain.arrBody (bodyA.fields.set j v))).2.size := by
        rw [Own.Proof.alloc_size]; omega
      have hleOld : ∀ k, refsIn k [bodyA.fields[j]] ≤ refsIn k bodyA.fields := by
        intro k
        have hmem : bodyA.fields[j] ∈ bodyA.fields := List.getElem_mem hj
        cases hfj : bodyA.fields[j] with
        | lit _ | ctor0 _ | erased => simp [refsIn]
        | loc m =>
          by_cases hmk : m = k
          · subst hmk; simp only [refsIn, ↓reduceIte, Nat.add_zero]
            exact Own.Rc.refsIn_pos (by rwa [← hfj])
          · have hne : ¬ RVal.loc m = RVal.loc k := fun e => by cases e; exact hmk rfl
            simp [refsIn, hne]
      have hH₂_cell : H₂.size = H.size + 1 ∧
          ∀ k, H₂.cell? k =
            if k = H.size then some (.live 1 .dyn (Own.Plain.arrBody (bodyA.fields.set j v)))
            else match H.cell? k with
              | some (.live rc .dyn b) =>
                some (.live (rc + refsIn k bodyA.fields - refsIn k [bodyA.fields[j]] - (if l = k then 1 else 0)) .dyn b)
              | c => c := by
        by_cases hnlOld : ∀ lo, bodyA.fields[j] ≠ RVal.loc lo
        · rw [dropAll_nonloc hnlOld] at hdropOld
          cases hdropOld
          have hrOld0 : ∀ k, refsIn k [bodyA.fields[j]] = 0 := fun k => by
            apply Own.Plain.refsIn_zero_of_avoid
            intro u hu heq; simp only [List.mem_singleton] at hu; rw [hu] at heq; exact hnlOld k heq
          refine ⟨by simp [Own.Rc.setCell_size, Own.Proof.alloc_size, hsz1], fun k => ?_⟩
          rw [Own.Rc.setCell_cell _ l _ hl1' k]
          by_cases hlk : l = k
          · subst hlk
            simp [Nat.ne_of_lt hlLt, hcl, hlNoSelf, hrOld0]
          · simp only [hlk, ↓reduceIte]
            by_cases hk : k = H.size
            · subst hk; simp only [↓reduceIte]
              rw [show H.size = H₁.size from hsz1.symm, Own.Proof.alloc_cell]; rfl
            · simp only [hk, ↓reduceIte]
              by_cases hlt : k < H.size
              · rw [(Own.Proof.Ext.alloc .rc H₁ _).2 k (by omega), hc1 k]
                cases hck : H.cell? k with
                | none => rfl
                | some c => cases c with
                  | dead => rfl
                  | live r m bd => cases m <;> simp [hrOld0]
              · have hNone : H.cell? k = none := Array.getElem?_eq_none (by unfold Own.Heap.size at *; omega)
                rw [alloc_cell_none (by omega), hNone]
        · have hlocOld : ∃ lo, bodyA.fields[j] = RVal.loc lo := by
            generalize hold : bodyA.fields[j] = ov
            cases ov with
            | loc lo => exact ⟨lo, rfl⟩
            | lit _ => exact absurd (fun _ hc => by rw [hold] at hc; cases hc) hnlOld
            | ctor0 _ => exact absurd (fun _ hc => by rw [hold] at hc; cases hc) hnlOld
            | erased => exact absurd (fun _ hc => by rw [hold] at hc; cases hc) hnlOld
          obtain ⟨lo, hold⟩ := hlocOld
          have hloLtL : lo < l := (hHok l refs .dyn bodyA hcl).2.2.2.2 lo (by rw [← hold]; exact List.getElem_mem hj)
          have hloNeL : l ≠ lo := by omega
          have hloLive : ∃ ro bo, H.cell? lo = some (.live ro .dyn bo) ∧ 0 < ro := by
            -- `bodyA.fields` was incremented in `hi1`, so `lo` must be live dyn in `H`!
            have hmem : RVal.loc lo ∈ bodyA.fields := by rw [← hold]; exact List.getElem_mem hj
            -- `incList` on `bodyA.fields` only succeeds when `lo` is live dyn; even easier, `hi1` implies `hc1 lo`
            -- Wait: let's prove via `H.cell? lo`: if `H.cell? lo` were none/dead/static, `refsIn lo bodyA.fields > 0`!
            have hpos := Own.Rc.refsIn_pos hmem
            -- Check `Own.Plain.incList_canDup` directly by cases on `H.cell? lo`:
            have hcd : CanDup H (.loc lo) := by
              have haux : ∀ (xs : List RVal) (H₀ Hx : Heap nc),
                  Own.Plain.incList H₀ xs = some Hx → HeapOk H₀ →
                  ∀ u ∈ xs, CanDup H₀ u := by
                intro xs
                induction xs with
                | nil => intro _ _ _ _ _ hm; cases hm
                | cons a as ih =>
                  intro H₀ Hx hinc hok u hu
                  simp only [Own.Plain.incList] at hinc
                  cases hia : Own.Rc.inc H₀ a 1 with
                  | none => simp [hia] at hinc
                  | some Hm =>
                    simp only [hia, bind, Option.bind] at hinc
                    have haDup : CanDup H₀ a := by
                      cases a with
                      | lit _ | ctor0 _ | erased => trivial
                      | loc lk =>
                        simp only [Own.Rc.inc, Own.Rc.changeCount] at hia
                        split at hia
                        · next r b hc =>
                          split at hia
                          · cases hia
                          · simp [CanDup, dynCount, hc]; exact (hok lk r .dyn b hc).2.1
                        · next r b hc => exact absurd (hok lk r .static b hc).1 (by decide)
                        · cases hia
                    rcases List.mem_cons.mp hu with rfl | hu'
                    · exact haDup
                    · obtain ⟨_, hcm⟩ := inc1_cell_exact hia hok
                      have hokm : HeapOk Hm := by
                        intro loc r m bd hclm
                        rw [hcm loc] at hclm
                        cases h0 : H₀.cell? loc with
                        | none => simp [h0] at hclm
                        | some c => cases c with
                          | dead => simp [h0] at hclm
                          | live r0 m0 b0 =>
                            cases m0 with
                            | static => simp [h0] at hclm; rcases hclm with ⟨rfl, rfl, rfl⟩; exact hok loc r0 .static b0 h0
                            | dyn => simp [h0] at hclm; rcases hclm with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, by have := (hok loc r0 .dyn b0 h0).2.1; omega, (hok loc r0 .dyn b0 h0).2.2⟩
                      have hdupm := ih Hm Hx hinc hokm u hu'
                      cases u with
                      | lit _ | ctor0 _ | erased => trivial
                      | loc lk =>
                        simp only [CanDup, dynCount] at hdupm ⊢
                        rw [hcm lk] at hdupm
                        cases h0 : H₀.cell? lk with
                        | none => simp [h0] at hdupm
                        | some c => cases c with
                          | dead => simp [h0] at hdupm
                          | live r0 m0 b0 =>
                            cases m0 with
                            | static => simp [h0] at hdupm
                            | dyn => simp; exact (hok lk r0 .dyn b0 h0).2.1
              exact haux bodyA.fields H H₁ hi1 hHok (.loc lo) hmem
            cases hclo : H.cell? lo with
            | none => simp [CanDup, dynCount, hclo] at hcd
            | some c => cases c with
              | dead => simp [CanDup, dynCount, hclo] at hcd
              | live ro mo bo =>
                cases mo with
                | static => simp [CanDup, dynCount, hclo] at hcd
                | dyn => exact ⟨ro, bo, rfl, by simpa [CanDup, dynCount, hclo] using hcd⟩
          obtain ⟨ro, bo, hclo, hroPos⟩ := hloLive
          have hposF : 0 < refsIn lo bodyA.fields := Own.Rc.refsIn_pos (by rw [← hold]; exact List.getElem_mem hj)
          have hwLo : Hw.cell? lo = some (.live (ro + refsIn lo bodyA.fields) .dyn bo) := by
            simp only [Hw]
            rw [Own.Rc.setCell_cell _ l _ hl1' lo, ite_eq_right hloNeL,
              (Own.Proof.Ext.alloc .rc H₁ _).2 lo (by omega), hc1 lo, hclo]
          rw [hold, dropAll_shared_loc hwLo (by omega)] at hdropOld
          cases hdropOld
          have hloW : lo < Hw.size := by simp [Hw, Own.Rc.setCell_size, Own.Proof.alloc_size]; omega
          refine ⟨by simp [Hw, Own.Rc.setCell_size, Own.Proof.alloc_size, hsz1], fun k => ?_⟩
          rw [Own.Rc.setCell_cell Hw lo _ hloW k]
          by_cases hlo : lo = k
          · subst hlo
            simp only [↓reduceIte, show lo ≠ H.size by omega, hclo, hold, refsIn, hloNeL]
            congr 2
          · simp only [hlo, ↓reduceIte, Hw]
            rw [Own.Rc.setCell_cell _ l _ hl1' k]
            by_cases hlk : l = k
            · subst hlk
              have hne : ¬ RVal.loc lo = RVal.loc l := fun e => by cases e; exact hlo rfl
              simp [Nat.ne_of_lt hlLt, hcl, hlNoSelf, hold, refsIn, hne]
            · simp only [hlk, ↓reduceIte]
              by_cases hk : k = H.size
              · subst hk; simp only [↓reduceIte]
                rw [show H.size = H₁.size from hsz1.symm, Own.Proof.alloc_cell]; rfl
              · simp only [hk, ↓reduceIte]
                by_cases hlt : k < H.size
                · rw [(Own.Proof.Ext.alloc .rc H₁ _).2 k (by omega), hc1 k]
                  cases hck : H.cell? k with
                  | none => rfl
                  | some c => cases c with
                    | dead => rfl
                    | live r m bd =>
                      have hne : ¬ RVal.loc lo = RVal.loc k := fun e => by cases e; exact hlo rfl
                      cases m <;> simp [hold, refsIn, hne]
                · have hNone : H.cell? k = none := Array.getElem?_eq_none (by unfold Own.Heap.size at *; omega)
                  rw [alloc_cell_none (by omega), hNone]
      -- Now characterize `H₃'` explicitly from `hdP : dropAll (HP.alloc ...) [.loc l, v] = some H₃'`!
      have hlNoOld : refsIn l [bodyA.fields[j]] = 0 := by
        apply Own.Plain.refsIn_zero_of_avoid
        intro u hu heq; simp only [List.mem_singleton] at hu; rw [hu] at heq
        have := (hHok l refs .dyn bodyA hcl).2.2.2.2 l (heq ▸ List.getElem_mem hj); omega
      have hsetL : refsIn l (bodyA.fields.set j v) = refsIn l [v] := by
        have := hsetRefs l; omega
      have hclP : (HP.alloc .rc (Own.Plain.arrBody (bodyA.fields.set j v))).2.cell? l =
          some (.live (refs + refsIn l [v]) .dyn bodyA) := by
        rw [(Own.Proof.Ext.alloc .rc HP _).2 l (by omega), hcP l, hcl, hsetL]
      have hdP1 := dropAll_shared_cons (rest := [v]) hclP (by omega)
      let Hmid := setCell (HP.alloc .rc (Own.Plain.arrBody (bodyA.fields.set j v))).2 l
        (.live (refs + refsIn l [v] - 1) .dyn bodyA)
      have hlP' : l < (HP.alloc .rc (Own.Plain.arrBody (bodyA.fields.set j v))).2.size := by
        rw [Own.Proof.alloc_size]; omega
      have hdropV : dropAll Hmid [v] = some H₂ := by
        by_cases hnlV : ∀ lv, v ≠ RVal.loc lv
        · rw [dropAll_nonloc hnlV]
          congr 1
          have hrV0 : ∀ k, refsIn k [v] = 0 := fun k => by
            cases v with
            | loc lv => exact absurd rfl (hnlV lv)
            | lit _ | ctor0 _ | erased => simp [refsIn]
          apply heap_ext
          · rw [hH₂_cell.1]; simp [Hmid, Own.Rc.setCell_size, Own.Proof.alloc_size, hszP]
          · intro k
            rw [hH₂_cell.2 k]
            simp only [Hmid]
            rw [Own.Rc.setCell_cell _ l _ hlP' k]
            by_cases hlk : l = k
            · subst hlk
              simp only [↓reduceIte, Nat.ne_of_lt hlLt, hcl, hlNoSelf, hlNoOld, hrV0]
              congr 2
            · simp only [hlk, ↓reduceIte]
              by_cases hk : k = H.size
              · subst hk; simp only [↓reduceIte]
                rw [show H.size = HP.size from hszP.symm, Own.Proof.alloc_cell]; rfl
              · simp only [hk, ↓reduceIte]
                by_cases hlt : k < H.size
                · rw [(Own.Proof.Ext.alloc .rc HP _).2 k (by omega), hcP k]
                  cases hck : H.cell? k with
                  | none => rfl
                  | some c => cases c with
                    | dead => rfl
                    | live r m bd =>
                      cases m with
                      | static => rfl
                      | dyn =>
                        have hrk := hsetRefs k
                        have hlo := hleOld k
                        rw [hrV0 k, Nat.add_zero] at hrk
                        simp only []; congr 2; omega
                · have hNone : H.cell? k = none := Array.getElem?_eq_none (by unfold Own.Heap.size at *; omega)
                  rw [alloc_cell_none (by omega), hNone]
        · have hlocV : ∃ lv, v = RVal.loc lv := by
            cases v with
            | loc lv => exact ⟨lv, rfl⟩
            | lit _ => exact absurd (fun _ hc => by cases hc) hnlV
            | ctor0 _ => exact absurd (fun _ hc => by cases hc) hnlV
            | erased => exact absurd (fun _ hc => by cases hc) hnlV
          obtain ⟨lv, rfl⟩ := hlocV
          have hmemV : RVal.loc lv ∈ bodyA.fields.set j (.loc lv) :=
            List.mem_of_getElem? (by rw [List.getElem?_set_self (by omega)])
          have hlvLive : ∃ rv bv, H.cell? lv = some (.live rv .dyn bv) ∧ 0 < rv := by
            have haux : ∀ (xs : List RVal) (H₀ Hx : Heap nc),
                Own.Plain.incList H₀ xs = some Hx → HeapOk H₀ →
                ∀ u ∈ xs, CanDup H₀ u := by
              intro xs
              induction xs with
              | nil => intro _ _ _ _ _ hm; cases hm
              | cons a as ih =>
                intro H₀ Hx hinc hok u hu
                simp only [Own.Plain.incList] at hinc
                cases hia : Own.Rc.inc H₀ a 1 with
                | none => simp [hia] at hinc
                | some Hm =>
                  simp only [hia, bind, Option.bind] at hinc
                  have haDup : CanDup H₀ a := by
                    cases a with
                    | lit _ | ctor0 _ | erased => trivial
                    | loc lk =>
                      simp only [Own.Rc.inc, Own.Rc.changeCount] at hia
                      split at hia
                      · next r b hc =>
                        split at hia
                        · cases hia
                        · simp [CanDup, dynCount, hc]; exact (hok lk r .dyn b hc).2.1
                      · next r b hc => exact absurd (hok lk r .static b hc).1 (by decide)
                      · cases hia
                  rcases List.mem_cons.mp hu with rfl | hu'
                  · exact haDup
                  · obtain ⟨_, hcm⟩ := inc1_cell_exact hia hok
                    have hokm : HeapOk Hm := by
                      intro loc r m bd hclm
                      rw [hcm loc] at hclm
                      cases h0 : H₀.cell? loc with
                      | none => simp [h0] at hclm
                      | some c => cases c with
                        | dead => simp [h0] at hclm
                        | live r0 m0 b0 =>
                          cases m0 with
                          | static => simp [h0] at hclm; rcases hclm with ⟨rfl, rfl, rfl⟩; exact hok loc r0 .static b0 h0
                          | dyn => simp [h0] at hclm; rcases hclm with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, by have := (hok loc r0 .dyn b0 h0).2.1; omega, (hok loc r0 .dyn b0 h0).2.2⟩
                    have hdupm := ih Hm Hx hinc hokm u hu'
                    cases u with
                    | lit _ | ctor0 _ | erased => trivial
                    | loc lk =>
                      simp only [CanDup, dynCount] at hdupm ⊢
                      rw [hcm lk] at hdupm
                      cases h0 : H₀.cell? lk with
                      | none => simp [h0] at hdupm
                      | some c => cases c with
                        | dead => simp [h0] at hdupm
                        | live r0 m0 b0 =>
                          cases m0 with
                          | static => simp [h0] at hdupm
                          | dyn => simp; exact (hok lk r0 .dyn b0 h0).2.1
            have hcd := haux _ H HP hiP hHok (.loc lv) hmemV
            cases hclv : H.cell? lv with
            | none => simp [CanDup, dynCount, hclv] at hcd
            | some c => cases c with
              | dead => simp [CanDup, dynCount, hclv] at hcd
              | live rv mv bv =>
                cases mv with
                | static => simp [CanDup, dynCount, hclv] at hcd
                | dyn => exact ⟨rv, bv, rfl, by simpa [CanDup, dynCount, hclv] using hcd⟩
          obtain ⟨rv, bv, hclv, hrvPos⟩ := hlvLive
          have hlvLt : lv < H.size := Own.Proof.cell?_some hclv
          have hposSet : 0 < refsIn lv (bodyA.fields.set j (.loc lv)) := Own.Rc.refsIn_pos hmemV
          have hmidLv : Hmid.cell? lv =
              some (.live (if l = lv then refs else rv + refsIn lv (bodyA.fields.set j (.loc lv))) .dyn
                (if l = lv then bodyA else bv)) := by
            simp only [Hmid]
            rw [Own.Rc.setCell_cell _ l _ hlP' lv]
            by_cases hllv : l = lv
            · subst hllv; simp [refsIn]
            · simp only [hllv, ↓reduceIte]
              rw [(Own.Proof.Ext.alloc .rc HP _).2 lv (by omega), hcP lv, hclv]
          have hgt1 : 1 < (if l = lv then refs else rv + refsIn lv (bodyA.fields.set j (.loc lv))) := by
            split <;> omega
          rw [dropAll_shared_loc hmidLv hgt1]
          congr 1
          apply heap_ext
          · rw [hH₂_cell.1]; simp [Hmid, Own.Rc.setCell_size, Own.Proof.alloc_size, hszP]
          · intro k
            have hlvM : lv < Hmid.size := by simp [Hmid, Own.Rc.setCell_size, Own.Proof.alloc_size]; omega
            rw [Own.Rc.setCell_cell Hmid lv _ hlvM k, hH₂_cell.2 k]
            by_cases hlv : lv = k
            · subst hlv
              by_cases hlk : l = lv
              · subst hlk
                simp only [↓reduceIte, Nat.ne_of_lt hlLt, hcl, hlNoSelf, hlNoOld]
                congr 2
              · simp only [↓reduceIte, hlk, show lv ≠ H.size by omega, hclv]
                have hrk := hsetRefs lv
                have hlo := hleOld lv
                have hrv1 : refsIn lv [.loc lv] = 1 := by simp [refsIn]
                rw [hrv1] at hrk
                congr 2; omega
            · simp only [hlv, ↓reduceIte, Hmid]
              rw [Own.Rc.setCell_cell _ l _ hlP' k]
              by_cases hlk : l = k
              · subst hlk
                have hne : ¬ RVal.loc lv = RVal.loc l := fun e => by cases e; exact hlv rfl
                have hrv0 : refsIn l [.loc lv] = 0 := by simp [refsIn, hne]
                simp only [↓reduceIte, Nat.ne_of_lt hlLt, hcl, hlNoSelf, hlNoOld, hrv0]
                congr 2
              · simp only [hlk, ↓reduceIte]
                by_cases hk : k = H.size
                · subst hk; simp only [↓reduceIte]
                  rw [show H.size = HP.size from hszP.symm, Own.Proof.alloc_cell]; rfl
                · simp only [hk, ↓reduceIte]
                  by_cases hlt : k < H.size
                  · rw [(Own.Proof.Ext.alloc .rc HP _).2 k (by omega), hcP k]
                    cases hck : H.cell? k with
                    | none => rfl
                    | some c => cases c with
                      | dead => rfl
                      | live r m bd =>
                        cases m with
                        | static => rfl
                        | dyn =>
                          have hrk := hsetRefs k
                          have hlo := hleOld k
                          have hne : ¬ RVal.loc lv = RVal.loc k := fun e => by cases e; exact hlv rfl
                          have hrv0 : refsIn k [.loc lv] = 0 := by simp [refsIn, hne]
                          rw [hrv0, Nat.add_zero] at hrk
                          simp only []; congr 2; omega
                  · have hNone : H.cell? k = none := Array.getElem?_eq_none (by unfold Own.Heap.size at *; omega)
                    rw [alloc_cell_none (by omega), hNone]
      rw [hdP1, hdropV] at hdP
      exact Option.some.inj hdP

/-! ## Section 4: Saturation Failure Lemmas for Boxed `Ops` (`*_inc_fails`) -/

/-- `Ops.set .boxed` on a shared array halts with `.resource .heap` if `Ops.incs` saturates. -/
theorem set_shared_boxed_inc_fails {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (Ops.set t .boxed)) (hf : FnsOk P t .boxed)
    {mem mem1 : Memory} {ctx a x : Word} {refs cls cap : Nat} {xs pre suf : List Word} {z : Word}
    (h : ArrCell mem a refs cls cap .boxed xs) (hsh : 1 < refs) {j : Nat} (hj : j < xs.length)
    (hsplit : xs = pre ++ z :: suf) (hpre : IncAll mem pre mem1)
    (hptr : ∀ y ∈ pre, Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64)
    (hcw : ∀ y, CountWords pre y → ¬ CellBytes a cls y)
    (hfail : ∀ rest clock,
      Sem.Reaches (semStep P)
        (State.mk mem1 ctx ({ fn := t.inc, label := 0, pos := 0, env := incEnv z } :: rest))
        clock (.resource .heap))
    (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P)
      (State.mk mem ctx ({ fn, label := 0, pos := 0, env := setEnv a j x } :: rest))
      (clock + 2 * pre.length + 2) (.resource .heap) := by
  have hlen := h.arrRead.len_lt
  have hlt : Cond.holds .ult .w64 (UInt64.ofNat j) (UInt64.ofNat xs.length) = true := by
    rw [cond_ult_w64, u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by omega)]
    exact decide_eq_true hj
  have hmax := h.shell.refs_le
  unfold maxCount at hmax
  have hne : Cond.holds .eq .w32 (UInt64.ofNat (refs - 1)) (UInt64.ofNat 0) = false := by
    rw [cond_eq_ofNat .w32 (by show refs - 1 < 2 ^ 32; omega) (by decide)]; simp; omega
  have hs := h.shell
  have hfit := hs.fit; have hp := hs.payload_le
  have hm := Nat.mul_le_mul_left ElemKind.boxed.bytes hs.size_le
  have hb8 : ElemKind.boxed.bytes = 8 := rfl
  let e3 := ((setEnv a j x).insert 3 (UInt64.ofNat xs.length)).insert 4 (UInt64.ofNat (refs - 1))
  have hpreStar : Sem.Star (semStep P)
      (State.mk mem ctx ({ fn, label := 0, pos := 0, env := setEnv a j x } :: rest)) 0
      (State.mk mem ctx ({ fn, label := 3, pos := 0, env := e3 } :: rest)) := by
    unfold e3 setEnv
    refine star_assign hfn rfl (by body_pos) rfl
      (rhs_load_eval (cellAddr_eval_8 (by env_lookup)) hs.size_load) ?_
    refine star_br_true_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hlt
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl
      (rhs_load_eval (cellAddr_eval_4 (by env_lookup)) hs.count_load) ?_
    exact star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne
      (evalArgs_nil _) rfl rfl (.refl _)
  have hincsF := incs_reaches_fail hf.incs hf.inc (lo := 0) (ys := xs) (ctx := ctx)
    (by rw [Nat.zero_add]; rw [hb8] at hp hm; omega) h.elems.elemsAt hsplit hpre hptr
    (fun y hy hr => hcw y hy ⟨by obtain ⟨r1, _⟩ := hr; unfold arrayPayloadOffset at r1; omega,
      by obtain ⟨_, r2⟩ := hr; rw [Nat.zero_add, hb8] at r2; rw [hb8] at hp hm
         unfold arrayPayloadOffset at hp r2; omega⟩)
    hfail ({ fn, label := 3, pos := 1, env := e3, dsts := [] } :: rest) clock
  simp only [Nat.zero_add] at hincsF
  have hcall := reaches_call (lbl := 3) (pos := 0) (env := e3) (rest := rest)
    (k := clock + 2 * pre.length + 1) hfn rfl (by body_pos) rfl
    (evalArgs3 (by unfold e3 setEnv; arg_eval) (by arg_eval) (by unfold e3 setEnv; arg_eval))
    hf.incs rfl hincsF
  simpa [Nat.add_assoc] using Sem.Reaches.star hpreStar hcall

/-- `Ops.push .boxed` on a shared array halts with `.resource .heap` if `Ops.incs` saturates. -/
theorem push_shared_boxed_inc_fails {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (Ops.push t .boxed)) (hf : FnsOk P t .boxed)
    {mem mem1 : Memory} {ctx a x : Word} {refs cls cap : Nat} {xs pre suf : List Word} {z : Word}
    (h : ArrCell mem a refs cls cap .boxed xs) (hsh : 1 < refs)
    (hsplit : xs = pre ++ z :: suf) (hpre : IncAll mem pre mem1)
    (hptr : ∀ y ∈ pre, Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64)
    (hcw : ∀ y, CountWords pre y → ¬ CellBytes a cls y)
    (hfail : ∀ rest clock,
      Sem.Reaches (semStep P)
        (State.mk mem1 ctx ({ fn := t.inc, label := 0, pos := 0, env := incEnv z } :: rest))
        clock (.resource .heap))
    (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P)
      (State.mk mem ctx ({ fn, label := 0, pos := 0, env := pushEnv a x } :: rest))
      (clock + 2 * pre.length + 2) (.resource .heap) := by
  have hmax := h.shell.refs_le
  unfold maxCount at hmax
  have hne : Cond.holds .eq .w32 (UInt64.ofNat (refs - 1)) (UInt64.ofNat 0) = false := by
    rw [cond_eq_ofNat .w32 (by show refs - 1 < 2 ^ 32; omega) (by decide)]; simp; omega
  have hs := h.shell
  have hfit := hs.fit; have hp := hs.payload_le
  have hm := Nat.mul_le_mul_left ElemKind.boxed.bytes hs.size_le
  have hb8 : ElemKind.boxed.bytes = 8 := rfl
  let e4 := (((pushEnv a x).insert 2 (UInt64.ofNat xs.length)).insert 3 (UInt64.ofNat cap)).insert
    4 (UInt64.ofNat (refs - 1))
  have hpreStar : Sem.Star (semStep P)
      (State.mk mem ctx ({ fn, label := 0, pos := 0, env := pushEnv a x } :: rest)) 0
      (State.mk mem ctx ({ fn, label := 4, pos := 0, env := e4 } :: rest)) := by
    unfold e4 pushEnv
    refine star_assign hfn rfl (by body_pos) rfl
      (rhs_load_eval (cellAddr_eval_8 (by env_lookup)) hs.size_load) ?_
    refine star_assign hfn rfl (by body_pos) rfl
      (rhs_load_eval (cellAddr_eval_16 (by env_lookup)) hs.cap_load) ?_
    refine star_assign hfn rfl (by body_pos) rfl
      (rhs_load_eval (cellAddr_eval_4 (by env_lookup)) hs.count_load) ?_
    exact star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne
      (evalArgs_nil _) rfl rfl (.refl _)
  have hincsF := incs_reaches_fail hf.incs hf.inc (lo := 0) (ys := xs) (ctx := ctx)
    (by rw [Nat.zero_add]; rw [hb8] at hp hm; omega) h.elems.elemsAt hsplit hpre hptr
    (fun y hy hr => hcw y hy ⟨by obtain ⟨r1, _⟩ := hr; unfold arrayPayloadOffset at r1; omega,
      by obtain ⟨_, r2⟩ := hr; rw [Nat.zero_add, hb8] at r2; rw [hb8] at hp hm
         unfold arrayPayloadOffset at hp r2; omega⟩)
    hfail ({ fn, label := 4, pos := 1, env := e4, dsts := [] } :: rest) clock
  simp only [Nat.zero_add] at hincsF
  have hcall := reaches_call (lbl := 4) (pos := 0) (env := e4) (rest := rest)
    (k := clock + 2 * pre.length + 1) hfn rfl (by body_pos) rfl
    (evalArgs3 (by unfold e4 pushEnv; arg_eval) (by arg_eval) (by unfold e4 pushEnv; arg_eval))
    hf.incs rfl hincsF
  simpa [Nat.add_assoc] using Sem.Reaches.star hpreStar hcall

/-- `Ops.pop .boxed` on a shared non-empty array halts with `.resource .heap` if `Ops.incs` saturates. -/
theorem pop_shared_boxed_inc_fails {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (Ops.pop t .boxed)) (hf : FnsOk P t .boxed)
    {mem mem1 : Memory} {ctx a : Word} {refs cls cap : Nat} {xs pre suf : List Word} {z : Word}
    (h : ArrCell mem a refs cls cap .boxed xs) (hsh : 1 < refs) (hne : xs ≠ [])
    (hsplit : xs.take (xs.length - 1) = pre ++ z :: suf) (hpre : IncAll mem pre mem1)
    (hptr : ∀ y ∈ pre, Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64)
    (hcw : ∀ y, CountWords pre y → ¬ CellBytes a cls y)
    (hfail : ∀ rest clock,
      Sem.Reaches (semStep P)
        (State.mk mem1 ctx ({ fn := t.inc, label := 0, pos := 0, env := incEnv z } :: rest))
        clock (.resource .heap))
    (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P)
      (State.mk mem ctx ({ fn, label := 0, pos := 0, env := ({} : Env).insert 0 a } :: rest))
      (clock + 2 * pre.length + 2) (.resource .heap) := by
  have hs := h.shell
  have hlen := h.arrRead.len_lt
  have hpos : 0 < xs.length := List.length_pos_iff.mpr hne
  have hne0 : Cond.holds .eq .w64 (UInt64.ofNat xs.length) (UInt64.ofNat 0) = false := by
    rw [cond_eq_w64]
    exact beq_false_of_ne (fun hq => by
      have := congrArg UInt64.toNat hq
      rw [u64_toNat_ofNat_lt (by omega), u64_toNat_ofNat_lt (by decide)] at this; omega)
  have hmax := hs.refs_le
  unfold maxCount at hmax
  have hneR : Cond.holds .eq .w32 (UInt64.ofNat (refs - 1)) (UInt64.ofNat 0) = false := by
    rw [cond_eq_ofNat .w32 (by show refs - 1 < 2 ^ 32; omega) (by decide)]; simp; omega
  have hfit := hs.fit; have hp := hs.payload_le
  have hm := Nat.mul_le_mul_left ElemKind.boxed.bytes hs.size_le
  have hb8 : ElemKind.boxed.bytes = 8 := rfl
  have htl : (xs.take (xs.length - 1)).length = xs.length - 1 := by simp
  let e4 := (((({} : Env).insert 0 a).insert 1 (UInt64.ofNat xs.length)).insert 2
    (UInt64.ofNat (xs.length - 1))).insert 3 (UInt64.ofNat (refs - 1))
  have hpreStar : Sem.Star (semStep P)
      (State.mk mem ctx ({ fn, label := 0, pos := 0, env := ({} : Env).insert 0 a } :: rest)) 0
      (State.mk mem ctx ({ fn, label := 4, pos := 0, env := e4 } :: rest)) := by
    unfold e4
    refine star_assign hfn rfl (by body_pos) rfl
      (rhs_load_eval (cellAddr_eval_8 (by env_lookup)) hs.size_load) ?_
    refine star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hne0
      (evalArgs_nil _) rfl rfl ?_
    refine star_assign hfn rfl (by body_pos) rfl
      (rhs_bin_eval (by arg_eval) (by arg_eval) (binOp_sub64 xs.length 1 (by omega) (by omega))) ?_
    refine star_assign hfn rfl (by body_pos) rfl
      (rhs_load_eval (cellAddr_eval_4 (by env_lookup)) hs.count_load) ?_
    exact star_br_false_fwd hfn rfl rfl rfl rfl (by arg_eval) (by arg_eval) hneR
      (evalArgs_nil _) rfl rfl (.refl _)
  have hincsF := incs_reaches_fail hf.incs hf.inc (lo := 0) (ys := xs.take (xs.length - 1)) (ctx := ctx)
    (by rw [Nat.zero_add, htl]; rw [hb8] at hp hm; omega) (h.elems.elemsAt.take _) hsplit hpre hptr
    (fun y hy hr => hcw y hy ⟨by obtain ⟨r1, _⟩ := hr; unfold arrayPayloadOffset at r1; omega,
      by obtain ⟨_, r2⟩ := hr; rw [Nat.zero_add, htl, hb8] at r2; rw [hb8] at hp hm
         unfold arrayPayloadOffset at hp r2; omega⟩)
    hfail ({ fn, label := 4, pos := 1, env := e4, dsts := [] } :: rest) clock
  simp only [Nat.zero_add, htl] at hincsF
  have hcall := reaches_call (lbl := 4) (pos := 0) (env := e4) (rest := rest)
    (k := clock + 2 * pre.length + 1) hfn rfl (by body_pos) rfl
    (evalArgs3 (by unfold e4; arg_eval) (by arg_eval) (by unfold e4; arg_eval))
    hf.incs rfl hincsF
  simpa [Nat.add_assoc] using Sem.Reaches.star hpreStar hcall

/-- `Ops.extract .boxed` halts with `.resource .heap` if `Ops.incs` saturates. -/
theorem extract_boxed_inc_fails {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (Ops.extract t .boxed)) (hf : FnsOk P t .boxed)
    {mem mem1 : Memory} {ctx a : Word} {refs cls cap : Nat} {xs pre suf : List Word} {z : Word}
    (h : ArrCell mem a refs cls cap .boxed xs) {start stop : Nat}
    (hs64 : start < 2 ^ 64) (ht64 : stop < 2 ^ 64)
    (hsplit : Src.ArraySpec.extractList xs start stop = pre ++ z :: suf)
    (hpre : IncAll mem pre mem1)
    (hptr : ∀ y ∈ pre, Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64)
    (hcw : ∀ y, CountWords pre y → ¬ CellBytes a cls y)
    (hfail : ∀ rest clock,
      Sem.Reaches (semStep P)
        (State.mk mem1 ctx ({ fn := t.inc, label := 0, pos := 0, env := incEnv z } :: rest))
        clock (.resource .heap))
    (rest : List Frame) (clock : Nat) :
    Sem.Reaches (semStep P)
      (State.mk mem ctx ({ fn, label := 0, pos := 0, env := extractEnv a start stop } :: rest))
      (clock + 2 * pre.length + 2) (.resource .heap) := by
  have hs := h.shell
  have hlen := h.arrRead.len_lt
  have hle : extractStart xs.length start stop + extractLen xs.length start stop ≤ xs.length := by
    unfold extractStart extractLen; split <;> omega
  obtain ⟨e1, h0, _, h7, h9, hhead⟩ :=
    extract_head (ctx := ctx) hfn h.arrRead hs64 ht64
  rw [extractList_eq] at hsplit
  have hfit := hs.fit; have hp := hs.payload_le
  have hm := Nat.mul_le_mul_left ElemKind.boxed.bytes hs.size_le
  have hb8 : ElemKind.boxed.bytes = 8 := rfl
  have hsl : ((xs.drop (extractStart xs.length start stop)).take
      (extractLen xs.length start stop)).length = extractLen xs.length start stop := by
    simp; omega
  have hel : ElemsAt mem a .boxed (extractStart xs.length start stop)
      ((xs.drop (extractStart xs.length start stop)).take (extractLen xs.length start stop)) :=
    (h.elems.drop _).take _
  have hincsF := incs_reaches_fail hf.incs hf.inc
    (lo := extractStart xs.length start stop)
    (ys := (xs.drop (extractStart xs.length start stop)).take (extractLen xs.length start stop))
    (ctx := ctx)
    (by rw [hsl]; rw [hb8] at hp hm
        have := Nat.mul_le_mul_left 8 hle; unfold arrayPayloadOffset at hp ⊢; omega)
    hel hsplit hpre hptr
    (fun y hy hr => hcw y hy ⟨by obtain ⟨r1, _⟩ := hr; unfold arrayPayloadOffset at r1; omega,
      by obtain ⟨_, r2⟩ := hr; rw [hsl, hb8] at r2; rw [hb8] at hp hm
         have := Nat.mul_le_mul_left 8 hle; unfold arrayPayloadOffset at hp r2; omega⟩)
    hfail ({ fn, label := 1, pos := 1, env := e1, dsts := [] } :: rest) clock
  rw [hsl] at hincsF
  have hcall := reaches_call (lbl := 1) (pos := 0) (env := e1) (rest := rest)
    (k := clock + 2 * pre.length + 1) hfn rfl (by body_pos) rfl
    (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hf.incs rfl hincsF
  simpa [Nat.add_assoc] using Sem.Reaches.star (hhead rest) hcall

/-- Split a list decomposition `a ++ b = pre ++ z :: suf` into `z` falling in `a` OR `z` falling in `b`. -/
private theorem split_append_cons {α : Type} {a b pre suf : List α} {z : α}
    (h : a ++ b = pre ++ z :: suf) :
    (∃ suf', a = pre ++ z :: suf' ∧ suf = suf' ++ b) ∨
    (∃ pre', b = pre' ++ z :: suf ∧ pre = a ++ pre') := by
  induction a generalizing pre with
  | nil =>
    exact Or.inr ⟨pre, by simpa using h, by simp⟩
  | cons x xs ih =>
    cases pre with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inl ⟨xs, rfl, rfl⟩
    | cons p ps =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, hrest⟩ := h
      rcases ih hrest with ⟨suf', ha, hsuf⟩ | ⟨pre', hb, hpre⟩
      · exact Or.inl ⟨suf', by simp [ha], hsuf⟩
      · exact Or.inr ⟨pre', hb, by simp [hpre]⟩

/-- `Ops.copySlice .boxed` halts with `.resource .heap` if any of its 3 `Ops.incs` calls saturates. -/
theorem copySlice_boxed_inc_fails {P : Program} {fn : FunId} {t : Fns}
    (hfn : P.funcs[fn]? = some (Ops.copySlice t .boxed)) (hf : FnsOk P t .boxed)
    {mem mem1 : Memory} {ctx s d : Word} {spanS spanD : Nat} {ys zs pre suf : List Word} {z : Word}
    (hs : RunSrc mem s spanS .boxed ys) (hd : RunSrc mem d spanD .boxed zs)
    {srcOff destOff len : Nat} (ho1 : srcOff < 2 ^ 64) (ho3 : destOff < 2 ^ 64) (ho4 : len < 2 ^ 64)
    (hsplit : Src.ArraySpec.copySliceList ys srcOff zs destOff len = pre ++ z :: suf)
    (hpre : IncAll mem pre mem1)
    (hptr : ∀ y ∈ pre, Cond.holds .tnz .w64 y 1 = false → y.toNat + 8 ≤ 2 ^ 64)
    (hcw : ∀ x, CountWords pre x →
      ¬ (s.toNat + 8 ≤ x ∧ x < s.toNat + spanS) ∧ ¬ (d.toNat + 8 ≤ x ∧ x < d.toNat + spanD))
    (rest : List Frame)
    (hfail : ∀ rest' clock',
      Sem.Reaches (semStep P)
        (State.mk mem1 ctx ({ fn := t.inc, label := 0, pos := 0, env := incEnv z } :: rest'))
        clock' (.resource .heap)) :
    ∃ c, ∀ clock : Nat, Sem.Reaches (semStep P)
      (State.mk mem ctx ({ fn, label := 0, pos := 0, env := copySliceEnv s srcOff d destOff len } :: rest))
      (clock + c) (.resource .heap) := by
  have hSlt := hs.len_lt
  have hLlt := hd.len_lt
  obtain ⟨e, h0, h2, h6, _, h10, _, _, h15, h16, h17, hhead⟩ :=
    copySlice_head (ctx := ctx) hfn hs.size_word hd.size_word hSlt hLlt ho1 ho3 ho4
  rw [copySliceList_pieces] at hsplit
  have hn0 : csS0 ys.length srcOff + csN ys.length srcOff len ≤ ys.length := by
    unfold csS0 csN; split <;> omega
  have hd0 : csD0 zs.length destOff ≤ zs.length := by unfold csD0; omega
  have hs3L : csS3 ys.length zs.length srcOff destOff len ≤ zs.length := by unfold csS3; omega
  generalize csS3 ys.length zs.length srcOff destOff len = s3 at *
  generalize csN ys.length srcOff len = n at *
  generalize csD0 zs.length destOff = d0 at *
  generalize csS0 ys.length srcOff = s0 at *
  have hssg := hs.span_ge; have hdsg := hd.span_ge
  have hsfit := hs.fit; have hdfit := hd.fit
  have hb8 : ElemKind.boxed.bytes = 8 := rfl
  rw [hb8] at hssg hdsg
  have hl1 : (zs.take d0).length = d0 := by simp; omega
  have hl2 : ((ys.drop s0).take n).length = n := by simp; omega
  have hl3 : ((zs.drop s3).take (zs.length - s3)).length = zs.length - s3 := by simp
  have hm1 := Nat.mul_le_mul_left 8 hd0
  have hm2 := Nat.mul_le_mul_left 8 hn0
  have hsubCw : ∀ {X : List Word}, (∀ y ∈ X, y ∈ pre) →
      ∀ x, CountWords X x →
        ¬ (s.toNat + 8 ≤ x ∧ x < s.toNat + spanS) ∧ ¬ (d.toNat + 8 ≤ x ∧ x < d.toNat + spanD) :=
    fun hX x hx => hcw x (CountWords.mono hX hx)
  -- Split `((zs.take d0 ++ (ys.drop s0).take n) ++ (zs.drop s3).take (zs.length - s3)) = pre ++ z :: suf`
  rcases split_append_cons hsplit with ⟨sufAB, hAB, _⟩ | ⟨preC, hC, rfl⟩
  · rcases split_append_cons hAB with ⟨sufA, hA, _⟩ | ⟨preB, hB, rfl⟩
    · -- Fails in 1st `t.incs(d, 0, d0)`!
      refine ⟨2 * pre.length + 2, fun clock => ?_⟩
      have hF1 := incs_reaches_fail hf.incs hf.inc (lo := 0) (ys := zs.take d0) (ctx := ctx)
        (by rw [Nat.zero_add, hl1]; unfold arrayPayloadOffset at hdsg ⊢; omega)
        (hd.elems.elemsAt.take d0) hA hpre hptr
        (fun x hx hr => (hcw x hx).2 ⟨by obtain ⟨r1, _⟩ := hr; unfold arrayPayloadOffset at r1; omega,
          by obtain ⟨_, r2⟩ := hr; rw [Nat.zero_add, hl1, hb8] at r2; unfold arrayPayloadOffset at hdsg r2; omega⟩)
        hfail ({ fn, label := 1, pos := 1, env := e, dsts := [] } :: rest) clock
      simp only [Nat.zero_add, hl1] at hF1
      have hcall := reaches_call (lbl := 1) (pos := 0) (env := e) (rest := rest)
        (k := clock + 2 * pre.length + 1) hfn rfl (by body_pos) rfl
        (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hf.incs rfl hF1
      simpa [Nat.add_assoc] using Sem.Reaches.star (hhead rest) hcall
    · -- 1st `t.incs` succeeds, fails in 2nd `t.incs(s, s0, s0 + n)`!
      obtain ⟨mA, hIA, hIB⟩ := IncAll.split hpre
      have hsubA : ∀ y ∈ zs.take d0, y ∈ zs.take d0 ++ preB := fun y hy => by simp [hy]
      have hsubB : ∀ y ∈ preB, y ∈ zs.take d0 ++ preB := fun y hy => by simp [hy]
      have hfrA := hIA.frame (fun y hy => hptr y (hsubA y hy))
      have hsA' : RunSrc mA s spanS .boxed ys :=
        hfrA.runSrc hs (fun x h1 h2 hx => (hsubCw hsubA x hx).1 ⟨by omega, h2⟩)
      have hRA : Returns0 P t.incs (incsEnv d 0 d0) mem ctx (2 * d0) mA := by
        have := incs_returns (ctx := ctx) hf.incs hf.inc (lo := 0) (ys := zs.take d0)
          (by rw [hl1]; unfold arrayPayloadOffset at hdsg ⊢; omega) (hd.elems.elemsAt.take d0) hIA
          (fun y hy => hptr y (hsubA y hy))
          (fun x hx hr => (hsubCw hsubA x hx).2 ⟨by obtain ⟨r1, _⟩ := hr; unfold arrayPayloadOffset at r1; omega,
            by obtain ⟨_, r2⟩ := hr; rw [Nat.zero_add, hl1, hb8] at r2; unfold arrayPayloadOffset at hdsg r2; omega⟩)
        simpa only [hl1, Nat.zero_add] using this
      refine ⟨2 * d0 + 1 + (2 * preB.length + 2), fun clock => ?_⟩
      have hF2 := incs_reaches_fail hf.incs hf.inc (lo := s0) (ys := (ys.drop s0).take n) (ctx := ctx)
        (by rw [hl2]; unfold arrayPayloadOffset at hssg ⊢; omega)
        ((hsA'.elems.drop s0).take n) hB hIB (fun y hy => hptr y (hsubB y hy))
        (fun x hx hr => (hsubCw hsubB x hx).1 ⟨by obtain ⟨r1, _⟩ := hr; rw [hb8] at r1; unfold arrayPayloadOffset at r1; omega,
          by obtain ⟨_, r2⟩ := hr; rw [hl2, hb8] at r2; unfold arrayPayloadOffset at hssg r2; omega⟩)
        hfail ({ fn, label := 1, pos := 2, env := e, dsts := [] } :: rest) clock
      rw [hl2] at hF2
      have hcall2 := reaches_call (lbl := 1) (pos := 1) (env := e) (rest := rest)
        (k := clock + 2 * preB.length + 1) hfn rfl (by body_pos) rfl
        (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hf.incs rfl hF2
      have hstar : Sem.Star (semStep P)
          (State.mk mem ctx ({ fn, label := 0, pos := 0, env := copySliceEnv s srcOff d destOff len } :: rest))
          (2 * d0 + 1)
          (State.mk mA ctx ({ fn, label := 1, pos := 1, env := e } :: rest)) := by
        refine star_trans0 (hhead rest) ?_
        exact star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl
          (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hf.incs rfl hRA (.refl _) (by omega)
      have hcomb := Sem.Reaches.star hstar hcall2
      rw [show clock + (2 * d0 + 1 + (2 * preB.length + 2)) = (clock + 2 * preB.length + 1 + 1) + (2 * d0 + 1) by omega]
      exact hcomb
  · -- 1st and 2nd `t.incs` succeed, fails in 3rd `t.incs(d, s3, zs.length)`!
    obtain ⟨mAB, hIAB, hIC⟩ := IncAll.split hpre
    obtain ⟨mA, hIA, hIB⟩ := IncAll.split hIAB
    have hsubA : ∀ y ∈ zs.take d0, y ∈ zs.take d0 ++ (ys.drop s0).take n ++ preC := fun y hy => by simp [hy]
    have hsubB : ∀ y ∈ (ys.drop s0).take n, y ∈ zs.take d0 ++ (ys.drop s0).take n ++ preC := fun y hy => by simp [hy]
    have hsubC : ∀ y ∈ preC, y ∈ zs.take d0 ++ (ys.drop s0).take n ++ preC := fun y hy => by simp [hy]
    have hfrA := hIA.frame (fun y hy => hptr y (hsubA y hy))
    have hfrB := hIB.frame (fun y hy => hptr y (hsubB y hy))
    have hsA' : RunSrc mA s spanS .boxed ys :=
      hfrA.runSrc hs (fun x h1 h2 hx => (hsubCw hsubA x hx).1 ⟨by omega, h2⟩)
    have hdA' : RunSrc mA d spanD .boxed zs :=
      hfrA.runSrc hd (fun x h1 h2 hx => (hsubCw hsubA x hx).2 ⟨by omega, h2⟩)
    have hdAB : RunSrc mAB d spanD .boxed zs :=
      hfrB.runSrc hdA' (fun x h1 h2 hx => (hsubCw hsubB x hx).2 ⟨by omega, h2⟩)
    have hRA : Returns0 P t.incs (incsEnv d 0 d0) mem ctx (2 * d0) mA := by
      have := incs_returns (ctx := ctx) hf.incs hf.inc (lo := 0) (ys := zs.take d0)
        (by rw [hl1]; unfold arrayPayloadOffset at hdsg ⊢; omega) (hd.elems.elemsAt.take d0) hIA
        (fun y hy => hptr y (hsubA y hy))
        (fun x hx hr => (hsubCw hsubA x hx).2 ⟨by obtain ⟨r1, _⟩ := hr; unfold arrayPayloadOffset at r1; omega,
          by obtain ⟨_, r2⟩ := hr; rw [Nat.zero_add, hl1, hb8] at r2; unfold arrayPayloadOffset at hdsg r2; omega⟩)
      simpa only [hl1, Nat.zero_add] using this
    have hRB : Returns0 P t.incs (incsEnv s s0 (s0 + n)) mA ctx (2 * n) mAB := by
      have := incs_returns (ctx := ctx) hf.incs hf.inc (lo := s0) (ys := (ys.drop s0).take n)
        (by rw [hl2]; unfold arrayPayloadOffset at hssg ⊢; omega) ((hsA'.elems.drop s0).take n) hIB
        (fun y hy => hptr y (hsubB y hy))
        (fun x hx hr => (hsubCw hsubB x hx).1 ⟨by obtain ⟨r1, _⟩ := hr; rw [hb8] at r1; unfold arrayPayloadOffset at r1; omega,
          by obtain ⟨_, r2⟩ := hr; rw [hl2, hb8] at r2; unfold arrayPayloadOffset at hssg r2; omega⟩)
      simpa only [hl2] using this
    refine ⟨2 * d0 + 2 * n + 2 + (2 * preC.length + 2), fun clock => ?_⟩
    have hF3 := incs_reaches_fail hf.incs hf.inc (lo := s3)
      (ys := (zs.drop s3).take (zs.length - s3)) (ctx := ctx)
      (by rw [hl3, show s3 + (zs.length - s3) = zs.length by omega]
          unfold arrayPayloadOffset at hdsg ⊢; omega)
      ((hdAB.elems.drop s3).take (zs.length - s3)) hC hIC (fun y hy => hptr y (hsubC y hy))
      (fun x hx hr => (hsubCw hsubC x hx).2 ⟨by obtain ⟨r1, _⟩ := hr; rw [hb8] at r1; unfold arrayPayloadOffset at r1; omega,
        by obtain ⟨_, r2⟩ := hr; rw [hl3, hb8, show s3 + (zs.length - s3) = zs.length by omega] at r2
           unfold arrayPayloadOffset at hdsg r2; omega⟩)
      hfail ({ fn, label := 1, pos := 3, env := e, dsts := [] } :: rest) clock
    rw [hl3, show s3 + (zs.length - s3) = zs.length by omega] at hF3
    have hcall3 := reaches_call (lbl := 1) (pos := 2) (env := e) (rest := rest)
      (k := clock + 2 * preC.length + 1) hfn rfl (by body_pos) rfl
      (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hf.incs rfl hF3
    have hstar : Sem.Star (semStep P)
        (State.mk mem ctx ({ fn, label := 0, pos := 0, env := copySliceEnv s srcOff d destOff len } :: rest))
        (2 * d0 + 2 * n + 2)
        (State.mk mAB ctx ({ fn, label := 1, pos := 2, env := e } :: rest)) := by
      refine star_trans0 (hhead rest) ?_
      refine star_call0_eq (c' := 2 * n + 1) hfn rfl (by body_pos) rfl
        (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hf.incs rfl hRA ?_ (by omega)
      exact star_call0_eq (c' := 0) hfn rfl (by body_pos) rfl
        (evalArgs3 (by arg_eval) (by arg_eval) (by arg_eval)) hf.incs rfl hRB (.refl _) (by omega)
    have hcomb := Sem.Reaches.star hstar hcall3
    rw [show clock + (2 * d0 + 2 * n + 2 + (2 * preC.length + 2)) = (clock + 2 * preC.length + 1 + 1) + (2 * d0 + 2 * n + 2) by omega]
    exact hcomb

/-! ## Section 5: Reusable Unified Call Specs (`Ops.extract .boxed` & `Ops.copySlice .boxed`) -/

/-- `IncAll mem ys mem'` (updating only `+4..+7` refcount fields of live cells in `ys`)
preserves the 16-bit header tag at `addr + 2` of every live cell in `H`. -/
theorem UnifiedAllocatorReady.incAll_liveTagPreserved
    {H H' : Heap nc} {addresses : AddressMap} {mem mem' : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    {vs : List RVal} {ys : List Word}
    (hrel : ListRel (fun v w => valueWord addresses v = some w) vs ys)
    (hdup : ∀ v ∈ vs, CanDup H v)
    (hall : IncAll mem ys mem')
    (hHok : HeapOk H)
    (hinc : Own.Plain.incList H vs = some H') :
    LiveTagPreserved H' addresses mem mem' := by
  intro l refs mode body addr hc' ha
  obtain ⟨_, hcEq⟩ := incList_cell_exact hinc hHok
  have hlLive : ∃ r0, H.cell? l = some (.live r0 mode body) := by
    have hcl := hcEq l
    rw [hc'] at hcl
    cases hc0 : H.cell? l with
    | none => simp [hc0] at hcl
    | some c =>
      cases c with
      | dead => simp [hc0] at hcl
      | live r0 m0 b0 =>
        cases m0 <;> simp [hc0] at hcl <;> obtain ⟨_, rfl, rfl⟩ := hcl <;> exact ⟨r0, rfl⟩
  obtain ⟨r0, hc0⟩ := hlLive
  obtain ⟨_, slot, hsm, _, hsa, hlc⟩ := h.idle.live_slot hc0
  rw [hsa] at ha; cases ha
  have hfit : slot.address.toNat + 4 ≤ 2 ^ 64 := by
    have := hlc.fit; have := hlc.classBytes_ge_16; omega
  have hfr := hall.frame (h.listRel_hptr hrel hdup)
  refine memFrame_loadTag_eq hfr hfit (fun x hx1 hx2 hcw => ?_)
  obtain ⟨y, hy, hptrY, hcw1, hcw2⟩ := hcw
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have hjv : j < vs.length := by rw [listRel_len hrel]; exact hj
  have hvw := listRel_get hrel j hjv hj
  obtain ⟨_, _, _, sY, _, _, hsmY, _, haY, hlcY⟩ :=
    h.val_word_ptr_fit hvw (hdup _ (List.getElem_mem hjv)) hptrY
  rw [← haY] at hcw1 hcw2
  by_cases hsame : sY.address = slot.address
  · rw [hsame] at hcw1; omega
  · have h16 := hlc.classBytes_ge_16
    have h16Y := hlcY.classBytes_ge_16
    rcases h.idle.slot_disjoint_of_ne hsmY hsm hsame with hd | hd <;> omega

/-- Unified specification of `Ops.extract .boxed` on a non-empty slice (`0 < extractLen`):
either returns a fresh array cell matching `(H₁.alloc .rc (arrBody us)).2` (where `H₁ = incList H us`),
or halts with `.resource .heap` (saturation or OOM). Every reserved slot is kept. -/
theorem UnifiedAllocatorReady.extract_boxed_unified_kept
    {P : Program} {t : ArrStaticFns} {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll)
    {H : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H)
    {l refs cap : Nat} {bodyA : Body} {slotA : Slot} {xs : List Word}
    (hcA : H.cell? l = some (.live refs .dyn bodyA))
    (hsmA : slotA ∈ slots) (hskA : slotA.kind = .live l) (_haA : addresses l = some slotA.address)
    (hacA : ArrCell mem slotA.address refs slotA.cls cap .boxed xs)
    (hrelA : ListRel (fun v u => valueWord addresses v = some u) bodyA.fields xs)
    {start stop : Nat} (hs64 : start < 2 ^ 64) (ht64 : stop < 2 ^ 64)
    (hne : 0 < (Src.ArraySpec.extractList bodyA.fields start stop).length) :
    let us := Src.ArraySpec.extractList bodyA.fields start stop
    (∃ (H₁ : Heap nc) (b : Word) (mem' : Memory) (bump' : Word) (slots' : List Slot) (lists' : Nat → List Word) (charges : Nat),
      ReservedKept slots slots' ∧
      Own.Plain.incList H us = some H₁ ∧
      Returns1 P t.boxed.extract (extractEnv slotA.address start stop) mem context charges b mem' ∧
      UnifiedAllocatorReady (H₁.alloc .rc (Own.Plain.arrBody us)).2
        (placeAddr addresses H.size b) mem'
        (fun k => external k + refsIn k [.loc H.size])
        context base bump' limit slots' lists' ∧
      ArrKindsPreserved H (H₁.alloc .rc (Own.Plain.arrBody us)).2 addresses
        (placeAddr addresses H.size b) mem mem' ∧
      LiveArrKind (placeAddr addresses H.size b) mem' H.size .boxed ∧
      H₁.size = H.size ∧
      HeapOk (H₁.alloc .rc (Own.Plain.arrBody us)).2 ∧
      mem'.readable = mem.readable ∧
      mem'.writable = mem.writable) ∨
    (∀ rest : List Frame, ∃ c : Nat, ∀ clock : Nat,
      Sem.Reaches (semStep P)
        (State.mk mem context (Frame.mk t.boxed.extract 0 0
          (extractEnv slotA.address start stop) [] :: rest))
        (clock + c) (.resource .heap)) := by
  intro us
  have hrelUs : ListRel (fun v u => valueWord addresses v = some u) us
      (Src.ArraySpec.extractList xs start stop) :=
    listRel_extractList hrelA start stop
  have husMem : ∀ u ∈ us, u ∈ bodyA.fields := by
    intro u hu
    unfold us Src.ArraySpec.extractList at hu
    exact List.mem_of_mem_drop (List.mem_of_mem_take hu)
  have hdupUs : ∀ u ∈ us, CanDup H u := by
    intro u hu
    have hmem := husMem u hu
    cases u with
    | lit _ | ctor0 _ | erased => trivial
    | loc child =>
      obtain ⟨cr, cb, hch⟩ := h.idle.fields_live l refs bodyA child hcA hmem
      simp [CanDup, dynCount, hch]; exact (hHok child cr .dyn cb hch).2.1
  have hnoSelfUs : ∀ u ∈ us, u ≠ .loc l := by
    intro u hu heq; subst heq
    have := (hHok l refs .dyn bodyA hcA).2.2.2.2 l (husMem _ hu); omega
  rcases UnifiedAllocatorReady.incList_or_fails hok.fns.incs hok.fns.inc us _ h hrelUs hdupUs with
    ⟨H₁, mem0, hinc, hall, h1, hprot0⟩ |
    ⟨pre, z, suf, memF, hsplit, hpre, hptrPre, _, hcbPre, hfail⟩
  · -- Increments succeeded! Check `AllocRoom` for `extractLen xs.length start stop`.
    have hlenEq : xs.length = bodyA.fields.length := (listRel_len hrelA).symm
    have hmaxCap : extractLen xs.length start stop ≤ ElemKind.boxed.maxCap := by
      have h1' := hacA.len_le_maxCap
      unfold extractLen; split <;> omega
    by_cases hroom : AllocRoom bump limit lists .boxed (extractLen xs.length start stop)
    · have hptr := h.listRel_hptr hrelUs hdupUs
      have ⟨hAlAp, hCbAp⟩ := h.listRel_countWords_apart hrelUs hdupUs
      have hallocA := h.idle.slot_allocated hsmA (by rw [hskA]; intro hc; cases hc)
      obtain ⟨b, mem', bump', lists', hret, hcb, _, halloc', _, _, _, _, hpost, hstep⟩ :=
        extract_boxed_step hok.extract hok.fns h.toArrayAllocator hacA hallocA hs64 ht64 hroom
          hall hptr (fun y hy => ⟨hAlAp y hy, hCbAp slotA l hsmA hskA hnoSelfUs y hy⟩)
      obtain ⟨hsz1, hc1⟩ := incList_cell_exact hinc hHok
      have hHok1 : HeapOk H₁ := (Own.Plain.incList_shape hHok hinc).1
      have hvbUs : ∀ u ∈ us, Own.Plain.Bounded H₁.size u := by
        intro u hu; rw [hsz1]
        have hlt := Own.Proof.cell?_some hcA
        cases u with
        | lit _ | ctor0 _ | erased => trivial
        | loc child =>
          have := (hHok l refs .dyn bodyA hcA).2.2.2.2 child (husMem _ hu)
          show child < H.size; omega
      have hflUs : ∀ child, .loc child ∈ us → ∃ cr cb, H₁.cell? child = some (.live cr .dyn cb) := by
        intro child hm
        obtain ⟨cr, cb, hch⟩ := h.idle.fields_live l refs bodyA child hcA (husMem _ hm)
        refine ⟨cr + refsIn child us, cb, ?_⟩
        rw [hc1 child, hch]
      have hbal2 : Balance (H₁.alloc .rc (Own.Plain.arrBody us)).2
          (fun k => external k + refsIn k [.loc H₁.size]) [] := by
        intro k
        have hb1 := h1.idle.balance k
        simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
          List.flatten_nil, refsIn, Nat.add_zero] at hb1 ⊢
        rw [Own.Rc.dynCount_alloc, Own.Rc.edgeCount_alloc]
        by_cases hk : k = H₁.size
        · subst hk
          have hdz := Own.Rc.dynCount_fresh H₁
          rw [hdz] at hb1
          have hru : refsIn H₁.size us = 0 := by
            apply Own.Plain.refsIn_zero_of_avoid
            intro u hu heq; subst heq
            have : H₁.size < H₁.size := hvbUs _ hu; omega
          simp [Own.Plain.arrBody, hru]; omega
        · have hne' : ¬ RVal.loc H₁.size = RVal.loc k := fun e => by cases e; exact hk rfl
          simp [hk, hne', Own.Plain.arrBody]; omega
      obtain ⟨slots', hkept, hready'⟩ := h1.install_fresh_arr_kept hHok1 trivial hne hstep halloc' hcb hrelUs
        hvbUs hpost hflUs hbal2
      have htag0 := h.incAll_liveTagPreserved hrelUs hdupUs hall hHok hinc
      have hak1 : ArrKindsPreserved H₁ (H₁.alloc .rc (Own.Plain.arrBody us)).2 addresses
          (placeAddr addresses H₁.size b) mem0 mem' :=
        h1.allocStep_arrKindsPreserved hstep hpost (fun l' r' m' b' hl' hc' => by
          rw [(Own.Proof.Ext.alloc .rc H₁ _).2 l' hl'] at hc'; exact ⟨r', m', b', hc'⟩)
      have hakAll : ArrKindsPreserved H (H₁.alloc .rc (Own.Plain.arrBody us)).2 addresses
          (placeAddr addresses H.size b) mem mem' := by
        intro l' r' m' b' k' hl' hc' hk'
        have hl1' : l' < H₁.size := by omega
        have hc1' : H₁.cell? l' = some (.live r' m' b') := by
          rwa [(Own.Proof.Ext.alloc .rc H₁ _).2 l' hl1'] at hc'
        have hk0 : LiveArrKind addresses mem0 l' k' := by
          obtain ⟨addr, ha, hload⟩ := hk'
          exact ⟨addr, ha, (htag0 l' r' m' b' addr hc1' ha).trans hload⟩
        rw [← hsz1]
        exact hak1 l' r' m' b' k' hl1' hc' hk0
      have hnewKind : LiveArrKind (placeAddr addresses H.size b) mem' H.size .boxed :=
        LiveArrKind.of_arrCell (placeAddr_new addresses H.size b) hcb
      rw [hsz1] at hready'
      have hHok2 : HeapOk (H₁.alloc .rc (Own.Plain.arrBody us)).2 :=
        Own.Rc.heapOk_alloc hHok1 ⟨by simp [Own.Plain.arrBody, Own.Plain.arrInfo_arity],
          by simp [Own.Plain.arrBody, Own.Plain.arrInfo_arity]; exact hne,
          fun k hk => hvbUs (.loc k) hk⟩
      exact Or.inl ⟨H₁, b, mem', bump', slots', lists', _, hkept, hinc, hret, hready', hakAll, hnewKind,
        hsz1, hHok2, hpost.readable.trans hprot0.readable, hpost.writable.trans hprot0.writable⟩
    · -- Refused by arena!
      have href : Refused bump limit lists .boxed (extractLen xs.length start stop) := by
        unfold Refused
        unfold AllocRoom at hroom
        right; refine ⟨hmaxCap, ?_⟩
        cases hl : lists (allocClass .boxed (extractLen xs.length start stop)) with
        | nil =>
          refine ⟨rfl, ?_⟩
          exact Nat.lt_of_not_ge (fun hle => hroom (Or.inr hle))
        | cons a as => exact absurd (Or.inl (by simp [hl])) hroom
      have hptr := h.listRel_hptr hrelUs hdupUs
      have ⟨hAlAp, hCbAp⟩ := h.listRel_countWords_apart hrelUs hdupUs
      exact Or.inr (fun rest => ⟨2 * extractLen xs.length start stop + 4, fun clock =>
        extract_boxed_refuses hok.extract hok.fns h.toArrayAllocator hacA hs64 ht64 href
          hall hptr (fun y hy => ⟨hAlAp y hy, hCbAp slotA l hsmA hskA hnoSelfUs y hy⟩) rest clock⟩)
  · -- Saturation during `Ops.incs`!
    exact Or.inr (fun rest => ⟨2 * pre.length + 2, fun clock =>
      extract_boxed_inc_fails hok.extract hok.fns hacA hs64 ht64 hsplit hpre hptrPre
        (hcbPre slotA l hsmA hskA hnoSelfUs) hfail rest clock⟩)

/-- Unified specification of `Ops.extract .boxed` on a non-empty slice (`0 < extractLen`):
either returns a fresh array cell matching `(H₁.alloc .rc (arrBody us)).2` (where `H₁ = incList H us`),
or halts with `.resource .heap` (saturation or OOM). -/
theorem UnifiedAllocatorReady.extract_boxed_unified
    {P : Program} {t : ArrStaticFns} {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll)
    {H : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H)
    {l refs cap : Nat} {bodyA : Body} {slotA : Slot} {xs : List Word}
    (hcA : H.cell? l = some (.live refs .dyn bodyA))
    (hsmA : slotA ∈ slots) (hskA : slotA.kind = .live l) (_haA : addresses l = some slotA.address)
    (hacA : ArrCell mem slotA.address refs slotA.cls cap .boxed xs)
    (hrelA : ListRel (fun v u => valueWord addresses v = some u) bodyA.fields xs)
    {start stop : Nat} (hs64 : start < 2 ^ 64) (ht64 : stop < 2 ^ 64)
    (hne : 0 < (Src.ArraySpec.extractList bodyA.fields start stop).length) :
    let us := Src.ArraySpec.extractList bodyA.fields start stop
    (∃ (H₁ : Heap nc) (b : Word) (mem' : Memory) (bump' : Word) (slots' : List Slot) (lists' : Nat → List Word) (charges : Nat),
      Own.Plain.incList H us = some H₁ ∧
      Returns1 P t.boxed.extract (extractEnv slotA.address start stop) mem context charges b mem' ∧
      UnifiedAllocatorReady (H₁.alloc .rc (Own.Plain.arrBody us)).2
        (placeAddr addresses H.size b) mem'
        (fun k => external k + refsIn k [.loc H.size])
        context base bump' limit slots' lists' ∧
      ArrKindsPreserved H (H₁.alloc .rc (Own.Plain.arrBody us)).2 addresses
        (placeAddr addresses H.size b) mem mem' ∧
      LiveArrKind (placeAddr addresses H.size b) mem' H.size .boxed ∧
      H₁.size = H.size ∧
      HeapOk (H₁.alloc .rc (Own.Plain.arrBody us)).2 ∧
      mem'.readable = mem.readable ∧
      mem'.writable = mem.writable) ∨
    (∀ rest : List Frame, ∃ c : Nat, ∀ clock : Nat,
      Sem.Reaches (semStep P)
        (State.mk mem context (Frame.mk t.boxed.extract 0 0
          (extractEnv slotA.address start stop) [] :: rest))
        (clock + c) (.resource .heap)) := by
  intro us
  rcases h.extract_boxed_unified_kept hok hHok hcA hsmA hskA _haA hacA hrelA hs64 ht64 hne with
    ⟨H₁, b, mem', bump', slots', lists', charges, -, hrest⟩ | hfail
  · exact Or.inl ⟨H₁, b, mem', bump', slots', lists', charges, hrest⟩
  · exact Or.inr hfail

/-- `copySlice_boxed_unified`, also keeping every reserved slot of `slots`. -/
theorem UnifiedAllocatorReady.copySlice_boxed_unified_kept
    {P : Program} {t : ArrStaticFns} {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll)
    {H : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H)
    {lS refsS capS : Nat} {bodyS : Body} {slotS : Slot} {ys : List Word}
    (hcS : H.cell? lS = some (.live refsS .dyn bodyS))
    (hsmS : slotS ∈ slots) (hskS : slotS.kind = .live lS) (_haS : addresses lS = some slotS.address)
    (hacS : ArrCell mem slotS.address refsS slotS.cls capS .boxed ys)
    (hrelS : ListRel (fun v u => valueWord addresses v = some u) bodyS.fields ys)
    {lD refsD capD : Nat} {bodyD : Body} {slotD : Slot} {zs : List Word}
    (hcD : H.cell? lD = some (.live refsD .dyn bodyD))
    (hsmD : slotD ∈ slots) (hskD : slotD.kind = .live lD) (haD : addresses lD = some slotD.address)
    (hacD : ArrCell mem slotD.address refsD slotD.cls capD .boxed zs)
    (hrelD : ListRel (fun v u => valueWord addresses v = some u) bodyD.fields zs)
    (h0D : 0 < bodyD.fields.length)
    (hextD : 1 ≤ external lD)
    {sOff dOff len : Nat} (ho1 : sOff < 2 ^ 64) (ho3 : dOff < 2 ^ 64) (ho4 : len < 2 ^ 64) :
    let us := Src.ArraySpec.copySliceList bodyS.fields sOff bodyD.fields dOff len
    (∃ (H₁ H₃ : Heap nc) (b : Word) (mem' : Memory) (bump' : Word) (slots' : List Slot) (lists' : Nat → List Word) (charges : Nat),
      ReservedKept slots slots' ∧
      Own.Plain.incList H us = some H₁ ∧
      dropAll (H₁.alloc .rc (Own.Plain.arrBody us)).2 [.loc lD] = some H₃ ∧
      Returns1 P t.boxed.copySlice (copySliceEnv slotS.address sOff slotD.address dOff len) mem context charges b mem' ∧
      UnifiedAllocatorReady H₃ (placeAddr addresses H.size b) mem'
        (fun k => external k - refsIn k [.loc lD] + refsIn k [.loc H.size])
        context base bump' limit slots' lists' ∧
      ArrKindsPreserved H H₃ addresses (placeAddr addresses H.size b) mem mem' ∧
      LiveArrKind (placeAddr addresses H.size b) mem' H.size .boxed ∧
      H₁.size = H.size ∧
      HeapOk H₃ ∧
      mem'.readable = mem.readable ∧
      mem'.writable = mem.writable) ∨
    (∀ rest : List Frame, ∃ c : Nat, ∀ clock : Nat,
      Sem.Reaches (semStep P)
        (State.mk mem context (Frame.mk t.boxed.copySlice 0 0
          (copySliceEnv slotS.address sOff slotD.address dOff len) [] :: rest))
        (clock + c) (.resource .heap)) := by
  intro us
  let ws := Src.ArraySpec.copySliceList ys sOff zs dOff len
  have hrelUs : ListRel (fun v u => valueWord addresses v = some u) us ws :=
    listRel_copySliceList hrelS hrelD sOff dOff len
  have husMem : ∀ u ∈ us, u ∈ bodyS.fields ∨ u ∈ bodyD.fields := by
    intro u hu
    unfold us Src.ArraySpec.copySliceList Src.ArraySpec.extractList at hu
    simp only [List.mem_append] at hu
    rcases hu with (h1 | h2) | h3
    · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h1))
    · exact Or.inl (List.mem_of_mem_drop (List.mem_of_mem_take h2))
    · exact Or.inr (List.mem_of_mem_drop (List.mem_of_mem_take h3))
  have hdupUs : ∀ u ∈ us, CanDup H u := by
    intro u hu
    cases u with
    | lit _ | ctor0 _ | erased => trivial
    | loc child =>
      rcases husMem _ hu with hm | hm
      · obtain ⟨cr, cb, hch⟩ := h.idle.fields_live lS refsS bodyS child hcS hm
        simp [CanDup, dynCount, hch]; exact (hHok child cr .dyn cb hch).2.1
      · obtain ⟨cr, cb, hch⟩ := h.idle.fields_live lD refsD bodyD child hcD hm
        simp [CanDup, dynCount, hch]; exact (hHok child cr .dyn cb hch).2.1
  have hlenEqS : ys.length = bodyS.fields.length := (listRel_len hrelS).symm
  have hlenEqD : zs.length = bodyD.fields.length := (listRel_len hrelD).symm
  have hneUs : 0 < us.length := by
    rw [listRel_len hrelUs]
    have hlen : ws.length = csNew ys.length zs.length sOff dOff len := by
      unfold ws; rw [copySliceList_pieces]
      simp only [List.length_append, List.length_take, List.length_drop]
      unfold csNew csS3 csD0 csN csS0; split <;> omega
    rw [hlen]; unfold csNew; omega
  have hAlApAll := (h.listRel_countWords_apart hrelUs hdupUs).1
  have hSAp := h.listRel_countWords_apart_plus8 hrelUs hdupUs hsmS
  have hDAp := h.listRel_countWords_apart_plus8 hrelUs hdupUs hsmD
  rcases UnifiedAllocatorReady.incList_or_fails hok.fns.incs hok.fns.inc us ws h hrelUs hdupUs with
    ⟨H₁, memI, hinc, hall, h1, hprotI⟩ |
    ⟨pre, z, suf, memF, hsplit, hpre, hptrPre, _, _, hfail⟩
  · -- Increments succeeded! Check `csNew ≤ maxCap ∧ AllocRoom`.
    let N := csNew ys.length zs.length sOff dOff len
    have hptr := h.listRel_hptr hrelUs hdupUs
    by_cases hcan : N ≤ ElemKind.boxed.maxCap ∧ AllocRoom bump limit lists .boxed N
    · obtain ⟨hNcap, hroom⟩ := hcan
      have hallocS := h.idle.slot_allocated hsmS (by rw [hskS]; intro hc; cases hc)
      have hallocD := h.idle.slot_allocated hsmD (by rw [hskD]; intro hc; cases hc)
      obtain ⟨b, mem3, bump', lists', hcb, halloc', _, _, _, _, hpost, hstep, htail⟩ :=
        copySlice_boxed_run_step hok.copySlice hok.fns h.toArrayAllocator
          hacS.runSrc (hallocS.srcApart h.toArrayAllocator)
          hacD.runSrc (hallocD.srcApart h.toArrayAllocator)
          ho1 ho3 ho4 hNcap hroom hall hptr
          (fun x hx => ⟨hAlApAll x hx, hSAp x hx, hDAp x hx⟩)
      obtain ⟨hsz1, hc1⟩ := incList_cell_exact hinc hHok
      have hHok1 : HeapOk H₁ := (Own.Plain.incList_shape hHok hinc).1
      have hvbUs : ∀ u ∈ us, Own.Plain.Bounded H₁.size u := by
        intro u hu; rw [hsz1]
        have hltS := Own.Proof.cell?_some hcS
        have hltD := Own.Proof.cell?_some hcD
        cases u with
        | lit _ | ctor0 _ | erased => trivial
        | loc child =>
          rcases husMem _ hu with hm | hm
          · have := (hHok lS refsS .dyn bodyS hcS).2.2.2.2 child hm; show child < H.size; omega
          · have := (hHok lD refsD .dyn bodyD hcD).2.2.2.2 child hm; show child < H.size; omega
      have hflUs : ∀ child, .loc child ∈ us → ∃ cr cb, H₁.cell? child = some (.live cr .dyn cb) := by
        intro child hm
        rcases husMem _ hm with hms | hmd
        · obtain ⟨cr, cb, hch⟩ := h.idle.fields_live lS refsS bodyS child hcS hms
          exact ⟨cr + refsIn child us, cb, by rw [hc1 child, hch]⟩
        · obtain ⟨cr, cb, hch⟩ := h.idle.fields_live lD refsD bodyD child hcD hmd
          exact ⟨cr + refsIn child us, cb, by rw [hc1 child, hch]⟩
      have hbal2 : Balance (H₁.alloc .rc (Own.Plain.arrBody us)).2
          (fun k => external k + refsIn k [.loc H₁.size]) [] := by
        intro k
        have hb1 := h1.idle.balance k
        simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
          List.flatten_nil, refsIn, Nat.add_zero] at hb1 ⊢
        rw [Own.Rc.dynCount_alloc, Own.Rc.edgeCount_alloc]
        by_cases hk : k = H₁.size
        · subst hk
          have hdz := Own.Rc.dynCount_fresh H₁
          rw [hdz] at hb1
          have hru : refsIn H₁.size us = 0 := by
            apply Own.Plain.refsIn_zero_of_avoid
            intro u hu heq; subst heq; have : H₁.size < H₁.size := hvbUs _ hu; omega
          simp [Own.Plain.arrBody, hru]; omega
        · have hne' : ¬ RVal.loc H₁.size = RVal.loc k := fun e => by cases e; exact hk rfl
          simp [hk, hne', Own.Plain.arrBody]; omega
      obtain ⟨slots2, hkept2, hready2⟩ := h1.install_fresh_arr_kept hHok1 trivial hneUs hstep halloc' hcb hrelUs
        hvbUs hpost hflUs hbal2
      -- Now run `decArr_release_unified_tags` on `dst` (`slotD.address = placeAddr addresses H.size b lD`)!
      have hlDLt : lD < H.size := Own.Proof.cell?_some hcD
      have hvalD : valueWord (placeAddr addresses H₁.size b) (.loc lD) = some slotD.address := by
        rw [placeAddr_old (by show lD < H₁.size; omega)]; exact haD
      have hready2' := hready2.congr_external (external' := fun k =>
        (external k - refsIn k [.loc lD] + refsIn k [.loc H₁.size]) + refsIn k [.loc lD]) (by
          funext k
          by_cases hk : lD = k
          · subst hk; simp [refsIn]; omega
          · have hne' : ¬ RVal.loc lD = RVal.loc k := fun e => by cases e; exact hk rfl
            simp [refsIn, hne'])
      obtain ⟨H₃, mem4, slots3, lists3, cd, hkept3, hd3, hready3, hprot3, htag3, hdecRet⟩ :=
        decArr_release_unified_tags_kept hok.dec hready2' hvalD
      have htagI := h.incAll_liveTagPreserved hrelUs hdupUs hall hHok hinc
      have hak1 : ArrKindsPreserved H₁ (H₁.alloc .rc (Own.Plain.arrBody us)).2 addresses
          (placeAddr addresses H₁.size b) memI mem3 :=
        h1.allocStep_arrKindsPreserved hstep hpost (fun l' r' m' b' hl' hc' => by
          rw [(Own.Proof.Ext.alloc .rc H₁ _).2 l' hl'] at hc'; exact ⟨r', m', b', hc'⟩)
      have hakAll : ArrKindsPreserved H H₃ addresses (placeAddr addresses H.size b) mem mem4 := by
        intro l' r' m' b' k' hl' hc3' hk'
        obtain ⟨r2, hc2'⟩ := dropAll_live_of_live hd3 hc3'
        have hl1' : l' < H₁.size := by omega
        have hc1' : H₁.cell? l' = some (.live r2 m' b') := by
          rwa [(Own.Proof.Ext.alloc .rc H₁ _).2 l' hl1'] at hc2'
        have hkI : LiveArrKind addresses memI l' k' := by
          obtain ⟨addr, ha, hload⟩ := hk'
          exact ⟨addr, ha, (htagI l' r2 m' b' addr hc1' ha).trans hload⟩
        obtain ⟨addr3, ha3, hload3⟩ := hak1 l' r2 m' b' k' hl1' hc2' hkI
        have hload4 := htag3 l' r' m' b' addr3 hc3' ha3
        rw [hsz1] at ha3
        exact ⟨addr3, ha3, hload4.trans hload3⟩
      have hnewKind : LiveArrKind (placeAddr addresses H.size b) mem4 H.size .boxed := by
        have hbal3 := hready3.idle.balance H₁.size
        have hneDL : ¬ RVal.loc lD = RVal.loc H₁.size := fun e => by cases e; omega
        simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
          List.flatten_nil, refsIn, hneDL, ↓reduceIte, Nat.add_zero] at hbal3
        have hpos3 : 0 < dynCount H₃ H₁.size := by omega
        cases hc3new : H₃.cell? H₁.size with
        | none => simp [dynCount, hc3new] at hpos3
        | some c =>
          cases c with
          | dead => simp [dynCount, hc3new] at hpos3
          | live rNew mNew bNew =>
            have htagNew := htag3 H₁.size rNew mNew bNew b hc3new (placeAddr_new addresses H₁.size b)
            exact ⟨b, placeAddr_new addresses H.size b, htagNew.trans (arrShell_tag_load hcb.shell)⟩
      have hHok2 : HeapOk (H₁.alloc .rc (Own.Plain.arrBody us)).2 :=
        Own.Rc.heapOk_alloc hHok1 ⟨by simp [Own.Plain.arrBody, Own.Plain.arrInfo_arity],
          by simp [Own.Plain.arrBody, Own.Plain.arrInfo_arity]; exact hneUs,
          fun k hk => hvbUs (.loc k) hk⟩
      have hHok3 : HeapOk H₃ := (Own.Rc.dropAll_shape _ _ hHok2 hd3).1
      rw [hsz1] at hready3
      exact Or.inl ⟨H₁, H₃, b, mem4, bump', slots3, lists3, _, hkept2.trans hkept3, hinc, hd3,
        htail cd mem4 hdecRet, hready3, hakAll, hnewKind, hsz1, hHok3,
        hprot3.readable.trans (hpost.readable.trans hprotI.readable),
        hprot3.writable.trans (hpost.writable.trans hprotI.writable)⟩
    · -- Refused (`N > maxCap` or no room)!
      have href : Refused bump limit lists .boxed N := by
        unfold Refused
        by_cases hcap : ElemKind.boxed.maxCap < N
        · exact Or.inl hcap
        · right; refine ⟨by omega, ?_⟩
          have hnoRoom : ¬ AllocRoom bump limit lists .boxed N := fun hr => hcan ⟨by omega, hr⟩
          unfold AllocRoom at hnoRoom
          cases hl : lists (allocClass .boxed N) with
          | nil =>
            refine ⟨rfl, ?_⟩
            exact Nat.lt_of_not_ge (fun hle => hnoRoom (Or.inr hle))
          | cons a as => exact absurd (Or.inl (by simp [hl])) hnoRoom
      exact Or.inr (fun rest => ⟨2 * N + 6, fun clock =>
        copySlice_boxed_refuses_step hok.copySlice hok.fns h.toArrayAllocator
          hacS.runSrc hacD.runSrc ho1 ho3 ho4 href hall hptr
          (fun x hx => ⟨hAlApAll x hx, hSAp x hx, hDAp x hx⟩) rest clock⟩)
  · -- Saturation during one of the 3 `Ops.incs` calls!
    have hsubPre : ∀ y ∈ pre, y ∈ ws := fun y hy => by rw [hsplit]; simp [hy]
    have hcwPre : ∀ x, CountWords pre x →
        ¬ (slotS.address.toNat + 8 ≤ x ∧ x < slotS.address.toNat + classBytes slotS.cls) ∧
        ¬ (slotD.address.toNat + 8 ≤ x ∧ x < slotD.address.toNat + classBytes slotD.cls) :=
      fun x hx => ⟨hSAp x (CountWords.mono hsubPre hx), hDAp x (CountWords.mono hsubPre hx)⟩
    exact Or.inr (fun rest =>
      copySlice_boxed_inc_fails hok.copySlice hok.fns hacS.runSrc hacD.runSrc
        ho1 ho3 ho4 hsplit hpre hptrPre hcwPre rest hfail)

/-- Unified specification of `Ops.copySlice .boxed` on two non-empty arrays `src` and `dst`:
matches `placeCopy` (increments `us`, allocates `us`, and releases `dst` via `Gen.decArr`),
handling BOTH unique AND shared `dst`, including nested self-references! -/
theorem UnifiedAllocatorReady.copySlice_boxed_unified
    {P : Program} {t : ArrStaticFns} {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll)
    {H : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H)
    {lS refsS capS : Nat} {bodyS : Body} {slotS : Slot} {ys : List Word}
    (hcS : H.cell? lS = some (.live refsS .dyn bodyS))
    (hsmS : slotS ∈ slots) (hskS : slotS.kind = .live lS) (_haS : addresses lS = some slotS.address)
    (hacS : ArrCell mem slotS.address refsS slotS.cls capS .boxed ys)
    (hrelS : ListRel (fun v u => valueWord addresses v = some u) bodyS.fields ys)
    {lD refsD capD : Nat} {bodyD : Body} {slotD : Slot} {zs : List Word}
    (hcD : H.cell? lD = some (.live refsD .dyn bodyD))
    (hsmD : slotD ∈ slots) (hskD : slotD.kind = .live lD) (haD : addresses lD = some slotD.address)
    (hacD : ArrCell mem slotD.address refsD slotD.cls capD .boxed zs)
    (hrelD : ListRel (fun v u => valueWord addresses v = some u) bodyD.fields zs)
    (h0D : 0 < bodyD.fields.length)
    (hextD : 1 ≤ external lD)
    {sOff dOff len : Nat} (ho1 : sOff < 2 ^ 64) (ho3 : dOff < 2 ^ 64) (ho4 : len < 2 ^ 64) :
    let us := Src.ArraySpec.copySliceList bodyS.fields sOff bodyD.fields dOff len
    (∃ (H₁ H₃ : Heap nc) (b : Word) (mem' : Memory) (bump' : Word) (slots' : List Slot) (lists' : Nat → List Word) (charges : Nat),
      Own.Plain.incList H us = some H₁ ∧
      dropAll (H₁.alloc .rc (Own.Plain.arrBody us)).2 [.loc lD] = some H₃ ∧
      Returns1 P t.boxed.copySlice (copySliceEnv slotS.address sOff slotD.address dOff len) mem context charges b mem' ∧
      UnifiedAllocatorReady H₃ (placeAddr addresses H.size b) mem'
        (fun k => external k - refsIn k [.loc lD] + refsIn k [.loc H.size])
        context base bump' limit slots' lists' ∧
      ArrKindsPreserved H H₃ addresses (placeAddr addresses H.size b) mem mem' ∧
      LiveArrKind (placeAddr addresses H.size b) mem' H.size .boxed ∧
      H₁.size = H.size ∧
      HeapOk H₃ ∧
      mem'.readable = mem.readable ∧
      mem'.writable = mem.writable) ∨
    (∀ rest : List Frame, ∃ c : Nat, ∀ clock : Nat,
      Sem.Reaches (semStep P)
        (State.mk mem context (Frame.mk t.boxed.copySlice 0 0
          (copySliceEnv slotS.address sOff slotD.address dOff len) [] :: rest))
        (clock + c) (.resource .heap)) := by
  intro us
  rcases h.copySlice_boxed_unified_kept hok hHok hcS hsmS hskS
      _haS hacS hrelS hcD hsmD hskD haD hacD hrelD h0D hextD ho1 ho3 ho4 with
    ⟨H₁, H₃, b, mem', bump', slots', lists', charges, -, hrest⟩ | hfail
  · exact Or.inl ⟨H₁, H₃, b, mem', bump', slots', lists', charges, hrest⟩
  · exact Or.inr hfail

/-! ## Section 6: Packed Unified Call Specs (`Ops.extract (.packed pw)` & `Ops.copySlice (.packed pw)`) -/

/-- Unified specification of `Ops.extract (.packed pw)` on a non-empty packed slice (`0 < extractLen`):
zero `Ops.incs` calls, handles all 4 packed widths `.w8`/`.w16`/`.w32`/`.w64`, returns a fresh
packed array matching `(H.alloc .rc (arrBody us)).2` with `ArrKindsPreserved` + `LiveArrKind`,
or halts with `.resource .heap` (arena OOM). Every reserved slot is kept. -/
theorem UnifiedAllocatorReady.extract_packed_unified_kept
    {P : Program} {t : ArrStaticFns} {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {pw : X86.Width}
    {H : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H)
    {l refs cap : Nat} {bodyA : Body} {slotA : Slot} {xs : List Word}
    (_hcA : H.cell? l = some (.live refs .dyn bodyA))
    (hsmA : slotA ∈ slots) (hskA : slotA.kind = .live l)
    (hacA : ArrCell mem slotA.address refs slotA.cls cap (.packed pw) xs)
    (hrelA : ListRel (arrElemRel addresses (.packed pw)) bodyA.fields xs)
    {start stop : Nat} (hs64 : start < 2 ^ 64) (ht64 : stop < 2 ^ 64)
    (hne : 0 < (Src.ArraySpec.extractList bodyA.fields start stop).length) :
    let us := Src.ArraySpec.extractList bodyA.fields start stop
    (∃ (b : Word) (mem' : Memory) (bump' : Word) (slots' : List Slot) (lists' : Nat → List Word) (charges : Nat),
      ReservedKept slots slots' ∧
      Own.Plain.incList H us = some H ∧
      Returns1 P (t.packed pw).extract (extractEnv slotA.address start stop) mem context charges b mem' ∧
      UnifiedAllocatorReady (H.alloc .rc (Own.Plain.arrBody us)).2
        (placeAddr addresses H.size b) mem'
        (fun k => external k + refsIn k [.loc H.size])
        context base bump' limit slots' lists' ∧
      ArrKindsPreserved H (H.alloc .rc (Own.Plain.arrBody us)).2 addresses
        (placeAddr addresses H.size b) mem mem' ∧
      LiveArrKind (placeAddr addresses H.size b) mem' H.size (.packed pw) ∧
      HeapOk (H.alloc .rc (Own.Plain.arrBody us)).2 ∧
      mem'.readable = mem.readable ∧
      mem'.writable = mem.writable) ∨
    (∀ rest : List Frame, ∃ c : Nat, ∀ clock : Nat,
      Sem.Reaches (semStep P)
        (State.mk mem context (Frame.mk (t.packed pw).extract 0 0
          (extractEnv slotA.address start stop) [] :: rest))
        (clock + c) (.resource .heap)) := by
  intro us
  have hrelUs : ListRel (arrElemRel addresses (.packed pw)) us
      (Src.ArraySpec.extractList xs start stop) :=
    listRel_extractList hrelA start stop
  have hmaxCap : extractLen xs.length start stop ≤ (ElemKind.packed pw).maxCap := by
    have h1' := hacA.len_le_maxCap
    unfold extractLen; split <;> omega
  by_cases hroom : AllocRoom bump limit lists (.packed pw) (extractLen xs.length start stop)
  · have hallocA := h.idle.slot_allocated hsmA (by rw [hskA]; intro hc; cases hc)
    obtain ⟨b, mem', bump', lists', hret, hcb, _, halloc', _, _, _, hpost, hstep⟩ :=
      extract_packed_step (hok.packedExtract pw) (hok.packedFns pw) h.toArrayAllocator
        hacA hallocA hs64 ht64 hroom
    have hinc0 : Own.Plain.incList H us = some H := listRel_arrElemRel_packed_incList hrelUs
    have hnlUs := listRel_arrElemRel_packed_nonloc hrelUs
    have hvbUs : ∀ u ∈ us, Own.Plain.Bounded H.size u := fun u hu => by
      cases hu_eq : u with
      | loc ch => exact absurd hu_eq (hnlUs u hu ch)
      | lit _ | ctor0 _ | erased => trivial
    have hflUs : ∀ child, .loc child ∈ us → ∃ cr cb, H.cell? child = some (.live cr .dyn cb) :=
      fun ch hm => absurd rfl (hnlUs (.loc ch) hm ch)
    have hbal2 : Balance (H.alloc .rc (Own.Plain.arrBody us)).2
        (fun k => external k + refsIn k [.loc H.size]) [] := by
      intro k
      have hb0 := h.idle.balance k
      simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
        List.flatten_nil, refsIn, Nat.add_zero] at hb0 ⊢
      rw [Own.Rc.dynCount_alloc, Own.Rc.edgeCount_alloc]
      have hru := listRel_arrElemRel_packed_refsIn hrelUs k
      by_cases hk : k = H.size
      · subst hk; rw [Own.Rc.dynCount_fresh H] at hb0; simp [Own.Plain.arrBody, hru]; omega
      · have hne' : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hk rfl
        simp [hk, hne', Own.Plain.arrBody, hru]; omega
    obtain ⟨slots', hkept, hready'⟩ := h.install_fresh_arr_kept hHok trivial hne hstep halloc' hcb hrelUs
      hvbUs hpost hflUs hbal2
    have hakAll : ArrKindsPreserved H (H.alloc .rc (Own.Plain.arrBody us)).2 addresses
        (placeAddr addresses H.size b) mem mem' :=
      h.allocStep_arrKindsPreserved hstep hpost (fun l' r' m' b' hl' hc' => by
        rw [(Own.Proof.Ext.alloc .rc H _).2 l' hl'] at hc'; exact ⟨r', m', b', hc'⟩)
    have hnewKind : LiveArrKind (placeAddr addresses H.size b) mem' H.size (.packed pw) :=
      LiveArrKind.of_arrCell (placeAddr_new addresses H.size b) hcb
    have hHok2 : HeapOk (H.alloc .rc (Own.Plain.arrBody us)).2 :=
      Own.Rc.heapOk_alloc hHok ⟨by simp [Own.Plain.arrBody, Own.Plain.arrInfo_arity],
        by simp [Own.Plain.arrBody, Own.Plain.arrInfo_arity]; exact hne,
        fun k hk => hvbUs (.loc k) hk⟩
    exact Or.inl ⟨b, mem', bump', slots', lists', _, hkept, hinc0, hret, hready', hakAll, hnewKind,
      hHok2, hpost.readable, hpost.writable⟩
  · have href : Refused bump limit lists (.packed pw) (extractLen xs.length start stop) := by
      unfold Refused
      unfold AllocRoom at hroom
      right; refine ⟨hmaxCap, ?_⟩
      cases hl : lists (allocClass (.packed pw) (extractLen xs.length start stop)) with
      | nil => exact ⟨rfl, Nat.lt_of_not_ge (fun hle => hroom (Or.inr hle))⟩
      | cons a as => exact absurd (Or.inl (by simp [hl])) hroom
    exact Or.inr (fun rest => ⟨3, fun clock => by
      rw [show clock + 3 = clock + 2 + 1 by omega]
      exact extract_packed_refuses (hok.packedExtract pw) (hok.packedFns pw)
        h.toArrayAllocator hacA.arrRead hs64 ht64 href rest clock⟩)

/-- Unified specification of `Ops.extract (.packed pw)` on a non-empty packed slice (`0 < extractLen`):
zero `Ops.incs` calls, handles all 4 packed widths `.w8`/`.w16`/`.w32`/`.w64`, returns a fresh
packed array matching `(H.alloc .rc (arrBody us)).2` with `ArrKindsPreserved` + `LiveArrKind`,
or halts with `.resource .heap` (arena OOM). -/
theorem UnifiedAllocatorReady.extract_packed_unified
    {P : Program} {t : ArrStaticFns} {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {pw : X86.Width}
    {H : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H)
    {l refs cap : Nat} {bodyA : Body} {slotA : Slot} {xs : List Word}
    (_hcA : H.cell? l = some (.live refs .dyn bodyA))
    (hsmA : slotA ∈ slots) (hskA : slotA.kind = .live l)
    (hacA : ArrCell mem slotA.address refs slotA.cls cap (.packed pw) xs)
    (hrelA : ListRel (arrElemRel addresses (.packed pw)) bodyA.fields xs)
    {start stop : Nat} (hs64 : start < 2 ^ 64) (ht64 : stop < 2 ^ 64)
    (hne : 0 < (Src.ArraySpec.extractList bodyA.fields start stop).length) :
    let us := Src.ArraySpec.extractList bodyA.fields start stop
    (∃ (b : Word) (mem' : Memory) (bump' : Word) (slots' : List Slot) (lists' : Nat → List Word) (charges : Nat),
      Own.Plain.incList H us = some H ∧
      Returns1 P (t.packed pw).extract (extractEnv slotA.address start stop) mem context charges b mem' ∧
      UnifiedAllocatorReady (H.alloc .rc (Own.Plain.arrBody us)).2
        (placeAddr addresses H.size b) mem'
        (fun k => external k + refsIn k [.loc H.size])
        context base bump' limit slots' lists' ∧
      ArrKindsPreserved H (H.alloc .rc (Own.Plain.arrBody us)).2 addresses
        (placeAddr addresses H.size b) mem mem' ∧
      LiveArrKind (placeAddr addresses H.size b) mem' H.size (.packed pw) ∧
      HeapOk (H.alloc .rc (Own.Plain.arrBody us)).2 ∧
      mem'.readable = mem.readable ∧
      mem'.writable = mem.writable) ∨
    (∀ rest : List Frame, ∃ c : Nat, ∀ clock : Nat,
      Sem.Reaches (semStep P)
        (State.mk mem context (Frame.mk (t.packed pw).extract 0 0
          (extractEnv slotA.address start stop) [] :: rest))
        (clock + c) (.resource .heap)) := by
  intro us
  rcases h.extract_packed_unified_kept hok hHok _hcA hsmA hskA hacA hrelA hs64 ht64 hne with
    ⟨b, mem', bump', slots', lists', charges, -, hrest⟩ | hfail
  · exact Or.inl ⟨b, mem', bump', slots', lists', charges, hrest⟩
  · exact Or.inr hfail

/-- `copySlice_packed_unified`, also keeping every reserved slot of `slots`. -/
theorem UnifiedAllocatorReady.copySlice_packed_unified_kept
    {P : Program} {t : ArrStaticFns} {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {pw : X86.Width}
    {H : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H)
    {lS refsS capS : Nat} {bodyS : Body} {slotS : Slot} {ys : List Word}
    (_hcS : H.cell? lS = some (.live refsS .dyn bodyS))
    (hsmS : slotS ∈ slots) (hskS : slotS.kind = .live lS)
    (hacS : ArrCell mem slotS.address refsS slotS.cls capS (.packed pw) ys)
    (hrelS : ListRel (arrElemRel addresses (.packed pw)) bodyS.fields ys)
    {lD refsD capD : Nat} {bodyD : Body} {slotD : Slot} {zs : List Word}
    (hcD : H.cell? lD = some (.live refsD .dyn bodyD))
    (hsmD : slotD ∈ slots) (hskD : slotD.kind = .live lD) (haD : addresses lD = some slotD.address)
    (hacD : ArrCell mem slotD.address refsD slotD.cls capD (.packed pw) zs)
    (hrelD : ListRel (arrElemRel addresses (.packed pw)) bodyD.fields zs)
    (h0D : 0 < bodyD.fields.length)
    (hextD : 1 ≤ external lD)
    {sOff dOff len : Nat} (ho1 : sOff < 2 ^ 64) (ho3 : dOff < 2 ^ 64) (ho4 : len < 2 ^ 64) :
    let us := Src.ArraySpec.copySliceList bodyS.fields sOff bodyD.fields dOff len
    (∃ (H₃ : Heap nc) (b : Word) (mem' : Memory) (bump' : Word) (slots' : List Slot) (lists' : Nat → List Word) (charges : Nat),
      ReservedKept slots slots' ∧
      Own.Plain.incList H us = some H ∧
      dropAll (H.alloc .rc (Own.Plain.arrBody us)).2 [.loc lD] = some H₃ ∧
      Returns1 P (t.packed pw).copySlice (copySliceEnv slotS.address sOff slotD.address dOff len) mem context charges b mem' ∧
      UnifiedAllocatorReady H₃ (placeAddr addresses H.size b) mem'
        (fun k => external k - refsIn k [.loc lD] + refsIn k [.loc H.size])
        context base bump' limit slots' lists' ∧
      ArrKindsPreserved H H₃ addresses (placeAddr addresses H.size b) mem mem' ∧
      LiveArrKind (placeAddr addresses H.size b) mem' H.size (.packed pw) ∧
      HeapOk H₃ ∧
      mem'.readable = mem.readable ∧
      mem'.writable = mem.writable) ∨
    (∀ rest : List Frame, ∃ c : Nat, ∀ clock : Nat,
      Sem.Reaches (semStep P)
        (State.mk mem context (Frame.mk (t.packed pw).copySlice 0 0
          (copySliceEnv slotS.address sOff slotD.address dOff len) [] :: rest))
        (clock + c) (.resource .heap)) := by
  intro us
  let ws := Src.ArraySpec.copySliceList ys sOff zs dOff len
  have hrelUs : ListRel (arrElemRel addresses (.packed pw)) us ws :=
    listRel_copySliceList hrelS hrelD sOff dOff len
  have hlenEqS : ys.length = bodyS.fields.length := (listRel_len hrelS).symm
  have hlenEqD : zs.length = bodyD.fields.length := (listRel_len hrelD).symm
  have hneUs : 0 < us.length := by
    rw [listRel_len hrelUs]
    have hlen : ws.length = csNew ys.length zs.length sOff dOff len := by
      unfold ws; rw [copySliceList_pieces]
      simp only [List.length_append, List.length_take, List.length_drop]
      unfold csNew csS3 csD0 csN csS0; split <;> omega
    rw [hlen]; unfold csNew; omega
  let N := csNew ys.length zs.length sOff dOff len
  by_cases hcan : N ≤ (ElemKind.packed pw).maxCap ∧ AllocRoom bump limit lists (.packed pw) N
  · obtain ⟨hNcap, hroom⟩ := hcan
    have hallocS := h.idle.slot_allocated hsmS (by rw [hskS]; intro hc; cases hc)
    have hallocD := h.idle.slot_allocated hsmD (by rw [hskD]; intro hc; cases hc)
    obtain ⟨b, mem3, bump', lists', hcb, halloc', _, _, _, _, hpost, hstep, htail⟩ :=
      copySlice_packed_run_step (hok.packedCopySlice pw) (hok.packedFns pw) h.toArrayAllocator
        hacS.runSrc (hallocS.srcApart h.toArrayAllocator)
        hacD.runSrc (hallocD.srcApart h.toArrayAllocator)
        ho1 ho3 ho4 hNcap hroom
    have hinc0 : Own.Plain.incList H us = some H := listRel_arrElemRel_packed_incList hrelUs
    have hnlUs := listRel_arrElemRel_packed_nonloc hrelUs
    have hvbUs : ∀ u ∈ us, Own.Plain.Bounded H.size u := fun u hu => by
      cases hu_eq : u with
      | loc ch => exact absurd hu_eq (hnlUs u hu ch)
      | lit _ | ctor0 _ | erased => trivial
    have hflUs : ∀ child, .loc child ∈ us → ∃ cr cb, H.cell? child = some (.live cr .dyn cb) :=
      fun ch hm => absurd rfl (hnlUs (.loc ch) hm ch)
    have hbal2 : Balance (H.alloc .rc (Own.Plain.arrBody us)).2
        (fun k => external k + refsIn k [.loc H.size]) [] := by
      intro k
      have hb0 := h.idle.balance k
      simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
        List.flatten_nil, refsIn, Nat.add_zero] at hb0 ⊢
      rw [Own.Rc.dynCount_alloc, Own.Rc.edgeCount_alloc]
      have hru := listRel_arrElemRel_packed_refsIn hrelUs k
      by_cases hk : k = H.size
      · subst hk; rw [Own.Rc.dynCount_fresh H] at hb0; simp [Own.Plain.arrBody, hru]; omega
      · have hne' : ¬ RVal.loc H.size = RVal.loc k := fun e => by cases e; exact hk rfl
        simp [hk, hne', Own.Plain.arrBody, hru]; omega
    obtain ⟨slots2, hkept2, hready2⟩ := h.install_fresh_arr_kept hHok trivial hneUs hstep halloc' hcb hrelUs
      hvbUs hpost hflUs hbal2
    have hlDLt : lD < H.size := Own.Proof.cell?_some hcD
    have hvalD : valueWord (placeAddr addresses H.size b) (.loc lD) = some slotD.address := by
      rw [placeAddr_old (show Own.Plain.Bounded H.size (.loc lD) from hlDLt)]; exact haD
    have hready2' := hready2.congr_external (external' := fun k =>
      (external k - refsIn k [.loc lD] + refsIn k [.loc H.size]) + refsIn k [.loc lD]) (by
        funext k
        by_cases hk : lD = k
        · subst hk; simp [refsIn]; omega
        · have hne' : ¬ RVal.loc lD = RVal.loc k := fun e => by cases e; exact hk rfl
          simp [refsIn, hne'])
    have hdecP : P.funcs[(t.packed pw).ops.dec]? = some Gen.decArr := by
      rw [hok.packedDec pw]; exact hok.dec
    obtain ⟨H₃, mem4, slots3, lists3, cd, hkept3, hd3, hready3, hprot3, htag3, hdecRet⟩ :=
      decArr_release_unified_tags_kept hdecP hready2' hvalD
    have hak1 : ArrKindsPreserved H (H.alloc .rc (Own.Plain.arrBody us)).2 addresses
        (placeAddr addresses H.size b) mem mem3 :=
      h.allocStep_arrKindsPreserved hstep hpost (fun l' r' m' b' hl' hc' => by
        rw [(Own.Proof.Ext.alloc .rc H _).2 l' hl'] at hc'; exact ⟨r', m', b', hc'⟩)
    have hakAll : ArrKindsPreserved H H₃ addresses (placeAddr addresses H.size b) mem mem4 := by
      intro l' r' m' b' k' hl' hc3' hk'
      obtain ⟨r2, hc2'⟩ := dropAll_live_of_live hd3 hc3'
      obtain ⟨addr3, ha3, hload3⟩ := hak1 l' r2 m' b' k' hl' hc2' hk'
      exact ⟨addr3, ha3, (htag3 l' r' m' b' addr3 hc3' ha3).trans hload3⟩
    have hnewKind : LiveArrKind (placeAddr addresses H.size b) mem4 H.size (.packed pw) := by
      have hbal3 := hready3.idle.balance H.size
      have hneDL : ¬ RVal.loc lD = RVal.loc H.size := fun e => by cases e; omega
      simp only [Option.toList_none, List.nil_append, unifiedCursorTokens, List.map_nil,
        List.flatten_nil, refsIn, hneDL, ↓reduceIte, Nat.add_zero] at hbal3
      have hpos3 : 0 < dynCount H₃ H.size := by omega
      cases hc3new : H₃.cell? H.size with
      | none => simp [dynCount, hc3new] at hpos3
      | some c =>
        cases c with
        | dead => simp [dynCount, hc3new] at hpos3
        | live rNew mNew bNew =>
          have htagNew := htag3 H.size rNew mNew bNew b hc3new (placeAddr_new addresses H.size b)
          exact ⟨b, placeAddr_new addresses H.size b, htagNew.trans (arrShell_tag_load hcb.shell)⟩
    have hHok2 : HeapOk (H.alloc .rc (Own.Plain.arrBody us)).2 :=
      Own.Rc.heapOk_alloc hHok ⟨by simp [Own.Plain.arrBody, Own.Plain.arrInfo_arity],
        by simp [Own.Plain.arrBody, Own.Plain.arrInfo_arity]; exact hneUs,
        fun k hk => hvbUs (.loc k) hk⟩
    have hHok3 : HeapOk H₃ := (Own.Rc.dropAll_shape _ _ hHok2 hd3).1
    exact Or.inl ⟨H₃, b, mem4, bump', slots3, lists3, _, hkept2.trans hkept3, hinc0, hd3,
      htail cd mem4 hdecRet, hready3, hakAll, hnewKind, hHok3,
      hprot3.readable.trans hpost.readable, hprot3.writable.trans hpost.writable⟩
  · have href : Refused bump limit lists (.packed pw) N := by
      unfold Refused
      by_cases hcap : (ElemKind.packed pw).maxCap < N
      · exact Or.inl hcap
      · right; refine ⟨by omega, ?_⟩
        have hnoRoom : ¬ AllocRoom bump limit lists (.packed pw) N := fun hr => hcan ⟨by omega, hr⟩
        unfold AllocRoom at hnoRoom
        cases hl : lists (allocClass (.packed pw) N) with
        | nil => exact ⟨rfl, Nat.lt_of_not_ge (fun hle => hnoRoom (Or.inr hle))⟩
        | cons a as => exact absurd (Or.inl (by simp [hl])) hnoRoom
    exact Or.inr (fun rest => ⟨3, fun clock => by
      rw [show clock + 3 = clock + 2 + 1 by omega]
      exact copySlice_packed_refuses (hok.packedCopySlice pw) (hok.packedFns pw)
        h.toArrayAllocator hacS.runSrc hacD.runSrc ho1 ho3 ho4 href rest clock⟩)

/-- Unified specification of `Ops.copySlice (.packed pw)` on two non-empty packed arrays `src`
and `dst`: zero `Ops.incs` calls, allocates the result cell at kind `.packed pw`, releases `dst`
via `Gen.decArr` (`decArr_release_unified_tags`), and preserves `ArrKindsPreserved` + `LiveArrKind`. -/
theorem UnifiedAllocatorReady.copySlice_packed_unified
    {P : Program} {t : ArrStaticFns} {wrapId : ElemKind → Src.ArrOp → Option FunId} {ll : ListLayout}
    (hok : ArrWrapperOk P t wrapId ll) {pw : X86.Width}
    {H : Heap nc} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (h : UnifiedAllocatorReady H addresses mem external context base bump limit slots lists)
    (hHok : HeapOk H)
    {lS refsS capS : Nat} {bodyS : Body} {slotS : Slot} {ys : List Word}
    (_hcS : H.cell? lS = some (.live refsS .dyn bodyS))
    (hsmS : slotS ∈ slots) (hskS : slotS.kind = .live lS)
    (hacS : ArrCell mem slotS.address refsS slotS.cls capS (.packed pw) ys)
    (hrelS : ListRel (arrElemRel addresses (.packed pw)) bodyS.fields ys)
    {lD refsD capD : Nat} {bodyD : Body} {slotD : Slot} {zs : List Word}
    (hcD : H.cell? lD = some (.live refsD .dyn bodyD))
    (hsmD : slotD ∈ slots) (hskD : slotD.kind = .live lD) (haD : addresses lD = some slotD.address)
    (hacD : ArrCell mem slotD.address refsD slotD.cls capD (.packed pw) zs)
    (hrelD : ListRel (arrElemRel addresses (.packed pw)) bodyD.fields zs)
    (h0D : 0 < bodyD.fields.length)
    (hextD : 1 ≤ external lD)
    {sOff dOff len : Nat} (ho1 : sOff < 2 ^ 64) (ho3 : dOff < 2 ^ 64) (ho4 : len < 2 ^ 64) :
    let us := Src.ArraySpec.copySliceList bodyS.fields sOff bodyD.fields dOff len
    (∃ (H₃ : Heap nc) (b : Word) (mem' : Memory) (bump' : Word) (slots' : List Slot) (lists' : Nat → List Word) (charges : Nat),
      Own.Plain.incList H us = some H ∧
      dropAll (H.alloc .rc (Own.Plain.arrBody us)).2 [.loc lD] = some H₃ ∧
      Returns1 P (t.packed pw).copySlice (copySliceEnv slotS.address sOff slotD.address dOff len) mem context charges b mem' ∧
      UnifiedAllocatorReady H₃ (placeAddr addresses H.size b) mem'
        (fun k => external k - refsIn k [.loc lD] + refsIn k [.loc H.size])
        context base bump' limit slots' lists' ∧
      ArrKindsPreserved H H₃ addresses (placeAddr addresses H.size b) mem mem' ∧
      LiveArrKind (placeAddr addresses H.size b) mem' H.size (.packed pw) ∧
      HeapOk H₃ ∧
      mem'.readable = mem.readable ∧
      mem'.writable = mem.writable) ∨
    (∀ rest : List Frame, ∃ c : Nat, ∀ clock : Nat,
      Sem.Reaches (semStep P)
        (State.mk mem context (Frame.mk (t.packed pw).copySlice 0 0
          (copySliceEnv slotS.address sOff slotD.address dOff len) [] :: rest))
        (clock + c) (.resource .heap)) := by
  intro us
  rcases h.copySlice_packed_unified_kept hok hHok _hcS hsmS hskS
      hacS hrelS hcD hsmD hskD haD hacD hrelD h0D hextD ho1 ho3 ho4 with
    ⟨H₃, b, mem', bump', slots', lists', charges, -, hrest⟩ | hfail
  · exact Or.inl ⟨H₃, b, mem', bump', slots', lists', charges, hrest⟩
  · exact Or.inr hfail

theorem ListLayout.ok_bounds {ll : ListLayout} (h : ll.ok = true) :
    ll.nilTag ≤ Rt.maxTag ∧ ll.consTag ≤ Rt.maxTag := by
  simpa [ListLayout.ok] using h

/-- Compatibility predicate between the pinned `(nilC, consC)` constructors and `ListLayout`. -/
def ListCtorsMatch (ll : ListLayout) (lc : Option (Fir.CtorInfo × Fir.CtorInfo)) : Prop :=
  ∀ nilC consC, lc = some (nilC, consC) →
    nilC.nobj = 0 ∧ nilC.nscalar = 0 ∧ nilC.tag = ll.nilTag ∧
    consC.key ≠ .arr ∧ consC.nobj = 2 ∧ consC.nscalar = 0 ∧
    consC.tag = ll.consTag ∧ consC.fieldKinds = [.shared, .shared]

/-- Expected raw-ness ABI of arguments to the static-kind array wrapper for `(k, op)`. -/
def arrOpParamWidths (k : ElemKind) (op : Src.ArrOp) : List (Option X86.Width) :=
  match k, op with
  | .boxed, .empty | .packed _, .empty => [none]
  | .boxed, .size | .packed _, .size => [none]
  | .boxed, .replicate => [none, none]
  | .boxed, .get => [none, none]
  | .boxed, .set => [none, none, none]
  | .boxed, .push => [none, none]
  | .boxed, .pop => [none]
  | .boxed, .append => [none, none]
  | .boxed, .extract => [none, none, none]
  | .boxed, .copySlice => [none, none, none, none, none]
  | .boxed, .ofList => [none]
  | .boxed, .toList => [none]
  | .packed pw, .replicate => [some .w64, some pw]
  | .packed _, .get => [none, some .w64]
  | .packed pw, .set => [none, some .w64, some pw]
  | .packed pw, .push => [none, some pw]
  | .packed _, .pop => [none]
  | .packed _, .append => [none, none]
  | .packed _, .extract => [none, some .w64, some .w64]
  | .packed _, .copySlice => [none, some .w64, none, some .w64, some .w64]
  | .packed _, .ofList => [none]
  | .packed _, .toList => [none]
  | _, .toLimbs | _, .ofLimbs => [none]

/-- Argument-list relation matching `vs` against machine words `ws` under expected widths `ows`. -/
inductive ArrArgsRel (addresses : AddressMap) :
    List (Option X86.Width) → List RVal → List Word → Prop where
  | nil : ArrArgsRel addresses [] [] []
  | cons {ow : Option X86.Width} {v : RVal} {w : Word}
      {ows : List (Option X86.Width)} {vs : List RVal} {ws : List Word}
      (h : ArrResRel addresses ow v w)
      (ht : ArrArgsRel addresses ows vs ws) :
      ArrArgsRel addresses (ow :: ows) (v :: vs) (w :: ws)

/-- Static-kind input array invariant for `(k, op)` on arguments `vs` in `(H, addresses, mem)`. -/
def ArrInputsKindOk (H : Heap nc) (lc : Option (Fir.CtorInfo × Fir.CtorInfo))
    (addresses : AddressMap) (mem : Memory) (k : ElemKind) (op : Src.ArrOp)
    (vs : List RVal) : Prop :=
  match op, vs with
  | .get, a :: _ | .set, a :: _ | .push, a :: _ | .pop, a :: _ | .extract, a :: _ | .toList, a :: _ =>
    ∀ l, a = .loc l → LiveArrKind addresses mem l k
  | .append, [a, b] =>
    (∀ l, a = .loc l → LiveArrKind addresses mem l k) ∧
    (∀ l, b = .loc l → LiveArrKind addresses mem l k)
  | .copySlice, [src, _, dst, _, _] =>
    (∀ l, src = .loc l → LiveArrKind addresses mem l k) ∧
    (∀ l, dst = .loc l → LiveArrKind addresses mem l k)
  | .ofList, [vL] =>
    ∀ pw, k = .packed pw → ∀ (fs : List RVal),
      (Own.pmodel H lc).asList (.val vL) = some (fs.map .val) →
      ∀ v ∈ fs, ∃ n, v = .lit (.nat n) ∧ n < 2 ^ pw.bits
  | _, _ => True

/-- The 10 non-list array operations do not inspect `lc`. -/
theorem evalArr_lc_irrel {H : Heap nc} {op : Src.ArrOp} {vs : List RVal}
    {lc : Option (Fir.CtorInfo × Fir.CtorInfo)}
    (hne1 : op ≠ .ofList) (hne2 : op ≠ .toList) :
    Own.Plain.evalArr H op vs lc = Own.Plain.evalArr H op vs none := by
  have hev : op.eval (Own.pmodel H lc) (vs.map .val) = op.eval (Own.pmodel H none) (vs.map .val) := by
    cases op with
    | ofList => exact absurd rfl hne1
    | toList => exact absurd rfl hne2
    | empty => match vs with | [_] => rfl | [] | _ :: _ :: _ => rfl
    | replicate => match vs with | [_, _] => rfl | [] | [_] | _ :: _ :: _ :: _ => rfl
    | size => match vs with | [_] => rfl | [] | _ :: _ :: _ => rfl
    | get => match vs with | [_, _] => rfl | [] | [_] | _ :: _ :: _ :: _ => rfl
    | set => match vs with | [_, _, _] => rfl | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rfl
    | push => match vs with | [_, _] => rfl | [] | [_] | _ :: _ :: _ :: _ => rfl
    | pop => match vs with | [_] => rfl | [] | _ :: _ :: _ => rfl
    | append => match vs with | [_, _] => rfl | [] | [_] | _ :: _ :: _ :: _ => rfl
    | extract => match vs with | [_, _, _] => rfl | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rfl
    | copySlice =>
      match vs with
      | [_, _, _, _, _] => rfl
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl
    | toLimbs => match vs with | [_] => rfl | [] | _ :: _ :: _ => rfl
    | ofLimbs => match vs with | [_] => rfl | [] | _ :: _ :: _ => rfl
  unfold Own.Plain.evalArr
  cases h : op.eval (Own.pmodel H lc) (vs.map .val) with
  | trap | stuck | timeout | resource _ => rw [← hev, h]
  | ok pv =>
    rw [← hev, h]
    cases pv with
    | val _ | arr _ => rfl
    | list ps =>
      have hop := (Own.Plain.eval_list_vals h).1
      exact absurd hop hne2

end IxCC.Rt.Rc.Array
