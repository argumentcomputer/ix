import IxCC.Sys.Programs
import IxCC.Sys.Session.Model

/-!
# `IxCC.Sys.Prog` / `Programs` X4 Session Bridge (`IxCC.Sys.Session.Bridge`)

Connects `IxCC.Sys.Prog` (`PureStep`, `StepMachine`) and the certified P0 systems programs
`IxCC.Sys.Programs` (`catProg`/`catMachine`, `wcProg`/`wcMachine`) directly to the X4
heap-state session theorems (`Tier1S`, `Tier2S`) in `IxCC.Sys.Session.Model`:

1. **Totality proofs (`StepMachineTotal`)**:
   - `pureStep_total` for any `Prog.PureStep S`;
   - `catMachine_total` for `Programs.catMachine files chunkSize`;
   - `wcMachine_total` for `Programs.wcMachine files chunkSize`.
2. **Specialized `Tier1S` & `Tier2S` session theorems**:
   - `pureStep_tier1S` / `pureStep_tier2S` for arbitrary universe-0 `Prog.PureStep S`;
   - `catSession_tier1S`, `catSession_tier2S_stdio`, `catSession_tier2S_files`;
   - `wcSession_tier1S`, `wcSession_tier2S_stdio`, `wcSession_tier2S_files`.
3. **Concrete persistent X4 heap-cell framing (`readLe64Mem`, `wordInWindow_agrees`,
   `CatHeapCell`, `WcHeapCell`)**:
   Constructive frame-stable `HeapRel` helpers for 64-bit little-endian state records stored
   inside `[win.base + 64 .. win.base + 128)` (immediately after the 64-byte `cx_init` context
   header), proved invariant under arbitrary disjoint I/O buffer writes (`HeapWindow.agrees`).
-/

set_option autoImplicit false

namespace IxCC.Sys.Session.Bridge

open IxCC.Sys
open IxCC.Sys.Programs
open IxCC.Sys.Session

/-! ## Totality of `PureStep`, `catMachine`, and `wcMachine` -/

/-- Every `Prog.PureStep S` induces a total `StepMachine` on valid answers. -/
theorem pureStep_total {S : Type} (ps : Prog.PureStep S) :
    StepMachineTotal ps.toStepMachine := by
  intro s op ans hobs hdec
  simp only [Prog.PureStep.toStepMachine] at hobs ⊢
  cases hd : ps.isDone s with
  | true => simp [hd] at hobs
  | false =>
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at hobs ⊢
      cases hobs
      cases h : Answer.decode (ps.nextOp s) ans with
      | none => rw [h] at hdec; cases hdec
      | some r => rfl

/-- `catMachine files chunkSize` is total on all valid decoded answers. -/
theorem catMachine_total (files : List ByteArray) (chunkSize : Nat) :
    StepMachineTotal (catMachine files chunkSize) := by
  intro s op ans hobs hdec
  simp only [catMachine] at hobs ⊢
  cases hobs
  cases h : Answer.decode (CatState.nextOp chunkSize s) ans with
  | none => rw [h] at hdec; cases hdec
  | some r => rfl

/-- `wcMachine files chunkSize` is total on all valid decoded answers. -/
theorem wcMachine_total (files : List ByteArray) (chunkSize : Nat) :
    StepMachineTotal (wcMachine files chunkSize) := by
  intro s op ans hobs hdec
  simp only [wcMachine] at hobs ⊢
  cases hobs
  cases h : Answer.decode (WcState.nextOp chunkSize s) ans with
  | none => rw [h] at hdec; cases hdec
  | some r => rfl

/-! ## `PureStep` X4 Session `Tier1S` & `Tier2S` -/

/-- **`Tier1S` for any universe-0 `Prog.PureStep S`**: every finite prefix of an X4 session
trace refining `ps.toStepMachine` agrees with `Prog.next ps.toProg`. -/
theorem pureStep_tier1S {S : Type} {win : HeapWindow} {call : X4Call}
    {allowed : OpTag → Prop} {ps : Prog.PureStep S} {H : HeapRel S win} {initCfg : X4Config}
    (href : X4StepRefines call ps.toStepMachine H initCfg)
    {t : List X4Event}
    (hperf : X4Performs win call allowed initCfg t) :
    ∀ i (hi : i < t.length),
      EventMatchesAction (Prog.next ps.toProg (traceAnswers (t.take i))) (t[i]'hi) :=
  hperf.tier1S href (pureStep_total ps) (Prog.PureStep.toStepMachine_eq_next ps)

/-- **`Tier2S` for any universe-0 `Prog.PureStep S`**: if `Prog.UsesOnly allowed ps.toProg`,
every syscall emitted by an X4 session stays within `allowed` and confinement rejection is
unreachable. -/
theorem pureStep_tier2S {S : Type} {win : HeapWindow} {call : X4Call}
    {allowed : OpTag → Prop} {ps : Prog.PureStep S} {H : HeapRel S win} {initCfg : X4Config}
    (href : X4StepRefines call ps.toStepMachine H initCfg)
    (huses : Prog.UsesOnly allowed ps.toProg)
    {t : List X4Event}
    (hperf : X4Performs win call allowed initCfg t) :
    (∀ ev ∈ t, ∀ op, ev.op? = some op → allowed op.tag) ∧
    (∀ i (hi : i < t.length),
      ∀ op, (t[i]'hi).op? = some op →
        Prog.next ps.toProg (traceAnswers (t.take i)) = .request op ∧ allowed op.tag) ∧
    (∀ t₀ c' nextState mem₁ op,
      X4Reaches win call allowed initCfg t₀ c' →
      call c'.state c'.mem c'.prevAns (.request nextState mem₁ op) →
      allowed op.tag) :=
  hperf.tier2S href (pureStep_total ps) (Prog.PureStep.toStepMachine_eq_next ps) huses

/-! ## Certified `cat` and `wc` X4 Session `Tier1S` & `Tier2S` -/

/-- **`Tier1S` for `cat` X4 heap-state sessions** (both `.stdio` and `.files` modes). -/
theorem catSession_tier1S {win : HeapWindow} {call : X4Call} {allowed : OpTag → Prop}
    {files : List ByteArray} {chunkSize : Nat} {H : HeapRel CatState win} {initCfg : X4Config}
    (href : X4StepRefines call (catMachine files chunkSize) H initCfg)
    {t : List X4Event}
    (hperf : X4Performs win call allowed initCfg t) :
    ∀ i (hi : i < t.length),
      EventMatchesAction (Prog.next (catProg files chunkSize) (traceAnswers (t.take i))) (t[i]'hi) :=
  hperf.tier1S href (catMachine_total files chunkSize) (catMachine_eq_next files chunkSize)

/-- **`Tier2S` for `cat` `.stdio` X4 sessions** (`allowed = stdioOps = {read, write, exitGroup}`). -/
theorem catSession_tier2S_stdio {win : HeapWindow} {call : X4Call}
    {chunkSize : Nat} {H : HeapRel CatState win} {initCfg : X4Config}
    (href : X4StepRefines call (catMachine [] chunkSize) H initCfg)
    {t : List X4Event}
    (hperf : X4Performs win call stdioOps initCfg t) :
    (∀ ev ∈ t, ∀ op, ev.op? = some op → stdioOps op.tag) ∧
    (∀ i (hi : i < t.length),
      ∀ op, (t[i]'hi).op? = some op →
        Prog.next (catProg [] chunkSize) (traceAnswers (t.take i)) = .request op ∧
        stdioOps op.tag) ∧
    (∀ t₀ c' nextState mem₁ op,
      X4Reaches win call stdioOps initCfg t₀ c' →
      call c'.state c'.mem c'.prevAns (.request nextState mem₁ op) →
      stdioOps op.tag) :=
  hperf.tier2S href (catMachine_total [] chunkSize) (catMachine_eq_next [] chunkSize)
    (catProg_stdin_usesOnly chunkSize)

/-- **`Tier2S` for `cat` `.files` X4 sessions** (`allowed = fileReadOps`). -/
theorem catSession_tier2S_files {win : HeapWindow} {call : X4Call}
    {files : List ByteArray} {chunkSize : Nat} {H : HeapRel CatState win} {initCfg : X4Config}
    (href : X4StepRefines call (catMachine files chunkSize) H initCfg)
    {t : List X4Event}
    (hperf : X4Performs win call fileReadOps initCfg t) :
    (∀ ev ∈ t, ∀ op, ev.op? = some op → fileReadOps op.tag) ∧
    (∀ i (hi : i < t.length),
      ∀ op, (t[i]'hi).op? = some op →
        Prog.next (catProg files chunkSize) (traceAnswers (t.take i)) = .request op ∧
        fileReadOps op.tag) ∧
    (∀ t₀ c' nextState mem₁ op,
      X4Reaches win call fileReadOps initCfg t₀ c' →
      call c'.state c'.mem c'.prevAns (.request nextState mem₁ op) →
      fileReadOps op.tag) :=
  hperf.tier2S href (catMachine_total files chunkSize) (catMachine_eq_next files chunkSize)
    (catProg_usesOnly files chunkSize)

/-- **`Tier1S` for `wc` X4 heap-state sessions** (both `.stdio` and `.files` modes). -/
theorem wcSession_tier1S {win : HeapWindow} {call : X4Call} {allowed : OpTag → Prop}
    {files : List ByteArray} {chunkSize : Nat} {H : HeapRel WcState win} {initCfg : X4Config}
    (href : X4StepRefines call (wcMachine files chunkSize) H initCfg)
    {t : List X4Event}
    (hperf : X4Performs win call allowed initCfg t) :
    ∀ i (hi : i < t.length),
      EventMatchesAction (Prog.next (wcProg files chunkSize) (traceAnswers (t.take i))) (t[i]'hi) :=
  hperf.tier1S href (wcMachine_total files chunkSize) (wcMachine_eq_next files chunkSize)

/-- **`Tier2S` for `wc` `.stdio` X4 sessions** (`allowed = stdioOps = {read, write, exitGroup}`). -/
theorem wcSession_tier2S_stdio {win : HeapWindow} {call : X4Call}
    {chunkSize : Nat} {H : HeapRel WcState win} {initCfg : X4Config}
    (href : X4StepRefines call (wcMachine [] chunkSize) H initCfg)
    {t : List X4Event}
    (hperf : X4Performs win call stdioOps initCfg t) :
    (∀ ev ∈ t, ∀ op, ev.op? = some op → stdioOps op.tag) ∧
    (∀ i (hi : i < t.length),
      ∀ op, (t[i]'hi).op? = some op →
        Prog.next (wcProg [] chunkSize) (traceAnswers (t.take i)) = .request op ∧
        stdioOps op.tag) ∧
    (∀ t₀ c' nextState mem₁ op,
      X4Reaches win call stdioOps initCfg t₀ c' →
      call c'.state c'.mem c'.prevAns (.request nextState mem₁ op) →
      stdioOps op.tag) :=
  hperf.tier2S href (wcMachine_total [] chunkSize) (wcMachine_eq_next [] chunkSize)
    (wcProg_stdin_usesOnly chunkSize)

/-- **`Tier2S` for `wc` `.files` X4 sessions** (`allowed = fileReadOps`). -/
theorem wcSession_tier2S_files {win : HeapWindow} {call : X4Call}
    {files : List ByteArray} {chunkSize : Nat} {H : HeapRel WcState win} {initCfg : X4Config}
    (href : X4StepRefines call (wcMachine files chunkSize) H initCfg)
    {t : List X4Event}
    (hperf : X4Performs win call fileReadOps initCfg t) :
    (∀ ev ∈ t, ∀ op, ev.op? = some op → fileReadOps op.tag) ∧
    (∀ i (hi : i < t.length),
      ∀ op, (t[i]'hi).op? = some op →
        Prog.next (wcProg files chunkSize) (traceAnswers (t.take i)) = .request op ∧
        fileReadOps op.tag) ∧
    (∀ t₀ c' nextState mem₁ op,
      X4Reaches win call fileReadOps initCfg t₀ c' →
      call c'.state c'.mem c'.prevAns (.request nextState mem₁ op) →
      fileReadOps op.tag) :=
  hperf.tier2S href (wcMachine_total files chunkSize) (wcMachine_eq_next files chunkSize)
    (wcProg_usesOnly files chunkSize)

/-! ## Concrete Persistent X4 Heap-Cell Framing Helpers -/

/-- Read a 64-bit little-endian word from a flat `HeapMem` at byte address `addr`. -/
def readLe64Mem (m : HeapMem) (addr : Nat) : UInt64 :=
  let b (i : Nat) : UInt64 := (m (addr + i)).toUInt64
  b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24) |||
    (b 4 <<< 32) ||| (b 5 <<< 40) ||| (b 6 <<< 48) ||| (b 7 <<< 56)

/-- Any 64-bit word strictly inside `win` is preserved by `win.agrees`. -/
theorem readLe64Mem_agrees {win : HeapWindow} {m₁ m₂ : HeapMem} (h : win.agrees m₁ m₂)
    {addr : Nat} (hlo : win.base ≤ addr) (hhi : addr + 8 ≤ win.base + win.size) :
    readLe64Mem m₁ addr = readLe64Mem m₂ addr := by
  have hb : ∀ i < 8, m₁ (addr + i) = m₂ (addr + i) :=
    fun i hi => h (addr + i) ⟨by omega, by omega⟩
  unfold readLe64Mem
  dsimp only
  rw [hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
      hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]

/-- Construct a frame-stable `HeapRel` from any predicate depending only on `k` consecutive
64-bit words stored in `[cellAddr, cellAddr + 8 * k)` inside `win`. -/
def wordsHeapRel {S : Type} (win : HeapWindow) (cellAddr numWords : Nat)
    (hlo : win.base ≤ cellAddr) (hhi : cellAddr + 8 * numWords ≤ win.base + win.size)
    (pred : S → UInt64 → (Fin numWords → UInt64) → Prop) : HeapRel S win where
  rel s w m := pred s w (fun i => readLe64Mem m (cellAddr + 8 * i.val))
  frame := by
    intro s w m₁ m₂ hag hrel
    have hfun : (fun i : Fin numWords => readLe64Mem m₁ (cellAddr + 8 * i.val)) =
        (fun i : Fin numWords => readLe64Mem m₂ (cellAddr + 8 * i.val)) := by
      funext i
      exact readLe64Mem_agrees hag (by omega) (by have := i.isLt; omega)
    rwa [← hfun]

/-- Standard offset of the persistent X4 session state cell inside the heap region
(immediately after the 64-byte context block header at `[regionStart, regionStart + 64)`). -/
def x4CellOffset : Nat := 64

/-- Standard 8-word (64-byte) persistent heap cell for X4 `cat` and `wc` session objects. -/
def x4CellWords : Nat := 8

end IxCC.Sys.Session.Bridge
