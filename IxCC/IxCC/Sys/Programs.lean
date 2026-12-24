import IxCC.Sys.Prog

/-!
# Certified P0 systems programs (`cat` and `wc`) and Stage-1 `Type 0` X4 Machines

Both `catProg` and `wcProg` are written once in direct-style `do` notation against
`IxCC.Sys.Prog`, with zero `IO`, zero `partial`, zero `Int`, zero `String` literals,
and zero custom axioms:

- `catProg`: streams `stdin` (when `files = []`) or a list of file paths (via `openat` +
  `read` + `write` + `close`) to `stdout`, handling arbitrary short reads, short writes,
  and `EINTR` retries, and terminating with `exitGroup`.
- `wcProg`: streams `stdin` or a list of file paths, counting lines, POSIX ASCII words,
  and bytes identically across arbitrary chunk boundaries (`WcCounts.updateList_append`),
  writing `"<lines> <words> <bytes>\n"` to `stdout`, and terminating with `exitGroup`.

In addition, this module provides the **universe-0 (`Type 0`) Stage-1 X4 heap-state
machines** `catMachine : StepMachine CatState` and `wcMachine : StepMachine WcState`
(zero `Type 1`, zero `Int`, zero `String` literals, zero closures in state), together with
kernel-checked bisimulation proofs **`catMachine_eq_next`** and **`wcMachine_eq_next`**
establishing bit-identical observable `Action` traces with `Prog.next` for EVERY answer list.
-/

set_option autoImplicit false

namespace IxCC.Sys.Programs

open IxCC.Sys

/-! ## Operation envelopes -/

/-- Minimal operation set for streaming stdio filters (no filesystem access). -/
def stdioOps (t : OpTag) : Prop :=
  t = .read ∨ t = .write ∨ t = .exitGroup

/-- Operation set for file-reading CLI tools (`cat` / `wc` with path arguments). -/
def fileReadOps (t : OpTag) : Prop :=
  t = .read ∨ t = .write ∨ t = .openat ∨ t = .close ∨ t = .exitGroup

theorem stdioOps_sub_fileReadOps {t : OpTag} (h : stdioOps t) : fileReadOps t := by
  rcases h with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inr (.inr rfl)))

/-! ## Pure byte-array constants and decimal rendering (zero `String` literals) -/

/-- ASCII bytes of `"cat: I/O error\n"`. -/
def catErrBytes : ByteArray :=
  ⟨#[0x63, 0x61, 0x74, 0x3a, 0x20, 0x49, 0x2f, 0x4f, 0x20, 0x65, 0x72, 0x72, 0x6f, 0x72, 0x0a]⟩

/-- ASCII bytes of `"wc: I/O error\n"`. -/
def wcErrBytes : ByteArray :=
  ⟨#[0x77, 0x63, 0x3a, 0x20, 0x49, 0x2f, 0x4f, 0x20, 0x65, 0x72, 0x72, 0x6f, 0x72, 0x0a]⟩

theorem catErrBytes_size_pos : 0 < catErrBytes.size := by decide
theorem wcErrBytes_size_pos : 0 < wcErrBytes.size := by decide

/-- Structural `Nat` → ASCII decimal bytes helper (`fuel = n + 1` always suffices). -/
def natDecimalAux : Nat → Nat → List UInt8 → List UInt8
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
      let d := UInt8.ofNat (48 + n % 10)
      if n < 10 then d :: acc
      else natDecimalAux fuel (n / 10) (d :: acc)

/-- Pure `Nat` → ASCII decimal byte list (universe-0, zero `String` literals). -/
def natDecimalBytes (n : Nat) : List UInt8 :=
  natDecimalAux (n + 1) n []

/-! ## Streaming `writeAll` and `copyFd` -/

/-- Write all bytes of `buf` starting at byte offset `off` to `fd`, looping on short
writes and `EINTR`. A zero-byte write returns `Errno.eio` so the loop never stalls. -/
def writeAllFrom (fd : Fd) (buf : ByteArray) (off : Nat) : Prog (Except Errno Unit) :=
  Prog.loopWith off
    (fun cur => if buf.size ≤ cur then some (.ok ()) else none)
    (fun cur => .write fd (buf.extract cur buf.size))
    (fun cur res =>
      match res with
      | .ok 0 => pure (.inr (.error Errno.eio))
      | .ok n => pure (.inl (cur + n))
      | .error e =>
          if e == Errno.eintr then pure (.inl cur)
          else pure (.inr (.error e)))

/-- Write all bytes of `buf` to `fd`, looping on short writes and `EINTR`. -/
def writeAll (fd : Fd) (buf : ByteArray) : Prog (Except Errno Unit) :=
  writeAllFrom fd buf 0

theorem writeAllFrom_usesOnly {allowed : OpTag → Prop} (hw : allowed .write)
    (fd : Fd) (buf : ByteArray) (off : Nat) :
    Prog.UsesOnly allowed (writeAllFrom fd buf off) := by
  apply Prog.UsesOnly.loopWith
  intro cur _
  refine ⟨hw, fun res => ?_⟩
  cases res with
  | ok n =>
      cases n <;> exact Prog.UsesOnly.ret allowed _
  | error e =>
      dsimp only
      split <;> exact Prog.UsesOnly.ret allowed _

theorem writeAll_usesOnly {allowed : OpTag → Prop} (hw : allowed .write)
    (fd : Fd) (buf : ByteArray) :
    Prog.UsesOnly allowed (writeAll fd buf) :=
  writeAllFrom_usesOnly hw fd buf 0

/-- Copy all bytes from `inFd` to `outFd` in chunks up to `chunkSize`, retrying `EINTR`
and stopping cleanly at EOF (`read` returning 0 bytes). -/
def copyFd (inFd outFd : Fd) (chunkSize : Nat := 4096) : Prog (Except Errno Unit) :=
  Prog.repeatOp ()
    (fun _ => .read inFd chunkSize)
    (fun _ res =>
      match res with
      | .ok bs =>
          if bs.isEmpty then
            pure (.inr (.ok ()))
          else
            Prog.bind (writeAll outFd bs) fun
              | .ok () => pure (.inl ())
              | .error e => pure (.inr (.error e))
      | .error e =>
          if e == Errno.eintr then pure (.inl ())
          else pure (.inr (.error e)))

theorem copyFd_usesOnly {allowed : OpTag → Prop} (hr : allowed .read) (hw : allowed .write)
    (inFd outFd : Fd) (chunkSize : Nat := 4096) :
    Prog.UsesOnly allowed (copyFd inFd outFd chunkSize) := by
  apply Prog.UsesOnly.repeatOp
  intro _
  refine ⟨hr, fun res => ?_⟩
  cases res with
  | ok bs =>
      dsimp only
      split
      · exact Prog.UsesOnly.ret allowed _
      · exact Prog.UsesOnly.bind (writeAll_usesOnly hw outFd bs) fun r => by
          cases r <;> exact Prog.UsesOnly.ret allowed _
  | error e =>
      dsimp only
      split <;> exact Prog.UsesOnly.ret allowed _

/-! ## `cat` -/

/-- Copy each path in `files` to `stdout`, closing each descriptor before continuing. -/
def catFiles (chunkSize : Nat) : List ByteArray → Prog (Except Errno Unit)
  | [] => pure (.ok ())
  | path :: rest => do
      match ← Prog.openat OpenFlags.atFdcwd path OpenFlags.rdonly 0 with
      | .error e => pure (.error e)
      | .ok fd =>
          let r ← copyFd fd Fd.stdout chunkSize
          let _ ← Prog.close fd
          match r with
          | .error e => pure (.error e)
          | .ok () => catFiles chunkSize rest

theorem catFiles_usesOnly {allowed : OpTag → Prop}
    (hr : allowed .read) (hw : allowed .write) (ho : allowed .openat) (hc : allowed .close)
    (chunkSize : Nat) : ∀ files, Prog.UsesOnly allowed (catFiles chunkSize files)
  | [] => Prog.UsesOnly.ret allowed _
  | path :: rest => by
      unfold catFiles
      refine Prog.UsesOnly.bind (Prog.UsesOnly.callOp ho) fun r => ?_
      cases r with
      | error e => exact Prog.UsesOnly.ret allowed _
      | ok fd =>
          refine Prog.UsesOnly.bind (copyFd_usesOnly hr hw fd Fd.stdout chunkSize) fun cr => ?_
          refine Prog.UsesOnly.bind (Prog.UsesOnly.callOp hc) fun _ => ?_
          cases cr with
          | error e => exact Prog.UsesOnly.ret allowed _
          | ok _ => exact catFiles_usesOnly hr hw ho hc chunkSize rest

/-- Certified `cat` program over `IxCC.Sys.Prog`.
With `files = []`, streams `stdin` to `stdout` using only `{read, write, exitGroup}`.
With non-empty `files`, opens and streams each file in order using `{read, write, openat, close, exitGroup}`. -/
def catProg (files : List ByteArray) (chunkSize : Nat := 4096) : Prog Unit := do
  let res ←
    match files with
    | [] => copyFd Fd.stdin Fd.stdout chunkSize
    | _ => catFiles chunkSize files
  match res with
  | .ok () => Prog.exitGroup 0
  | .error _ =>
      let _ ← writeAll Fd.stderr catErrBytes
      Prog.exitGroup 1

theorem catProg_stdin_usesOnly (chunkSize : Nat := 4096) :
    Prog.UsesOnly stdioOps (catProg [] chunkSize) := by
  unfold catProg
  refine Prog.UsesOnly.bind
    (copyFd_usesOnly (.inl rfl) (.inr (.inl rfl)) Fd.stdin Fd.stdout chunkSize) fun res => ?_
  cases res with
  | ok _ => exact Prog.UsesOnly.exitGroup 0 (.inr (.inr rfl))
  | error _ =>
      refine Prog.UsesOnly.bind (writeAll_usesOnly (.inr (.inl rfl)) Fd.stderr _) fun _ => ?_
      exact Prog.UsesOnly.exitGroup 1 (.inr (.inr rfl))

theorem catProg_usesOnly (files : List ByteArray) (chunkSize : Nat := 4096) :
    Prog.UsesOnly fileReadOps (catProg files chunkSize) := by
  cases files with
  | nil =>
      exact Prog.UsesOnly.mono (fun _ => stdioOps_sub_fileReadOps) (catProg_stdin_usesOnly chunkSize)
  | cons p ps =>
      unfold catProg
      refine Prog.UsesOnly.bind
        (catFiles_usesOnly (.inl rfl) (.inr (.inl rfl))
          (.inr (.inr (.inl rfl))) (.inr (.inr (.inr (.inl rfl)))) chunkSize (p :: ps)) fun res => ?_
      cases res with
      | ok _ => exact Prog.UsesOnly.exitGroup 0 (.inr (.inr (.inr (.inr rfl))))
      | error _ =>
          refine Prog.UsesOnly.bind (writeAll_usesOnly (.inr (.inl rfl)) Fd.stderr _) fun _ => ?_
          exact Prog.UsesOnly.exitGroup 1 (.inr (.inr (.inr (.inr rfl))))

/-! ## `wc` -/

/-- POSIX ASCII whitespace predicate (`' '`, `\t`, `\n`, `\r`, `\v`, `\f`). -/
def isAsciiSpace (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0a || b == 0x0d || b == 0x0b || b == 0x0c

/-- Streaming word-count accumulator. -/
structure WcCounts where
  lines : Nat := 0
  words : Nat := 0
  bytes : Nat := 0
  inWord : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Advance `WcCounts` by a single byte. -/
def WcCounts.stepByte (c : WcCounts) (b : UInt8) : WcCounts :=
  let lines := if b == 0x0a then c.lines + 1 else c.lines
  let bytes := c.bytes + 1
  if isAsciiSpace b then
    { lines, words := c.words, bytes, inWord := false }
  else
    { lines, words := if c.inWord then c.words else c.words + 1, bytes, inWord := true }

/-- Advance `WcCounts` across a list of bytes. -/
def WcCounts.updateList (c : WcCounts) (bs : List UInt8) : WcCounts :=
  bs.foldl WcCounts.stepByte c

/-- Advance `WcCounts` across a `ByteArray` chunk. -/
def WcCounts.update (c : WcCounts) (bs : ByteArray) : WcCounts :=
  c.updateList bs.data.toList

/-- Chunk-boundary invariance: updating over `bs₁` then `bs₂` produces the exact same
`WcCounts` as updating over `bs₁ ++ bs₂`. -/
theorem WcCounts.updateList_append (c : WcCounts) (bs₁ bs₂ : List UInt8) :
    (c.updateList bs₁).updateList bs₂ = c.updateList (bs₁ ++ bs₂) := by
  simp [WcCounts.updateList, List.foldl_append]

/-- Render `"<lines> <words> <bytes>\n"` as ASCII bytes (universe-0, zero `String` literals). -/
def WcCounts.render (c : WcCounts) : ByteArray :=
  ⟨(natDecimalBytes c.lines ++ [0x20] ++ natDecimalBytes c.words ++ [0x20] ++
    natDecimalBytes c.bytes ++ [0x0a]).toArray⟩

theorem WcCounts.render_size_pos (c : WcCounts) : 0 < c.render.size := by
  simp [WcCounts.render, ByteArray.size]
  omega

/-- Stream `inFd` to EOF, updating `WcCounts`. -/
def wcFd (inFd : Fd) (init : WcCounts := {}) (chunkSize : Nat := 4096) :
    Prog (Except Errno WcCounts) :=
  Prog.repeatOp init
    (fun _ => .read inFd chunkSize)
    (fun acc res =>
      match res with
      | .ok bs =>
          if bs.isEmpty then pure (.inr (.ok acc))
          else pure (.inl (acc.update bs))
      | .error e =>
          if e == Errno.eintr then pure (.inl acc)
          else pure (.inr (.error e)))

theorem wcFd_usesOnly {allowed : OpTag → Prop} (hr : allowed .read)
    (inFd : Fd) (init : WcCounts := {}) (chunkSize : Nat := 4096) :
    Prog.UsesOnly allowed (wcFd inFd init chunkSize) := by
  apply Prog.UsesOnly.repeatOp
  intro _
  refine ⟨hr, fun res => ?_⟩
  cases res with
  | ok bs => dsimp only; split <;> exact Prog.UsesOnly.ret allowed _
  | error e => dsimp only; split <;> exact Prog.UsesOnly.ret allowed _

/-- Count lines, words, and bytes across a list of files. -/
def wcFiles (chunkSize : Nat) (acc : WcCounts) : List ByteArray → Prog (Except Errno WcCounts)
  | [] => pure (.ok acc)
  | path :: rest => do
      match ← Prog.openat OpenFlags.atFdcwd path OpenFlags.rdonly 0 with
      | .error e => pure (.error e)
      | .ok fd =>
          let r ← wcFd fd acc chunkSize
          let _ ← Prog.close fd
          match r with
          | .error e => pure (.error e)
          | .ok acc' => wcFiles chunkSize acc' rest

theorem wcFiles_usesOnly {allowed : OpTag → Prop}
    (hr : allowed .read) (ho : allowed .openat) (hc : allowed .close)
    (chunkSize : Nat) : ∀ (acc : WcCounts) (files : List ByteArray),
      Prog.UsesOnly allowed (wcFiles chunkSize acc files)
  | _, [] => Prog.UsesOnly.ret allowed _
  | acc, path :: rest => by
      unfold wcFiles
      refine Prog.UsesOnly.bind (Prog.UsesOnly.callOp ho) fun r => ?_
      cases r with
      | error e => exact Prog.UsesOnly.ret allowed _
      | ok fd =>
          refine Prog.UsesOnly.bind (wcFd_usesOnly hr fd acc chunkSize) fun wr => ?_
          refine Prog.UsesOnly.bind (Prog.UsesOnly.callOp hc) fun _ => ?_
          cases wr with
          | error e => exact Prog.UsesOnly.ret allowed _
          | ok acc' => exact wcFiles_usesOnly hr ho hc chunkSize acc' rest

/-- Certified `wc` program over `IxCC.Sys.Prog`.
Counts lines, words, and bytes from `stdin` (when `files = []`) or across `files`, writes
`"<lines> <words> <bytes>\n"` to `stdout`, and exits with status 0 (or 1 on error). -/
def wcProg (files : List ByteArray) (chunkSize : Nat := 4096) : Prog Unit := do
  let res ←
    match files with
    | [] => wcFd Fd.stdin {} chunkSize
    | _ => wcFiles chunkSize {} files
  match res with
  | .ok counts =>
      match ← writeAll Fd.stdout counts.render with
      | .ok () => Prog.exitGroup 0
      | .error _ => Prog.exitGroup 1
  | .error _ =>
      let _ ← writeAll Fd.stderr wcErrBytes
      Prog.exitGroup 1

theorem wcProg_stdin_usesOnly (chunkSize : Nat := 4096) :
    Prog.UsesOnly stdioOps (wcProg [] chunkSize) := by
  unfold wcProg
  refine Prog.UsesOnly.bind (wcFd_usesOnly (.inl rfl) Fd.stdin {} chunkSize) fun res => ?_
  cases res with
  | ok counts =>
      refine Prog.UsesOnly.bind (writeAll_usesOnly (.inr (.inl rfl)) Fd.stdout counts.render) fun wr => ?_
      cases wr with
      | ok _ => exact Prog.UsesOnly.exitGroup 0 (.inr (.inr rfl))
      | error _ => exact Prog.UsesOnly.exitGroup 1 (.inr (.inr rfl))
  | error _ =>
      refine Prog.UsesOnly.bind (writeAll_usesOnly (.inr (.inl rfl)) Fd.stderr _) fun _ => ?_
      exact Prog.UsesOnly.exitGroup 1 (.inr (.inr rfl))

theorem wcProg_usesOnly (files : List ByteArray) (chunkSize : Nat := 4096) :
    Prog.UsesOnly fileReadOps (wcProg files chunkSize) := by
  cases files with
  | nil =>
      exact Prog.UsesOnly.mono (fun _ => stdioOps_sub_fileReadOps) (wcProg_stdin_usesOnly chunkSize)
  | cons p ps =>
      unfold wcProg
      refine Prog.UsesOnly.bind
        (wcFiles_usesOnly (.inl rfl) (.inr (.inr (.inl rfl)))
          (.inr (.inr (.inr (.inl rfl)))) chunkSize {} (p :: ps)) fun res => ?_
      cases res with
      | ok counts =>
          refine Prog.UsesOnly.bind (writeAll_usesOnly (.inr (.inl rfl)) Fd.stdout counts.render) fun wr => ?_
          cases wr with
          | ok _ => exact Prog.UsesOnly.exitGroup 0 (.inr (.inr (.inr (.inr rfl))))
          | error _ => exact Prog.UsesOnly.exitGroup 1 (.inr (.inr (.inr (.inr rfl))))
      | error _ =>
          refine Prog.UsesOnly.bind (writeAll_usesOnly (.inr (.inl rfl)) Fd.stderr _) fun _ => ?_
          exact Prog.UsesOnly.exitGroup 1 (.inr (.inr (.inr (.inr rfl))))

/-! ## Universe-0 (`Type 0`) Stage-1 X4 Heap-State Machines (`catMachine` & `wcMachine`) -/

/-- Continuation after a `writeAll` drain inside Stage-1 `CatState` (universe-0). -/
inductive CatAfterWrite : Type where
  | toReadStdin
  | toReadFile (fd : Fd) (rest : List ByteArray)
  | toExitErr
  deriving Inhabited

/-- Universe-0 (`Type 0`) algebraic heap state for Stage-1 X4 `cat`.
Contains zero `Type 1` quantifiers, zero `Int`, zero `String` literals, and zero closures. -/
inductive CatState : Type where
  | readStdin
  | openFile (path : ByteArray) (rest : List ByteArray)
  | readFile (fd : Fd) (rest : List ByteArray)
  | closeFile (fd : Fd) (failed : Bool) (rest : List ByteArray)
  | writing (fd : Fd) (buf : ByteArray) (off : Nat) (next : CatAfterWrite)
  | exiting (status : UInt8)
  deriving Inhabited

/-- Next operation requested by `CatState`. -/
def CatState.nextOp (chunkSize : Nat) : CatState → Op
  | .readStdin => .read Fd.stdin chunkSize
  | .openFile path _ => .openat OpenFlags.atFdcwd path OpenFlags.rdonly 0
  | .readFile fd _ => .read fd chunkSize
  | .closeFile fd _ _ => .close fd
  | .writing fd buf off _ => .write fd (buf.extract off buf.size)
  | .exiting status => .exitGroup status

/-- Advance `CatState` on a decoded typed result. -/
def CatState.advance (chunkSize : Nat) : (s : CatState) → Res (CatState.nextOp chunkSize s) → CatState
  | .readStdin, .ok bs =>
      if bs.isEmpty then .exiting 0
      else .writing Fd.stdout bs 0 .toReadStdin
  | .readStdin, .error e =>
      if e == Errno.eintr then .readStdin
      else .writing Fd.stderr catErrBytes 0 .toExitErr
  | .openFile _ rest, .ok fd => .readFile fd rest
  | .openFile _ _, .error _ => .writing Fd.stderr catErrBytes 0 .toExitErr
  | .readFile fd rest, .ok bs =>
      if bs.isEmpty then .closeFile fd false rest
      else .writing Fd.stdout bs 0 (.toReadFile fd rest)
  | .readFile fd rest, .error e =>
      if e == Errno.eintr then .readFile fd rest
      else .closeFile fd true rest
  | .closeFile _ failed rest, _ =>
      if failed then .writing Fd.stderr catErrBytes 0 .toExitErr
      else
        match rest with
        | [] => .exiting 0
        | p :: ps => .openFile p ps
  | .writing _ _ _ next, .ok 0 =>
      match next with
      | .toReadStdin => .writing Fd.stderr catErrBytes 0 .toExitErr
      | .toReadFile f rest => .closeFile f true rest
      | .toExitErr => .exiting 1
  | .writing fd buf off next, .ok (n + 1) =>
      let off' := off + (n + 1)
      if buf.size ≤ off' then
        match next with
        | .toReadStdin => .readStdin
        | .toReadFile f rest => .readFile f rest
        | .toExitErr => .exiting 1
      else
        .writing fd buf off' next
  | .writing fd buf off next, .error e =>
      if e == Errno.eintr then .writing fd buf off next
      else
        match next with
        | .toReadStdin => .writing Fd.stderr catErrBytes 0 .toExitErr
        | .toReadFile f rest => .closeFile f true rest
        | .toExitErr => .exiting 1
  | .exiting _, r => Empty.elim r

/-- Universe-0 (`Type 0`) Stage-1 X4 `StepMachine` for `cat`. -/
def catMachine (files : List ByteArray) (chunkSize : Nat := 4096) : Prog.StepMachine CatState where
  init := match files with | [] => .readStdin | p :: ps => .openFile p ps
  observe s := .request (CatState.nextOp chunkSize s)
  step s ans := (Answer.decode (CatState.nextOp chunkSize s) ans).map (CatState.advance chunkSize s)

private def catExitKont : Except Errno Unit → Prog Unit
  | .ok () => Prog.exitGroup 0
  | .error _ => Prog.bind (writeAll Fd.stderr catErrBytes) fun _ => Prog.exitGroup 1

private def catAfterFileKont (chunkSize : Nat) (fd : Fd) (rest : List ByteArray)
    (r : Except Errno Unit) : Prog Unit :=
  Prog.bind (Prog.close fd) fun _ =>
    match r with
    | .error e => catExitKont (.error e)
    | .ok () => Prog.bind (catFiles chunkSize rest) catExitKont

private def catAfterWriteKont (chunkSize : Nat) : CatAfterWrite → Except Errno Unit → Prog Unit
  | .toReadStdin, .ok () => Prog.bind (copyFd Fd.stdin Fd.stdout chunkSize) catExitKont
  | .toReadStdin, .error e => catExitKont (.error e)
  | .toReadFile f rest, .ok () =>
      Prog.bind (copyFd f Fd.stdout chunkSize) (catAfterFileKont chunkSize f rest)
  | .toReadFile f rest, .error e => catAfterFileKont chunkSize f rest (.error e)
  | .toExitErr, _ => Prog.exitGroup 1

private def CatState.wf : CatState → Prop
  | .writing _ buf off _ => off < buf.size
  | _ => True

private def CatState.denote (chunkSize : Nat) : CatState → Prog Unit
  | .readStdin => Prog.bind (copyFd Fd.stdin Fd.stdout chunkSize) catExitKont
  | .openFile path rest => Prog.bind (catFiles chunkSize (path :: rest)) catExitKont
  | .readFile fd rest =>
      Prog.bind (copyFd fd Fd.stdout chunkSize) (catAfterFileKont chunkSize fd rest)
  | .closeFile fd failed rest =>
      catAfterFileKont chunkSize fd rest (if failed then .error Errno.eio else .ok ())
  | .writing fd buf off next =>
      Prog.bind (writeAllFrom fd buf off) (catAfterWriteKont chunkSize next)
  | .exiting status => Prog.exitGroup status

private theorem catExitKont_err_eq (e₁ e₂ : Errno) :
    catExitKont (.error e₁) = catExitKont (.error e₂) := rfl

private theorem catAfterFileKont_err_eq (chunkSize : Nat) (fd : Fd) (rest : List ByteArray)
    (e₁ e₂ : Errno) :
    catAfterFileKont chunkSize fd rest (.error e₁) =
      catAfterFileKont chunkSize fd rest (.error e₂) := rfl

private theorem head_writeAllFrom_lt {fd : Fd} {buf : ByteArray} {off : Nat} (hlt : off < buf.size)
    (k : Except Errno Unit → Prog Unit) :
    Prog.head (Prog.bind (writeAllFrom fd buf off) k) =
      .req (.write fd (buf.extract off buf.size)) (fun res =>
        match res with
        | .ok 0 => k (.error Errno.eio)
        | .ok (n + 1) =>
            Prog.bind (writeAllFrom fd buf (off + (n + 1))) k
        | .error e =>
            if e == Errno.eintr then Prog.bind (writeAllFrom fd buf off) k
            else k (.error e)) := by
  have hnot : ¬ (buf.size ≤ off) := Nat.not_le_of_lt hlt
  rw [Prog.head_bind]
  simp only [writeAllFrom, Prog.loopWith, Prog.head, hnot, ↓reduceIte]
  congr
  funext res
  cases res with
  | ok n =>
      cases n <;> rfl
  | error e =>
      cases h : (e == Errno.eintr) <;> simp only [h, ↓reduceIte, Bool.false_eq_true] <;> rfl

private theorem head_copyFd {inFd outFd : Fd} {chunkSize : Nat}
    (k : Except Errno Unit → Prog Unit) :
    Prog.head (Prog.bind (copyFd inFd outFd chunkSize) k) =
      .req (.read inFd chunkSize) (fun res =>
        match res with
        | .ok bs =>
            if bs.isEmpty then k (.ok ())
            else Prog.bind (writeAll outFd bs) fun
              | .ok () => Prog.bind (copyFd inFd outFd chunkSize) k
              | .error e => k (.error e)
        | .error e =>
            if e == Errno.eintr then Prog.bind (copyFd inFd outFd chunkSize) k
            else k (.error e)) := by
  rw [Prog.head_bind]
  simp only [copyFd, Prog.repeatOp, Prog.head]
  congr
  funext res
  cases res with
  | ok bs =>
      cases hemp : bs.isEmpty with
      | true => simp only [hemp, ↓reduceIte]; rfl
      | false =>
          simp only [hemp, Bool.false_eq_true, ↓reduceIte, Prog.bind_assoc]
          congr
          funext r
          cases r <;> rfl
  | error e =>
      cases h : (e == Errno.eintr) <;> simp only [h, ↓reduceIte, Bool.false_eq_true] <;> rfl

private theorem head_eq_of_writeAllFrom_ge {fd : Fd} {buf : ByteArray} {off : Nat}
    (hge : buf.size ≤ off) (k : Except Errno Unit → Prog Unit) :
    Prog.head (Prog.bind (writeAllFrom fd buf off) k) = Prog.head (k (.ok ())) := by
  rw [Prog.head_bind]
  simp [writeAllFrom, Prog.loopWith, Prog.head, hge]

private theorem requestMachine_eq_next {S : Type}
    (init : S) (nextOp : S → Op) (advance : (s : S) → Res (nextOp s) → S)
    (R : S → Prog Unit → Prop)
    (hStep : ∀ s p, R s p →
      ∃ k, Prog.head p = .req (nextOp s) k ∧ ∀ r, R (advance s r) (k r))
    {p : Prog Unit} (hInit : R init p) (answers : List Answer) :
    let m : Prog.StepMachine S :=
      { init, observe := fun s => .request (nextOp s),
        step := fun s ans => (Answer.decode (nextOp s) ans).map (advance s) }
    m.run init answers = Prog.next p answers := by
  intro m
  apply Prog.StepMachine.simulates_next m R
  · intro s p hR hh
    obtain ⟨k, hreq, _⟩ := hStep s p hR
    rw [hreq] at hh
    cases hh
  · intro s p op k hR hh
    obtain ⟨k', hreq, hadv⟩ := hStep s p hR
    rw [hreq] at hh
    cases hh
    refine ⟨rfl, fun ans => ?_⟩
    cases hdec : Answer.decode (nextOp s) ans with
    | none => simp [m, hdec]
    | some r => exact ⟨advance s r, by simp [m, hdec], hadv r⟩
  · exact hInit

private theorem byteArray_size_pos_of_not_isEmpty {bs : ByteArray} (h : bs.isEmpty = false) :
    0 < bs.size := by
  simp only [ByteArray.isEmpty, beq_eq_false_iff_ne] at h
  omega

private def catOpenKont (chunkSize : Nat) (rest : List ByteArray) :
    Except Errno Fd → Prog (Except Errno Unit)
  | .error e => pure (.error e)
  | .ok fd =>
      Prog.bind (copyFd fd Fd.stdout chunkSize) fun cr =>
        Prog.bind (Prog.close fd) fun _ =>
          match cr with
          | .error e => pure (.error e)
          | .ok () => catFiles chunkSize rest

private theorem catFiles_cons_eq (chunkSize : Nat) (path : ByteArray) (rest : List ByteArray) :
    catFiles chunkSize (path :: rest) =
      Prog.bind (Prog.openat OpenFlags.atFdcwd path OpenFlags.rdonly 0)
        (catOpenKont chunkSize rest) := by
  unfold catFiles
  congr

/-- **Stage-1 X4 bisimulation for `cat`**: the universe-0 `catMachine` produces the exact
same observable `Action` as `Prog.next (catProg files chunkSize)` on every answer list. -/
theorem catMachine_eq_next (files : List ByteArray) (chunkSize : Nat := 4096)
    (answers : List Answer) :
    (catMachine files chunkSize).run (catMachine files chunkSize).init answers =
      Prog.next (catProg files chunkSize) answers := by
  refine requestMachine_eq_next (catMachine files chunkSize).init
    (CatState.nextOp chunkSize) (CatState.advance chunkSize)
    (fun s p => s.wf ∧ Prog.head p = Prog.head (s.denote chunkSize)) ?_ ?_ answers
  · intro s p ⟨hwf, hhd⟩
    cases s with
    | readStdin =>
        refine ⟨_, hhd.trans (head_copyFd catExitKont), fun r => ?_⟩
        cases r with
        | ok bs =>
            cases hemp : bs.isEmpty with
            | true =>
                simp only [CatState.advance, hemp, ↓reduceIte]
                exact ⟨trivial, rfl⟩
            | false =>
                have hpos : 0 < bs.size := byteArray_size_pos_of_not_isEmpty hemp
                simp only [CatState.advance, hemp, Bool.false_eq_true, ↓reduceIte]
                refine ⟨hpos, ?_⟩
                simp only [CatState.denote, writeAll]
                congr 1; congr 1; funext x; cases x <;> rfl
        | error e =>
            cases he : (e == Errno.eintr) with
            | true =>
                simp only [CatState.advance, he, ↓reduceIte]
                exact ⟨trivial, rfl⟩
            | false =>
                simp only [CatState.advance, he, Bool.false_eq_true, ↓reduceIte]
                exact ⟨catErrBytes_size_pos, rfl⟩
    | openFile path rest =>
        have hopen : Prog.head (CatState.denote chunkSize (.openFile path rest)) =
            .req (CatState.nextOp chunkSize (.openFile path rest)) (fun r =>
              Prog.bind (catOpenKont chunkSize rest r) catExitKont) := by
          rw [CatState.denote, catFiles_cons_eq, Prog.bind_assoc, Prog.head_bind]
          rfl
        refine ⟨_, hhd.trans hopen, fun r => ?_⟩
        cases r with
        | ok fd =>
            simp only [CatState.advance]
            refine ⟨trivial, ?_⟩
            simp only [CatState.denote, catOpenKont, Prog.bind_assoc]
            congr 1; congr 1; funext cr
            simp only [catAfterFileKont]
            congr 1; funext u; cases cr <;> rfl
        | error e =>
            simp only [CatState.advance]
            exact ⟨catErrBytes_size_pos, rfl⟩
    | readFile fd rest =>
        refine ⟨_, hhd.trans (head_copyFd (catAfterFileKont chunkSize fd rest)), fun r => ?_⟩
        cases r with
        | ok bs =>
            cases hemp : bs.isEmpty with
            | true =>
                simp only [CatState.advance, hemp, ↓reduceIte]
                exact ⟨trivial, rfl⟩
            | false =>
                have hpos : 0 < bs.size := byteArray_size_pos_of_not_isEmpty hemp
                simp only [CatState.advance, hemp, Bool.false_eq_true, ↓reduceIte]
                refine ⟨hpos, ?_⟩
                simp only [CatState.denote, writeAll]
                congr 1; congr 1; funext x; cases x <;> rfl
        | error e =>
            cases he : (e == Errno.eintr) with
            | true =>
                simp only [CatState.advance, he, ↓reduceIte]
                exact ⟨trivial, rfl⟩
            | false =>
                simp only [CatState.advance, he, Bool.false_eq_true, ↓reduceIte]
                refine ⟨trivial, ?_⟩
                simp only [CatState.denote, ↓reduceIte]
                rw [catAfterFileKont_err_eq chunkSize fd rest e Errno.eio]
    | closeFile fd failed rest =>
        have hclose : Prog.head (CatState.denote chunkSize (.closeFile fd failed rest)) =
            .req (CatState.nextOp chunkSize (.closeFile fd failed rest)) (fun _ =>
              if failed then catExitKont (.error Errno.eio)
              else Prog.bind (catFiles chunkSize rest) catExitKont) := by
          cases failed <;> rfl
        refine ⟨_, hhd.trans hclose, fun _ => ?_⟩
        cases failed with
        | true =>
            simp only [CatState.advance, ↓reduceIte]
            exact ⟨catErrBytes_size_pos, rfl⟩
        | false =>
            simp only [CatState.advance, Bool.false_eq_true, ↓reduceIte]
            cases rest with
            | nil => exact ⟨trivial, rfl⟩
            | cons p ps => exact ⟨trivial, rfl⟩
    | writing fd buf off next =>
        have hlt : off < buf.size := hwf
        refine ⟨_, hhd.trans (head_writeAllFrom_lt hlt (catAfterWriteKont chunkSize next)), fun r => ?_⟩
        cases r with
        | ok n =>
            cases n with
            | zero =>
                simp only [CatState.advance]
                cases next with
                | toReadStdin => exact ⟨catErrBytes_size_pos, rfl⟩
                | toReadFile f rest => exact ⟨trivial, rfl⟩
                | toExitErr => exact ⟨trivial, rfl⟩
            | succ m =>
                by_cases hge : buf.size ≤ off + (m + 1)
                · simp only [CatState.advance, hge, ↓reduceIte]
                  rw [head_eq_of_writeAllFrom_ge hge]
                  cases next <;> exact ⟨trivial, rfl⟩
                · have hlt' : off + (m + 1) < buf.size := Nat.lt_of_not_ge hge
                  simp only [CatState.advance, hge, ↓reduceIte]
                  exact ⟨hlt', rfl⟩
        | error e =>
            cases he : (e == Errno.eintr) with
            | true =>
                simp only [CatState.advance, he, ↓reduceIte]
                exact ⟨hlt, rfl⟩
            | false =>
                simp only [CatState.advance, he, Bool.false_eq_true, ↓reduceIte]
                cases next with
                | toReadStdin => exact ⟨catErrBytes_size_pos, rfl⟩
                | toReadFile f rest =>
                    refine ⟨trivial, ?_⟩
                    simp only [CatState.denote, catAfterWriteKont, ↓reduceIte]
                    rw [catAfterFileKont_err_eq chunkSize f rest e Errno.eio]
                | toExitErr => exact ⟨trivial, rfl⟩
    | exiting status =>
        refine ⟨_, hhd, fun r => Empty.elim r⟩
  · cases files with
    | nil => exact ⟨trivial, rfl⟩
    | cons p ps => exact ⟨trivial, rfl⟩

/-- Universe-0 (`Type 0`) algebraic heap state for Stage-1 X4 `wc`.
Contains zero `Type 1` quantifiers, zero `Int`, zero `String` literals, and zero closures. -/
inductive WcState : Type where
  | readStdin (acc : WcCounts)
  | openFile (acc : WcCounts) (path : ByteArray) (rest : List ByteArray)
  | readFile (fd : Fd) (acc : WcCounts) (rest : List ByteArray)
  | closeFile (fd : Fd) (res : Option WcCounts) (rest : List ByteArray)
  | writeOut (buf : ByteArray) (off : Nat)
  | writeErr (off : Nat)
  | exiting (status : UInt8)
  deriving Inhabited

/-- Next operation requested by `WcState`. -/
def WcState.nextOp (chunkSize : Nat) : WcState → Op
  | .readStdin _ => .read Fd.stdin chunkSize
  | .openFile _ path _ => .openat OpenFlags.atFdcwd path OpenFlags.rdonly 0
  | .readFile fd _ _ => .read fd chunkSize
  | .closeFile fd _ _ => .close fd
  | .writeOut buf off => .write Fd.stdout (buf.extract off buf.size)
  | .writeErr off => .write Fd.stderr (wcErrBytes.extract off wcErrBytes.size)
  | .exiting status => .exitGroup status

/-- Advance `WcState` on a decoded typed result. -/
def WcState.advance (chunkSize : Nat) : (s : WcState) → Res (WcState.nextOp chunkSize s) → WcState
  | .readStdin acc, .ok bs =>
      if bs.isEmpty then .writeOut acc.render 0
      else .readStdin (acc.update bs)
  | .readStdin acc, .error e =>
      if e == Errno.eintr then .readStdin acc
      else .writeErr 0
  | .openFile acc _ rest, .ok fd => .readFile fd acc rest
  | .openFile _ _ _, .error _ => .writeErr 0
  | .readFile fd acc rest, .ok bs =>
      if bs.isEmpty then .closeFile fd (some acc) rest
      else .readFile fd (acc.update bs) rest
  | .readFile fd acc rest, .error e =>
      if e == Errno.eintr then .readFile fd acc rest
      else .closeFile fd none rest
  | .closeFile _ none _, _ => .writeErr 0
  | .closeFile _ (some acc) [], _ => .writeOut acc.render 0
  | .closeFile _ (some acc) (p :: ps), _ => .openFile acc p ps
  | .writeOut _ _, .ok 0 => .exiting 1
  | .writeOut buf off, .ok (n + 1) =>
      let off' := off + (n + 1)
      if buf.size ≤ off' then .exiting 0 else .writeOut buf off'
  | .writeOut buf off, .error e =>
      if e == Errno.eintr then .writeOut buf off else .exiting 1
  | .writeErr _, .ok 0 => .exiting 1
  | .writeErr off, .ok (n + 1) =>
      let off' := off + (n + 1)
      if wcErrBytes.size ≤ off' then .exiting 1 else .writeErr off'
  | .writeErr off, .error e =>
      if e == Errno.eintr then .writeErr off else .exiting 1
  | .exiting _, r => Empty.elim r

/-- Universe-0 (`Type 0`) Stage-1 X4 `StepMachine` for `wc`. -/
def wcMachine (files : List ByteArray) (chunkSize : Nat := 4096) : Prog.StepMachine WcState where
  init := match files with | [] => .readStdin {} | p :: ps => .openFile {} p ps
  observe s := .request (WcState.nextOp chunkSize s)
  step s ans := (Answer.decode (WcState.nextOp chunkSize s) ans).map (WcState.advance chunkSize s)

private def wcExitKont : Except Errno WcCounts → Prog Unit
  | .ok counts =>
      Prog.bind (writeAll Fd.stdout counts.render) fun
        | .ok () => Prog.exitGroup 0
        | .error _ => Prog.exitGroup 1
  | .error _ =>
      Prog.bind (writeAll Fd.stderr wcErrBytes) fun _ => Prog.exitGroup 1

private def wcAfterFileKont (chunkSize : Nat) (fd : Fd) (rest : List ByteArray)
    (r : Except Errno WcCounts) : Prog Unit :=
  Prog.bind (Prog.close fd) fun _ =>
    match r with
    | .error e => wcExitKont (.error e)
    | .ok acc' => Prog.bind (wcFiles chunkSize acc' rest) wcExitKont

private def WcState.wf : WcState → Prop
  | .writeOut buf off => off < buf.size
  | .writeErr off => off < wcErrBytes.size
  | _ => True

private def WcState.denote (chunkSize : Nat) : WcState → Prog Unit
  | .readStdin acc => Prog.bind (wcFd Fd.stdin acc chunkSize) wcExitKont
  | .openFile acc path rest => Prog.bind (wcFiles chunkSize acc (path :: rest)) wcExitKont
  | .readFile fd acc rest =>
      Prog.bind (wcFd fd acc chunkSize) (wcAfterFileKont chunkSize fd rest)
  | .closeFile fd none rest => wcAfterFileKont chunkSize fd rest (.error Errno.eio)
  | .closeFile fd (some acc) rest => wcAfterFileKont chunkSize fd rest (.ok acc)
  | .writeOut buf off =>
      Prog.bind (writeAllFrom Fd.stdout buf off) fun
        | .ok () => Prog.exitGroup 0
        | .error _ => Prog.exitGroup 1
  | .writeErr off =>
      Prog.bind (writeAllFrom Fd.stderr wcErrBytes off) fun _ => Prog.exitGroup 1
  | .exiting status => Prog.exitGroup status

private theorem wcAfterFileKont_err_eq (chunkSize : Nat) (fd : Fd) (rest : List ByteArray)
    (e₁ e₂ : Errno) :
    wcAfterFileKont chunkSize fd rest (.error e₁) =
      wcAfterFileKont chunkSize fd rest (.error e₂) := rfl

private theorem head_wcFd {inFd : Fd} {acc : WcCounts} {chunkSize : Nat}
    (k : Except Errno WcCounts → Prog Unit) :
    Prog.head (Prog.bind (wcFd inFd acc chunkSize) k) =
      .req (.read inFd chunkSize) (fun res =>
        match res with
        | .ok bs =>
            if bs.isEmpty then k (.ok acc)
            else Prog.bind (wcFd inFd (acc.update bs) chunkSize) k
        | .error e =>
            if e == Errno.eintr then Prog.bind (wcFd inFd acc chunkSize) k
            else k (.error e)) := by
  rw [Prog.head_bind]
  simp only [wcFd, Prog.repeatOp, Prog.head]
  congr
  funext res
  cases res with
  | ok bs => cases hemp : bs.isEmpty <;> simp only [hemp, ↓reduceIte, Bool.false_eq_true] <;> rfl
  | error e => cases h : (e == Errno.eintr) <;> simp only [h, ↓reduceIte, Bool.false_eq_true] <;> rfl

private def wcOpenKont (chunkSize : Nat) (acc : WcCounts) (rest : List ByteArray) :
    Except Errno Fd → Prog (Except Errno WcCounts)
  | .error e => pure (.error e)
  | .ok fd =>
      Prog.bind (wcFd fd acc chunkSize) fun wr =>
        Prog.bind (Prog.close fd) fun _ =>
          match wr with
          | .error e => pure (.error e)
          | .ok acc' => wcFiles chunkSize acc' rest

private theorem wcFiles_cons_eq (chunkSize : Nat) (acc : WcCounts) (path : ByteArray)
    (rest : List ByteArray) :
    wcFiles chunkSize acc (path :: rest) =
      Prog.bind (Prog.openat OpenFlags.atFdcwd path OpenFlags.rdonly 0)
        (wcOpenKont chunkSize acc rest) := by
  unfold wcFiles
  congr

/-- **Stage-1 X4 bisimulation for `wc`**: the universe-0 `wcMachine` produces the exact
same observable `Action` as `Prog.next (wcProg files chunkSize)` on every answer list. -/
theorem wcMachine_eq_next (files : List ByteArray) (chunkSize : Nat := 4096)
    (answers : List Answer) :
    (wcMachine files chunkSize).run (wcMachine files chunkSize).init answers =
      Prog.next (wcProg files chunkSize) answers := by
  refine requestMachine_eq_next (wcMachine files chunkSize).init
    (WcState.nextOp chunkSize) (WcState.advance chunkSize)
    (fun s p => s.wf ∧ Prog.head p = Prog.head (s.denote chunkSize)) ?_ ?_ answers
  · intro s p ⟨hwf, hhd⟩
    cases s with
    | readStdin acc =>
        refine ⟨_, hhd.trans (head_wcFd wcExitKont), fun r => ?_⟩
        cases r with
        | ok bs =>
            cases hemp : bs.isEmpty with
            | true =>
                simp only [WcState.advance, hemp, ↓reduceIte]
                exact ⟨acc.render_size_pos, rfl⟩
            | false =>
                simp only [WcState.advance, hemp, Bool.false_eq_true, ↓reduceIte]
                exact ⟨trivial, rfl⟩
        | error e =>
            cases he : (e == Errno.eintr) with
            | true =>
                simp only [WcState.advance, he, ↓reduceIte]
                exact ⟨trivial, rfl⟩
            | false =>
                simp only [WcState.advance, he, Bool.false_eq_true, ↓reduceIte]
                exact ⟨wcErrBytes_size_pos, rfl⟩
    | openFile acc path rest =>
        have hopen : Prog.head (WcState.denote chunkSize (.openFile acc path rest)) =
            .req (WcState.nextOp chunkSize (.openFile acc path rest)) (fun r =>
              Prog.bind (wcOpenKont chunkSize acc rest r) wcExitKont) := by
          rw [WcState.denote, wcFiles_cons_eq, Prog.bind_assoc, Prog.head_bind]
          rfl
        refine ⟨_, hhd.trans hopen, fun r => ?_⟩
        cases r with
        | ok fd =>
            simp only [WcState.advance]
            refine ⟨trivial, ?_⟩
            simp only [WcState.denote, wcOpenKont, Prog.bind_assoc]
            congr 1; congr 1; funext wr
            simp only [wcAfterFileKont]
            congr 1; funext u; cases wr <;> rfl
        | error e =>
            simp only [WcState.advance]
            exact ⟨wcErrBytes_size_pos, rfl⟩
    | readFile fd acc rest =>
        refine ⟨_, hhd.trans (head_wcFd (wcAfterFileKont chunkSize fd rest)), fun r => ?_⟩
        cases r with
        | ok bs =>
            cases hemp : bs.isEmpty with
            | true =>
                simp only [WcState.advance, hemp, ↓reduceIte]
                exact ⟨trivial, rfl⟩
            | false =>
                simp only [WcState.advance, hemp, Bool.false_eq_true, ↓reduceIte]
                exact ⟨trivial, rfl⟩
        | error e =>
            cases he : (e == Errno.eintr) with
            | true =>
                simp only [WcState.advance, he, ↓reduceIte]
                exact ⟨trivial, rfl⟩
            | false =>
                simp only [WcState.advance, he, Bool.false_eq_true, ↓reduceIte]
                refine ⟨trivial, ?_⟩
                simp only [WcState.denote]
                rw [wcAfterFileKont_err_eq chunkSize fd rest e Errno.eio]
    | closeFile fd res rest =>
        cases res with
        | none =>
            have hclose : Prog.head (WcState.denote chunkSize (.closeFile fd none rest)) =
                .req (WcState.nextOp chunkSize (.closeFile fd none rest))
                  (fun _ => wcExitKont (.error Errno.eio)) := rfl
            refine ⟨_, hhd.trans hclose, fun _ => ⟨wcErrBytes_size_pos, rfl⟩⟩
        | some acc =>
            have hclose : Prog.head (WcState.denote chunkSize (.closeFile fd (some acc) rest)) =
                .req (WcState.nextOp chunkSize (.closeFile fd (some acc) rest))
                  (fun _ => Prog.bind (wcFiles chunkSize acc rest) wcExitKont) := rfl
            refine ⟨_, hhd.trans hclose, fun _ => ?_⟩
            cases rest with
            | nil => exact ⟨acc.render_size_pos, rfl⟩
            | cons p ps => exact ⟨trivial, rfl⟩
    | writeOut buf off =>
        have hlt : off < buf.size := hwf
        refine ⟨_, hhd.trans (head_writeAllFrom_lt hlt _), fun r => ?_⟩
        cases r with
        | ok n =>
            cases n with
            | zero => exact ⟨trivial, rfl⟩
            | succ m =>
                by_cases hge : buf.size ≤ off + (m + 1)
                · simp only [WcState.advance, hge, ↓reduceIte]
                  rw [head_eq_of_writeAllFrom_ge hge]
                  exact ⟨trivial, rfl⟩
                · have hlt' : off + (m + 1) < buf.size := Nat.lt_of_not_ge hge
                  simp only [WcState.advance, hge, ↓reduceIte]
                  exact ⟨hlt', rfl⟩
        | error e =>
            cases he : (e == Errno.eintr) with
            | true =>
                simp only [WcState.advance, he, ↓reduceIte]
                exact ⟨hlt, rfl⟩
            | false =>
                simp only [WcState.advance, he, Bool.false_eq_true, ↓reduceIte]
                exact ⟨trivial, rfl⟩
    | writeErr off =>
        have hlt : off < wcErrBytes.size := hwf
        refine ⟨_, hhd.trans (head_writeAllFrom_lt hlt _), fun r => ?_⟩
        cases r with
        | ok n =>
            cases n with
            | zero => exact ⟨trivial, rfl⟩
            | succ m =>
                by_cases hge : wcErrBytes.size ≤ off + (m + 1)
                · simp only [WcState.advance, hge, ↓reduceIte]
                  rw [head_eq_of_writeAllFrom_ge hge]
                  exact ⟨trivial, rfl⟩
                · have hlt' : off + (m + 1) < wcErrBytes.size := Nat.lt_of_not_ge hge
                  simp only [WcState.advance, hge, ↓reduceIte]
                  exact ⟨hlt', rfl⟩
        | error e =>
            cases he : (e == Errno.eintr) with
            | true =>
                simp only [WcState.advance, he, ↓reduceIte]
                exact ⟨hlt, rfl⟩
            | false =>
                simp only [WcState.advance, he, Bool.false_eq_true, ↓reduceIte]
                exact ⟨trivial, rfl⟩
    | exiting status =>
        refine ⟨_, hhd, fun r => Empty.elim r⟩
  · cases files with
    | nil => exact ⟨trivial, rfl⟩
    | cons p ps => exact ⟨trivial, rfl⟩

end IxCC.Sys.Programs
