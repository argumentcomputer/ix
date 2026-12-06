import IxCC.Sys.Prog

/-!
# Certified P0 systems programs (`cat` and `wc`) over `IxCC.Sys.Prog`

Both `catProg` and `wcProg` are written once in direct-style `do` notation against
`IxCC.Sys.Prog`, with zero `IO`, zero `partial`, and zero axioms:

- `catProg`: streams `stdin` (when `files = []`) or a list of file paths (via `openat` +
  `read` + `write` + `close`) to `stdout`, handling arbitrary short reads, short writes,
  and `EINTR` retries, and terminating with `exitGroup`.
- `wcProg`: streams `stdin` or a list of file paths, counting lines, POSIX ASCII words,
  and bytes identically across arbitrary chunk boundaries (`WcCounts.update_append`),
  writing `"<lines> <words> <bytes>\n"` to `stdout`, and terminating with `exitGroup`.

Both carry kernel-checked `UsesOnly` confinement theorems establishing the exact static
`OpTag` envelope required for seccomp BPF generation (`catStdinOps`, `catFileOps`).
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

/-! ## Streaming `writeAll` and `copyFd` -/

/-- Write all bytes of `buf` to `fd`, looping on short writes and `EINTR`.
A zero-byte write returns `Errno.eio` so the loop never stalls. -/
def writeAll (fd : Fd) (buf : ByteArray) : Prog (Except Errno Unit) :=
  Prog.loopWith (0 : Nat)
    (fun off => if buf.size ≤ off then some (.ok ()) else none)
    (fun off => .write fd (buf.extract off buf.size))
    (fun off res =>
      match res with
      | .ok 0 => pure (.inr (.error Errno.eio))
      | .ok n => pure (.inl (off + n))
      | .error e =>
          if e == Errno.eintr then pure (.inl off)
          else pure (.inr (.error e)))

theorem writeAll_usesOnly {allowed : OpTag → Prop} (hw : allowed .write)
    (fd : Fd) (buf : ByteArray) :
    Prog.UsesOnly allowed (writeAll fd buf) := by
  apply Prog.UsesOnly.loopWith
  intro off _
  refine ⟨hw, fun res => ?_⟩
  cases res with
  | ok n =>
      cases n <;> exact Prog.UsesOnly.ret allowed _
  | error e =>
      dsimp only
      split <;> exact Prog.UsesOnly.ret allowed _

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
      let _ ← writeAll Fd.stderr "cat: I/O error\n".toUTF8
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

/-- Render `"<lines> <words> <bytes>\n"` as UTF-8 bytes. -/
def WcCounts.render (c : WcCounts) : ByteArray :=
  s!"{c.lines} {c.words} {c.bytes}\n".toUTF8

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
      let _ ← writeAll Fd.stderr "wc: I/O error\n".toUTF8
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

end IxCC.Sys.Programs
