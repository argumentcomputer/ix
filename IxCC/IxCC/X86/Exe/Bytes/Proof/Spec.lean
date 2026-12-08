import IxCC.X86.Exe.Bytes
import IxCC.X86.Exe.Plain.Proof.Spec

/-! # Specification of the standard-input shell

What every finite trace of a standard-input executable (`X86.Exe.Bytes.shell`)
is (`ByteShows`), under the same three platform specifications as the `--exe`
and `--machine` shells (`Process.Loaded`, `Process.Syscall`, `Process.Step`):

1. the confinement, or its refusal (`ByteRefused`, status 75);
2. a wrong argument count (`argc ≠ 1`): the `count` report (status 2);
3. reading standard input (`ReadsTo`): `read(0, …)` until a call returns 0
   (`eof bs`, the bytes read), fails (`error`, status 77) or fills the buffer
   (`full`, status 76);
4. on `eof bs`, the two object calls as the model `callBytes` makes them
   (`cx_init`, the input laid out by `layList`, the root on the list's word),
   and what the shell does with their outcome, exactly as `--exe`'s
   (`PlainShows`): the result written, a report, nothing more (a timeout), or,
   past a call the model shows stuck, anything.

**What it does not say.** `callBytes` is the object's x86 execution: nothing
here relates it to the source. That relation, the object theorem over byte
inputs, is lane L6's step 5 (`notes/l6-byte-input.md`). Today's root export
wrapper tags its argument as a `Nat` (`2a + 1`, `Xv/Stacking/Wrapper.lean`),
so the root does not receive the list's word as its value; the theorem below
is about that object, whatever it computes. -/

set_option autoImplicit false

namespace IxCC.X86.Exe.Bytes

open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Plain (WriteSeq writeSeq_nil PrintsResult renderPlain PlainOutcome)
open IxCC.Sem (Result Obs)

/-! ## The object's call on input bytes (the model) -/

/-- The root's call on the words `args`, from the bytes `bytes`, at the root's site. -/
def rootCallWords (L : LinkedAt) (r : Linked.Root) (args : List Word) (bytes : Word → UInt8) (k : Nat) :
    Result (Word × Memory) :=
  ObjectEval.call L.linked.object r.symbol L.rootDriver.base (L.rootDriver.core args bytes) L.rootDriver.flags k

/-- **The object's call on input bytes `bs`**, as the shell makes it (steps 4–6
of `X86/Exe/Bytes.lean`'s note): `cx_init` (`Linked.initCall`); the input laid
out on the bytes it left (`layList`; heap exhaustion when a check fails); the
root on the list's word from the bytes that gives, at the root's site; the
result read back (`Linked.observe`). -/
def callBytes (L : LinkedAt) (r : Linked.Root) (bs : List UInt8) (k : Nat) : Result (Option Obs) :=
  (L.linked.initCall k).bind fun v =>
    match layList L.linked.driver v.2.bytes bs with
    | none => .resource .heap
    | some (bytes', w) => (rootCallWords L r [w] bytes' k).map fun v' => L.linked.observe r v'.1 v'.2

/-! ## Reports -/

/-- A prefix of the standard-error report of message `m`. -/
def ReportsMsg (m : Message) (ρ : List Sys) : Prop :=
  ∃ ok full, WriteSeq 2 m.status m.text.toUTF8.toList ok full ∧ ρ <+: full

/-- Confinement refusal (read-only data at `D`). -/
def ByteRefused (D : Nat) (σ : List Sys) : Prop :=
  (∃ r ρ, r ≠ 0 ∧ ReportsMsg .confine ρ ∧
    σ <+: .prctl prSetNoNewPrivs 1 r :: ρ) ∨
  (∃ r ρ, r ≠ 0 ∧ ReportsMsg .confine ρ ∧
    σ <+: .prctl prSetNoNewPrivs 1 0 :: .seccomp seccompSetModeFilter 0 (UInt64.ofNat (fprogAddr D)) r :: ρ)

/-- The confinement, made: `prctl` and `seccomp` (with this shell's filter)
returning 0. -/
def startedB (D : Nat) : List Sys :=
  [.prctl prSetNoNewPrivs 1 0, .seccomp seccompSetModeFilter 0 (UInt64.ofNat (fprogAddr D)) 0]

/-! ## Reading standard input -/

/-- How reading standard input ended. -/
inductive ReadEnd where
  /-- A `read` returned 0: the input is `bytes`. -/
  | eof (bytes : List UInt8)
  /-- The input filled the buffer. -/
  | full
  /-- A `read` failed. -/
  | error
  deriving DecidableEq, Repr

/-- **The system calls of reading standard input** into a buffer of `cap` bytes
that holds `acc`: while it is not full, `read(0, …)` with the platform's answer,
a count of bytes delivered (more), 0 (the end), or an error. -/
inductive ReadsTo (cap : Nat) : List UInt8 → ReadEnd → List Sys → Prop where
  | eof {acc : List UInt8} (hroom : acc.length < cap) : ReadsTo cap acc (.eof acc) [.read 0 [] 0]
  | more {acc data : List UInt8} {r : Word} {out : ReadEnd} {ρ : List Sys} (hroom : acc.length < cap)
      (hpos : 0 < r.toNat) (hle : r.toNat ≤ cap - acc.length) (hlen : data.length = r.toNat)
      (rest : ReadsTo cap (acc ++ data) out ρ) :
      ReadsTo cap acc out (.read 0 data r :: ρ)
  | full {acc : List UInt8} (hfull : cap ≤ acc.length) : ReadsTo cap acc .full []
  | error {acc : List UInt8} {r : Word} (hroom : acc.length < cap) (herr : 2 ^ 63 ≤ r.toNat) :
      ReadsTo cap acc .error [.read 0 [] r]

/-! ## The object calls' outcomes -/

/-- A failure's report, as the shell's `fail` dispatch maps a status. -/
def failMsg : Message → Prop
  | .heap | .stack | .natOverflow | .trap => True
  | _ => False

/-- What `callBytes`'s outcome `res` says of the shell's outcome (`--exe`'s
`PlainCallMatches`, with this shell's messages). -/
def CallMatches (result : ResultKind) (res : Result (Option Obs)) : PlainOutcome → Prop :=
  Plain.PlainCallMatches result res

/-- The outcome of the calls on `bs` over every driver keeping the contract at
both call sites (`Driver.Ok textSize`), as `objPlainCall` for `--exe`. -/
def objByteCall (linked : Driver → Driver.Site → LinkedAt) (textSize : Nat) (result : ResultKind)
    (bs : List UInt8) (out : PlainOutcome) : Prop :=
  ∃ (D : Driver) (site : Driver.Site) (r : Linked.Root) (k : Nat),
    (linked D site).linked.roots[0]? = some r ∧
    D.Ok textSize ∧
    (D.withSite site).Ok textSize ∧
    CallMatches result (callBytes (linked D site) r bs k) out

/-- `--exe`'s failure messages as this shell's. -/
def ofPlain : X86.Exe.Message → Message
  | .count => .count
  | .numeral => .readFail
  | .heap => .heap
  | .stack => .stack
  | .natOverflow => .natOverflow
  | .trap => .trap
  | .abi => .abi
  | .notValue => .notValue
  | .confine => .confine

/-- What the shell does after reading `bs` to its end (`ρ` the system calls
after the reads), for each outcome of the calls. -/
def AfterInput (linked : Driver → Driver.Site → LinkedAt) (textSize : Nat) (result : ResultKind)
    (bs : List UInt8) (ρ : List Sys) : Prop :=
  (∃ v, objByteCall linked textSize result bs (.value v) ∧ PrintsResult result v ρ) ∨
  (objByteCall linked textSize result bs .notValue ∧ ReportsMsg .notValue ρ) ∨
  (∃ m, objByteCall linked textSize result bs (.fail m) ∧ ReportsMsg (ofPlain m) ρ) ∨
  (objByteCall linked textSize result bs .timeout ∧ ρ = []) ∨
  objByteCall linked textSize result bs .stuck

/-- **The observable trace specification of the standard-input shell**: from
`Process.Loaded`, every finite system-call trace `σ` is

- a confinement refusal (`ByteRefused`), or a prefix of `startedB D`;
- or `startedB D ++ ρ` where
  - `ρ` is the `count` report (any argument list: `Process.ArgBlock` does not
    tell `argc = 0` from no arguments), or
  - the invocation has no arguments and `ρ` is a prefix of a reading of standard
    input (`ReadsTo cap []`), or such a whole reading followed by: the
    `tooLarge` report (the buffer filled), the `readFail` report (a `read`
    failed), or, at the end of the input `bs`, what `AfterInput` allows. -/
def ByteShows (linked : Driver → Driver.Site → LinkedAt) (textSize : Nat) (result : ResultKind)
    (D cap : Nat) (args : List (List Nat)) (σ : List Sys) : Prop :=
  ByteRefused D σ ∨
  σ <+: startedB D ∨
  ∃ ρ, σ = startedB D ++ ρ ∧
    (ReportsMsg .count ρ ∨
     args = [] ∧
      ((∃ out ρr, ReadsTo cap [] out ρr ∧ ρ <+: ρr) ∨
       ∃ out ρr ρ', ReadsTo cap [] out ρr ∧ ρ = ρr ++ ρ' ∧
        match out with
        | .full => ReportsMsg .tooLarge ρ'
        | .error => ReportsMsg .readFail ρ'
        | .eof bs => AfterInput linked textSize result bs ρ'))

end IxCC.X86.Exe.Bytes
