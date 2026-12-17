import Ix.Compile.SourceContract.Elab
open scoped Ix.Modes

/-! IxCC fixture `msg-loop-annot`: the `msg-loop` fixture with ix definition assertions and parameter
modes written in the source. The definitions compute what those of `msg-loop` compute, so
`msg-loop/expected.txt` applies. See `VARIANT.md`. -/

/-! Benchmark `msg-loop` (Rust Parity Plan §3.3 Acceptance Gate A1 — RC-unfriendly).

Zero-sharing linear state-machine / message-processing loop:
  `step (s : State) (m : Msg) : State`
Pure ADT/struct representation (no `Array`) so BOTH `--rc on --opt` AND
`--rc off --opt` compile cleanly and can be compared head-to-head on wall time
and peak RSS against Rust `Box`, C `malloc`/`free`, OCaml, and Lean 4! -/

namespace MsgLoopBench

structure Header where
  seq   : UInt32
  tag   : UInt32
  flags : UInt32

inductive Msg where
  | data (hdr : Header) (v0 v1 : UInt32)
  | ctrl (hdr : Header) (code : UInt32)

structure Ring8 where
  r0 : UInt32
  r1 : UInt32
  r2 : UInt32
  r3 : UInt32
  r4 : UInt32
  r5 : UInt32
  r6 : UInt32
  r7 : UInt32

@[inline] def Ring8.get (r : Ring8) (idx : Nat) : UInt32 :=
  match idx with
  | 0 => r.r0
  | 1 => r.r1
  | 2 => r.r2
  | 3 => r.r3
  | 4 => r.r4
  | 5 => r.r5
  | 6 => r.r6
  | _ => r.r7

@[inline] def Ring8.set (r : Ring8) (idx : Nat) (v : UInt32) : Ring8 :=
  match idx with
  | 0 => { r with r0 := v }
  | 1 => { r with r1 := v }
  | 2 => { r with r2 := v }
  | 3 => { r with r3 := v }
  | 4 => { r with r4 := v }
  | 5 => { r with r5 := v }
  | 6 => { r with r6 := v }
  | _ => { r with r7 := v }

structure State where
  acc0    : UInt32
  acc1    : UInt32
  count   : Nat
  lastSeq : UInt32
  ring    : Ring8

@[noinline, no_rc] def mkMsg (i : Nat) (seed : UInt32) : @[unique] Msg :=
  let seq := UInt32.ofNat i
  let tag := (seq * (2654435761 : UInt32)) ^^^ seed
  let flags := (tag >>> (16 : UInt32)) &&& (0xff : UInt32)
  let hdr : Header := { seq := seq, tag := tag, flags := flags }
  if (tag &&& (3 : UInt32)) == (0 : UInt32) then
    Msg.ctrl hdr ((tag >>> (8 : UInt32)) ^^^ (seq * (17 : UInt32)))
  else
    Msg.data hdr (tag + seq) ((tag ^^^ (0x9e3779b9 : UInt32)) + (seed <<< (3 : UInt32)))

@[noinline, no_rc] def step (@[unique] s : State) (@[unique] m : Msg) : @[unique] State :=
  match m with
  | Msg.data hdr v0 v1 =>
    let idx := (hdr.seq.toNat) % 8
    let prev := s.ring.get idx
    let mixed := (prev ^^^ v0) + (v1 * (33 : UInt32)) + hdr.flags
    let ring' := s.ring.set idx mixed
    { acc0 := s.acc0 + mixed
      acc1 := (s.acc1 ^^^ (mixed >>> (7 : UInt32))) + hdr.tag
      count := s.count + 1
      lastSeq := hdr.seq
      ring := ring' }
  | Msg.ctrl hdr code =>
    let idx := ((hdr.seq.toNat) + (code.toNat)) % 8
    let prev := s.ring.get idx
    let mixed := (prev * (131 : UInt32)) ^^^ code ^^^ hdr.tag
    let ring' := s.ring.set idx mixed
    { acc0 := s.acc0 ^^^ mixed
      acc1 := s.acc1 + (mixed &&& (0xffff : UInt32)) + hdr.flags
      count := s.count + 1
      lastSeq := hdr.seq
      ring := ring' }

def initState : State :=
  { acc0 := 0x12345678
    acc1 := 0x9abcdef0
    count := 0
    lastSeq := 0
    ring := { r0 := 3, r1 := 20, r2 := 37, r3 := 54, r4 := 71, r5 := 88, r6 := 105, r7 := 122 } }

@[no_rc] def runLoopAux (rem i : Nat) (@[unique] st : State) : @[unique] State :=
  match rem, i, st with
  | 0, _, st => st
  | rem + 1, i, st =>
    let msg := mkMsg i st.acc0
    let st' := step st msg
    runLoopAux rem (i + 1) st'

def runLoop (n : Nat) : Nat :=
  let st := runLoopAux n 0 initState
  let h0 : Nat := (st.acc0.toNat + st.acc1.toNat + st.count + st.lastSeq.toNat) % 1000000007
  let h1 := (h0 * 131 + st.ring.r0.toNat) % 1000000007
  let h2 := (h1 * 131 + st.ring.r1.toNat) % 1000000007
  let h3 := (h2 * 131 + st.ring.r2.toNat) % 1000000007
  let h4 := (h3 * 131 + st.ring.r3.toNat) % 1000000007
  let h5 := (h4 * 131 + st.ring.r4.toNat) % 1000000007
  let h6 := (h5 * 131 + st.ring.r5.toNat) % 1000000007
  let h7 := (h6 * 131 + st.ring.r6.toNat) % 1000000007
  (h7 * 131 + st.ring.r7.toNat) % 1000000007

end MsgLoopBench

def entry (n : Nat) : Nat := MsgLoopBench.runLoop n

def main : List String → IO UInt32
  | [s] =>
    match s.toNat? with
    | some n => do
      IO.println (entry n)
      pure 0
    | none => do
      IO.eprintln "usage: msg-loop N"
      pure 1
  | _ => do
    IO.eprintln "usage: msg-loop N"
    pure 1
