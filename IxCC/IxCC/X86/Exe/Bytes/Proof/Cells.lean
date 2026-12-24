import IxCC.X86.Exe.Bytes
import IxCC.X86.Exe.Machine.Proof.Paths
import IxCC.X86.ByteAgree

/-! # The input cells the shell builds (`writeCells`), as functions of the bytes

The facts of `X86.Exe.Bytes.writeCells` the shell proof uses: it is the cells one by
one (`writeCells_snoc`), it ends 24 bytes per byte further on (`writeCells_addr`), and
it changes no byte outside `[addr, addr + 24 n)` (`writeCells_outside`). A store's bytes
depend only on the bytes it stores into (`write_bytes_congr`), so the process's memory,
whatever its permissions, follows the model's. -/

set_option autoImplicit false

namespace IxCC.X86.Exe.Bytes

open IxCC.X86
open IxCC.X86.Exe.Process

/-- A store's bytes do not depend on the permissions. -/
theorem write_bytes_perm (m : Memory) (R W : Word → Bool) (w : Width) (a v : Word) :
    ((⟨m.bytes, R, W⟩ : Memory).write w a v).bytes = (m.write w a v).bytes :=
  (congrArg Memory.bytes (ByteAgree.writeLittle_withPerms (R := R) (W := W) m a v w.bytes) : _)

/-- A store into memories with the same bytes gives the same bytes. -/
theorem write_bytes_congr {m m' : Memory} (h : m.bytes = m'.bytes) (w : Width) (a v : Word) :
    (m.write w a v).bytes = (m'.write w a v).bytes := by
  rw [← write_bytes_perm m (fun _ => true) (fun _ => true), ← write_bytes_perm m' (fun _ => true) (fun _ => true), h]

/-- One cell at `addr`: the header, the byte's word and the tail. -/
def cellBytes (m : Word → UInt8) (addr tail : Word) (b : UInt8) : Word → UInt8 :=
  ((((⟨m, fun _ => true, fun _ => true⟩ : Memory).write .w64 addr consHeader).write .w64 (addr + 8)
    (byteWord b)).write .w64 (addr + 16) tail).bytes

theorem writeCells_nil (m : Word → UInt8) (addr tail : Word) :
    writeCells m addr tail [] = (m, addr, tail) := rfl

theorem writeCells_cons (m : Word → UInt8) (addr tail : Word) (b : UInt8) (rest : List UInt8) :
    writeCells m addr tail (b :: rest) = writeCells (cellBytes m addr tail b) (addr + 24) addr rest := rfl

/-- `writeCells` is the cells one by one. -/
theorem writeCells_snoc : ∀ (l : List UInt8) (m : Word → UInt8) (addr tail : Word) (b : UInt8),
    writeCells m addr tail (l ++ [b]) =
      (cellBytes (writeCells m addr tail l).1 (writeCells m addr tail l).2.1 (writeCells m addr tail l).2.2 b,
        (writeCells m addr tail l).2.1 + 24, (writeCells m addr tail l).2.1)
  | [], _, _, _, _ => rfl
  | x :: l, m, addr, tail, b => by
    show writeCells (cellBytes m addr tail x) (addr + 24) addr (l ++ [b]) = _
    rw [writeCells_snoc l]
    rfl

/-- The next free address: 24 bytes per byte on. -/
theorem writeCells_addr : ∀ (l : List UInt8) (m : Word → UInt8) (addr tail : Word),
    (writeCells m addr tail l).2.1 = addr + UInt64.ofNat (24 * l.length)
  | [], _, addr, _ => by
    show addr = addr + UInt64.ofNat 0
    simp
  | x :: l, m, addr, tail => by
    show (writeCells (cellBytes m addr tail x) (addr + 24) addr l).2.1 = _
    rw [writeCells_addr l, UInt64.add_assoc, show (24 : Word) = UInt64.ofNat 24 from rfl, ← UInt64.ofNat_add]
    exact congrArg (addr + ·) (congrArg UInt64.ofNat (by simp [List.length_cons]; omega))

/-- The list's word: the last cell written (the tail when nothing is). -/
theorem writeCells_head : ∀ (l : List UInt8) (m : Word → UInt8) (addr tail : Word), l ≠ [] →
    (writeCells m addr tail l).2.2 = addr + UInt64.ofNat (24 * (l.length - 1))
  | [], _, _, _, h => absurd rfl h
  | [x], m, addr, tail, _ => by
    rw [writeCells_cons, writeCells_nil]
    simp
  | x :: y :: l, m, addr, tail, _ => by
    rw [writeCells_cons]
    rw [writeCells_head (y :: l) _ _ _ (List.cons_ne_nil _ _), UInt64.add_assoc,
      show (24 : Word) = UInt64.ofNat 24 from rfl, ← UInt64.ofNat_add]
    exact congrArg (addr + ·) (congrArg UInt64.ofNat (by simp [List.length_cons]; omega))

private theorem add_ofNat_assoc (a : Word) (i j : Nat) :
    a + UInt64.ofNat i + UInt64.ofNat j = a + UInt64.ofNat (i + j) := by
  rw [UInt64.add_assoc, ← UInt64.ofNat_add]

/-- A cell changes no byte outside its 24. -/
theorem cellBytes_outside {m : Word → UInt8} {addr tail : Word} {b : UInt8} {a : Word}
    (h : ∀ j < 24, a ≠ addr + UInt64.ofNat j) : cellBytes m addr tail b a = m a := by
  unfold cellBytes
  rw [write_bytes_apart, write_bytes_apart, write_bytes_apart]
  · intro j hj heq
    exact h j (by simp [Width.bytes] at hj; omega) heq
  · intro j hj heq
    refine h (8 + j) (by simp [Width.bytes] at hj; omega) ?_
    rw [heq, show (8 : Word) = UInt64.ofNat 8 from rfl, add_ofNat_assoc]
  · intro j hj heq
    refine h (16 + j) (by simp [Width.bytes] at hj; omega) ?_
    rw [heq, show (16 : Word) = UInt64.ofNat 16 from rfl, add_ofNat_assoc]

/-- `writeCells` changes no byte outside `[addr, addr + 24 n)`. -/
theorem writeCells_outside : ∀ (l : List UInt8) (m : Word → UInt8) (addr tail : Word) (a : Word),
    (∀ j < 24 * l.length, a ≠ addr + UInt64.ofNat j) → (writeCells m addr tail l).1 a = m a
  | [], _, _, _, _, _ => rfl
  | x :: l, m, addr, tail, a, h => by
    show (writeCells (cellBytes m addr tail x) (addr + 24) addr l).1 a = _
    rw [writeCells_outside l _ _ _ a (fun j hj heq => h (24 + j) (by simp [List.length_cons]; omega)
      (by rw [heq, show (24 : Word) = UInt64.ofNat 24 from rfl, add_ofNat_assoc]))]
    exact cellBytes_outside (fun j hj => h j (by simp [List.length_cons]; omega))

end IxCC.X86.Exe.Bytes
