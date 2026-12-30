import IxCC.X86.IxMP.Emit
import IxMP.Mpn.Work

/-!
# Certified IxMP Assembly Kernels: Compile-Time Guards & Golden Vector Generator (`IxCCTests.IxMP.AsmKernels`)

1. Compile-time `#guard` checks on both emitted relocatable ELF64 objects (`ixmp_kernels_modern.o`
   and `ixmp_kernels_avx512.o`): exact symbol counts (`10 + 6 = 16`), zero relocations, 16-byte
   aligned symbol entry offsets resolved via `ELF.symbol?`, and non-empty `.text` / ELF bytes.
2. CLI entry point `main [outDir]` writing `ixmp_kernels_modern.o`, `ixmp_kernels_avx512.o`, and
   `golden_vectors.txt` (pure-Lean `IxMP.Mpn.{Work, NttFast}` golden outputs across edge values
   `0`, `1`, `q-1`, `q`, `2q-1`, `2^64-1`, odd/even lengths, all 3 Proth primes `q1, q2, q3`, and
   PRNG seeds) for 100% bit-exact live hardware differential testing of all 16 kernels.
-/

set_option autoImplicit false

namespace IxCCTests.IxMP.AsmKernels

open IxCC.X86
open IxCC.X86.IxMP.Emit
open IxMP.Mpn
open IxMP.Mpn.NttFast

/-! ## 1. Compile-Time ELF Bundle & Symbol Resolution Guards -/

#guard ixmpKernelsModernElf.size > 0
#guard ixmpKernelsAvx512Elf.size > 0
#guard ixmpKernelsModernInput.encoded.relocations.size == 0
#guard ixmpKernelsAvx512Input.encoded.relocations.size == 0
#guard ixmpKernelsModernInput.encoded.blockOffsets.size == 10
#guard ixmpKernelsAvx512Input.encoded.blockOffsets.size == 6

private def modernExpectedSymbols : List String :=
  [ "ixmp_add_n", "ixmp_sub_n", "ixmp_addmul1_adx", "ixmp_addmul2_adx",
    "ixmp_ntt_pointwise_mul_scalar", "ixmp_ntt_pointwise_sqr_scalar",
    "ixmp_ntt_dif_last2_scalar", "ixmp_ntt_dit_first2_scalar",
    "ixmp_ntt_dif_r4_scalar", "ixmp_ntt_dit_r4_scalar" ]

private def avx512ExpectedSymbols : List String :=
  [ "ixmp_ntt_pointwise_mul_avx512", "ixmp_ntt_pointwise_sqr_avx512",
    "ixmp_ntt_dif_last2_avx512", "ixmp_ntt_dit_first2_avx512",
    "ixmp_ntt_dif_r4_avx512", "ixmp_ntt_dit_r4_avx512" ]

private def symbolAligned (elf : ByteArray) (sym : String) : Bool :=
  match ELF.symbol? elf sym with
  | some off => off % 16 == 0
  | none => false

#guard modernExpectedSymbols.all (symbolAligned ixmpKernelsModernElf)
#guard avx512ExpectedSymbols.all (symbolAligned ixmpKernelsAvx512Elf)
#guard (ELF.checkTextNoDeniedControl [] ixmpKernelsModernInput.encoded.text).isOk

/-! ## 2. Deterministic Golden Test-Vector Helpers (Pure Lean, Zero `partial`) -/

private def hexDigit (n : Nat) : Char :=
  match n % 16 with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

private def u64Hex (x : UInt64) : String :=
  let rec go : Nat → List Char → String
    | 0, acc => String.ofList acc
    | k + 1, acc =>
        let nib := ((x >>> UInt64.ofNat (4 * k)) &&& 0xf).toNat
        go k (acc ++ [hexDigit nib])
  go 16 []

private def hexList (a : Array UInt64) : String :=
  String.intercalate " " (a.toList.map u64Hex)

private def lcgNext (s : UInt64) : UInt64 :=
  s * 6364136223846793005 + 1442695040888963407

private def genFullArray (n : Nat) (kind : Nat) (seed0 : UInt64) : Array UInt64 × UInt64 :=
  let rec go : Nat → UInt64 → Array UInt64 → Array UInt64 × UInt64
    | 0, s, acc => (acc, s)
    | k + 1, s, acc =>
        let s' := lcgNext s
        let v : UInt64 := match kind with
          | 0 => 0
          | 1 => 0xffffffffffffffff
          | 2 => if k % 2 == 0 then 0xffffffffffffffff else 0
          | 3 => if k == 0 then 1 else 0
          | _ => s'
        go k s' (acc.push v)
  go n seed0 (Array.emptyWithCapacity n)

private def mod2Q (q2 x : UInt64) : UInt64 :=
  UInt64.ofNat (x.toNat % q2.toNat)

private def genNttArray (q q2 : UInt64) (n : Nat) (kind : Nat) (seed0 : UInt64) :
    Array UInt64 × UInt64 :=
  let rec go : Nat → UInt64 → Array UInt64 → Array UInt64 × UInt64
    | 0, s, acc => (acc, s)
    | k + 1, s, acc =>
        let s' := lcgNext s
        let v : UInt64 := match kind with
          | 0 => 0
          | 1 => q - 1
          | 2 => q2 - 1
          | 3 =>
              match k % 5 with
              | 0 => 0
              | 1 => 1
              | 2 => q - 1
              | 3 => q
              | _ => q2 - 1
          | _ => mod2Q q2 s'
        go k s' (acc.push v)
  go n seed0 (Array.emptyWithCapacity n)

private structure PrimeSpec where
  name : String
  q : UInt64
  q2 : UInt64
  J : UInt64
  Jq : UInt64
  iJ : UInt64
  iJq : UInt64
  qInv : UInt64
  qNorm : UInt64
  qRecip : UInt64
  w32 : UInt64

private def allPrimes : List PrimeSpec :=
  [ { name := "q1", q := q1, q2 := q1_2, J := J1, Jq := J1q, iJ := iJ1, iJq := iJ1q,
      qInv := q1Inv, qNorm := q1Norm, qRecip := q1Recip, w32 := w1 }
  , { name := "q2", q := q2, q2 := q2_2, J := J2, Jq := J2q, iJ := iJ2, iJq := iJ2q,
      qInv := q2Inv, qNorm := q2Norm, qRecip := q2Recip, w32 := w2 }
  , { name := "q3", q := q3, q2 := q3_2, J := J3, Jq := J3q, iJ := iJ3, iJq := iJ3q,
      qInv := q3Inv, qNorm := q3Norm, qRecip := q3Recip, w32 := w3 } ]

private def emitLimbVectors (out : IO.FS.Handle) : IO Nat := do
  let mut count : Nat := 0
  let mut seed : UInt64 := 0x123456789abcdef1
  let lens : List Nat := [0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 32, 64, 129]
  -- ADD_N and SUB_N
  for n in lens do
    for (ka, kb) in [(0, 0), (1, 1), (1, 3), (0, 3), (2, 2), (4, 4)] do
      let (a, s1) := genFullArray n ka seed
      let (b, s2) := genFullArray n kb s1
      seed := s2
      -- Pure Lean Work.addW on w = dst(n+1) ++ a(n) ++ b(n)
      let w0 := Array.replicate (n + 1) (0 : UInt64) ++ a ++ b
      let wAdd := addW w0 0 (n + 1) (2 * n + 1) (2 * n + 1) 0
      let addDst := wAdd.extract 0 n
      let addCarry := wAdd[n]!
      out.putStrLn s!"ADD_N {n} {u64Hex addCarry}"
      out.putStrLn (hexList a)
      out.putStrLn (hexList b)
      out.putStrLn (hexList addDst)
      let wSub := subW w0 0 (n + 1) (2 * n + 1) (2 * n + 1) 0
      let subDst := wSub.extract 0 n
      let subBorrow := wSub[n]!
      out.putStrLn s!"SUB_N {n} {u64Hex subBorrow}"
      out.putStrLn (hexList a)
      out.putStrLn (hexList b)
      out.putStrLn (hexList subDst)
      count := count + 2
  -- ADDMUL1 and ADDMUL2
  let m1s : List UInt64 := [0, 1, 0xffffffffffffffff, 0x8000000000000001, 0x9e3779b97f4a7c15]
  for n in lens do
    for kind in [0, 1, 2, 4] do
      let (dstIn, s1) := genFullArray n kind seed
      let (a, s2) := genFullArray n kind s1
      seed := s2
      for m in m1s do
        let w0 := dstIn.push 0 ++ a
        let wRes := addMulRowW w0 0 (n + 1) (2 * n + 1) m 0
        let dstOut := wRes.extract 0 n
        let carry := wRes[n]!
        out.putStrLn s!"ADDMUL1 {n} {u64Hex m} {u64Hex carry}"
        out.putStrLn (hexList dstIn)
        out.putStrLn (hexList a)
        out.putStrLn (hexList dstOut)
        count := count + 1
  let m2s : List (UInt64 × UInt64) :=
    [ (0, 0), (1, 0), (0, 1), (0xffffffffffffffff, 0xffffffffffffffff),
      (0xffffffffffffffff, 0), (0, 0xffffffffffffffff),
      (0x9e3779b97f4a7c15, 0xbf58476d1ce4e5b9) ]
  for n in lens do
    for kind in [0, 1, 2, 4] do
      let (dstIn, s1) := genFullArray (n + 2) kind seed
      let (a, s2) := genFullArray n kind s1
      seed := s2
      for (m0, m1) in m2s do
        let w0 := dstIn ++ a
        let wRes := addMul2RowW w0 0 (n + 2) (2 * n + 2) m0 m1 0 0
        let dstOut := wRes.extract 0 (n + 2)
        out.putStrLn s!"ADDMUL2 {n} {u64Hex m0} {u64Hex m1}"
        out.putStrLn (hexList dstIn)
        out.putStrLn (hexList a)
        out.putStrLn (hexList dstOut)
        count := count + 1
  pure count

private def emitNttPointwiseAndLast2Vectors (out : IO.FS.Handle) : IO Nat := do
  let mut count : Nat := 0
  let mut seed : UInt64 := 0xfeedfacecafebeef
  let pwLens : List Nat := [0, 1, 2, 3, 7, 8, 9, 15, 16, 17, 31, 32, 65]
  let l2Lens : List Nat := [0, 1, 2, 3, 7, 8, 9, 15, 16, 17, 33]
  for p in allPrimes do
    for rem in pwLens do
      for kind in [0, 1, 2, 3, 4] do
        let (b1, s1) := genNttArray p.q p.q2 rem kind seed
        let (b2, s2) := genNttArray p.q p.q2 rem (if kind == 4 then 4 else 3) s1
        seed := s2
        if h : rem ≤ b1.size ∧ rem ≤ b2.size then
          let expMul := pointwiseMulQLoop p.q p.qInv b1 b2 0 rem (by omega) (by omega)
          out.putStrLn s!"PW_MUL {rem} {u64Hex p.q} {u64Hex p.qInv}"
          out.putStrLn (hexList b1)
          out.putStrLn (hexList b2)
          out.putStrLn (hexList expMul)
          let expSqr := pointwiseSqrQLoop p.q p.qInv b1 0 rem (by omega)
          out.putStrLn s!"PW_SQR {rem} {u64Hex p.q} {u64Hex p.qInv}"
          out.putStrLn (hexList b1)
          out.putStrLn (hexList expSqr)
          count := count + 2
    for rem in l2Lens do
      for kind in [0, 1, 2, 3, 4] do
        let (buf, s1) := genNttArray p.q p.q2 (4 * rem) kind seed
        seed := s1
        if h : 4 * rem ≤ buf.size then
          let expDif := difFwdLast2 p.q p.q2 p.J p.Jq buf 0 rem (by omega)
          out.putStrLn s!"DIF_LAST2 {rem} {u64Hex p.q} {u64Hex p.q2} {u64Hex p.J} {u64Hex p.Jq}"
          out.putStrLn (hexList buf)
          out.putStrLn (hexList expDif)
          let expDit := ditInvFirst2 p.q p.q2 p.iJ p.iJq buf 0 rem (by omega)
          out.putStrLn s!"DIT_FIRST2 {rem} {u64Hex p.q} {u64Hex p.q2} {u64Hex p.iJ} {u64Hex p.iJq}"
          out.putStrLn (hexList buf)
          out.putStrLn (hexList expDit)
          count := count + 2
  pure count

private def emitNttR4Vectors (out : IO.FS.Handle) : IO Nat := do
  let mut count : Nat := 0
  let mut seed : UInt64 := 0x0123456789abcdef
  -- (k, n = 2^k, stages (m, step2)) covering all valid radix-4 stages and partial/full rem
  let configs : List (Nat × Nat × List (Nat × Nat)) :=
    [ (4, 16, [(4, 2)])
    , (5, 32, [(8, 2), (4, 4)])
    , (6, 64, [(16, 2), (4, 8)])
    , (8, 256, [(64, 2), (16, 8), (4, 32)]) ]
  for p in allPrimes do
    for (k, n, stages) in configs do
      let root := sqrNShoup p.q p.qNorm p.qRecip p.w32 (32 - k)
      let pows := buildPows p.q p.qNorm p.qRecip root (n / 2)
      let twoN := 2 * n
      for (m, step2) in stages do
        let rems := ([0, 1, 3, 7, 8, 9, 15, m - 1].filter (· < m)).eraseDups
        for rem in rems do
          for kind in [0, 1, 2, 3, 4] do
            let (buf, s1) := genNttArray p.q p.q2 (4 * m) kind seed
            seed := s1
            let j0 : Nat := 1
            let idx : Nat := step2
            if h : 2 ≤ step2 ∧ j0 + 3 * m + rem ≤ buf.size ∧ 3 * (idx + rem * step2) ≤ pows.size ∧
                   twoN ≤ pows.size ∧ 3 * (idx + rem * step2) ≤ twoN ∧ 2 ≤ idx then
              let expDif := difFwdR4Inner p.q p.q2 p.J p.Jq buf pows m j0 idx step2 rem
                h.1 h.2.1 h.2.2.1
              out.putStrLn s!"DIF_R4 {m} {j0} {idx} {step2} {rem} {pows.size} {buf.size} {u64Hex p.q} {u64Hex p.q2} {u64Hex p.J} {u64Hex p.Jq}"
              out.putStrLn (hexList pows)
              out.putStrLn (hexList buf)
              out.putStrLn (hexList expDif)
              let expDit := ditInvR4Inner p.q p.q2 p.iJ p.iJq buf pows twoN m j0 idx step2 rem
                h.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
              out.putStrLn s!"DIT_R4 {twoN} {m} {j0} {idx} {step2} {rem} {pows.size} {buf.size} {u64Hex p.q} {u64Hex p.q2} {u64Hex p.iJ} {u64Hex p.iJq}"
              out.putStrLn (hexList pows)
              out.putStrLn (hexList buf)
              out.putStrLn (hexList expDit)
              count := count + 2
  pure count

end IxCCTests.IxMP.AsmKernels

open IxCC.X86.IxMP.Emit in
def main (args : List String) : IO Unit := do
  let outDir : System.FilePath := match args with
    | dir :: _ => dir
    | [] => "."
  IO.FS.createDirAll outDir
  IO.FS.writeBinFile (outDir / "ixmp_kernels_modern.o") ixmpKernelsModernElf
  IO.FS.writeBinFile (outDir / "ixmp_kernels_avx512.o") ixmpKernelsAvx512Elf
  let vecPath := outDir / "golden_vectors.txt"
  let handle ← IO.FS.Handle.mk vecPath .write
  let c1 ← IxCCTests.IxMP.AsmKernels.emitLimbVectors handle
  let c2 ← IxCCTests.IxMP.AsmKernels.emitNttPointwiseAndLast2Vectors handle
  let c3 ← IxCCTests.IxMP.AsmKernels.emitNttR4Vectors handle
  handle.flush
  IO.println s!"Emitted ixmp_kernels_modern.o ({ixmpKernelsModernElf.size} B, 10 syms), ixmp_kernels_avx512.o ({ixmpKernelsAvx512Elf.size} B, 6 syms), and {c1 + c2 + c3} golden vectors ({c1} limb, {c2} pw/l2, {c3} r4)."
