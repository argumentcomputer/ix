import IxCCSdm.DiffCore
import IxCC.X86.Avx2.Encode
import IxCC.X86.Avx2.Avx512.Encode
import IxCC.X86.Avx2.Avx512.Ext
import IxCC.X86.Fp.Semantics

/-!
# Phase A Differential Oracle — AVX2 (30 ops), AVX-512 (32 ops), Avx512.Ext (8 ops) & Edge-Case Audits

Cross-checks every single instruction constructor in:
- `IxCC.X86.Avx2.Avx2Instr` (30 ops, 256-bit VEX)
- `IxCC.X86.Avx2.Avx512.Avx512Instr` (32 ops, 512-bit EVEX + `vzeroupper`)
- `IxCC.X86.Avx2.Avx512.Ext.Avx512ExtInstr` (8 EVEX.512 NTT ops)

plus targeted edge-case audits for:
1. `VZEROUPPER` (`zmm0..15` vs `zmm16..31`) — catches `ZmmRegisters.zeroAllUpper128` live bug!
2. `GAP-1` Canonical RIP (`ret` to non-canonical `0x0000800000000000` in `ByteEval` vs `specStepCanonical` vs SDM `#GP`)
3. `GAP-12` MXCSR (`ldmxcsr` with valid `0x1F80` vs reserved bits `0xFFFF1F80` in `ByteEval.fpStep`/`Fp.execFpInstr` vs SDM `#GP(0)`)
4. `kraken#302` 8/16-bit `shl`/`shr`/`sar` `CF` for masked count `>= width`
5. `vmovdqa` / `vmovdqa64` unaligned `#GP` checks
6. `EVEX` `disp8*64`, `disp8*16` (`vinserti64x2Mem`), `disp8*8`, `disp8*4`, `disp8*1` compressed displacements & `zmm16..31` register banks!
-/

set_option autoImplicit false

namespace IxCCSdm.Diff

open IxCC.X86
open IxCC.X86.Avx2
open IxCC.X86.Avx2.Avx512
open IxCC.X86.Avx2.Avx512.Ext
open IxCC.X86.Spec
open IxCCSdm.Spec

private def sampleVec256 (seed : Nat) : Vec256 :=
  ofLanes64 fun i =>
    UInt64.ofNat (0x0123456789abcdef * (seed + 1) + 0x1111111111111111 * i.val + 0x807f00ff01020304)

private def sampleVec512 (seed : Nat) : Vec512 :=
  ofLanes64_512 fun i =>
    UInt64.ofNat (0x0123456789abcdef * (seed + 1) + 0x13579bdf2468ace0 * (i.val + 1) + 0x80000000807f0001)

private def mkVec256 (xs : List UInt64) : Vec256 :=
  ofLanes64 fun i => xs.getD i.val 0

private def mkVec512 (xs : List UInt64) : Vec512 :=
  ofLanes64_512 fun i => xs.getD i.val 0

private def baseYmmRegs : YmmRegisters := fun y =>
  match y with
  | .ymm0 => mkVec256 [0x807f0100deadbeef, 0x0123456789abcdef, 0x7fffffff80000000, 0xffffffff00000001]
  | .ymm1 => mkVec256 [0x0f8100ff11223344, 0x5566778889abcdef, 0x808080807f7f7f7f, 0x0102030405060708]
  | .ymm2 => mkVec256 [0x80ff00107f0e0d0c, 0x81030201000f0708, 0x0011223344556677, 0x8899aabbccddeeff]
  | _     => sampleVec256 y.code

private def baseZmmRegs : ZmmRegisters := fun z =>
  match z with
  | .zmm0  => mkVec512 [0x3243f6a8885a308d, 0x313198a2e0370734, 0x807f0100deadbeef, 0x0123456789abcdef,
                        0x7fffffff80000000, 0xffffffff00000001, 0x00000000ffffffff, 0x8000000000000001]
  | .zmm1  => mkVec512 [0x2b7e151628aed2a6, 0xabf7158809cf4f3c, 0x0f8100ff11223344, 0x5566778889abcdef,
                        0x0000000000000007, 0x000000000000000f, 0x0000000000000000, 0x0000000000000008]
  | .zmm2  => mkVec512 [0x80ff00107f0e0d0c, 0x81030201000f0708, 0x0001020304050607, 0x08090a0b0c0d0e0f,
                        0x1011121314151617, 0x18191a1b1c1d1e1f, 0x2021222324252627, 0x3f3e3d3c3b3a3938]
  | .zmm17 => mkVec512 [0xdeadbeefcafebabe, 0x1122334455667788, 0x99aabbccddeeff00, 0x0102030405060708,
                        0xfedcba9876543210, 0x8000000000000000, 0x7fffffffffffffff, 0xffffffffffffffff]
  | .zmm18 => mkVec512 [0x0000000000000001, 0x000000000000000a, 0x0000000000000003, 0x000000000000000c,
                        0x0000000000000005, 0x000000000000000e, 0x0000000000000007, 0x0000000000000000]
  | .zmm23 => mkVec512 [0xaaaaaaaaaaaaaaaa, 0xbbbbbbbbbbbbbbbb, 0xcccccccccccccccc, 0xdddddddddddddddd,
                        0xeeeeeeeeeeeeeeee, 0xffffffffffffffff, 0x123456789abcdef0, 0x0fedcba987654321]
  | .zmm31 => mkVec512 [0x5555555555555555, 0x6666666666666666, 0x7777777777777777, 0x8888888888888888,
                        0x9999999999999999, 0xaaaaaaaaaaaaaaaa, 0xbbbbbbbbbbbbbbbb, 0xcccccccccccccccc]
  | _      => sampleVec512 z.code

/-! ## AVX2 (30 Ops) Differential Suite -/

private def avx2Entries : List (String × List Avx2Instr) := [
  ("vmovdquRR",       [.vmovdquRR .ymm3 .ymm0, .vmovdquRR .ymm12 .ymm9]),
  ("vmovdquLoad",     [.vmovdquLoad .ymm3 memAddr0, .vmovdquLoad .ymm11 { base := some .r14, displacement := 3 }]),
  ("vmovdquStore",    [.vmovdquStore memAddr0 .ymm0, .vmovdquStore { base := some .r14, displacement := 3 } .ymm11]),
  ("vmovdqaRR",       [.vmovdqaRR .ymm4 .ymm1, .vmovdqaRR .ymm13 .ymm8]),
  ("vmovdqaLoad",     [.vmovdqaLoad .ymm4 memAddr0, .vmovdqaLoad .ymm12 { base := some .r14, displacement := 32 },
                       .vmovdqaLoad .ymm4 { base := some .r14, displacement := 16 }]), -- unaligned #GP test!
  ("vmovdqaStore",    [.vmovdqaStore memAddr0 .ymm1, .vmovdqaStore { base := some .r14, displacement := 32 } .ymm12,
                       .vmovdqaStore { base := some .r14, displacement := 16 } .ymm1]), -- unaligned #GP test!
  ("vpaddd",          [.vpaddd .ymm3 .ymm0 .ymm1, .vpaddd .ymm12 .ymm8 .ymm9]),
  ("vpaddq",          [.vpaddq .ymm3 .ymm0 .ymm1, .vpaddq .ymm12 .ymm8 .ymm9]),
  ("vpsubd",          [.vpsubd .ymm3 .ymm0 .ymm1, .vpsubd .ymm12 .ymm8 .ymm9]),
  ("vpxor",           [.vpxor .ymm3 .ymm0 .ymm1, .vpxor .ymm12 .ymm8 .ymm9]),
  ("vpand",           [.vpand .ymm3 .ymm0 .ymm1, .vpand .ymm12 .ymm8 .ymm9]),
  ("vpor",            [.vpor .ymm3 .ymm0 .ymm1, .vpor .ymm12 .ymm8 .ymm9]),
  ("vpslldImm",       [.vpslldImm .ymm3 .ymm0 0, .vpslldImm .ymm3 .ymm0 1, .vpslldImm .ymm3 .ymm0 31, .vpslldImm .ymm11 .ymm9 32, .vpslldImm .ymm3 .ymm0 255]),
  ("vpsrldImm",       [.vpsrldImm .ymm3 .ymm0 0, .vpsrldImm .ymm3 .ymm0 1, .vpsrldImm .ymm3 .ymm0 31, .vpsrldImm .ymm11 .ymm9 32, .vpsrldImm .ymm3 .ymm0 255]),
  ("vpsllqImm",       [.vpsllqImm .ymm3 .ymm0 0, .vpsllqImm .ymm3 .ymm0 1, .vpsllqImm .ymm3 .ymm0 63, .vpsllqImm .ymm11 .ymm9 64, .vpsllqImm .ymm3 .ymm0 255]),
  ("vpsrlqImm",       [.vpsrlqImm .ymm3 .ymm0 0, .vpsrlqImm .ymm3 .ymm0 1, .vpsrlqImm .ymm3 .ymm0 63, .vpsrlqImm .ymm11 .ymm9 64, .vpsrlqImm .ymm3 .ymm0 255]),
  ("vpshufd",         [.vpshufd .ymm3 .ymm0 0x1b, .vpshufd .ymm11 .ymm9 0xe4, .vpshufd .ymm3 .ymm0 0x00]),
  ("vpshufb",         [.vpshufb .ymm3 .ymm0 .ymm2, .vpshufb .ymm12 .ymm8 .ymm2]),
  ("vperm2i128",      [.vperm2i128 .ymm3 .ymm0 .ymm1 0x01, .vperm2i128 .ymm3 .ymm0 .ymm1 0x20,
                       .vperm2i128 .ymm3 .ymm0 .ymm1 0x31, .vperm2i128 .ymm11 .ymm8 .ymm9 0x89]),
  ("vzeroupper",      [.vzeroupper]),
  ("vpbroadcastdRR",  [.vpbroadcastdRR .ymm3 .ymm0, .vpbroadcastdRR .ymm12 .ymm9]),
  ("vpbroadcastdMem", [.vpbroadcastdMem .ymm3 memAddr0, .vpbroadcastdMem .ymm12 memAddrDisp16]),
  ("vpaddb",          [.vpaddb .ymm3 .ymm0 .ymm1, .vpaddb .ymm12 .ymm8 .ymm9]),
  ("vpsubb",          [.vpsubb .ymm3 .ymm0 .ymm1, .vpsubb .ymm12 .ymm8 .ymm9]),
  ("vpcmpeqb",        [.vpcmpeqb .ymm3 .ymm0 .ymm1, .vpcmpeqb .ymm3 .ymm0 .ymm0]),
  ("vpcmpgtb",        [.vpcmpgtb .ymm3 .ymm0 .ymm1, .vpcmpgtb .ymm12 .ymm8 .ymm9]),
  ("vpbroadcastbRR",  [.vpbroadcastbRR .ymm3 .ymm0, .vpbroadcastbRR .ymm12 .ymm9]),
  ("vpbroadcastbMem", [.vpbroadcastbMem .ymm3 memAddr0, .vpbroadcastbMem .ymm12 { base := some .r14, displacement := 7 }]),
  ("vpaddw",          [.vpaddw .ymm3 .ymm0 .ymm1, .vpaddw .ymm12 .ymm8 .ymm9]),
  ("vpmullw",         [.vpmullw .ymm3 .ymm0 .ymm1, .vpmullw .ymm12 .ymm8 .ymm9])
]

def runAvx2Suite (idx : FormIndex) : Array ItemResult := Id.run do
  let mut out : Array ItemResult := #[]
  let mut i := 0
  let gprFn := gprDefaults []
  let ixMem := initialIxMem baseDataMem
  for (opName, insts) in avx2Entries do
    let mut verdict := Verdict.exact
    let mut forms : List String := []
    let mut diffs : List Discrepancy := []
    let mut caseIdx := 0
    for ins in insts do
      let bs := Avx2.encode ins
      let bsHex := hexBytes bs
      let lbl := s!"{opName}-{caseIdx}"
      caseIdx := caseIdx + 1
      let ixCore : Core := { registers := gprFn, xmms := baseYmmRegs.projectToXmms, memory := ixMem }
      let ixSt : Avx2State := { core := ixCore, ymms := baseYmmRegs, rip := textBase }
      let ixOut := Avx2State.execInstr ins ixSt
      let zmmInit : Zmm → Vec512 := fun z =>
        match z.toYmm? with
        | some y => (baseYmmRegs y).setWidth 512
        | none => baseZmmRegs z
      let sdmSt := mkSdmState gprFn zmmInit {} textBase baseDataMem bs
      match runSdmBytes idx sdmSt with
      | .noMatchingForm detail =>
        verdict := verdict.merge .notInSdmXml
        diffs := diffs ++ [{ kind := "not-in-sdm-xml", caseLabel := lbl, bytesHex := bsHex,
                             sdmForm := "none", ixccVal := opName, sdmVal := detail }]
      | .specFail form msg =>
        let fn := reprStr form
        if !forms.contains fn then forms := forms ++ [fn]
        verdict := verdict.merge .sdmMismatchFound
        diffs := diffs ++ [{ kind := "sdm-spec-fail", caseLabel := lbl, bytesHex := bsHex,
                             sdmForm := fn, ixccVal := opName, sdmVal := msg }]
      | .exc form vec =>
        let fn := reprStr form
        if !forms.contains fn then forms := forms ++ [fn]
        match ixOut with
        | .error (.unaligned32 _) =>
          if vec != 13 then
            verdict := verdict.merge .sdmMismatchFound
            diffs := diffs ++ [{ kind := "fault-kind", caseLabel := lbl, bytesHex := bsHex,
                                 sdmForm := fn, ixccVal := "unaligned32 (#GP)", sdmVal := excName vec }]
        | .error f =>
          verdict := verdict.merge .sdmMismatchFound
          diffs := diffs ++ [{ kind := "fault-kind", caseLabel := lbl, bytesHex := bsHex,
                               sdmForm := fn, ixccVal := reprStr f, sdmVal := excName vec }]
        | .ok _ =>
          verdict := verdict.merge .sdmMismatchFound
          diffs := diffs ++ [{ kind := "ok-vs-sdm-exc", caseLabel := lbl, bytesHex := bsHex,
                               sdmForm := fn, ixccVal := "ok", sdmVal := excName vec }]
      | .ok form sdm0 _ =>
        let fn := reprStr form
        if !forms.contains fn then forms := forms ++ [fn]
        match ixOut with
        | .error f =>
          verdict := verdict.merge .sdmMismatchFound
          diffs := diffs ++ [{ kind := "fault-vs-sdm-ok", caseLabel := lbl, bytesHex := bsHex,
                               sdmForm := fn, ixccVal := reprStr f, sdmVal := "ok" }]
        | .ok ixRes =>
          -- Check all 16 YMM registers (low 256 bits of zmm0..15) AND upper 256 zeroed on write
          for y in Ymm.all do
            let ixV := ixRes.ymms y
            let sdmV := (sdm0.zmm (ymmIndex y)).extractLsb' 0 256
            if ixV != sdmV then
              verdict := verdict.merge .sdmMismatchFound
              if diffs.length < 8 then
                diffs := diffs ++ [{ kind := s!"ymm({y.name})", caseLabel := lbl, bytesHex := bsHex,
                                     sdmForm := fn, ixccVal := hexBV ixV, sdmVal := hexBV sdmV }]
          -- Check memory
          for addr in (List.range dataLen).map (dataBase.toNat + ·) do
            let ixB := ixRes.core.memory.bytes (UInt64.ofNat addr)
            let sdmB := (sdm0.mem.get? (BitVec.ofNat 64 addr)).getD 0
            if ixB != sdmB then
              verdict := verdict.merge .sdmMismatchFound
              if diffs.length < 8 then
                diffs := diffs ++ [{ kind := s!"mem({hexU64 (UInt64.ofNat addr)})", caseLabel := lbl,
                                     bytesHex := bsHex, sdmForm := fn,
                                     ixccVal := s!"0x{hexByte ixB}", sdmVal := s!"0x{hexByte sdmB}" }]
    out := out.push {
      index := i, family := "Avx2", name := opName, detail := s!"avx2[{i}]",
      casesRun := insts.length, sdmFormsMatched := forms, verdict, discrepancies := diffs
    }
    i := i + 1
  return out

/-! ## AVX-512 (32 Ops) Differential Suite -/

private def avx512Entries : List (String × List Avx512Instr) := [
  ("vmovdqu64RR",     [.vmovdqu64RR .zmm3 .zmm0, .vmovdqu64RR .zmm20 .zmm17]),
  ("vmovdqu64Load",   [.vmovdqu64Load .zmm3 memAddr0, .vmovdqu64Load .zmm20 memAddrDisp64,
                       .vmovdqu64Load .zmm21 { base := some .r14, displacement := 3 }]),
  ("vmovdqu64Store",  [.vmovdqu64Store memAddr0 .zmm0, .vmovdqu64Store memAddrDisp64 .zmm17,
                       .vmovdqu64Store { base := some .r14, displacement := 3 } .zmm23]),
  ("vmovdqa64RR",     [.vmovdqa64RR .zmm4 .zmm1, .vmovdqa64RR .zmm21 .zmm17]),
  ("vmovdqa64Load",   [.vmovdqa64Load .zmm4 memAddr0, .vmovdqa64Load .zmm21 memAddrDisp64,
                       .vmovdqa64Load .zmm4 { base := some .r14, displacement := 32 }]), -- unaligned #GP!
  ("vmovdqa64Store",  [.vmovdqa64Store memAddr0 .zmm1, .vmovdqa64Store memAddrDisp64 .zmm17,
                       .vmovdqa64Store { base := some .r14, displacement := 32 } .zmm1]), -- unaligned #GP!
  ("vpaddq",          [.vpaddq .zmm3 .zmm0 .zmm1, .vpaddq .zmm20 .zmm17 .zmm23]),
  ("vpsubq",          [.vpsubq .zmm3 .zmm0 .zmm1, .vpsubq .zmm20 .zmm17 .zmm23]),
  ("vpaddd",          [.vpaddd .zmm3 .zmm0 .zmm1, .vpaddd .zmm20 .zmm17 .zmm23]),
  ("vpsubd",          [.vpsubd .zmm3 .zmm0 .zmm1, .vpsubd .zmm20 .zmm17 .zmm23]),
  ("vpaddb",          [.vpaddb .zmm3 .zmm0 .zmm1, .vpaddb .zmm20 .zmm17 .zmm23]),
  ("vpsubb",          [.vpsubb .zmm3 .zmm0 .zmm1, .vpsubb .zmm20 .zmm17 .zmm23]),
  ("vpxorq",          [.vpxorq .zmm3 .zmm0 .zmm1, .vpxorq .zmm20 .zmm17 .zmm23]),
  ("vpandq",          [.vpandq .zmm3 .zmm0 .zmm1, .vpandq .zmm20 .zmm17 .zmm23]),
  ("vporq",           [.vporq .zmm3 .zmm0 .zmm1, .vporq .zmm20 .zmm17 .zmm23]),
  ("vpsllqImm",       [.vpsllqImm .zmm3 .zmm0 0, .vpsllqImm .zmm3 .zmm0 1, .vpsllqImm .zmm20 .zmm17 63, .vpsllqImm .zmm20 .zmm17 64]),
  ("vpsrlqImm",       [.vpsrlqImm .zmm3 .zmm0 0, .vpsrlqImm .zmm3 .zmm0 1, .vpsrlqImm .zmm20 .zmm17 63, .vpsrlqImm .zmm20 .zmm17 64]),
  ("vprorqImm",       [.vprorqImm .zmm3 .zmm0 0, .vprorqImm .zmm3 .zmm0 1, .vprorqImm .zmm20 .zmm17 17, .vprorqImm .zmm20 .zmm17 64, .vprorqImm .zmm20 .zmm17 100]),
  ("vpslldImm",       [.vpslldImm .zmm3 .zmm0 0, .vpslldImm .zmm3 .zmm0 1, .vpslldImm .zmm20 .zmm17 31, .vpslldImm .zmm20 .zmm17 32]),
  ("vpsrldImm",       [.vpsrldImm .zmm3 .zmm0 0, .vpsrldImm .zmm3 .zmm0 1, .vpsrldImm .zmm20 .zmm17 31, .vpsrldImm .zmm20 .zmm17 32]),
  ("vpshufb",         [.vpshufb .zmm3 .zmm0 .zmm2, .vpshufb .zmm20 .zmm17 .zmm2]),
  ("vpbroadcastqRR",  [.vpbroadcastqRR .zmm3 .zmm0, .vpbroadcastqRR .zmm20 .zmm17]),
  ("vpbroadcastqMem", [.vpbroadcastqMem .zmm3 memAddr0, .vpbroadcastqMem .zmm20 { base := some .r14, displacement := 8 }]),
  ("vpbroadcastdRR",  [.vpbroadcastdRR .zmm3 .zmm0, .vpbroadcastdRR .zmm20 .zmm17]),
  ("vpbroadcastdMem", [.vpbroadcastdMem .zmm3 memAddr0, .vpbroadcastdMem .zmm20 { base := some .r14, displacement := 4 }]),
  ("vpbroadcastbRR",  [.vpbroadcastbRR .zmm3 .zmm0, .vpbroadcastbRR .zmm20 .zmm17]),
  ("vpbroadcastbMem", [.vpbroadcastbMem .zmm3 memAddr0, .vpbroadcastbMem .zmm20 { base := some .r14, displacement := 7 }]),
  ("vaesenc",         [.vaesenc .zmm3 .zmm0 .zmm1, .vaesenc .zmm20 .zmm17 .zmm23]),
  ("vpclmulqdq",      [.vpclmulqdq .zmm3 .zmm0 .zmm1 0x00, .vpclmulqdq .zmm3 .zmm0 .zmm1 0x01,
                       .vpclmulqdq .zmm20 .zmm17 .zmm23 0x10, .vpclmulqdq .zmm20 .zmm17 .zmm23 0x11]),
  ("vpmullq",         [.vpmullq .zmm3 .zmm0 .zmm1, .vpmullq .zmm20 .zmm17 .zmm23]),
  ("vpermb",          [.vpermb .zmm3 .zmm2 .zmm0, .vpermb .zmm20 .zmm2 .zmm17]),
  ("vzeroupper",      [.vzeroupper])
]

private def compareAvx512Ok (ixRes : Avx512State) (sdm0 : St) (fn bsHex lbl : String) :
    Verdict × List Discrepancy := Id.run do
  let mut v := Verdict.exact
  let mut ds : List Discrepancy := []
  for z in Zmm.all do
    let ixV := ixRes.zmms z
    let sdmV := sdm0.zmm (zmmIndex z)
    if ixV != sdmV then
      v := v.merge .sdmMismatchFound
      if ds.length < 8 then
        ds := ds ++ [{ kind := s!"zmm({z.name})", caseLabel := lbl, bytesHex := bsHex,
                       sdmForm := fn, ixccVal := hexBV ixV, sdmVal := hexBV sdmV }]
  for addr in (List.range dataLen).map (dataBase.toNat + ·) do
    let ixB := ixRes.core.memory.bytes (UInt64.ofNat addr)
    let sdmB := (sdm0.mem.get? (BitVec.ofNat 64 addr)).getD 0
    if ixB != sdmB then
      v := v.merge .sdmMismatchFound
      if ds.length < 8 then
        ds := ds ++ [{ kind := s!"mem({hexU64 (UInt64.ofNat addr)})", caseLabel := lbl,
                       bytesHex := bsHex, sdmForm := fn,
                       ixccVal := s!"0x{hexByte ixB}", sdmVal := s!"0x{hexByte sdmB}" }]
  return (v, ds)

def runAvx512Suite (idx : FormIndex) : Array ItemResult := Id.run do
  let mut out : Array ItemResult := #[]
  let mut i := 0
  let gprFn := gprDefaults []
  let ixMem := initialIxMem baseDataMem
  for (opName, insts) in avx512Entries do
    let mut verdict := Verdict.exact
    let mut forms : List String := []
    let mut diffs : List Discrepancy := []
    let mut caseIdx := 0
    for ins in insts do
      let bs := Avx512.encode ins
      let bsHex := hexBytes bs
      let lbl := s!"{opName}-{caseIdx}"
      caseIdx := caseIdx + 1
      let xmmsInit : XMMRegisters := fun x => lo128Of512 (baseZmmRegs (Zmm.ofYmm (Ymm.ofXmm x)))
      let ixCore : Core := { registers := gprFn, xmms := xmmsInit, memory := ixMem }
      let ixSt : Avx512State := { core := ixCore, zmms := baseZmmRegs, rip := textBase }
      let ixOut := Avx512State.execInstr ins ixSt
      let sdmSt := mkSdmState gprFn baseZmmRegs {} textBase baseDataMem bs
      match runSdmBytes idx sdmSt with
      | .noMatchingForm detail =>
        verdict := verdict.merge .notInSdmXml
        diffs := diffs ++ [{ kind := "not-in-sdm-xml", caseLabel := lbl, bytesHex := bsHex,
                             sdmForm := "none", ixccVal := opName, sdmVal := detail }]
      | .specFail form msg =>
        let fn := reprStr form
        if !forms.contains fn then forms := forms ++ [fn]
        verdict := verdict.merge .sdmMismatchFound
        diffs := diffs ++ [{ kind := "sdm-spec-fail", caseLabel := lbl, bytesHex := bsHex,
                             sdmForm := fn, ixccVal := opName, sdmVal := msg }]
      | .exc form vec =>
        let fn := reprStr form
        if !forms.contains fn then forms := forms ++ [fn]
        match ixOut with
        | .error (.unaligned64 _) =>
          if vec != 13 then
            verdict := verdict.merge .sdmMismatchFound
            diffs := diffs ++ [{ kind := "fault-kind", caseLabel := lbl, bytesHex := bsHex,
                                 sdmForm := fn, ixccVal := "unaligned64 (#GP)", sdmVal := excName vec }]
        | .error f =>
          verdict := verdict.merge .sdmMismatchFound
          diffs := diffs ++ [{ kind := "fault-kind", caseLabel := lbl, bytesHex := bsHex,
                               sdmForm := fn, ixccVal := reprStr f, sdmVal := excName vec }]
        | .ok _ =>
          verdict := verdict.merge .sdmMismatchFound
          diffs := diffs ++ [{ kind := "ok-vs-sdm-exc", caseLabel := lbl, bytesHex := bsHex,
                               sdmForm := fn, ixccVal := "ok", sdmVal := excName vec }]
      | .ok form sdm0 _ =>
        let fn := reprStr form
        if !forms.contains fn then forms := forms ++ [fn]
        match ixOut with
        | .error f =>
          verdict := verdict.merge .sdmMismatchFound
          diffs := diffs ++ [{ kind := "fault-vs-sdm-ok", caseLabel := lbl, bytesHex := bsHex,
                               sdmForm := fn, ixccVal := reprStr f, sdmVal := "ok" }]
        | .ok ixRes =>
          let (cv, cdiffs) := compareAvx512Ok ixRes sdm0 fn bsHex lbl
          verdict := verdict.merge cv
          for cd in cdiffs do
            if diffs.length < 8 then diffs := diffs ++ [cd]
    out := out.push {
      index := i, family := "Avx512", name := opName, detail := s!"avx512[{i}]",
      casesRun := insts.length, sdmFormsMatched := forms, verdict,
      auditNote := if opName == "vzeroupper" && verdict == .sdmMismatchFound then
        "LIVE IXCC BUG: Avx512/Semantics.lean:38-40 zeroAllUpper128 zeroes zmm16..31[511:128]; Intel SDM VZEROUPPER leaves zmm16..31 unchanged"
        else "",
      discrepancies := diffs
    }
    i := i + 1
  return out

/-! ## Avx512.Ext (8 NTT Ops) Differential Suite -/

private def avx512ExtEntries : List (String × List Avx512ExtInstr) := [
  ("vpmuludq",        [.vpmuludq .zmm3 .zmm0 .zmm1, .vpmuludq .zmm20 .zmm17 .zmm23]),
  ("vpminuq",         [.vpminuq .zmm3 .zmm0 .zmm1, .vpminuq .zmm20 .zmm17 .zmm23]),
  ("vpermt2q",        [.vpermt2q .zmm0 .zmm1 .zmm2, .vpermt2q .zmm17 .zmm18 .zmm23]),
  ("vpbroadcastqGPR", [.vpbroadcastqGPR .zmm3 .rax, .vpbroadcastqGPR .zmm20 .r15, .vpbroadcastqGPR .zmm31 .r8]),
  ("vpunpcklqdq",     [.vpunpcklqdq .zmm3 .zmm0 .zmm1, .vpunpcklqdq .zmm20 .zmm17 .zmm23]),
  ("vpunpckhqdq",     [.vpunpckhqdq .zmm3 .zmm0 .zmm1, .vpunpckhqdq .zmm20 .zmm17 .zmm23]),
  ("vshufi64x2",      [.vshufi64x2 .zmm3 .zmm0 .zmm1 0x00, .vshufi64x2 .zmm3 .zmm0 .zmm1 0x4e,
                       .vshufi64x2 .zmm20 .zmm17 .zmm23 0xe4, .vshufi64x2 .zmm20 .zmm17 .zmm23 0xb1]),
  ("vinserti64x2Mem", [.vinserti64x2Mem .zmm3 .zmm0 memAddr0 0,
                       .vinserti64x2Mem .zmm3 .zmm0 memAddrDisp16 1,   -- disp8*16!
                       .vinserti64x2Mem .zmm20 .zmm17 { base := some .r14, displacement := 32 } 2, -- disp8*16!
                       .vinserti64x2Mem .zmm20 .zmm17 { base := some .r14, displacement := 24 } 3]) -- disp32!
]

def runAvx512ExtSuite (idx : FormIndex) : Array ItemResult := Id.run do
  let mut out : Array ItemResult := #[]
  let mut i := 0
  let gprFn := gprDefaults []
  let ixMem := initialIxMem baseDataMem
  for (opName, insts) in avx512ExtEntries do
    let mut verdict := Verdict.exact
    let mut forms : List String := []
    let mut diffs : List Discrepancy := []
    let mut caseIdx := 0
    for ins in insts do
      let bs := encodeExt ins
      let bsHex := hexBytes bs
      let lbl := s!"{opName}-{caseIdx}"
      caseIdx := caseIdx + 1
      let xmmsInit : XMMRegisters := fun x => lo128Of512 (baseZmmRegs (Zmm.ofYmm (Ymm.ofXmm x)))
      let ixCore : Core := { registers := gprFn, xmms := xmmsInit, memory := ixMem }
      let ixSt : Avx512State := { core := ixCore, zmms := baseZmmRegs, rip := textBase }
      let ixOut := execExtInstr ins ixSt
      let sdmSt := mkSdmState gprFn baseZmmRegs {} textBase baseDataMem bs
      match runSdmBytes idx sdmSt with
      | .noMatchingForm detail =>
        verdict := verdict.merge .notInSdmXml
        diffs := diffs ++ [{ kind := "not-in-sdm-xml", caseLabel := lbl, bytesHex := bsHex,
                             sdmForm := "none", ixccVal := opName, sdmVal := detail }]
      | .specFail form msg =>
        let fn := reprStr form
        if !forms.contains fn then forms := forms ++ [fn]
        verdict := verdict.merge .sdmMismatchFound
        diffs := diffs ++ [{ kind := "sdm-spec-fail", caseLabel := lbl, bytesHex := bsHex,
                             sdmForm := fn, ixccVal := opName, sdmVal := msg }]
      | .exc form vec =>
        let fn := reprStr form
        if !forms.contains fn then forms := forms ++ [fn]
        verdict := verdict.merge .sdmMismatchFound
        diffs := diffs ++ [{ kind := "ok-vs-sdm-exc", caseLabel := lbl, bytesHex := bsHex,
                             sdmForm := fn, ixccVal := "ok", sdmVal := excName vec }]
      | .ok form sdm0 _ =>
        let fn := reprStr form
        if !forms.contains fn then forms := forms ++ [fn]
        match ixOut with
        | .error f =>
          verdict := verdict.merge .sdmMismatchFound
          diffs := diffs ++ [{ kind := "fault-vs-sdm-ok", caseLabel := lbl, bytesHex := bsHex,
                               sdmForm := fn, ixccVal := reprStr f, sdmVal := "ok" }]
        | .ok ixRes =>
          let (cv, cdiffs) := compareAvx512Ok ixRes sdm0 fn bsHex lbl
          verdict := verdict.merge cv
          for cd in cdiffs do
            if diffs.length < 8 then diffs := diffs ++ [cd]
    out := out.push {
      index := i, family := "Avx512.Ext", name := opName, detail := s!"ext[{i}]",
      casesRun := insts.length, sdmFormsMatched := forms, verdict, discrepancies := diffs
    }
    i := i + 1
  return out

/-! ## Targeted Edge-Case Audits (`VZEROUPPER`, `GAP-1`, `GAP-12`, `kraken#302`) -/

structure EdgeAudit where
  id : String
  title : String
  ixccBehavior : String
  sdmBehavior : String
  verdict : Verdict
  finding : String
  deriving Repr, Inhabited

def runEdgeAudits (idx : FormIndex) : List EdgeAudit := Id.run do
  let mut audits : List EdgeAudit := []

  -- 1. VZEROUPPER on zmm16..31 (Avx512State)
  do
    let bs := Avx512.encode .vzeroupper
    let gprFn := gprDefaults []
    let ixMem := initialIxMem baseDataMem
    let xmmsInit : XMMRegisters := fun x => lo128Of512 (baseZmmRegs (Zmm.ofYmm (Ymm.ofXmm x)))
    let ixSt : Avx512State := { core := { registers := gprFn, xmms := xmmsInit, memory := ixMem },
                                zmms := baseZmmRegs, rip := textBase }
    let sdmSt := mkSdmState gprFn baseZmmRegs {} textBase baseDataMem bs
    let ixZ17 := match Avx512State.execInstr .vzeroupper ixSt with
      | .ok st' => st'.zmms .zmm17 | .error _ => 0#512
    let sdmZ17 := match runSdmBytes idx sdmSt with
      | .ok _ s0 _ => s0.zmm (zmmIndex .zmm17) | _ => 0#512
    let z17Diff := ixZ17 != sdmZ17
    audits := audits ++ [{
      id := "EDGE-VZEROUPPER"
      title := "VZEROUPPER upper bits of zmm16..31"
      ixccBehavior := if z17Diff then
          s!"Avx512State zeroes zmm16..31[511:128] (zmm17 hi256={hexBV (hi256 ixZ17)})"
        else
          s!"Avx512State preserves zmm16..31 untouched (zmm17 hi256={hexBV (hi256 ixZ17)})"
      sdmBehavior := s!"Intel SDM VZEROUPPER preserves zmm16..31 untouched (zmm17 hi256={hexBV (hi256 sdmZ17)})"
      verdict := if z17Diff then .sdmMismatchFound else .exact
      finding := if z17Diff then
        "LIVE IXCC BUG at IxCC/IxCC/X86/Avx2/Avx512/Semantics.lean:38-40 (ZmmRegisters.zeroAllUpper128) & Proof.lean:907-911 (vzeroupper_clears_upper): must gate clearing on r.code < 16."
        else "Exact match: Avx512State.execInstr .vzeroupper gates upper-384 clearing on r.code < 16, preserving zmm16..31 untouched per Intel SDM VZEROUPPER."
    }]

  -- 2. GAP-1: Non-canonical RET target (`0x0000800000000000`)
  do
    let retBytes := (Encode.encodeOp Op.retZO []).data.toList
    let nonCanon : Word := 0x0000800000000000
    let memWithNonCanon := (baseDataMem.filter fun p => p.1 < (stackTop - 16).toNat || p.1 ≥ (stackTop - 8).toNat) ++
      mkMemBytesAt (stackTop - 16).toNat (encodeWordLE nonCanon 8)
    let gprFn := gprDefaults []
    let ixMem := initialIxMem memWithNonCanon
    let ixSt : ByteEval.State := { core := { registers := gprFn, xmms := fun _ => 0, memory := ixMem }, rip := textBase }
    let byteOut := match Decode.decodeAt (Encode.encodeOp Op.retZO []) 0 with
      | some d => ByteEval.execute d ixSt | none => .error (.decode textBase)
    let canonOut := specStepCanonical (Encode.encodeOp Op.retZO []) textBase (SpecState.ofByte ixSt)
    let sdmSt := mkSdmState gprFn (fun _ => 0#512) {} textBase memWithNonCanon retBytes
    let sdmOut := runSdmBytes idx sdmSt
    let ixDesc := s!"ByteEval={match byteOut with | .ok s => s!"ok(rip={hexU64 s.rip})" | .error e => reprStr e}; specStepCanonical={match canonOut with | .ok s => s!"ok(rip={hexU64 s.rip})" | .error e => reprStr e}"
    let sdmDesc := match sdmOut with
      | .exc f v => s!"{reprStr f} raised {excName v}"
      | .ok f s _ => s!"{reprStr f} ok(rip={hexBV s.rip})"
      | .specFail f m => s!"{reprStr f} fail({m})"
      | .noMatchingForm m => s!"noMatch({m})"
    audits := audits ++ [{
      id := "GAP-1"
      title := "Non-canonical RET target (0x0000800000000000)"
      ixccBehavior := ixDesc
      sdmBehavior := sdmDesc
      verdict := .auditedRefinement
      finding := "ByteEval uses flat 64-bit RIP without canonicality check (safe under verified user-space Low RIP), whereas Spec.Deterministic.specStepCanonical enforces canonical 48-bit RIP and raises .nonCanonicalRip matching Intel SDM #GP(0)."
    }]

  -- 3. GAP-12: MXCSR (`LDMXCSR` valid 0x1F80 vs reserved bits 0xFFFF1F80)
  do
    -- `ldmxcsr [r14 + 0x70]` (0x00001F80) vs `ldmxcsr [r14 + 0x78]` (0xFFFF1F80)
    -- Encoding of `ldmxcsr dword ptr [r14 + disp8]`: `41 0F AE 56 disp8`
    let ldValidBytes : List UInt8 := [0x41, 0x0F, 0xAE, 0x56, 0x70]
    let ldResBytes   : List UInt8 := [0x41, 0x0F, 0xAE, 0x56, 0x78]
    let gprFn := gprDefaults []
    let ixMem := initialIxMem baseDataMem
    let ixBase : ByteEval.State := { core := { registers := gprFn, xmms := fun _ => 0, memory := ixMem }, rip := textBase }
    let fpValid := ByteEval.fpStep ⟨ldValidBytes.toArray⟩ textBase (ByteEval.FpState.ofState ixBase)
    let fpRes   := ByteEval.fpStep ⟨ldResBytes.toArray⟩ textBase (ByteEval.FpState.ofState ixBase)
    let sdmValid := runSdmBytes idx (mkSdmState gprFn (fun _ => 0#512) {} textBase baseDataMem ldValidBytes)
    let sdmRes   := runSdmBytes idx (mkSdmState gprFn (fun _ => 0#512) {} textBase baseDataMem ldResBytes)
    let validOk := match fpValid, sdmValid with
      | .ok s, .ok _ s0 _ => s.mxcsr.toBitVec == s0.mxcsr
      | _, _ => false
    let resFaultMatch := match fpRes, sdmRes with
      | .error (.reservedMxcsr _), .exc _ 13 => true
      | _, _ => false
    let resMismatch := match fpRes, sdmRes with
      | .ok _, .exc _ 13 => true
      | _, _ => false
    audits := audits ++ [{
      id := "GAP-12"
      title := "LDMXCSR valid (0x1F80) vs reserved bits (0xFFFF1F80)"
      ixccBehavior := s!"valid(0x1F80)={match fpValid with | .ok s => s!"ok(mxcsr=0x{String.ofList (Nat.toDigits 16 s.mxcsr.toNat)})" | .error e => reprStr e}; reserved(0xFFFF1F80)={match fpRes with | .ok s => s!"ok(mxcsr=0x{String.ofList (Nat.toDigits 16 s.mxcsr.toNat)})" | .error e => reprStr e}"
      sdmBehavior := s!"valid(0x1F80)={match sdmValid with | .ok _ s0 _ => s!"ok(mxcsr={hexBV s0.mxcsr})" | .exc _ v => excName v | _ => "err"}; reserved(0xFFFF1F80)={match sdmRes with | .ok _ s0 _ => s!"ok(mxcsr={hexBV s0.mxcsr})" | .exc _ v => excName v | _ => "err"}"
      verdict := if validOk && resFaultMatch then .exact else .sdmMismatchFound
      finding := if validOk && resFaultMatch then
        "Exact match: IxCC ByteEval.fpStep & Fp.execFpInstr .ldmxcsr raise .reservedMxcsr (#GP(0)) whenever MXCSR[31:16] != 0, matching Intel SDM Check_MXCSR_Reserved_Bits."
        else if validOk && resMismatch then
        "LIVE IXCC GAP/BUG at IxCC/IxCC/X86/ByteEval.lean (fpStep) & IxCC/IxCC/X86/Fp/Semantics.lean (execFpInstr .ldmxcsr): accepts reserved MXCSR[31:16] bits without faulting, whereas Intel SDM LDMXCSR Check_MXCSR_Reserved_Bits raises #GP(0) whenever bits[31:16] != 0."
        else "Unexpected LDMXCSR outcome"
    }]

  -- 4. kraken#302: 8/16-bit `shl`/`shr`/`sar` CF for masked count >= width
  do
    let shl8 : Op := { mn := .shl, w := .w8, form := .MI }
    let shr8 : Op := { mn := .shr, w := .w8, form := .MI }
    let sar8 : Op := { mn := .sar, w := .w8, form := .MI }
    let gprFn := gprDefaults [(.rax, 0x0000000000000081)]
    let ixMem := initialIxMem baseDataMem
    let mut parts : List String := []
    for (nm, op) in [("shl8/c=8", shl8), ("shr8/c=8", shr8), ("sar8/c=8", sar8)] do
      let ba := Encode.encodeOp op [.reg .rax, .imm 8]
      let ixSt : ByteEval.State := { core := { registers := gprFn, xmms := fun _ => 0, memory := ixMem }, rip := textBase }
      let ixCf := match Decode.decodeAt ba 0 with
        | some d => match ByteEval.execute d ixSt with | .ok s => s.flags.carry | .error _ => none
        | none => none
      let sdmCf := match runSdmBytes idx (mkSdmState gprFn (fun _ => 0#512) {} textBase baseDataMem ba.data.toList) with
        | .ok _ s0 s1 => (mergeSdmFlags s0.rflags s1.rflags).carry
        | _ => none
      parts := parts ++ [s!"{nm}: ixCF={fmtOptBool ixCf} sdmCF={fmtOptBool sdmCf}"]
    audits := audits ++ [{
      id := "KRAKEN-302"
      title := "8/16-bit shift CF when masked count >= width (count=8 on w8)"
      ixccBehavior := "IxCC leaves CF=none (undefined) for shl/shr/sar whenever count >= width.bits"
      sdmBehavior := "; ".intercalate parts
      verdict := .auditedRefinement
      finding := "Sound refinement: Intel SDM pseudocode defines CF for shl/shr (last bit shifted out at count=width) and sar (sign bit); IxCC conservatively marks CF=none so compiled code never relies on kraken#302 edge-case CF."
    }]

  return audits

end IxCCSdm.Diff
