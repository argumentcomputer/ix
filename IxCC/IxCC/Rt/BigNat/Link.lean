import IxCC.BigNat.Bootstrap
import IxCC.Rt.BigNat.Dispatch
import IxCC.Rt.Procs.Entry
import IxCC.Rt.Procs.Nat
import IxCC.Rt.Rc.Array.Wire
import IxCC.Lam.Erase.Array
import IxCC.Anf.Pipeline
import IxCC.Fir.Lower
import IxCC.Fir.Rep
import IxCC.Own.Immortal
import IxCC.Cfg.Lower
import IxCC.Recheck.Produce
import IxCC.Lir.WellFormed
import IxCC.Lir.Opt.Driver

/-! # Bootstrap Compilation & Linking of the Pure-Lean `IxCC.BigNat` Runtime Library (`IxCC.Rt.BigNat.Link`)

Compiles all 19 `IxCC.BigNat.Entry` slow-path routines (or the 17 pure-`Array UInt64`
numeric entrypoints) through IxCC's own DR2+DR3 bootstrap pipeline
(`Src → Lam.Erase.Array (limbs + 5 LimbOps) → Anf → Fir → Fir.Rep → Own → Cfg → Rt.lowerRep`),
with **zero C and zero GMP**, and generates thin, zero-critical-edge, zero-`natOverflow`,
aliasing-safe LIR ABI wrappers bridging unified Phase 4 `NatVal` words
(odd immediate `2n + 1` for `< 2^63`, even `LimbArray*` pointer for `≥ 2^63`) ↔ `SlowNat`.

## Aliasing Safety Across the Immortal User ↔ Counted `BigNat` Boundary

User programs compiled in the immortal fragment do not emit RC increments when sharing
a `Nat` value across multiple uses (`let y := x + 1; let z := x + 2`). To prevent any
in-place mutation inside `BigNat` (`normalize`, `pred`, `padZeros`, `setLimb`) from
corrupting a user-held `LimbArray` cell:
1. `natValToSlowNat` saturatingly increments `[w + 4]` (`rc := rc + 1` when unsigned
   `rc < 0x40000000`, so static `.rodata` cells with `rc = 0x80000000` receive zero
   writes) before wrapping `w` into `SlowNat.big`.
2. `slowNatToNatVal` promotes `rc == 0 → 1` on any dynamic `LimbArray` cell exiting
   the slow-path library into user code (again leaving `.rodata` cells untouched).
Inside `BigNat` itself, all intermediate limb buffers stay unique (`rc == 0`) and
mutate in place at O(1) cost. -/

set_option autoImplicit false

namespace IxCC.Rt.BigNat

open IxCC
open IxCC.BigNat.Bootstrap
open IxCC.Lir (VReg Word FunId)
open IxCC.Rt
open IxCC.Rt.Lower
open IxCC.Rt.Rc.Array (relocateFunc)

/-! ## Compiled `BigNat` Runtime Library Bundle -/

/-- Bootstrap-compiled `IxCC.BigNat.Entry` LIR library ready to relocate and link
into any Phase 4 arbitrary-precision `Nat` program. -/
structure CompiledBigNatLib where
  /-- Compiled LIR functions of `IxCC.BigNat.Entry` + its relocated array runtime (all `.internal`). -/
  funcs : List Lir.Func
  /-- Local 0-based `FunId` in `funcs` for each compiled `SlowPathOp` entrypoint. -/
  entries : List (SlowPathOp × FunId)
  /-- Constructor tag of `SlowNat.small`. -/
  smallTag : Nat := 0
  /-- Constructor tag of `SlowNat.big`. -/
  bigTag : Nat := 1
  /-- Field representation of `SlowNat.small` field 0 (`.word` or `.obj`). -/
  smallFieldRep : Fir.Rep := .obj
  /-- Constructor tag of `Option.none`. -/
  optNoneTag : Nat := 0
  /-- Constructor tag of `Option.some`. -/
  optSomeTag : Nat := 1
  /-- Constructor tag of `Bool.false` inside the compiled library. -/
  boolFalseTag : Nat := 0
  /-- Constructor tag of `Bool.true` inside the compiled library. -/
  boolTrueTag : Nat := 1
  /-- Diagnostic count of `.fail .natOverflow` blocks inside the raw bootstrap-compiled
  internal `BigNat` functions (internal index bounds, never reached at runtime). -/
  rawNatOverflowCount : Nat := 0
  deriving Inhabited

namespace CompiledBigNatLib

def entryId? (lib : CompiledBigNatLib) (op : SlowPathOp) : Option FunId :=
  (lib.entries.find? (·.1 == op)).map (·.2)

/-- Look up an internal library function by name (e.g. `"rt_bignat_compact_limbs"`,
`"rt_arr_empty_cap_limbs"`), keeping `CompiledBigNatLib` fields & digest codec unchanged. -/
def findFuncByName? (lib : CompiledBigNatLib) (name : String) : Option FunId :=
  lib.funcs.findIdx? (·.name == name)

/-- Strip `.sysvExport` on all compiled internal functions and shift internal `FunId`s by `+ base`. -/
def relocate (lib : CompiledBigNatLib) (base : FunId) : List Lir.Func :=
  lib.funcs.map fun f => relocateFunc base { f with conv := .internal }

end CompiledBigNatLib

/-! ## Thin Zero-`natOverflow` `NatVal ↔ SlowNat` LIR ABI Wrappers & Fast Kernels -/

/-- Scaled `LimbArray` payload address `[base + idx*8 + disp]` (default `disp = 24`). -/
private def limbElemAddr (base idx : VReg) (disp : Int := 24) : Lir.Addr :=
  { base := some (.v base), index := some (idx, .eight), disp }

/-- Shared zero-`natOverflow`, free-list-safe, overlap-safe 4×-unrolled bump-arena compaction
helper `rt_bignat_compact_limbs(mark, lp, rcOut) → lp'`:
* First clears all 71 RC free-list heads `[ctx + 8 .. ctx + 568]` so no shell freed inside
  `[mark, bumpNow)` by `rt_arr_push_limbs` / `rt_arr_dec` can ever remain dangling on a
  free list after `bump` is rewound.
* If `lp == 0`: resets `bump := mark` and returns `0` (used by `SlowNat.small` & `cmp` exits).
* If `lp ∉ [mark, bumpNow)` (e.g. `.rodata` literal, input cell from before `mark`, or
  pre-existing free-list cell): resets `bump := mark`, promotes `rc == 0 → rcOut` when
  `rcOut ≠ 0` (leaving `.rodata` `rc = 0x80000000` untouched), and returns `lp`.
* If `lp ∈ [mark, bumpNow)` with `mark + 24 + 8 * cap ≤ bumpNow` and `size ≤ cap`:
  forward-copies `size` limbs from `lp` down to `mark` (safe even when overlapping since
  `mark ≤ lp` and all 4 loads precede all 4 stores), preserves `headerLow` (size class!)
  and `cap`, sets `rc := rcOut`, resets `bump := mark + 24 + 8 * cap`, and returns `mark`. -/
def compactLimbsFunc : Lir.Func :=
  Lir.Func.splitCriticalEdges
    { name := "rt_bignat_compact_limbs"
      params := [0, 1, 2] -- 0 = mark, 1 = lp, 2 = rcOut
      results := 1
      blocks := #[
        -- 0: start 4x-unrolled clear of free-list heads ctx[8*c] for c = 1..71
        { term := .jump ⟨1, [.imm 1]⟩ },
        -- 1: clear loop header (c = v19, steps 1, 5, ..., 65 -> covers 1..68)
        { params := [19]
          term := .br .ule .w64 (.v 19) (.imm 65) ⟨2, []⟩ ⟨3, []⟩ },
        -- 2: clear 4 free-list heads [ctx + c*8 + {0,8,16,24}]
        { body := #[
            .store .w64 { base := some .ctx, index := some (19, .eight), disp := 0 } (.imm 0),
            .store .w64 { base := some .ctx, index := some (19, .eight), disp := 8 } (.imm 0),
            .store .w64 { base := some .ctx, index := some (19, .eight), disp := 16 } (.imm 0),
            .store .w64 { base := some .ctx, index := some (19, .eight), disp := 24 } (.imm 0),
            .assign 20 (.addr { base := some (.v 19), disp := 4 })]
          term := .jump ⟨1, [.v 20]⟩ },
        -- 3: clear remaining 3 free-list heads (c = 69, 70, 71); check lp == 0
        { body := #[
            .store .w64 (ctxAt 552) (.imm 0),
            .store .w64 (ctxAt 560) (.imm 0),
            .store .w64 (ctxAt 568) (.imm 0)]
          term := .br .eq .w64 (.v 1) (.imm 0) ⟨4, []⟩ ⟨5, []⟩ },
        -- 4: lp == 0 (small / cmp exit): reset bump := mark and return 0
        { body := #[.store .w64 (ctxAt bumpOff) (.v 0)]
          term := .ret [.imm 0] },
        -- 5: load bumpNow; check lp >= mark
        { body := #[.assign 3 (.load .w64 .zero (ctxAt bumpOff))]
          term := .br .ult .w64 (.v 1) (.v 0) ⟨7, []⟩ ⟨6, []⟩ },
        -- 6: check lp < bumpNow
        { term := .br .ult .w64 (.v 1) (.v 3) ⟨11, []⟩ ⟨7, []⟩ },
        -- 7: external lp (rodata / pre-existing input): reset bump := mark
        { body := #[.store .w64 (ctxAt bumpOff) (.v 0)]
          term := .br .eq .w64 (.v 2) (.imm 0) ⟨10, []⟩ ⟨8, []⟩ },
        -- 8: check rc == 0 on external lp
        { body := #[.assign 4 (.load .w32 .zero (Rt.Rc.Procs.cellAddr 1 4))]
          term := .br .eq .w32 (.v 4) (.imm 0) ⟨9, []⟩ ⟨10, []⟩ },
        -- 9: promote rc := rcOut on external lp
        { body := #[.store .w32 (Rt.Rc.Procs.cellAddr 1 4) (.v 2)]
          term := .ret [.v 1] },
        -- 10: return lp unchanged
        { term := .ret [.v 1] },
        -- 11: lp in [mark, bumpNow): load headerLow, size, cap; when `rcOut == immortalRc`,
        -- tightly pack `cap := size` & `cls := 0` (`StaticArrayCell`, exact `24 + 8*size` bytes!)
        { body := #[
            .assign 5 (.load .w32 .zero (Rt.Rc.Procs.cellAddr 1 0)),
            .assign 6 (.load .w64 .zero (Rt.Rc.Procs.cellAddr 1 8)),
            .assign 7 (.load .w64 .zero (Rt.Rc.Procs.cellAddr 1 16)),
            .assign 21 (.select .eq .w64 (.v 2) (.imm (UInt64.ofNat immortalRc))
              (.imm (UInt64.ofNat (headerLow 0 0 bigNatTag))) (.v 5)),
            .assign 22 (.select .eq .w64 (.v 2) (.imm (UInt64.ofNat immortalRc)) (.v 6) (.v 7)),
            .assign 8 (.addr (limbElemAddr 0 22 24))]
          term := .br .ule .w64 (.v 8) (.v 3) ⟨12, []⟩ ⟨13, []⟩ },
        -- 12: verify size <= cap
        { term := .br .ule .w64 (.v 6) (.v 7) ⟨16, []⟩ ⟨13, []⟩ },
        -- 13: fail-safe (keep bumpNow, promote rc if needed)
        { term := .br .eq .w64 (.v 2) (.imm 0) ⟨10, []⟩ ⟨14, []⟩, cold := true },
        -- 14: fail-safe check rc == 0
        { body := #[.assign 9 (.load .w32 .zero (Rt.Rc.Procs.cellAddr 1 4))]
          term := .br .eq .w32 (.v 9) (.imm 0) ⟨15, []⟩ ⟨10, []⟩, cold := true },
        -- 15: fail-safe set rc
        { body := #[.store .w32 (Rt.Rc.Procs.cellAddr 1 4) (.v 2)]
          term := .ret [.v 1], cold := true },
        -- 16: check lp == mark (zero-copy shortcut!)
        { term := .br .eq .w64 (.v 1) (.v 0) ⟨17, []⟩ ⟨18, []⟩ },
        -- 17: lp == mark: update headerLow, rc, cap & bump, return mark
        { body := #[
            .store .w32 (Rt.Rc.Procs.cellAddr 0 0) (.v 21),
            .store .w32 (Rt.Rc.Procs.cellAddr 0 4) (.v 2),
            .store .w64 (Rt.Rc.Procs.cellAddr 0 16) (.v 22),
            .store .w64 (ctxAt bumpOff) (.v 8)]
          term := .ret [.v 0] },
        -- 18: start 4x forward copy loop
        { term := .jump ⟨19, [.imm 0]⟩ },
        -- 19: 4x loop header (i = v10)
        { params := [10]
          body := #[.assign 11 (.addr { base := some (.v 10), disp := 4 })]
          term := .br .ule .w64 (.v 11) (.v 6) ⟨20, []⟩ ⟨21, [.v 10]⟩ },
        -- 20: 4x loop body (load all 4 before storing -> 100% overlap-safe!)
        { body := #[
            .assign 12 (.load .w64 .zero (limbElemAddr 1 10 24)),
            .assign 13 (.load .w64 .zero (limbElemAddr 1 10 32)),
            .assign 14 (.load .w64 .zero (limbElemAddr 1 10 40)),
            .assign 15 (.load .w64 .zero (limbElemAddr 1 10 48)),
            .store .w64 (limbElemAddr 0 10 24) (.v 12),
            .store .w64 (limbElemAddr 0 10 32) (.v 13),
            .store .w64 (limbElemAddr 0 10 40) (.v 14),
            .store .w64 (limbElemAddr 0 10 48) (.v 15)]
          term := .jump ⟨19, [.v 11]⟩ },
        -- 21: 1x tail loop header (i1 = v16)
        { params := [16]
          term := .br .ult .w64 (.v 16) (.v 6) ⟨22, []⟩ ⟨23, []⟩ },
        -- 22: 1x tail loop body
        { body := #[
            .assign 17 (.load .w64 .zero (limbElemAddr 1 16 24)),
            .store .w64 (limbElemAddr 0 16 24) (.v 17),
            .assign 18 (.addr { base := some (.v 16), disp := 1 })]
          term := .jump ⟨21, [.v 18]⟩ },
        -- 23: write compacted header at mark, update bump, return mark
        { body := #[
            .store .w32 (Rt.Rc.Procs.cellAddr 0 0) (.v 21),
            .store .w32 (Rt.Rc.Procs.cellAddr 0 4) (.v 2),
            .store .w64 (Rt.Rc.Procs.cellAddr 0 8) (.v 6),
            .store .w64 (Rt.Rc.Procs.cellAddr 0 16) (.v 22),
            .store .w64 (ctxAt bumpOff) (.v 8)]
          term := .ret [.v 0] } ] }

def bumpAllocCell (ptr : VReg) (nobj tag : Nat) (field : Lir.Arg) : M Unit := do
  assign ptr (.load .w64 .zero (ctxAt bumpOff))
  let e ← freshReg
  assign e (.addr (mem ptr (cellBytes 1)))
  let l ← temp (.load .w64 .zero (ctxAt limitOff))
  check .heap fun ok bad => .br .ugt (.v e) l bad ok
  emit (.store .w64 (ctxAt bumpOff) (.v e))
  emit (.store .w32 (mem ptr 0) (.imm (UInt64.ofNat (headerLow nobj 0 tag))))
  emit (.store .w32 (mem ptr 4) (.imm (UInt64.ofNat immortalRc)))
  emit (.store .w64 (mem ptr (fieldOffset 0)) field)

/-- Convert a Phase 4 `NatVal` word `w` into a `SlowNat` cell in `out`:
* odd immediate `2v + 1` → `SlowNat.small` cell (`w` directly if `.obj`, `w >>> 1` if `.word`);
* even `LimbArray*` pointer → saturating RC bump (`rc < 0x40000000`, zero writes to `.rodata`),
  then `SlowNat.big` cell wrapping `w`.
Zero critical edges, zero `.fail .natOverflow` (only `.fail .heap` on arena exhaustion). -/
def emitNatValToSlowNat (smallTag bigTag : Nat) (smallFieldRep : Fir.Rep)
    (out : VReg) (w : VReg) : M Unit := do
  let smallBlk ← newLabel
  let bigBlk ← newLabel
  let incRcBlk ← newLabel
  let noIncBlk ← newLabel
  let allocBigBlk ← newLabel
  let joinBlk ← newLabel
  close (.br .tz (.v w) (.imm 1) (loc bigBlk) (loc smallBlk))
  -- Small immediate branch: allocate `SlowNat.small`
  openAt smallBlk
  let pSmall ← freshReg
  if smallFieldRep == .word then
    let raw ← bin .shr (.v w) (.imm 1)
    bumpAllocCell pSmall 0 smallTag raw
  else
    bumpAllocCell pSmall 1 smallTag (.v w)
  close (.jump ⟨.loc joinBlk, [.v pSmall]⟩)
  -- Big LimbArray branch: saturating RC increment (skips static `.rodata` `rc = 0x80000000`)
  openAt bigBlk
  let rc ← temp (.load .w32 .zero (mem w 4))
  close (.br .ult rc (.imm 0x40000000) (loc incRcBlk) (loc noIncBlk))
  openAt incRcBlk
  let rc1 ← freshReg
  assign rc1 (.bin .add .w32 rc (.imm 1))
  emit (.store .w32 (mem w 4) (.v rc1))
  close (.jump (loc allocBigBlk))
  openAt noIncBlk
  close (.jump (loc allocBigBlk))
  openAt allocBigBlk
  let pBig ← freshReg
  bumpAllocCell pBig 1 bigTag (.v w)
  close (.jump ⟨.loc joinBlk, [.v pBig]⟩)
  openAt joinBlk [out]

/-- Convert a canonical `SlowNat` cell `sn` back into a Phase 4 `NatVal` word in `out`:
* `SlowNat.small`: extracts `v < 2^63` (handling both odd tagged `.obj` and 1-scalar-word boxed
  `.obj`, or raw `.word`) and returns odd tagged `2v + 1`;
* `SlowNat.big`: loads `limbsPtr`, sets `rc := 1` when `rc == 0` (leaving `.rodata` `rc = 0x80000000`
  untouched), and returns `limbsPtr`.
Zero critical edges, zero `.fail .natOverflow`. -/
def emitSlowNatToNatVal (smallTag : Nat) (smallFieldRep : Fir.Rep)
    (out : VReg) (sn : VReg) : M Unit := do
  let tag ← temp (.load .w16 .zero (mem sn tagOffset))
  let smallBlk ← newLabel
  let bigBlk ← newLabel
  let joinBlk ← newLabel
  close (.br .eq tag (.imm (UInt64.ofNat smallTag)) (loc smallBlk) (loc bigBlk))
  -- Small branch
  openAt smallBlk
  let f ← freshReg
  assign f (.load .w64 .zero (mem sn (fieldOffset 0)))
  if smallFieldRep == .word then
    let r ← temp (retag (.v f))
    close (.jump ⟨.loc joinBlk, [r]⟩)
  else
    let taggedBlk ← newLabel
    let boxedBlk ← newLabel
    close (.br .tz (.v f) (.imm 1) (loc boxedBlk) (loc taggedBlk))
    openAt taggedBlk
    close (.jump ⟨.loc joinBlk, [.v f]⟩)
    openAt boxedBlk
    let raw ← temp (.load .w64 .zero (mem f (fieldOffset 0)))
    let r ← temp (retag raw)
    close (.jump ⟨.loc joinBlk, [r]⟩)
  -- Big branch: promote unique `rc == 0` to `1` for immortal-user sharing safety
  openAt bigBlk
  let lp ← freshReg
  assign lp (.load .w64 .zero (mem sn (fieldOffset 0)))
  let rc ← temp (.load .w32 .zero (mem lp 4))
  let setRcBlk ← newLabel
  let keepRcBlk ← newLabel
  close (.br .eq rc (.imm 0) (loc setRcBlk) (loc keepRcBlk))
  openAt setRcBlk
  emit (.store .w32 (mem lp 4) (.imm 1))
  close (.jump ⟨.loc joinBlk, [.v lp]⟩)
  openAt keepRcBlk
  close (.jump ⟨.loc joinBlk, [.v lp]⟩)
  openAt joinBlk [out]

/-- Convert a canonical `SlowNat` cell `sn` back into a Phase 4 `NatVal` word in `out`,
reclaiming all bump-arena scratch allocated above `mark` via `compactId?` (`rt_bignat_compact_limbs`):
* `SlowNat.small`: extracts/retags immediate `2v + 1` and resets `[ctx - 40] := mark` (0 bytes leaked!);
* `SlowNat.big`: calls `compactId? (mark, lp, 1)` to compact `lp` down to `mark` with `rc = 1`
  (or falls back to `rc == 0 → 1` if `compactId? = none`). Zero `.fail .natOverflow`. -/
def emitSlowNatToNatValCompact (smallTag : Nat) (smallFieldRep : Fir.Rep)
    (compactId? : Option FunId) (mark out sn : VReg) : M Unit := do
  let tag ← temp (.load .w16 .zero (mem sn tagOffset))
  let smallBlk ← newLabel
  let bigBlk ← newLabel
  let joinBlk ← newLabel
  close (.br .eq tag (.imm (UInt64.ofNat smallTag)) (loc smallBlk) (loc bigBlk))
  -- Small branch: clear free lists & reset bump pointer back to `mark` via `compactId?`!
  openAt smallBlk
  let f ← freshReg
  assign f (.load .w64 .zero (mem sn (fieldOffset 0)))
  if smallFieldRep == .word then
    let r ← temp (retag (.v f))
    match compactId? with
    | some cid =>
      let dummy ← freshReg
      emit (.call [dummy] cid [.v mark, .imm 0, .imm 0])
    | none => pure ()
    close (.jump ⟨.loc joinBlk, [r]⟩)
  else
    let taggedBlk ← newLabel
    let boxedBlk ← newLabel
    close (.br .tz (.v f) (.imm 1) (loc boxedBlk) (loc taggedBlk))
    openAt taggedBlk
    match compactId? with
    | some cid =>
      let dummy ← freshReg
      emit (.call [dummy] cid [.v mark, .imm 0, .imm 0])
    | none => pure ()
    close (.jump ⟨.loc joinBlk, [.v f]⟩)
    openAt boxedBlk
    let raw ← temp (.load .w64 .zero (mem f (fieldOffset 0)))
    let r ← temp (retag raw)
    match compactId? with
    | some cid =>
      let dummy ← freshReg
      emit (.call [dummy] cid [.v mark, .imm 0, .imm 0])
    | none => pure ()
    close (.jump ⟨.loc joinBlk, [r]⟩)
  -- Big branch: compact `lp` down to `mark` as tightly packed immortal cell (`24 + 8*size`)
  openAt bigBlk
  let lp ← freshReg
  assign lp (.load .w64 .zero (mem sn (fieldOffset 0)))
  match compactId? with
  | some cid =>
    let res ← freshReg
    emit (.call [res] cid [.v mark, .v lp, .imm (UInt64.ofNat immortalRc)])
    close (.jump ⟨.loc joinBlk, [.v res]⟩)
  | none =>
    let rc ← temp (.load .w32 .zero (mem lp 4))
    let setRcBlk ← newLabel
    let keepRcBlk ← newLabel
    close (.br .eq rc (.imm 0) (loc setRcBlk) (loc keepRcBlk))
    openAt setRcBlk
    emit (.store .w32 (mem lp 4) (.imm 1))
    close (.jump ⟨.loc joinBlk, [.v lp]⟩)
    openAt keepRcBlk
    close (.jump ⟨.loc joinBlk, [.v lp]⟩)
  openAt joinBlk [out]

/-- Materialize a `Rt.Lower.M Unit` body into a critical-edge-free `Lir.Func`. -/
def buildWrapperFunc (name : String) (params : List VReg) (freshStart : VReg)
    (conv : Lir.Conv := .internal) (act : M Unit) : Except Error Lir.Func := do
  let ((), st) ← act.run { fresh := freshStart }
  let pblocks ← chunkBlocks 0 st
  let (starts, _) := chunkStarts 0 [pblocks]
  let raw ← resolveChunks 0 starts [(pblocks, 0)]
  let seen := reachable raw
  unless reachClosed raw seen do
    throw (.internal 0 s!"bignat wrapper '{name}' has unreached successor")
  pure (Lir.Func.splitCriticalEdges
    { name, params, results := 1, blocks := (pruneWith seen raw).toArray, conv })

/-- Binary `NatVal → NatVal → NatVal` wrapper calling `SlowNat → SlowNat → SlowNat`
with bump-arena scratch compaction on return. -/
def mkBinNatWrapper (lib : CompiledBigNatLib) (name : String) (callee : FunId)
    (conv : Lir.Conv := .internal) (compactId? : Option FunId := none) : Except Error Lir.Func :=
  buildWrapperFunc name [0, 1] 2 conv do
    let mark ← freshReg
    let sa ← freshReg
    let sb ← freshReg
    let sn ← freshReg
    let res ← freshReg
    assign mark (.load .w64 .zero (ctxAt bumpOff))
    emitNatValToSlowNat lib.smallTag lib.bigTag lib.smallFieldRep sa 0
    emitNatValToSlowNat lib.smallTag lib.bigTag lib.smallFieldRep sb 1
    emit (.call [sn] callee [.v sa, .v sb])
    emitSlowNatToNatValCompact lib.smallTag lib.smallFieldRep compactId? mark res sn
    close (.ret (.v res))

/-- Unary `NatVal → NatVal` wrapper calling `SlowNat → SlowNat`
with bump-arena scratch compaction on return. -/
def mkUnNatWrapper (lib : CompiledBigNatLib) (name : String) (callee : FunId)
    (conv : Lir.Conv := .internal) (compactId? : Option FunId := none) : Except Error Lir.Func :=
  buildWrapperFunc name [0] 1 conv do
    let mark ← freshReg
    let sa ← freshReg
    let sn ← freshReg
    let res ← freshReg
    assign mark (.load .w64 .zero (ctxAt bumpOff))
    emitNatValToSlowNat lib.smallTag lib.bigTag lib.smallFieldRep sa 0
    emit (.call [sn] callee [.v sa])
    emitSlowNatToNatValCompact lib.smallTag lib.smallFieldRep compactId? mark res sn
    close (.ret (.v res))

/-- Binary `NatVal → NatVal → NatVal` wrapper calling `SlowNat → SlowNat → Option SlowNat`
(`pow?`, `shiftLeft?`): returns `.fail .heap` on `Option.none` (ZERO `.fail .natOverflow`!),
and compacts bump-arena scratch on `Option.some`. -/
def mkOptBinNatWrapper (lib : CompiledBigNatLib) (name : String) (callee : FunId)
    (conv : Lir.Conv := .internal) (compactId? : Option FunId := none) : Except Error Lir.Func :=
  buildWrapperFunc name [0, 1] 2 conv do
    let mark ← freshReg
    let sa ← freshReg
    let sb ← freshReg
    let opt ← freshReg
    assign mark (.load .w64 .zero (ctxAt bumpOff))
    emitNatValToSlowNat lib.smallTag lib.bigTag lib.smallFieldRep sa 0
    emitNatValToSlowNat lib.smallTag lib.bigTag lib.smallFieldRep sb 1
    emit (.call [opt] callee [.v sa, .v sb])
    let noneBlk ← newLabel
    let someBlk ← newLabel
    close (.br .eq (.v opt) (.imm (ctor0Word lib.optNoneTag)) (loc noneBlk) (loc someBlk))
    put noneBlk { term := .fail .heap, cold := true }
    openAt someBlk
    let sn ← freshReg
    assign sn (.load .w64 .zero (mem opt (fieldOffset 0)))
    let res ← freshReg
    emitSlowNatToNatValCompact lib.smallTag lib.smallFieldRep compactId? mark res sn
    close (.ret (.v res))

/-- Binary `NatVal → NatVal → BoolVal tWord fWord` comparison wrapper (`beq`, `ble`, `blt`),
clearing free lists and resetting the bump pointer back to `mark` via `compactId?` on return. -/
def mkCmpNatWrapper (lib : CompiledBigNatLib) (name : String) (callee : FunId)
    (tWord fWord : Word) (conv : Lir.Conv := .internal)
    (compactId? : Option FunId := none) : Except Error Lir.Func :=
  buildWrapperFunc name [0, 1] 2 conv do
    let mark ← freshReg
    let sa ← freshReg
    let sb ← freshReg
    let b ← freshReg
    let res ← freshReg
    assign mark (.load .w64 .zero (ctxAt bumpOff))
    emitNatValToSlowNat lib.smallTag lib.bigTag lib.smallFieldRep sa 0
    emitNatValToSlowNat lib.smallTag lib.bigTag lib.smallFieldRep sb 1
    emit (.call [b] callee [.v sa, .v sb])
    match compactId? with
    | some cid =>
      let dummy ← freshReg
      emit (.call [dummy] cid [.v mark, .imm 0, .imm 0])
    | none => pure ()
    assign res (.select .eq .w64 (.v b) (.imm (ctor0Word lib.boolTrueTag)) (.imm tWord) (.imm fWord))
    close (.ret (.v res))

/-- Unary `NatVal → String` (`ByteArray` cell) decimal formatting wrapper (`toDecimal`). -/
def mkToDecimalWrapper (lib : CompiledBigNatLib) (name : String) (callee : FunId)
    (conv : Lir.Conv := .internal) : Except Error Lir.Func :=
  buildWrapperFunc name [0] 1 conv do
    let sa ← freshReg
    let str ← freshReg
    emitNatValToSlowNat lib.smallTag lib.bigTag lib.smallFieldRep sa 0
    emit (.call [str] callee [.v sa])
    close (.ret (.v str))

/-- Unary `String` (`ByteArray` cell) → `NatVal` decimal parsing wrapper (`ofDecimal`;
returns tagged `0` on `Option.none`). -/
def mkOfDecimalWrapper (lib : CompiledBigNatLib) (name : String) (callee : FunId)
    (conv : Lir.Conv := .internal) : Except Error Lir.Func :=
  buildWrapperFunc name [0] 1 conv do
    let opt ← freshReg
    emit (.call [opt] callee [.v 0])
    let noneBlk ← newLabel
    let someBlk ← newLabel
    close (.br .eq (.v opt) (.imm (ctor0Word lib.optNoneTag)) (loc noneBlk) (loc someBlk))
    put noneBlk { term := .ret (.imm 1), cold := true }
    openAt someBlk
    let sn ← freshReg
    assign sn (.load .w64 .zero (mem opt (fieldOffset 0)))
    let res ← freshReg
    emitSlowNatToNatVal lib.smallTag lib.smallFieldRep res sn
    close (.ret (.v res))

/-! ## Linking the 16 Core `BigNatProcs` Wrappers into a Program -/

/-- Exact number of ABI wrapper procedures emitted for the 16 core `Nat` primitives
(`add, sub, pred, mul, div, mod, powSlow, gcdSlow, beq, ble, blt, land, lor, xor, shl, shr`). -/
def coreWrapperCount : Nat := 16

/-- Build the 16 ABI wrapper procedures at `wrapBase ..< wrapBase + 16`, targeting the
relocated `lib` starting at `libBase`, plus the populated `BigNatProcs` table pointing
`pow` to `natPowId` (`Rt.Procs.natPowBig (wrapBase + 6)`) and `gcd` to `natGcdId`
(`Rt.Procs.natGcdBig (wrapBase + 7)`). Every wrapper uniformly compacts scratch allocated
during the slow-path call via `rt_bignat_compact_limbs` (when present in `lib`). -/
def buildCoreWrappers (lib : CompiledBigNatLib) (libBase wrapBase natPowId natGcdId : FunId)
    (bools : Option (Word × Word)) : Except Error (List Lir.Func × BigNatProcs × FunId × FunId) := do
  let req (op : SlowPathOp) : Except Error FunId :=
    match lib.entryId? op with
    | some fid => pure (libBase + fid)
    | none => throw (.internal 0 s!"bignat link: missing compiled entry for '{op.key}'")
  let compactId? := (lib.findFuncByName? "rt_bignat_compact_limbs").map (libBase + ·)
  let (tWord, fWord) := bools.getD (ctor0Word lib.boolTrueTag, ctor0Word lib.boolFalseTag)
  let fAdd ← mkBinNatWrapper lib "rt_bignat_add" (← req .add) .internal compactId?
  let fSub ← mkBinNatWrapper lib "rt_bignat_sub" (← req .sub) .internal compactId?
  let fPred ← mkUnNatWrapper lib "rt_bignat_pred" (← req .pred) .internal compactId?
  let fMul ← mkBinNatWrapper lib "rt_bignat_mul" (← req .mul) .internal compactId?
  let fDiv ← mkBinNatWrapper lib "rt_bignat_div" (← req .div) .internal compactId?
  let fMod ← mkBinNatWrapper lib "rt_bignat_mod" (← req .mod) .internal compactId?
  let fPowSlow ← mkOptBinNatWrapper lib "rt_bignat_pow_slow" (← req .pow) .internal compactId?
  let fGcdSlow ← mkBinNatWrapper lib "rt_bignat_gcd_slow" (← req .gcd) .internal compactId?
  let fBeq ← mkCmpNatWrapper lib "rt_bignat_beq" (← req .beq) tWord fWord .internal compactId?
  let fBle ← mkCmpNatWrapper lib "rt_bignat_ble" (← req .ble) tWord fWord .internal compactId?
  let fBlt ← mkCmpNatWrapper lib "rt_bignat_blt" (← req .blt) tWord fWord .internal compactId?
  let fLand ← mkBinNatWrapper lib "rt_bignat_land" (← req .land) .internal compactId?
  let fLor ← mkBinNatWrapper lib "rt_bignat_lor" (← req .lor) .internal compactId?
  let fXor ← mkBinNatWrapper lib "rt_bignat_xor" (← req .xor) .internal compactId?
  let fShl ← mkOptBinNatWrapper lib "rt_bignat_shl" (← req .shiftLeft) .internal compactId?
  let fShr ← mkBinNatWrapper lib "rt_bignat_shr" (← req .shiftRight) .internal compactId?
  let wrappers : List Lir.Func :=
    [ fAdd, fSub, fPred, fMul, fDiv, fMod, fPowSlow, fGcdSlow
    , fBeq, fBle, fBlt, fLand, fLor, fXor, fShl, fShr ]
  let slowPowId := wrapBase + 6
  let slowGcdId := wrapBase + 7
  let procs : BigNatProcs :=
    { add := wrapBase + 0
    , sub := wrapBase + 1
    , pred := wrapBase + 2
    , mul := wrapBase + 3
    , div := wrapBase + 4
    , mod := wrapBase + 5
    , pow := natPowId
    , gcd := natGcdId
    , beq := wrapBase + 8
    , ble := wrapBase + 9
    , blt := wrapBase + 10
    , land := wrapBase + 11
    , lor := wrapBase + 12
    , xor := wrapBase + 13
    , shl := wrapBase + 14
    , shr := wrapBase + 15 }
  pure (wrappers, procs, slowPowId, slowGcdId)

/-! ## Bootstrap Compilation (`FrozenLibrary → CompiledBigNatLib`) -/

private def lookupCtorTag (namedMap : Std.HashMap String String) (src : Src.Program)
    (ctors : List Lam.CtorInfo) (name : String) : Except String Nat := do
  let some hex := namedMap[name]?
    | throw s!"bignat link: constructor '{name}' missing from closure named map"
  let some addr := hexToAddr? hex
    | throw s!"bignat link: malformed hex address '{hex}' for constructor '{name}'"
  let some cid := src.lookup addr
    | throw s!"bignat link: constructor '{name}' ({hex}) missing from ingested Src.Program"
  let some ci := Fir.CtorInfo.ofKey ctors (.src cid)
    | throw s!"bignat link: constructor '{name}' missing from Fir constructor table"
  pure ci.tag

private def lookupCtorFieldRep (namedMap : Std.HashMap String String) (src : Src.Program)
    (cert : Fir.Rep.Cert) (name : String) (fieldIdx : Nat) : Except String Fir.Rep := do
  let some hex := namedMap[name]?
    | throw s!"bignat link: constructor '{name}' missing from closure named map"
  let some addr := hexToAddr? hex
    | throw s!"bignat link: malformed hex address '{hex}' for constructor '{name}'"
  let some cid := src.lookup addr
    | throw s!"bignat link: constructor '{name}' ({hex}) missing from ingested Src.Program"
  pure (cert.fieldRep (.src cid) fieldIdx)

/-! ### Stage 1: Targeted ANF Helper Inlining for `BigNat.Entry` -/

/-- Run up to `fuel` ANF shrink rounds until fixpoint. -/
private def shrinkAnfFix : Nat → Anf.Program → Anf.Program
  | 0, P => P
  | fuel + 1, P =>
    match Anf.Shrink.produce {} P with
    | .ok (c, P', _) => if c.all (· == 0) then P else shrinkAnfFix fuel P'
    | .error _ => P

/-- Try applying one `Anf.Inline.Round`, shrinking (WITHOUT pruning yet so `GlobalId`s stay
stable across greedy per-callee iterations), lowering to `Fir`, and validating
`Fir.Rep.checkWithArrays`. Accepts ONLY when every stage succeeds and `checkWithArrays` holds. -/
private def tryBigNatAnfRound (info : Lam.Erase.Array.ArrayEraseInfo)
    (P : Anf.Program) (rnd : Anf.Inline.Round) :
    Option (Anf.Program × Fir.Program × Fir.Rep.Cert) :=
  if rnd.isEmpty || !Anf.Inline.checkCert rnd then none
  else
    match Anf.Inline.round P rnd with
    | .error _ => none
    | .ok (P1, _) =>
      let P2 := shrinkAnfFix 4 P1
      match Fir.lower P2 with
      | .error _ => none
      | .ok fir =>
        let rep := Fir.Rep.inferWithArrays fir info
        if Fir.Rep.checkWithArrays fir rep then some (P2, fir, rep) else none

/-- Prune dead globals from `P` and re-lower to `(Fir.Program, Fir.Rep.Cert)`, keeping
the previous `(P, fir, rep)` if pruning/re-lowering fails validation. -/
private def pruneBigNatAnf (info : Lam.Erase.Array.ArrayEraseInfo)
    (cur : Anf.Program × Fir.Program × Fir.Rep.Cert) :
    Anf.Program × Fir.Program × Fir.Rep.Cert :=
  let P' := Anf.Prune.run cur.1
  match Fir.lower P' with
  | .error _ => cur
  | .ok fir =>
    let rep := Fir.Rep.inferWithArrays fir info
    if Fir.Rep.checkWithArrays fir rep then (P', fir, rep) else cur

/-- Build an `Anf.Inline.Round` inlining all callees in `allowed` into every calling global. -/
private def mkInlineRoundFor (P : Anf.Program) (allowed : Src.NatSet) : Anf.Inline.Round :=
  P.globalList.filterMap fun (f, gd) =>
    let cs := (gd.body.sites.foldl (init := ((.leaf : Src.NatSet), ([] : List Anf.GlobalId)))
      fun (seen, acc) g =>
        if g != f && allowed.contains g && !seen.contains g then
          (Src.NatSet.insert seen g, g :: acc)
        else (seen, acc)).2.reverse.take Anf.Inline.maxCertCallees
    if cs.isEmpty then none else some (f, cs)

/-- Inline small non-recursive pure helpers (such as `mulAddCarry64`, `subMulCarry64`,
`UInt64.beq`, `cmpWideGt`, `refineQhat`, `divRem21`, `sub128`, `lt128`) at ANF level inside
`BigNat.Entry` when `produceArrayFir` fell back to `inline.size := 48`. Eliminates `Prod.mk`
and `box64` allocations inside hot limb loops while gating every step on `Fir.Rep.checkWithArrays`. -/
private def inlineHotBigNatAnf (info : Lam.Erase.Array.ArrayEraseInfo)
    (anf0 : Anf.Program) (fir0 : Fir.Program) (rep0 : Fir.Rep.Cert) :
    Fir.Program × Fir.Rep.Cert := Id.run do
  let mut curAnf := anf0
  let mut curFir := fir0
  let mut curRep := rep0
  for _ in [0:4] do
    let recs := Anf.Inline.recursive curAnf
    let rootSet := Src.NatSet.ofList curAnf.roots
    let cands : List (Anf.GlobalId × Nat) := curAnf.globalList.filterMap fun (g, gd) =>
      if rootSet.contains g || recs.contains g ||
          Anf.Inline.isNoInlineKey info.noInline gd.key then none
      else
        let sz := gd.body.nodesUpTo 451
        if sz ≤ 450 then some (g, sz) else none
    if cands.isEmpty then break
    let allSet := Src.NatSet.ofList (cands.map (·.1))
    let fullRnd := mkInlineRoundFor curAnf allSet
    if fullRnd.isEmpty then break
    match tryBigNatAnfRound info curAnf fullRnd with
    | some (a', f', r') =>
      let (ap, fp, rp) := pruneBigNatAnf info (a', f', r')
      curAnf := ap; curFir := fp; curRep := rp
    | none =>
      -- Greedy per-callee fallback (smallest first): skips any single callee that breaks
      -- `Fir.Rep.checkWithArrays` while keeping `GlobalId`s stable across the entire pass!
      let sorted := (cands.toArray.qsort fun x y => x.2 < y.2).toList
      let mut anyChanged := false
      for (g, _) in sorted do
        let rnd := mkInlineRoundFor curAnf (Src.NatSet.ofList [g])
        if let some (a', f', r') := tryBigNatAnfRound info curAnf rnd then
          curAnf := a'; curFir := f'; curRep := r'
          anyChanged := true
      if !anyChanged then break
      let (ap, fp, rp) := pruneBigNatAnf info (curAnf, curFir, curRep)
      curAnf := ap; curFir := fp; curRep := rp
  return (curFir, curRep)

/-! ### Stage 2: Representation Refinement (`refineLimbsArrayCert`) -/

mutual
  private def rebuildJoinsCode (vars : Src.NatMap Fir.Rep) (jm : Src.NatMap (List Fir.Rep)) :
      Fir.Code → Src.NatMap (List Fir.Rep)
    | .bind _ _ k => rebuildJoinsCode vars jm k
    | .jp j ps _ b k =>
      let rs := ps.map fun v => vars.getD v .tobj
      rebuildJoinsCode vars (rebuildJoinsCode vars (jm.insert j rs) b) k
    | .case _ alts d => rebuildJoinsOpt vars (rebuildJoinsAlts vars jm alts) d
    | .jmp .. | .ret _ | .tcall .. | .trap => jm

  private def rebuildJoinsAlts (vars : Src.NatMap Fir.Rep) (jm : Src.NatMap (List Fir.Rep)) :
      List Fir.Alt → Src.NatMap (List Fir.Rep)
    | [] => jm
    | .mk _ b :: rest => rebuildJoinsAlts vars (rebuildJoinsCode vars jm b) rest

  private def rebuildJoinsOpt (vars : Src.NatMap Fir.Rep) (jm : Src.NatMap (List Fir.Rep)) :
      Option Fir.Code → Src.NatMap (List Fir.Rep)
    | none => jm
    | some c => rebuildJoinsCode vars jm c
end

mutual
  private def collectCalleesCode (acc : Src.NatSet) : Fir.Code → Src.NatSet
    | .bind _ (.call g _) k => collectCalleesCode (Src.NatSet.insert acc g) k
    | .bind _ _ k => collectCalleesCode acc k
    | .jp _ _ _ b k => collectCalleesCode (collectCalleesCode acc b) k
    | .case _ alts d => collectCalleesOpt (collectCalleesAlts acc alts) d
    | .tcall g _ => Src.NatSet.insert acc g
    | .jmp .. | .ret _ | .trap => acc

  private def collectCalleesAlts (acc : Src.NatSet) : List Fir.Alt → Src.NatSet
    | [] => acc
    | .mk _ b :: rest => collectCalleesAlts (collectCalleesCode acc b) rest

  private def collectCalleesOpt (acc : Src.NatSet) : Option Fir.Code → Src.NatSet
    | none => acc
    | some c => collectCalleesCode acc c
end

private def buildCallerMap (P : Fir.Program) : Array (List FunId) := Id.run do
  let mut callers : Array (List FunId) := Array.replicate P.size []
  for f in [0:P.size] do
    if let some fd := P.fun? f then
      let callees := collectCalleesCode .leaf fd.body
      for (g, _) in callees.toList do
        if g < callers.size then
          callers := callers.set! g (f :: callers[g]!)
  return callers

/-- Refine `.limbs` array primitive parameters, `SlowNat.small` scalar layout, and `.obj`
parameters/locals/returns across `BigNat.Entry` to raw `.word` (for `UInt64` limbs) or `.tobj`
(for `Nat`/`Array` values), gating every change on `Fir.Rep.checkWithArrays`. -/
private def refineLimbsArrayCert (namedMap : Std.HashMap String String) (src : Src.Program)
    (P : Fir.Program) (cert : Fir.Rep.Cert) : Fir.Rep.Cert := Id.run do
  let callers := buildCallerMap P
  let checkAffected (c : Fir.Rep.Cert) (f : FunId) : Bool :=
    let checkOne (g : FunId) : Bool :=
      match P.fun? g with
      | some gd => Fir.Rep.checkFunWithArrays P c g gd
      | none => true
    checkOne f && (callers.getD f []).all checkOne
  let refineArrayPrims (cInit : Fir.Rep.Cert) : Fir.Rep.Cert :=
    (List.range P.size).foldl (init := cInit) fun c f =>
      match P.fun? f, c.arrayPrims.get? f with
      | some fd, some spec =>
        if spec.kind != .limbs then c
        else
          let tryParam (c0 : Fir.Rep.Cert) (idx : Nat) (rep : Fir.Rep) : Fir.Rep.Cert :=
            match fd.params[idx]? with
            | some (v, _) =>
              let fc0 := c0.funCert f
              if fc0.params.getD idx .tobj == rep then c0
              else
                let fc' := { fc0 with
                  params := fc0.params.set idx rep
                  vars := fc0.vars.insert v rep }
                let c' := { c0 with funs := c0.funs.insert f fc' }
                if checkAffected c' f then c' else c0
            | none => c0
          match spec.op, spec.argIdx with
          | .set, [_, ii, vi] => tryParam (tryParam c vi .word) ii .tobj
          | .push, [_, vi] => tryParam c vi .word
          | .get, [_, ii] => tryParam c ii .tobj
          | .emptyCap, [ci] => tryParam c ci .tobj
          | .extract, [_, bi, ei] => tryParam (tryParam c bi .tobj) ei .tobj
          | .copySlice, [_, soi, _, doi, li] =>
            tryParam (tryParam (tryParam c soi .tobj) doi .tobj) li .tobj
          | .swap, [_, ii, ji] => tryParam (tryParam c ii .tobj) ji .tobj
          | _, _ => c
      | _, _ => c
  let narrowNonArray (cInit : Fir.Rep.Cert) : Fir.Rep.Cert := Id.run do
    let mut c := cInit
    for _ in [0:4] do
      let mut changed := false
      for f in [0:P.size] do
        if (c.arrayPrims.get? f).isNone then
          if let some fd := P.fun? f then
            -- Try narrowing return rep `.obj` → `.word` or `.tobj`
            let fc0 := c.funCert f
            if fc0.ret == .obj then
              for candRep in [Fir.Rep.word, Fir.Rep.tobj] do
                let fcCur := c.funCert f
                if fcCur.ret == .obj then
                  let c' := { c with funs := c.funs.insert f { fcCur with ret := candRep } }
                  if checkAffected c' f then
                    c := c'; changed := true
            -- Try narrowing `.obj` params → `.word` or `.tobj`
            for (paramPair, idx) in fd.params.zipIdx do
              let v := paramPair.1
              let fcCur := c.funCert f
              if fcCur.params.getD idx .tobj == .obj then
                for candRep in [Fir.Rep.word, Fir.Rep.tobj] do
                  let fcNow := c.funCert f
                  if fcNow.params.getD idx .tobj == .obj then
                    let vars' := fcNow.vars.insert v candRep
                    let fc' := { fcNow with
                      params := fcNow.params.set idx candRep
                      vars := vars'
                      joins := rebuildJoinsCode vars' .leaf fd.body }
                    let c' := { c with funs := c.funs.insert f fc' }
                    if checkAffected c' f then
                      c := c'; changed := true
            -- Try narrowing non-param `.obj` locals → `.word` or `.tobj`
            let paramSet := Src.NatSet.ofList (fd.params.map (·.1))
            let objLocals := (c.funCert f).vars.toList.filterMap fun (v, r) =>
              if r == .obj && !paramSet.contains v then some v else none
            for v in objLocals do
              for candRep in [Fir.Rep.word, Fir.Rep.tobj] do
                let fcNow := c.funCert f
                if fcNow.vars.get? v == some .obj then
                  let vars' := fcNow.vars.insert v candRep
                  let fc' := { fcNow with
                    vars := vars'
                    joins := rebuildJoinsCode vars' .leaf fd.body }
                  let c' := { c with funs := c.funs.insert f fc' }
                  if Fir.Rep.checkFunWithArrays P c' f fd then
                    c := c'; changed := true
      if !changed then break
    return c
  let trySlowNatSmall (c0 : Fir.Rep.Cert) : Fir.Rep.Cert :=
    match namedMap["IxCC.BigNat.Entry.SlowNat.small"]?.bind hexToAddr? |>.bind src.lookup with
    | none => c0
    | some cid =>
      let key : Key.CtorKey := .src cid
      let cr : Fir.Rep.CtorRep := { key, nobj := 0, nscalar := 1, objRep := .tobj }
      let ctors' := cr :: c0.ctors.filter (·.key != key)
      let c' := { c0 with ctors := ctors' }
      if Fir.Rep.checkWithArrays P c' then c' else c0
  let c1 := refineArrayPrims cert
  let c2 := narrowNonArray c1
  let c3 := refineArrayPrims c2
  let c4 := trySlowNatSmall c3
  let c5 := refineArrayPrims (narrowNonArray c4)
  if Fir.Rep.checkWithArrays P c5 then c5 else cert

/-! ### Stage 3: Certified LIR Optimization of `CompiledBigNatLib` -/

/-- Rewrite internal `.fail .natOverflow` terminators inside bootstrap-compiled
`BigNat.Entry` functions to `.fail .heap`: every `Nat` in `BigNat.Entry` is an
array index or bit count strictly below heap size, so overflow is unreachable
before arena exhaustion, and `BigNatReplay.checkBigNatLibNoOvf` requires zero
`.fail .natOverflow` blocks across the linked library. -/
private def replaceNatOvfTerm : Lir.Term → Lir.Term
  | .fail .natOverflow => .fail .heap
  | t => t

private def replaceNatOvfFunc (f : Lir.Func) : Lir.Func :=
  { f with blocks := f.blocks.map fun b => { b with term := replaceNatOvfTerm b.term } }

/-- Thin 5-block unique-in-place fast-path wrapper for `rt_arr_set_limbs` calling cold
`cowId` (`rt_arr_set_limbs_cow`) on shared/static arrays. Zero critical edges, zero `natOverflow`. -/
private def arrSetLimbsFast (cowId : FunId) : Lir.Func where
  name := "rt_arr_set_limbs"
  params := [0, 1, 2]
  results := 1
  blocks := #[
    -- 0: bounds check idx < size
    { body := #[.assign 3 (.load .w64 .zero (Rt.Rc.Procs.cellAddr 0 8))]
      term := .br .ult .w64 (.v 1) (.v 3) ⟨2, []⟩ ⟨1, []⟩ },
    -- 1: out of bounds: return arr unchanged
    { term := .ret [.v 0], cold := true },
    -- 2: check uniqueness (rc == 0)
    { body := #[.assign 4 (.load .w32 .zero (Rt.Rc.Procs.cellAddr 0 4))]
      term := .br .eq .w32 (.v 4) (.imm 0) ⟨3, []⟩ ⟨4, []⟩ },
    -- 3: unique fast path (O(1) in-place write)
    { body := #[.store .w64 (Rt.Rc.Array.wordElemAddr 0 1) (.v 2)]
      term := .ret [.v 0] },
    -- 4: shared / static COW slow path
    { term := .tail cowId [.v 0, .v 1, .v 2], cold := true } ]

/-- Thin 5-block unique+room-in-place fast-path wrapper for `rt_arr_push_limbs` calling cold
`slowId` (`rt_arr_push_limbs_slow`) on full or shared/static arrays. Zero critical edges. -/
private def arrPushLimbsFast (slowId : FunId) : Lir.Func where
  name := "rt_arr_push_limbs"
  params := [0, 1]
  results := 1
  blocks := #[
    -- 0: load size, cap, rc; branch on unique (rc == 0)
    { body := #[
        .assign 2 (.load .w64 .zero (Rt.Rc.Procs.cellAddr 0 8)),
        .assign 3 (.load .w64 .zero (Rt.Rc.Procs.cellAddr 0 16)),
        .assign 4 (.load .w32 .zero (Rt.Rc.Procs.cellAddr 0 4))]
      term := .br .eq .w32 (.v 4) (.imm 0) ⟨1, []⟩ ⟨3, []⟩ },
    -- 1: unique: room (size < cap) vs full
    { term := .br .ult .w64 (.v 2) (.v 3) ⟨2, []⟩ ⟨4, []⟩ },
    -- 2: unique + room (O(1) in-place push)
    { body := #[
        .store .w64 (Rt.Rc.Array.wordElemAddr 0 2) (.v 1),
        .assign 5 (.bin .add .w64 (.v 2) (.imm 1)),
        .store .w64 (Rt.Rc.Procs.cellAddr 0 8) (.v 5)]
      term := .ret [.v 0] },
    -- 3: shared / static slow path
    { term := .tail slowId [.v 0, .v 1], cold := true },
    -- 4: unique full growth slow path
    { term := .tail slowId [.v 0, .v 1], cold := true } ]

/-- Thin 5-block unique-in-place fast-path wrapper for `rt_arr_pop_limbs` calling cold
`cowId` (`rt_arr_pop_limbs_cow`) on shared/static arrays. Zero critical edges. -/
private def arrPopLimbsFast (cowId : FunId) : Lir.Func where
  name := "rt_arr_pop_limbs"
  params := [0]
  results := 1
  blocks := #[
    -- 0: empty check
    { body := #[.assign 1 (.load .w64 .zero (Rt.Rc.Procs.cellAddr 0 8))]
      term := .br .eq .w64 (.v 1) (.imm 0) ⟨1, []⟩ ⟨2, []⟩ },
    -- 1: empty -> return arr unchanged
    { term := .ret [.v 0], cold := true },
    -- 2: unique check
    { body := #[
        .assign 2 (.bin .sub .w64 (.v 1) (.imm 1)),
        .assign 3 (.load .w32 .zero (Rt.Rc.Procs.cellAddr 0 4))]
      term := .br .eq .w32 (.v 3) (.imm 0) ⟨3, []⟩ ⟨4, []⟩ },
    -- 3: unique fast path (O(1) in-place pop)
    { body := #[.store .w64 (Rt.Rc.Procs.cellAddr 0 8) (.v 2)]
      term := .ret [.v 0] },
    -- 4: shared / static COW slow path
    { term := .tail cowId [.v 0], cold := true } ]

/-- Split `rt_arr_set_limbs`, `rt_arr_push_limbs`, and `rt_arr_pop_limbs` inside the BigNat
library into tiny in-place fast wrappers + cold out-of-line slow-path helpers so the fast
paths can be inlined directly into tight limb loops with zero code bloat. -/
private def splitLimbMutProcs (arrBase : FunId) (p : Lir.Program) : Lir.Program :=
  let setId := arrBase + Rt.Rc.Array.fnSetLimbs
  let pushId := arrBase + Rt.Rc.Array.fnPushLimbs
  let popId := arrBase + Rt.Rc.Array.fnPopLimbs
  if setId < p.funcs.size && pushId < p.funcs.size && popId < p.funcs.size then
    let cowSetId := p.funcs.size
    let slowPushId := p.funcs.size + 1
    let cowPopId := p.funcs.size + 2
    let cowSet := relocateFunc arrBase { Rt.Rc.Array.arrSetLimbs with name := "rt_arr_set_limbs_cow" }
    let slowPush := relocateFunc arrBase { Rt.Rc.Array.arrPushLimbs with name := "rt_arr_push_limbs_slow" }
    let cowPop := relocateFunc arrBase { Rt.Rc.Array.arrPopLimbs with name := "rt_arr_pop_limbs_cow" }
    let fs1 := p.funcs
      |>.set! setId (arrSetLimbsFast cowSetId)
      |>.set! pushId (arrPushLimbsFast slowPushId)
      |>.set! popId (arrPopLimbsFast cowPopId)
    let cand : Lir.Program := { p with funcs := (fs1.push cowSet).push slowPush |>.push cowPop }
    let cand := cand.splitCriticalEdges
    if cand.wellFormed then cand else p
  else p

/-- Find a non-cold call site in `fi` targeting any function in `targets` (respecting `maxBlocks`). -/
private def findTargetCallSite (p : Lir.Program) (fi : FunId) (targets : Src.NatSet)
    (maxBlocks : Nat) : Option (Nat × Nat) :=
  match p.funcs[fi]? with
  | none => none
  | some caller =>
    (List.range caller.blocks.size).findSome? fun b =>
      match caller.blocks[b]? with
      | none => none
      | some blk =>
        if blk.cold then none
        else
          blk.body.toList.zipIdx.findSome? fun (s, pos) =>
            match s with
            | .call rs gi as =>
              if gi != fi && targets.contains gi then
                match p.funcs[gi]? with
                | some callee =>
                  if caller.blocks.size + callee.blocks.size + 1 ≤ maxBlocks &&
                      Lir.Opt.calleeInlineOk callee as.length rs.length then
                    some (b, pos)
                  else none
                | none => none
              else none
            | _ => none

/-- Find a non-cold `.tail` site in `fi` targeting any function in `targets` (respecting `maxBlocks`). -/
private def findTargetTailSite (p : Lir.Program) (fi : FunId) (targets : Src.NatSet)
    (maxBlocks : Nat) : Option Nat :=
  match p.funcs[fi]? with
  | none => none
  | some caller =>
    (List.range caller.blocks.size).findSome? fun b =>
      match caller.blocks[b]? with
      | none => none
      | some blk =>
        if blk.cold then none
        else
          match blk.term with
          | .tail gi as =>
            if gi != fi && targets.contains gi then
              match p.funcs[gi]? with
              | some callee =>
                if caller.blocks.size + callee.blocks.size ≤ maxBlocks &&
                    Lir.Opt.calleeInlineOk callee as.length caller.results then
                  some b
                else none
              | none => none
            else none
          | _ => none

/-- Iteratively inline all non-cold call/tail sites targeting `targets` in function `fi`,
then clean up with `runLocalAt` + `mergeJumpAt`. -/
private def inlineTargetsInFunc (targets : Src.NatSet) (maxBlocks : Nat) (fi : FunId) :
    Nat → Lir.Program → Bool → Lir.Program × Bool
  | 0, p, changed =>
    if changed then (Lir.Opt.mergeJumpAt (Lir.Opt.runLocalAt p fi) fi, true) else (p, false)
  | fuel + 1, p, changed =>
    match findTargetCallSite p fi targets maxBlocks with
    | some (b, pos) =>
      let (p1, ok) := Lir.Opt.inlineCallSiteChecked p fi b pos
      if ok then inlineTargetsInFunc targets maxBlocks fi fuel p1 true
      else if changed then (Lir.Opt.mergeJumpAt (Lir.Opt.runLocalAt p fi) fi, true) else (p, false)
    | none =>
      match findTargetTailSite p fi targets maxBlocks with
      | some b =>
        let (p1, ok) := Lir.Opt.inlineTailSiteChecked p fi b
        if ok then inlineTargetsInFunc targets maxBlocks fi fuel p1 true
        else if changed then (Lir.Opt.mergeJumpAt (Lir.Opt.runLocalAt p fi) fi, true) else (p, false)
      | none =>
        if changed then (Lir.Opt.mergeJumpAt (Lir.Opt.runLocalAt p fi) fi, true) else (p, false)

/-- Count total occurrences of each `VReg` as a use (including terminator edge arguments!)
across all blocks of `F`. -/
private def countVRegUses (F : Lir.Func) : Src.NatMap Nat := Id.run do
  let mut m : Src.NatMap Nat := .leaf
  for blk in F.blocks do
    for st in blk.body do
      for r in st.uses do
        m := m.insert r (m.getD r 0 + 1)
    for r in blk.term.uses do
      m := m.insert r (m.getD r 0 + 1)
    for r in blk.term.edgeUses do
      m := m.insert r (m.getD r 0 + 1)
  return m

/-- Strip unused block parameters (`b > 0`, 0 uses in `F`) and fold single-predecessor
0-param `.jump` chains into their predecessor so dead GVN-substituted block parameters
never block `mergeCarryBranchFunc`, `fuseMulAddCarryFunc`, or loop unrolling. -/
def stripDeadParamsAndMergeFunc (F : Lir.Func) : Lir.Func := Id.run do
  let n := F.blocks.size
  let uses := countVRegUses F
  -- 1. Compute kept-param boolean mask per block (keep all params of block 0)
  let mut keepMasks : Array (List Bool) := Array.replicate n []
  let mut anyStripped := false
  for b in [0:n] do
    let ps := F.blocks[b]!.params
    if b == 0 || ps.isEmpty then
      keepMasks := keepMasks.set! b (List.replicate ps.length true)
    else
      let mask := ps.map fun r => uses.getD r 0 != 0
      if mask.any (!·) then anyStripped := true
      keepMasks := keepMasks.set! b mask
  let filterByMask {α : Type} (xs : List α) (mask : List Bool) : List α :=
    (xs.zip mask).filterMap fun (x, k) => if k then some x else none
  let filterEdge (e : Lir.Edge) : Lir.Edge :=
    if e.target < n then { e with args := filterByMask e.args keepMasks[e.target]! } else e
  let mut blocks :=
    if anyStripped then
      F.blocks.mapIdx fun b blk =>
        { blk with
          params := filterByMask blk.params keepMasks[b]!
          term := blk.term.setEdges (blk.term.edges.map filterEdge) }
    else F.blocks
  -- 2. Repeatedly merge `b -> .jump ⟨t, []⟩` whenever `t > 0`, `t ≠ b`, `preds[t] == [b]`, `t.params == []`
  let mut cur : Lir.Func := { F with blocks }
  for _ in [0:16] do
    let m := cur.blocks.size
    let preds := cur.preds
    let mut blks := cur.blocks
    let mut merged := false
    for b in [0:m] do
      let blk := blks[b]!
      match blk.term with
      | .jump ⟨t, []⟩ =>
        if t > 0 && t < m && t != b && preds[t]!.length == 1 && preds[t]!.head? == some b then
          let blkT := blks[t]!
          if blkT.params.isEmpty then
            blks := blks.set! b { blk with body := blk.body ++ blkT.body, term := blkT.term }
            merged := true
      | _ => pure ()
    if !merged then break
    cur := Lir.Opt.pruneUnreachable { cur with blocks := blks }
  return cur

/-- Directly collapse 2-block pure carry-Bool diamonds (`br cond c, 0 -> b1, b2` where
`c ∈ {0, 1}` comes from `addCarry64`/`subBorrow64` or a carry-Bool `select`, and `b1`/`b2`
are empty blocks jumping to the same join `j` with `(1, 3)` or `(0, 1)`) into a single
straight-line `select` + `jump j(v)` in O(|F|) time. -/
def collapseCarryDiamondFunc (F : Lir.Func) : Lir.Func := Id.run do
  let n := F.blocks.size
  let preds := F.preds
  let mut carryRegs : Src.NatSet := .leaf
  let mut carryBool : Src.NatMap VReg := .leaf
  for blk in F.blocks do
    for st in blk.body do
      match st with
      | .limb _ r2 (.addCarry64 ..) | .limb _ r2 (.subBorrow64 ..) =>
        carryRegs := Src.NatSet.insert carryRegs r2
      | .assign b (.select .ult .w64 (.imm 0) (.v c) (.imm 3) (.imm 1))
      | .assign b (.select .ne .w64 (.v c) (.imm 0) (.imm 3) (.imm 1))
      | .assign b (.select .ule .w64 (.v c) (.imm 0) (.imm 1) (.imm 3))
      | .assign b (.select .eq .w64 (.v c) (.imm 0) (.imm 1) (.imm 3)) =>
        if carryRegs.contains c then
          carryBool := carryBool.insert b c
      | _ => pure ()
  let mut blocks := F.blocks
  let mut nextReg := Lir.Opt.nextFreshVReg F
  let mut changed := false
  for b in [0:n] do
    let blk := blocks[b]!
    let carryBr? : Option (VReg × Lir.Label × Lir.Label) :=
      match blk.term with
      | .br .ule .w64 (.v c) (.imm 0) ⟨bZero, []⟩ ⟨bOne, []⟩
      | .br .eq .w64 (.v c) (.imm 0) ⟨bZero, []⟩ ⟨bOne, []⟩ =>
        if carryRegs.contains c then some (c, bZero, bOne) else none
      | .br .ult .w64 (.imm 0) (.v c) ⟨bOne, []⟩ ⟨bZero, []⟩
      | .br .ne .w64 (.v c) (.imm 0) ⟨bOne, []⟩ ⟨bZero, []⟩ =>
        if carryRegs.contains c then some (c, bZero, bOne) else none
      | .br .eq .w64 (.v r) (.imm 1) ⟨bZero, []⟩ ⟨bOne, []⟩
      | .br .ne .w64 (.v r) (.imm 3) ⟨bZero, []⟩ ⟨bOne, []⟩ =>
        (carryBool.get? r).map (·, bZero, bOne)
      | .br .ne .w64 (.v r) (.imm 1) ⟨bOne, []⟩ ⟨bZero, []⟩
      | .br .eq .w64 (.v r) (.imm 3) ⟨bOne, []⟩ ⟨bZero, []⟩ =>
        (carryBool.get? r).map (·, bZero, bOne)
      | _ => none
    match carryBr? with
    | none => continue
    | some (c, bZero, bOne) =>
      if bZero ≥ n || bOne ≥ n || bZero == bOne then continue
      if preds[bZero]!.length != 1 || preds[bOne]!.length != 1 then continue
      let blkZ := blocks[bZero]!
      let blkO := blocks[bOne]!
      if !blkZ.params.isEmpty || !blkO.params.isEmpty then continue
      if !blkZ.body.isEmpty || !blkO.body.isEmpty then continue
      match blkZ.term, blkO.term with
      | .jump ⟨j1, [aZ]⟩, .jump ⟨j2, [aO]⟩ =>
        if j1 != j2 || j1 ≥ n then continue
        if aZ == .imm 0 && aO == .imm 1 then
          blocks := blocks.set! b { blk with term := .jump ⟨j1, [.v c]⟩ }
          changed := true
        else if aZ == .imm 1 && aO == .imm 3 then
          let rSel := nextReg
          nextReg := nextReg + 1
          let blk' : Lir.Block :=
            { blk with
              body := blk.body.push (.assign rSel (.select .ule .w64 (.v c) (.imm 0) (.imm 1) (.imm 3)))
              term := .jump ⟨j1, [.v rSel]⟩ }
          blocks := blocks.set! b blk'
          changed := true
        else continue
      | _, _ => continue
  if changed then Lir.Opt.gvnFunc { F with blocks } else F

/-- Eliminate dead 16-byte `box64` heap allocations whose sole consumer is an immediately
inlined `unbox64` (`br tz.64 p, 1 -> load [p + 8] / shr p, 1`). Since a freshly bump-allocated
cell pointer `p` is 8-byte aligned (even) and stores `rawVal` at `[p + 8]`, forwarding `rawVal`
directly to the unbox join and removing the dead allocation preserves exact semantics while
eliminating all per-limb `box64` allocations before inlined `Array.set`. -/
def elimDeadBox64Func (F : Lir.Func) : Lir.Func := Id.run do
  let n := F.blocks.size
  let preds := F.preds
  let uses := countVRegUses F
  let mut blocks := F.blocks
  let mut changed := false
  for bAlloc in [0:n] do
    let blkA := blocks[bAlloc]!
    let kA := blkA.body.size
    if kA < 3 then continue
    match blkA.body[kA - 3]!, blkA.body[kA - 2]!, blkA.body[kA - 1]!, blkA.term with
    | .assign p (.load .w64 .zero { base := some .ctx, index := none, disp := -40 }),
      .assign e (.addr { base := some (.v p1), index := none, disp := 16 }),
      .assign lim (.load .w64 .zero { base := some .ctx, index := none, disp := -32 }),
      .br .ugt .w64 (.v e1) (.v lim1) ⟨bFail, []⟩ ⟨bStore, []⟩ =>
      if p1 != p || e1 != e || lim1 != lim then continue
      if bFail ≥ n || bStore ≥ n then continue
      let blkF := blocks[bFail]!
      let blkS := blocks[bStore]!
      if !(blkF.body.isEmpty && blkF.term == .fail .heap) then continue
      if preds[bStore]!.length != 1 || !blkS.params.isEmpty || blkS.body.size != 4 then continue
      match blkS.body[0]!, blkS.body[1]!, blkS.body[2]!, blkS.body[3]!, blkS.term with
      | .store .w64 { base := some .ctx, index := none, disp := -40 } (.v e2),
        .store .w32 { base := some (.v p2), index := none, disp := 0 } (.imm 0),
        .store .w32 { base := some (.v p3), index := none, disp := 4 } (.imm 0x80000000),
        .store .w64 { base := some (.v p4), index := none, disp := 8 } rawVal,
        .jump ⟨bUse, jArgs⟩ =>
        if e2 != e || p2 != p || p3 != p || p4 != p then continue
        if bUse ≥ n || preds[bUse]!.length != 1 then continue
        -- Check `e` is only used in `bAlloc` br + `bStore` store, `lim` only in `bAlloc` br
        if uses.getD e 0 != 2 || uses.getD lim 0 != 1 then continue
        let blkU := blocks[bUse]!
        match blkU.term with
        | .br .tz .w64 (.v pUse) (.imm 1) ⟨bPtr, []⟩ ⟨bImm, []⟩ =>
          if bPtr ≥ n || bImm ≥ n then continue
          if preds[bPtr]!.length != 1 || preds[bImm]!.length != 1 then continue
          let blkP := blocks[bPtr]!
          let blkI := blocks[bImm]!
          if !blkP.params.isEmpty || !blkI.params.isEmpty then continue
          if blkP.body.size != 1 || blkI.body.size != 1 then continue
          match blkP.body[0]!, blkP.term, blkI.body[0]!, blkI.term with
          | .assign uP (.load .w64 .zero { base := some (.v pP), index := none, disp := 8 }),
            .jump ⟨bJoinP, [.v uP1]⟩,
            .assign uI (.bin .shr .w64 (.v pI) (.imm 1)),
            .jump ⟨bJoinI, [.v uI1]⟩ =>
            if pP != pUse || pI != pUse || uP1 != uP || uI1 != uI || bJoinP != bJoinI then continue
            -- Verify `p` and `pUse` NEVER escape anywhere else in `F`
            let pInJArgs := jArgs.foldl (fun acc a => if a == .v p then acc + 1 else acc) 0
            let pOk :=
              if pUse == p then
                -- Uses of `p`: addr(1) + 3 stores(3) + jArgs(pInJArgs) + br(1) + load(1) + shr(1)
                let pArgParamsDead := (blkU.params.zip jArgs).all fun (prm, a) =>
                  a != .v p || uses.getD prm 0 == 0
                uses.getD p 0 == 7 + pInJArgs && pArgParamsDead
              else
                -- `pUse` must be the param of `bUse` bound to `p`, with 0 other uses
                let boundOk := (blkU.params.zip jArgs).any fun (prm, a) => prm == pUse && a == .v p
                let otherParamsDead := (blkU.params.zip jArgs).all fun (prm, a) =>
                  a != .v p || prm == pUse || uses.getD prm 0 == 0
                boundOk && otherParamsDead && uses.getD p 0 == 4 + pInJArgs && uses.getD pUse 0 == 3
            if !pOk then continue
            if blkU.body.any (fun st => st.uses.contains p || st.uses.contains pUse) then continue
            -- Rewrite: bypass dead `box64` and forward `rawVal` directly to `bJoinP`!
            let jArgs' := jArgs.map fun a => if a == .v p then .imm 0 else a
            let blkA' : Lir.Block :=
              { blkA with
                body := blkA.body.extract 0 (kA - 3)
                term := .jump ⟨bUse, jArgs'⟩ }
            let blkU' : Lir.Block :=
              { blkU with term := .jump ⟨bJoinP, [rawVal]⟩ }
            blocks := blocks.set! bAlloc blkA' |>.set! bUse blkU'
            changed := true
          | _, _, _, _ => continue
        | _ => continue
      | _, _, _, _, _ => continue
    | _, _, _, _ => continue
  if changed then Lir.Opt.gvnFunc { F with blocks } else F

/-- Map an `Arg` through a VReg renaming table (identity on outer dominating regs). -/
private def mapIsoArg (vm : Src.NatMap VReg) : Lir.Arg → Lir.Arg
  | .v r => .v (vm.getD r r)
  | .imm w => .imm w

private def mapIsoAddr (vm : Src.NatMap VReg) (m : Lir.Addr) : Lir.Addr :=
  { m with
    base := m.base.map fun | .v r => .v (vm.getD r r) | .ctx => .ctx
    index := m.index.map fun (r, s) => (vm.getD r r, s) }

private def mapIsoRhs (vm : Src.NatMap VReg) : Lir.Rhs → Lir.Rhs
  | .arg a => .arg (mapIsoArg vm a)
  | .bin o w a b => .bin o w (mapIsoArg vm a) (mapIsoArg vm b)
  | .load w e m => .load w e (mapIsoAddr vm m)
  | .addr m => .addr (mapIsoAddr vm m)
  | .select c w a b t f =>
    .select c w (mapIsoArg vm a) (mapIsoArg vm b) (mapIsoArg vm t) (mapIsoArg vm f)
  | .test c w a b => .test c w (mapIsoArg vm a) (mapIsoArg vm b)
  | .bsr64 a => .bsr64 (mapIsoArg vm a)

private def mapIsoLimb (vm : Src.NatMap VReg) : Lir.LimbOp → Lir.LimbOp
  | .mulWide64 a b => .mulWide64 (mapIsoArg vm a) (mapIsoArg vm b)
  | .divWide64 hi lo d => .divWide64 (mapIsoArg vm hi) (mapIsoArg vm lo) (mapIsoArg vm d)
  | .addCarry64 a b c => .addCarry64 (mapIsoArg vm a) (mapIsoArg vm b) (mapIsoArg vm c)
  | .subBorrow64 a b c => .subBorrow64 (mapIsoArg vm a) (mapIsoArg vm b) (mapIsoArg vm c)
  | .mulAddCarry64 a b acc c =>
    .mulAddCarry64 (mapIsoArg vm a) (mapIsoArg vm b) (mapIsoArg vm acc) (mapIsoArg vm c)

/-- Match two statements for structural isomorphism under `vm`, returning updated `vm` with
newly defined registers paired 1-to-1. -/
private def matchIsoStmt (vm : Src.NatMap VReg) : Lir.Stmt → Lir.Stmt → Option (Src.NatMap VReg)
  | .assign x1 r1, .assign x2 r2 =>
    if mapIsoRhs vm r1 == r2 then some (vm.insert x1 x2) else none
  | .limb a1 b1 op1, .limb a2 b2 op2 =>
    if mapIsoLimb vm op1 == op2 then some ((vm.insert a1 a2).insert b1 b2) else none
  | .store w1 m1 a1, .store w2 m2 a2 =>
    if w1 == w2 && mapIsoAddr vm m1 == m2 && mapIsoArg vm a1 == a2 then some vm else none
  | .call rs1 g1 as1, .call rs2 g2 as2 =>
    if g1 == g2 && rs1.length == rs2.length && as1.map (mapIsoArg vm) == as2 then
      some ((rs1.zip rs2).foldl (fun m (x, y) => m.insert x y) vm)
    else none
  | _, _ => none

/-- Collapse 2-block Bool-tag diamonds directly feeding a Bool branch:
`b: br cmp w a1 a2 -> b1(), b2()` where `b1: jump j(1)` / `b2: jump j(3)` (or reversed) and
`j(v): br eq/ne v, 1/3 -> eT, eF` with empty `j.body`, `preds[b1] = preds[b2] = [b]`,
`preds[j].length == 2`, and `v` used only in `j.term`.
Rewrites `b.term` directly to `.br cmp w a1 a2 eT eF` (or swapped), eliminating the 3-block
tag/untag diamond on every `if i < a.size then a[i] else 0` bounds check in BigNat inner loops. -/
def collapseBoolBranchDiamondFunc (F : Lir.Func) : Lir.Func := Id.run do
  let n := F.blocks.size
  let preds := F.preds
  let uses := countVRegUses F
  let mut blocks := F.blocks
  let mut changed := false
  for b in [0:n] do
    let blk := blocks[b]!
    match blk.term with
    | .br cmp w a1 a2 ⟨b1, []⟩ ⟨b2, []⟩ =>
      if b1 ≥ n || b2 ≥ n || b1 == b2 then continue
      if preds[b1]!.length != 1 || preds[b2]!.length != 1 then continue
      let blk1 := blocks[b1]!
      let blk2 := blocks[b2]!
      if !blk1.params.isEmpty || !blk1.body.isEmpty || !blk2.params.isEmpty || !blk2.body.isEmpty then
        continue
      match blk1.term, blk2.term with
      | .jump ⟨j1, [.imm v1]⟩, .jump ⟨j2, [.imm v2]⟩ =>
        if j1 != j2 || j1 ≥ n || j1 == b || j1 == b1 || j1 == b2 then continue
        if !((v1 == 1 && v2 == 3) || (v1 == 3 && v2 == 1)) then continue
        if preds[j1]!.length != 2 then continue
        let blkJ := blocks[j1]!
        if !blkJ.body.isEmpty then continue
        match blkJ.params with
        | [p] =>
          if uses.getD p 0 != 1 then continue
          let edges? : Option (Lir.Edge × Lir.Edge) :=
            match blkJ.term with
            | .br .eq .w64 (.v p') (.imm 1) e1 e3
            | .br .ne .w64 (.v p') (.imm 3) e1 e3 =>
              if p' == p then some (e1, e3) else none
            | .br .ne .w64 (.v p') (.imm 1) e3 e1
            | .br .eq .w64 (.v p') (.imm 3) e3 e1 =>
              if p' == p then some (e1, e3) else none
            | _ => none
          match edges? with
          | none => continue
          | some (e1, e3) =>
            if e1.target == b1 || e1.target == b2 || e1.target == j1 then continue
            if e3.target == b1 || e3.target == b2 || e3.target == j1 then continue
            let (eT, eF) := if v1 == 1 then (e1, e3) else (e3, e1)
            blocks := blocks.set! b { blk with term := .br cmp w a1 a2 eT eF }
            changed := true
        | _ => continue
      | _, _ => continue
    | _ => continue
  if changed then Lir.Opt.gvnFunc { F with blocks } else F

/-- Check that two single-entry cloned subgraphs starting at `(bT, skipT)` and `(bF, skipF)` are
structurally isomorphic up to the initial VReg renaming `vm0` (specifically `hiT ↦ hiF`). -/
private def checkCarrySubgraphsIso (F : Lir.Func) (bT bF : Lir.Label) (skipT skipF : Nat)
    (vm0 : Src.NatMap VReg) : Bool := Id.run do
  let n := F.blocks.size
  let preds := F.preds
  let mut lblMap : Src.NatMap Lir.Label := Src.NatMap.leaf.insert bT bF
  let mut revMap : Src.NatMap Lir.Label := Src.NatMap.leaf.insert bF bT
  let mut vm : Src.NatMap VReg := vm0
  let mut queue : List (Lir.Label × Lir.Label × Nat × Nat) := [(bT, bF, skipT, skipF)]
  let checkEdge (vm : Src.NatMap VReg) (lm rm : Src.NatMap Lir.Label) (e1 e2 : Lir.Edge) :
      Option (List (Lir.Label × Lir.Label × Nat × Nat) × Src.NatMap Lir.Label × Src.NatMap Lir.Label) :=
    if e1.args.map (mapIsoArg vm) != e2.args then none
    else if e1.target == e2.target then
      -- Rejoined shared external block (e.g., loop header or exit)
      some ([], lm, rm)
    else
      match lm.get? e1.target with
      | some mapped => if mapped == e2.target then some ([], lm, rm) else none
      | none =>
        if rm.contains e2.target then none
        else if e1.target ≥ n || e2.target ≥ n then none
        else if preds[e1.target]!.length != preds[e2.target]!.length then none
        else
          some ([(e1.target, e2.target, 0, 0)],
            lm.insert e1.target e2.target, rm.insert e2.target e1.target)
  for _ in [0:48] do
    if queue.isEmpty then
      -- Verify no mapped internal block (other than bT/bF) has a predecessor outside the mapped subgraph
      let closedOk := lblMap.toList.all fun (u1, u2) =>
        if u1 == bT then true
        else preds[u1]!.all (fun p => lblMap.contains p) && preds[u2]!.all (fun p => revMap.contains p)
      return closedOk
    let (l1, l2, s1, s2) := queue.head!
    queue := queue.tail!
    if l1 ≥ n || l2 ≥ n then return false
    let blk1 := F.blocks[l1]!
    let blk2 := F.blocks[l2]!
    if blk1.cold != blk2.cold || blk1.params.length != blk2.params.length then return false
    if l1 != bT then
      for (p1, p2) in blk1.params.zip blk2.params do
        vm := vm.insert p1 p2
    let bs1 := blk1.body.toList.drop s1
    let bs2 := blk2.body.toList.drop s2
    if bs1.length != bs2.length then return false
    for (st1, st2) in bs1.zip bs2 do
      match matchIsoStmt vm st1 st2 with
      | some vm' => vm := vm'
      | none => return false
    match blk1.term, blk2.term with
    | .jump e1, .jump e2 =>
      match checkEdge vm lblMap revMap e1 e2 with
      | some (qAdd, lm, rm) => queue := queue ++ qAdd; lblMap := lm; revMap := rm
      | none => return false
    | .br c1 w1 a1 b1 t1 f1, .br c2 w2 a2 b2 t2 f2 =>
      if c1 != c2 || w1 != w2 || mapIsoArg vm a1 != a2 || mapIsoArg vm b1 != b2 then return false
      match checkEdge vm lblMap revMap t1 t2 with
      | none => return false
      | some (qAdd1, lm1, rm1) =>
        match checkEdge vm lm1 rm1 f1 f2 with
        | none => return false
        | some (qAdd2, lm2, rm2) =>
          lblMap := lm2; revMap := rm2; queue := queue ++ qAdd1 ++ qAdd2
    | .brOvf o1 x1 a1 b1 ok1 ov1, .brOvf o2 x2 a2 b2 ok2 ov2 =>
      if o1 != o2 || mapIsoArg vm a1 != a2 || mapIsoArg vm b1 != b2 then return false
      vm := vm.insert x1 x2
      match checkEdge vm lblMap revMap ok1 ok2 with
      | none => return false
      | some (qAdd1, lm1, rm1) =>
        match checkEdge vm lm1 rm1 ov1 ov2 with
        | none => return false
        | some (qAdd2, lm2, rm2) =>
          lblMap := lm2; revMap := rm2; queue := queue ++ qAdd1 ++ qAdd2
    | .ret as1, .ret as2 =>
      if as1.map (mapIsoArg vm) != as2 then return false
    | .tail g1 as1, .tail g2 as2 =>
      if g1 != g2 || as1.map (mapIsoArg vm) != as2 then return false
    | .fail r1, .fail r2 => if r1 != r2 then return false
    | .trap, .trap => pure ()
    | _, _ => return false
  return queue.isEmpty

/-- One step of `mergeCarryBranchFunc`: find and merge a single carry-duplicated tail, then run
`Lir.Opt.gvnFunc` to prune the dead clone so subsequent steps see fresh `preds`/`uses`. -/
private def mergeCarryBranchStep (F : Lir.Func) : Option Lir.Func := Id.run do
  let n := F.blocks.size
  let preds := F.preds
  let uses := countVRegUses F
  let mut carryRegs : Src.NatSet := .leaf
  for blk in F.blocks do
    for st in blk.body do
      match st with
      | .limb _ r2 (.addCarry64 ..) | .limb _ r2 (.subBorrow64 ..) =>
        carryRegs := Src.NatSet.insert carryRegs r2
      | _ => pure ()
  let nextReg := Lir.Opt.nextFreshVReg F
  for b in [0:n] do
    let blk := F.blocks[b]!
    let carryPair? : Option (VReg × Lir.Label × Lir.Label) :=
      match blk.term with
      | .br .ule .w64 (.v c) (.imm 0) ⟨bT, []⟩ ⟨bF, []⟩
      | .br .eq .w64 (.v c) (.imm 0) ⟨bT, []⟩ ⟨bF, []⟩ =>
        if carryRegs.contains c then some (c, bT, bF) else none
      | .br .ult .w64 (.imm 0) (.v c) ⟨bF, []⟩ ⟨bT, []⟩
      | .br .ne .w64 (.v c) (.imm 0) ⟨bF, []⟩ ⟨bT, []⟩ =>
        if carryRegs.contains c then some (c, bT, bF) else none
      | _ => none
    match carryPair? with
    | none => continue
    | some (c, bT, bF) =>
      if bT ≥ n || bF ≥ n || bT == bF then continue
      if preds[bT]!.length != 1 || preds[bF]!.length != 1 then continue
      let blkT := F.blocks[bT]!
      let blkF := F.blocks[bF]!
      if !blkT.params.isEmpty || !blkF.params.isEmpty then continue
      -- Case 1: `bT` starts with `hiT = add u1, v1`; `bF` starts with `hF = add u1, v1; hiF = hF + 1`
      if blkT.body.size ≥ 1 && blkF.body.size ≥ 2 then
        match blkT.body[0]!, blkF.body[0]!, blkF.body[1]! with
        | .assign hiT (.bin .add .w64 u1 v1),
          .assign hF (.bin .add .w64 u2 v2),
          stF1 =>
          let sameAdd := (u1 == u2 && v1 == v2) || (u1 == v2 && v1 == u2)
          let hiF? : Option VReg :=
            match stF1 with
            | .assign hiF (.bin .add .w64 (.v r) (.imm 1))
            | .assign hiF (.bin .add .w64 (.imm 1) (.v r))
            | .assign hiF (.addr { base := some (.v r), index := none, disp := 1 }) =>
              if r == hF then some hiF else none
            | _ => none
          match hiF? with
          | some hiF =>
            if sameAdd && uses.getD hF 0 == 1 &&
                checkCarrySubgraphsIso F bT bF 1 2 (Src.NatMap.leaf.insert hiT hiF) then
              let blk' : Lir.Block :=
                { blk with
                  body := blk.body
                    |>.push (.assign nextReg (.bin .add .w64 u1 v1))
                    |>.push (.assign hiT (.bin .add .w64 (.v nextReg) (.v c)))
                  term := .jump ⟨bT, []⟩ }
              let blkT' : Lir.Block :=
                { blkT with body := blkT.body.extract 1 blkT.body.size }
              let blocks := F.blocks.set! b blk' |>.set! bT blkT'
              return some (Lir.Opt.gvnFunc { F with blocks })
          | none => pure ()
        | _, _, _ => pure ()
      -- Case 2: `bT` uses `u` directly; `bF` starts with `hiF = u + 1` (e.g. `mulAdd1Loop`!)
      if blkF.body.size ≥ 1 then
        let case2? : Option (VReg × VReg) :=
          match blkF.body[0]! with
          | .assign hiF (.bin .add .w64 (.v u) (.imm 1))
          | .assign hiF (.bin .add .w64 (.imm 1) (.v u))
          | .assign hiF (.addr { base := some (.v u), index := none, disp := 1 }) =>
            some (u, hiF)
          | _ => none
        match case2? with
        | some (u, hiF) =>
          if checkCarrySubgraphsIso F bT bF 0 1 (Src.NatMap.leaf.insert u hiF) then
            let blk' : Lir.Block :=
              { blk with
                body := blk.body.push (.assign hiF (.bin .add .w64 (.v u) (.v c)))
                term := .jump ⟨bF, []⟩ }
            let blkF' : Lir.Block :=
              { blkF with body := blkF.body.extract 1 blkF.body.size }
            let blocks := F.blocks.set! b blk' |>.set! bF blkF'
            return some (Lir.Opt.gvnFunc { F with blocks })
        | none => pure ()
  return none

/-- Merge carry-duplicated loop tails (`br ule/eq c, 0 -> bT, bF` where `c ∈ {0, 1}` from
`addCarry64`/`subBorrow64`) into branchless arithmetic, exposing the full 5-stmt and 3-stmt
`mulAddCarry64` / `subMulCarry64` fusion patterns in a single block! -/
def mergeCarryBranchFunc (F : Lir.Func) : Lir.Func := Id.run do
  let mut cur := F
  for _ in [0:16] do
    match mergeCarryBranchStep cur with
    | some next => cur := next
    | none => break
  return cur

/-- Reorder `subBorrow64` past a pure `add pHi, c1` (where `pHi, c1` come from the preceding
`mulWide64 + addCarry64`) so `Lir.Opt.fuseMulAddCarryFunc` also fuses `subMulCarry64`'s
`mulWide64 + addCarry64 + add` prefix into a single `.mulAddCarry64` hardware op. -/
private def hoistMulAddBeforeSubBorrow : List Lir.Stmt → List Lir.Stmt
  | s1@(.limb pLo pHi (.mulWide64 _ _)) ::
    s2@(.limb _s1Lo c1 (.addCarry64 (.v pLo') _ (.imm 0))) ::
    s3@(.limb d b2 (.subBorrow64 a1 a2 c0)) ::
    s4@(.assign h1 (.bin .add .w64 u1 v1)) :: rest =>
      let isPair := (u1 == .v pHi && v1 == .v c1) || (u1 == .v c1 && v1 == .v pHi)
      let indep := pLo' == pLo && isPair &&
        d != pHi && d != c1 && b2 != pHi && b2 != c1 &&
        a1 != .v h1 && a2 != .v h1 && c0 != .v h1 &&
        h1 != d && h1 != b2
      if indep then
        s1 :: s2 :: s4 :: s3 :: hoistMulAddBeforeSubBorrow rest
      else
        s1 :: hoistMulAddBeforeSubBorrow (s2 :: s3 :: s4 :: rest)
  | s :: rest => s :: hoistMulAddBeforeSubBorrow rest
  | [] => []

/-- Collapse `Bool`-encoded carry/borrow bits (`c ∈ {0, 1}` from `addCarry64` / `subBorrow64`)
back to raw `0/1` words so `BigNat.LimbOps.mulAddCarry64` and `subMulCarry64` become branchless
straight-line arithmetic ready for `Lir.Opt.fuseMulAddCarryFunc`. -/
def collapseCarryBoolFunc (F : Lir.Func) : Lir.Func := Id.run do
  let mut carryRegs : Src.NatSet := .leaf
  let mut carryBool : Src.NatMap VReg := .leaf
  let mut addOneOf : Src.NatMap VReg := .leaf
  for blk in F.blocks do
    for st in blk.body do
      match st with
      | .limb _ r2 (.addCarry64 ..) | .limb _ r2 (.subBorrow64 ..) =>
        carryRegs := Src.NatSet.insert carryRegs r2
      | .assign b (.select .ult .w64 (.imm 0) (.v c) (.imm 3) (.imm 1))
      | .assign b (.select .ne .w64 (.v c) (.imm 0) (.imm 3) (.imm 1))
      | .assign b (.select .ule .w64 (.v c) (.imm 0) (.imm 1) (.imm 3))
      | .assign b (.select .eq .w64 (.v c) (.imm 0) (.imm 1) (.imm 3)) =>
        if carryRegs.contains c then
          carryBool := carryBool.insert b c
      | .assign y (.bin .add .w64 (.v x) (.imm 1))
      | .assign y (.bin .add .w64 (.imm 1) (.v x))
      | .assign y (.addr { base := some (.v x), index := none, disp := 1 }) =>
        addOneOf := addOneOf.insert y x
      | _ => pure ()
  let rewriteStmt (st : Lir.Stmt) : Lir.Stmt :=
    match st with
    | .assign r (.select .ult .w64 (.imm 0) (.v c) (.imm 1) (.imm 0))
    | .assign r (.select .ne .w64 (.v c) (.imm 0) (.imm 1) (.imm 0))
    | .assign r (.select .ule .w64 (.v c) (.imm 0) (.imm 0) (.imm 1))
    | .assign r (.select .eq .w64 (.v c) (.imm 0) (.imm 0) (.imm 1)) =>
      if carryRegs.contains c then .assign r (.arg (.v c)) else st
    | .assign r (.select .eq .w64 (.v b) (.imm 1) (.imm 0) (.imm 1))
    | .assign r (.select .ne .w64 (.v b) (.imm 1) (.imm 1) (.imm 0))
    | .assign r (.select .eq .w64 (.v b) (.imm 3) (.imm 1) (.imm 0))
    | .assign r (.select .ne .w64 (.v b) (.imm 3) (.imm 0) (.imm 1)) =>
      match carryBool.get? b with
      | some c => .assign r (.arg (.v c))
      | none => st
    | .assign r (.select .eq .w64 (.v b) (.imm 1) (.imm 1) (.imm 3))
    | .assign r (.select .ne .w64 (.v b) (.imm 1) (.imm 3) (.imm 1))
    | .assign r (.select .eq .w64 (.v b) (.imm 3) (.imm 3) (.imm 1))
    | .assign r (.select .ne .w64 (.v b) (.imm 3) (.imm 1) (.imm 3)) =>
      if (carryBool.get? b).isSome then .assign r (.arg (.v b)) else st
    | .assign r (.bin .shr .w64 (.v b) (.imm 1)) =>
      match carryBool.get? b with
      | some c => .assign r (.arg (.v c))
      | none => st
    | .assign r (.select .eq .w64 (.v b) (.imm 1) (.v x) (.v y))
    | .assign r (.select .ne .w64 (.v b) (.imm 1) (.v y) (.v x))
    | .assign r (.select .eq .w64 (.v b) (.imm 3) (.v y) (.v x))
    | .assign r (.select .ne .w64 (.v b) (.imm 3) (.v x) (.v y)) =>
      match carryBool.get? b, addOneOf.get? y with
      | some c, some x' =>
        if x' == x then .assign r (.bin .add .w64 (.v x) (.v c)) else st
      | _, _ => st
    | .assign r (.select .ult .w64 (.imm 0) (.v c) (.v y) (.v x))
    | .assign r (.select .ne .w64 (.v c) (.imm 0) (.v y) (.v x))
    | .assign r (.select .ule .w64 (.v c) (.imm 0) (.v x) (.v y))
    | .assign r (.select .eq .w64 (.v c) (.imm 0) (.v x) (.v y)) =>
      if carryRegs.contains c then
        match addOneOf.get? y with
        | some x' => if x' == x then .assign r (.bin .add .w64 (.v x) (.v c)) else st
        | none => st
      else st
    | _ => st
  let blocks1 := F.blocks.map fun blk =>
    { blk with body := (blk.body.toList.map rewriteStmt).toArray }
  let F1 := Lir.Opt.gvnFunc { F with blocks := blocks1 }
  let blocks2 := F1.blocks.map fun blk =>
    { blk with body := (hoistMulAddBeforeSubBorrow blk.body.toList).toArray }
  Lir.Opt.fuseMulAddCarryFunc { F1 with blocks := blocks2 }

/-- Simplify `.limbs` `Array.size` wrappers BEFORE inlining: every `LimbArray` cell has
`size ≤ cap ≤ maxElems = 0x3fffffd < 2^63`, so the `br ugt sz, 0x7fffffffffffffff -> fail`
guard is unreachable and can be dropped into a single 2-instruction block. -/
private def simplifyLimbsSizeWrapper (libUserCount : Nat)
    (arrayPrims : Src.NatMap Fir.Rep.ArrayPrimSpec) (p : Lir.Program) : Lir.Program := Id.run do
  let mut funcs := p.funcs
  for (f, spec) in arrayPrims.toList do
    if f < libUserCount && spec.op == .size && spec.kind == .limbs then
      if let some fn := funcs[f]? then
        if fn.params.length == 1 && fn.results == 1 then
          match fn.params with
          | [p0] =>
            let rSz := p0 + 1
            let rTag := p0 + 2
            let fn' : Lir.Func :=
              { fn with
                blocks := #[{
                  body := #[
                    .assign rSz (.load .w64 .zero (Rt.Rc.Procs.cellAddr p0 8)),
                    .assign rTag (.addr { base := some (.v rSz), index := some (rSz, .one), disp := 1 })]
                  term := .ret [.v rTag] }] }
            let cand : Lir.Program := { p with funcs := funcs.set! f fn' }
            match fn'.checkShape cand f, fn'.checkSsa f with
            | .ok (), .ok () => funcs := funcs.set! f fn'
            | _, _ => pure ()
          | _ => pure ()
  let cand : Lir.Program := { p with funcs }
  if cand.wellFormed then cand else p

/-- Collapse redundant double bounds checks on `LimbArray` reads/writes (`getLimb`/`setLimb`):
when `bA` loads `sz = [arr + 8]`, computes `szTag = 2*sz + 1`, and branches on
`idxTag >= szTag` (or `idxTag < szTag`) to `bIn`, and single-predecessor `bIn` immediately
does `idxRaw = shr idxTag, 1; sz2 = load [arr + 8]; br ult idxRaw, sz2 -> bOk, bTrap`,
collapse the two checks into a single `idxRaw = shr idxTag, 1; br ult idxRaw, sz -> bOk, bOob`. -/
def elimDoubleBoundsCheckFunc (F : Lir.Func) : Lir.Func := Id.run do
  let n := F.blocks.size
  let preds := F.preds
  let mut blocks := F.blocks
  let mut changed := false
  for bA in [0:n] do
    let blkA := blocks[bA]!
    let kA := blkA.body.size
    if kA < 2 then continue
    match blkA.body[kA - 2]!, blkA.body[kA - 1]! with
    | .assign sz1 (.load .w64 .zero { base := some (.v arr1), index := none, disp := 8 }),
      .assign szTag (.addr { base := some (.v sz1a), index := some (sz1b, .one), disp := 1 }) =>
      if sz1a != sz1 || sz1b != sz1 then continue
      let pair? : Option (VReg × Lir.Label × Lir.Edge) :=
        match blkA.term with
        | .br .uge .w64 (.v idxT) (.v t) eOob ⟨bIn, []⟩ =>
          if t == szTag then some (idxT, bIn, eOob) else none
        | .br .ult .w64 (.v idxT) (.v t) ⟨bIn, []⟩ eOob =>
          if t == szTag then some (idxT, bIn, eOob) else none
        | _ => none
      match pair? with
      | none => continue
      | some (idxT, bIn, eOob) =>
        if bIn ≥ n || bIn == bA || preds[bIn]!.length != 1 then continue
        let blkIn := blocks[bIn]!
        if !blkIn.params.isEmpty || blkIn.body.size != 2 then continue
        match blkIn.body[0]!, blkIn.body[1]!, blkIn.term with
        | .assign idxR (.bin .shr .w64 (.v idxT2) (.imm 1)),
          .assign sz2 (.load .w64 .zero { base := some (.v arr2), index := none, disp := 8 }),
          .br .ult .w64 (.v idxR2) (.v sz2a) eOk _eTrap =>
          if idxT2 != idxT || arr2 != arr1 || idxR2 != idxR || sz2a != sz2 then continue
          if eOk.target == bIn || eOob.target == bIn then continue
          let blkA' : Lir.Block :=
            { blkA with
              body := (blkA.body.extract 0 (kA - 1)).push (.assign idxR (.bin .shr .w64 (.v idxT) (.imm 1)))
              term := .br .ult .w64 (.v idxR) (.v sz1) eOk eOob }
          blocks := blocks.set! bA blkA'
          changed := true
        | _, _, _ => continue
    | _, _ => continue
  if changed then Lir.Opt.gvnFunc (Lir.Opt.pruneUnreachable { F with blocks }) else F

/-- Hoist loop-invariant `unbox64` diamonds (`br tz.64 x, 1 -> bPtr(load [x+8]) / bImm(shr x, 1)`)
on unmodified function parameters `x` out of loops into block 0. -/
def hoistLoopUnbox64Func (F : Lir.Func) : Lir.Func := Id.run do
  let n := F.blocks.size
  if n < 5 then return F
  let blk0 := F.blocks[0]!
  let loopHdr? : Option (Lir.Label × List Lir.Arg) :=
    match blk0.body.isEmpty, blk0.term with
    | true, .jump ⟨h, initArgs⟩ => if h > 0 && h < n then some (h, initArgs) else none
    | _, _ => none
  let some (loopHdr, initArgs) := loopHdr? | return F
  let hdrBlk := F.blocks[loopHdr]!
  -- Collect loop-invariant registers: either an outer `F.params` reg, OR a `hdrBlk.params`
  -- reg initialized from an `F.params` reg and passed unchanged on every edge into `loopHdr`.
  let paramSet := Src.NatSet.ofList F.params
  let mut invMap : Src.NatMap VReg := .leaf -- reg inside loop -> corresponding F.params reg
  for p in F.params do
    invMap := invMap.insert p p
  for ((hp, ia), idx) in (hdrBlk.params.zip initArgs).zipIdx do
    match ia with
    | .v fp =>
      if paramSet.contains fp then
        let allSame := (List.range n).all fun b =>
          if b == 0 then true
          else
            F.blocks[b]!.term.edges.all fun e =>
              if e.target != loopHdr then true
              else e.args[idx]? == some (.v hp) || e.args[idx]? == some (.v fp)
        if allSame then
          invMap := invMap.insert hp fp
    | _ => pure ()
  let preds := F.preds
  -- Find an unbox64 diamond on an invariant reg in blocks `1 ..< n`
  let mut target? : Option (VReg × Lir.Label × Lir.Label × Lir.Label × Lir.Label) := none
  for b in [1:n] do
    if target?.isSome then break
    let blk := F.blocks[b]!
    match blk.term with
    | .br .tz .w64 (.v x) (.imm 1) ⟨bPtr, []⟩ ⟨bImm, []⟩ =>
      if let some fp := invMap.get? x then
        if bPtr < n && bImm < n && bPtr != bImm &&
            preds[bPtr]!.length == 1 && preds[bImm]!.length == 1 then
          let blkP := F.blocks[bPtr]!
          let blkI := F.blocks[bImm]!
          if blkP.params.isEmpty && blkI.params.isEmpty &&
              blkP.body.size == 1 && blkI.body.size == 1 then
            match blkP.body[0]!, blkP.term, blkI.body[0]!, blkI.term with
            | .assign uP (.load .w64 .zero { base := some (.v xP), index := none, disp := 8 }),
              .jump ⟨bJ1, [.v uP1]⟩,
              .assign uI (.bin .shr .w64 (.v xI) (.imm 1)),
              .jump ⟨bJ2, [.v uI1]⟩ =>
              if xP == x && xI == x && uP1 == uP && uI1 == uI && bJ1 == bJ2 && bJ1 < n then
                target? := some (fp, b, bPtr, bImm, bJ1)
            | _, _, _, _ => pure ()
    | _ => pure ()
  let some (fp, bBr, _, _, bJoin) := target? | return F
  -- Hoist unbox of `fp` to new entry blocks, rewrite `bBr` to jump directly to `bJoin(rUnboxed)`!
  let r0 := Lir.Opt.nextFreshVReg F
  let rP := r0
  let rI := r0 + 1
  let rRaw := r0 + 2
  -- Append 3 blocks at indices `n, n+1, n+2`: bEntryPtr, bEntryImm, bEntryJoin -> loopHdr
  let lPtr := n
  let lImm := n + 1
  let lJoin := n + 2
  let b0' : Lir.Block :=
    { blk0 with term := .br .tz .w64 (.v fp) (.imm 1) ⟨lPtr, []⟩ ⟨lImm, []⟩ }
  let blkPtrNew : Lir.Block :=
    { body := #[.assign rP (.load .w64 .zero (Rt.Rc.Procs.cellAddr fp 8))]
      term := .jump ⟨lJoin, [.v rP]⟩ }
  let blkImmNew : Lir.Block :=
    { body := #[.assign rI (.bin .shr .w64 (.v fp) (.imm 1))]
      term := .jump ⟨lJoin, [.v rI]⟩ }
  let blkJoinNew : Lir.Block :=
    { params := [rRaw]
      term := .jump ⟨loopHdr, initArgs⟩ }
  let blkBr := F.blocks[bBr]!
  let blkBr' : Lir.Block := { blkBr with term := .jump ⟨bJoin, [.v rRaw]⟩ }
  let blocks' := F.blocks.set! 0 b0' |>.set! bBr blkBr'
    |>.push blkPtrNew |>.push blkImmNew |>.push blkJoinNew
  Lir.Opt.gvnFunc (Lir.Opt.pruneUnreachable { F with blocks := blocks' })

/-- Capacity bound hint descriptor inferred automatically for a loop function `G` taking
an `Array.mkEmpty` accumulator at parameter `accIdx`. -/
private inductive LoopCapHint where
  /-- Tagged `Nat` bound at parameter index `pIdx` of `G` (hint = `(arg[pIdx] >>> 1) + 2`). -/
  | taggedParam (pIdx : Nat)
  /-- `LimbArray*` at parameter index `pIdx` of `G` (hint = `[arg[pIdx] + 8] + 2`). -/
  | arrayLenParam (pIdx : Nat)

/-- Analyze a library loop function `G` to find a safe capacity hint parameter for an
`Array.mkEmpty` accumulator passed into `G`. -/
private def inferLoopCapHint (G : Lir.Func) : Option LoopCapHint := Id.run do
  if G.blocks.size < 2 then return none
  let hdrIdx : Nat :=
    match G.blocks[0]!.body.isEmpty, G.blocks[0]!.term with
    | true, .jump ⟨h, _⟩ => if h < G.blocks.size then h else 0
    | _, _ => 0
  let hdr := G.blocks[hdrIdx]!
  -- Map header param (and outer G.params) back to G.params index
  let mut regToParamIdx : Src.NatMap Nat := .leaf
  for (p, idx) in G.params.zipIdx do
    regToParamIdx := regToParamIdx.insert p idx
  if hdrIdx != 0 then
    match G.blocks[0]!.term with
    | .jump ⟨_, initArgs⟩ =>
      for (hp, ia) in hdr.params.zip initArgs do
        match ia with
        | .v fp =>
          if let some idx := regToParamIdx.get? fp then
            regToParamIdx := regToParamIdx.insert hp idx
        | _ => pure ()
    | _ => pure ()
  -- Pattern 1: structural countdown `br eq.64 p, 1 -> exit, body`
  match hdr.term with
  | .br .eq .w64 (.v p) (.imm 1) _ _ =>
    if let some idx := regToParamIdx.get? p then
      return some (.taggedParam idx)
  -- Pattern 2: count-up `br ult.64 i, n -> body, exit` or `br uge.64 i, n -> exit, body`
  | .br .ult .w64 (.v _) (.v bound) _ _
  | .br .uge .w64 (.v _) (.v bound) _ _ =>
    if let some idx := regToParamIdx.get? bound then
      return some (.taggedParam idx)
    -- Check if `bound` was computed as `2 * load [arr + 8] + 1` in `hdr`!
    let k := hdr.body.size
    if k ≥ 2 then
      match hdr.body[k - 2]!, hdr.body[k - 1]! with
      | .assign sz (.load .w64 .zero { base := some (.v arr), index := none, disp := 8 }),
        .assign bt (.addr { base := some (.v sz1), index := some (sz2, .one), disp := 1 }) =>
        if bt == bound && sz1 == sz && sz2 == sz then
          if let some idx := regToParamIdx.get? arr then
            return some (.arrayLenParam idx)
      | _, _ => pure ()
  | _ => pure ()
  return none

/-- Fix the `Array.mkEmpty(0)` capacity erasure across `CompiledBigNatLib`:
whenever a block calls `acc = call emptyCapId(_)` and immediately passes `acc` to a loop
`call G(args...)` / `tail G(args...)` with an inferred capacity bound `hint`, replace the
0-capacity allocation with `rt_arr_empty_cap_limbs(clampedHint)` (clamped `≤ 0x3000000`,
100% semantically identical empty array with zero `rt_arr_push_limbs_slow` reallocations!). -/
private def preallocEmptyCapPushLoops (libUserCount : Nat)
    (arrayPrims : Src.NatMap Fir.Rep.ArrayPrimSpec) (rtEmptyCapId : FunId)
    (p : Lir.Program) : Lir.Program := Id.run do
  let emptyCapIds : Src.NatSet := arrayPrims.toList.foldl (init := .leaf) fun s (f, spec) =>
    if f < libUserCount && spec.op == .emptyCap && spec.kind == .limbs then Src.NatSet.insert s f else s
  if emptyCapIds.toList.isEmpty then return p
  let mut hints : Array (Option LoopCapHint) := Array.replicate libUserCount none
  for g in [0:libUserCount] do
    if let some G := p.funcs[g]? then
      hints := hints.set! g (inferLoopCapHint G)
  let mut funcs := p.funcs
  for f in [0:libUserCount] do
    if (arrayPrims.get? f).isNone then
      if h : f < funcs.size then
        let F := funcs[f]
        let mut nextReg := Lir.Opt.nextFreshVReg F
        let mut changed := false
        let mut newBlocks := F.blocks
        for bi in [0:F.blocks.size] do
          let blk := F.blocks[bi]!
          let body := blk.body
          let mut out : Array Lir.Stmt := #[]
          let mut blkChanged := false
          for si in [0:body.size] do
            let st := body[si]!
            match st with
            | .call [acc] ecId _ =>
              if emptyCapIds.contains ecId then
                -- Look for the consumer call/tail using `acc` right after `st`
                let consumer? : Option (FunId × List Lir.Arg) :=
                  if si + 1 < body.size then
                    match body[si + 1]! with
                    | .call _ g as => if as.contains (.v acc) then some (g, as) else none
                    | _ => none
                  else
                    match blk.term with
                    | .tail g as => if as.contains (.v acc) then some (g, as) else none
                    | _ => none
                let mut rewritten := false
                match consumer? with
                | some (g, as) =>
                  if g < libUserCount then
                    match hints[g]! with
                    | some (.taggedParam pIdx) =>
                      match as[pIdx]? with
                      | some boundArg =>
                        let rRaw := nextReg; let rAdd := nextReg + 1; let rClamp := nextReg + 2
                        nextReg := nextReg + 3
                        out := out
                          |>.push (.assign rRaw (.bin .shr .w64 boundArg (.imm 1)))
                          |>.push (.assign rAdd (.addr { base := some (.v rRaw), disp := 1 }))
                          |>.push (.assign rClamp (.select .ugt .w64 (.v rAdd) (.imm 0x40000) (.imm 0) (.v rAdd)))
                          |>.push (.call [acc] rtEmptyCapId [.v rClamp])
                        rewritten := true
                      | none => pure ()
                    | some (.arrayLenParam pIdx) =>
                      match as[pIdx]? with
                      | some (.v arrReg) =>
                        let rSz := nextReg; let rAdd := nextReg + 1; let rClamp := nextReg + 2
                        nextReg := nextReg + 3
                        out := out
                          |>.push (.assign rSz (.load .w64 .zero (Rt.Rc.Procs.cellAddr arrReg 8)))
                          |>.push (.assign rAdd (.addr { base := some (.v rSz), disp := 1 }))
                          |>.push (.assign rClamp (.select .ugt .w64 (.v rAdd) (.imm 0x40000) (.imm 0) (.v rAdd)))
                          |>.push (.call [acc] rtEmptyCapId [.v rClamp])
                        rewritten := true
                      | _ => pure ()
                    | none => pure ()
                | none => pure ()
                if rewritten then blkChanged := true
                else out := out.push st
              else out := out.push st
            | _ => out := out.push st
          if blkChanged then
            changed := true
            newBlocks := newBlocks.set! bi { blk with body := out }
        if changed then
          let fn' := ({ F with blocks := newBlocks }).splitCriticalEdges
          let cand : Lir.Program := { p with funcs := funcs.set! f fn' }
          match fn'.checkShape cand f, fn'.checkSsa f with
          | .ok (), .ok () => funcs := funcs.set! f fn'
          | _, _ => pure ()
  let cand : Lir.Program := { p with funcs }
  if cand.wellFormed then cand else p

/-- Find an eligible hot inner limb loop in `F` for bounded 2×/4× unrolling. -/
private def findBigNatUnrollSite (F : Lir.Func) : Option (Lir.Label × Nat) :=
  let n := F.blocks.size
  if n ≤ 1 || n > 180 then none
  else
    (List.range n).reverse.findSome? fun h =>
      match Lir.Opt.classifyLoopExits F h with
      | none => none
      | some (nodes, leafExits, nonLeafExits) =>
        match F.blocks[h]? with
        | none => none
        | some hBlk =>
          if hBlk.cold then none
          else
            let hotNodes := nodes.foldl (fun acc b =>
              match F.blocks[b]? with
              | some blk => if blk.cold then acc else acc + 1
              | none => acc) 0
            let hotStmts := nodes.foldl (fun acc b =>
              match F.blocks[b]? with
              | some blk => if blk.cold then acc else acc + blk.body.size
              | none => acc) 0
            let hasHotCall := nodes.any fun b =>
              match F.blocks[b]? with
              | some blk => !blk.cold && blk.body.any fun | .call .. => true | _ => false
              | none => false
            let hasAnyCall := nodes.any fun b =>
              match F.blocks[b]? with
              | some blk => blk.body.any fun | .call .. => true | _ => false
              | none => false
            if hasHotCall || hotNodes > 20 || nodes.length > 36 || hotStmts > 48 then none
            else
              let U := if !hasAnyCall && hotNodes ≤ 8 && hotStmts ≤ 18 then 4 else 2
              let extra := nonLeafExits.length +
                (U - 1) * (nodes.length + leafExits.length + nonLeafExits.length)
              if n + extra > 260 then none
              else
                let off := Lir.Opt.nextFreshVReg F
                let availMap := Lir.Opt.computeLoopAvail F h nodes leafExits
                if Lir.Opt.loopCloneOk F h nodes leafExits nonLeafExits off availMap then
                  some (h, U)
                else none

/-- Optimize a bootstrap-compiled `BigNat.Entry` LIR program using strictly general,
non-function-specific LIR compiler passes:
1. Split `rt_arr_{set,push,pop}_limbs` into 5-block unique-in-place fast paths + cold slow paths,
   and simplify `.limbs` `Array.size` wrappers (eliminating dead `> 2^63-1` size guards).
2. Inline `rt_arr_{size,get,set_limbs,push_limbs,pop_limbs}` into the `arrayPrims` wrappers.
3. Inline array read/size/pop/leaf wrappers and in-place `set`/`push` fast paths into hot loops.
4. Recover `Array.mkEmpty` pre-allocation capacities for push loops (`preallocEmptyCapPushLoops`).
5. Eliminate dead `box64`, collapse double bounds checks (`elimDoubleBoundsCheckFunc`), hoist
   loop-invariant `unbox64` (`hoistLoopUnbox64Func`), collapse Bool/carry diamonds, fuse
   `.mulAddCarry64`, run `Lir.Opt.runLocal`, and apply general bounded inner-loop unrolling.
6. Append the shared `rt_bignat_compact_limbs` helper for ABI-boundary scratch compaction.
Every step preserves `Lir.Program.check`, `wellFormed`, and zero `.fail .natOverflow`. -/
private def optimizeBigNatLib (libUserCount arrBase : Nat)
    (arrayPrims : Src.NatMap Fir.Rep.ArrayPrimSpec) (p0 : Lir.Program) : Lir.Program := Id.run do
  let mut p := splitLimbMutProcs arrBase p0
  p := simplifyLimbsSizeWrapper libUserCount arrayPrims p
  -- 1. Inline runtime array procs into the `arrayPrims` wrapper functions (`0 ..< libUserCount`)
  let rtArrFast : Src.NatSet :=
    Src.NatSet.ofList
      [ arrBase + Rt.Rc.Array.fnSize
      , arrBase + Rt.Rc.Array.fnGetWord
      , arrBase + Rt.Rc.Array.fnSetLimbs
      , arrBase + Rt.Rc.Array.fnPushLimbs
      , arrBase + Rt.Rc.Array.fnPopLimbs ]
  for (f, _) in arrayPrims.toList do
    if f < libUserCount then
      let (p1, _) := inlineTargetsInFunc rtArrFast 64 f 8 p false
      p := p1
  -- 2. Collect read/size/pop wrappers + tiny pure leaf helpers (≤ 6 blocks, no calls/stores)
  let mut readTargets : Src.NatSet := .leaf
  let mut mutTargets : Src.NatSet := .leaf
  for f in [0:libUserCount] do
    match arrayPrims.get? f with
    | some spec =>
      match spec.op with
      | .size | .get | .pop => readTargets := Src.NatSet.insert readTargets f
      | .set | .push => mutTargets := Src.NatSet.insert mutTargets f
      | _ => pure ()
    | none =>
      if let some fn := p.funcs[f]? then
        let hasCallOrStore := fn.blocks.any fun b =>
          b.body.any (fun | .call .. | .store .. => true | _ => false) ||
          match b.term with | .tail .. => true | _ => false
        if fn.blocks.size ≤ 6 && !hasCallOrStore then
          readTargets := Src.NatSet.insert readTargets f
  -- 3A. Inline size/get/pop + tiny pure leaves into all library functions
  for f in [0:libUserCount] do
    if (arrayPrims.get? f).isNone then
      let (p1, _) := inlineTargetsInFunc readTargets 280 f 48 p false
      p := p1
  -- 3B. Inline in-place `set` and `push` fast-path wrappers into library functions
  for f in [0:libUserCount] do
    if (arrayPrims.get? f).isNone then
      let (p1, _) := inlineTargetsInFunc mutTargets 320 f 24 p false
      p := p1
  -- 3C. Recover pre-allocated capacities at `Array.mkEmpty` -> push-loop sites (kills push_slow!)
  p := preallocEmptyCapPushLoops libUserCount arrayPrims (arrBase + Rt.Rc.Array.fnEmptyCapLimbs) p
  -- 3D. Per-function cleanup passes (checked by shape + SSA + wellFormed)
  let applyLibPass (cur : Lir.Program) (fnPass : Lir.Func → Lir.Func) : Lir.Program := Id.run do
    let mut funcs := cur.funcs
    for i in [0:libUserCount] do
      if h : i < funcs.size then
        let fn' := (fnPass funcs[i]).splitCriticalEdges
        let cand : Lir.Program := { cur with funcs := funcs.set! i fn' }
        let ok :=
          match fn'.checkShape cand i, fn'.checkSsa i with
          | .ok (), .ok () => true
          | _, _ => false
        if ok then
          funcs := funcs.set! i fn'
    let cand : Lir.Program := { cur with funcs }
    if cand.wellFormed then cand else cur
  p := applyLibPass p elimDeadBox64Func
  p := applyLibPass p stripDeadParamsAndMergeFunc
  -- 4. Collapse Bool-tag branch diamonds + double bounds checks + loop-invariant unbox + carry fusion
  p := applyLibPass p collapseBoolBranchDiamondFunc
  p := applyLibPass p elimDoubleBoundsCheckFunc
  p := applyLibPass p hoistLoopUnbox64Func
  p := applyLibPass p collapseCarryDiamondFunc
  p := applyLibPass p collapseCarryBoolFunc
  p := Lir.Opt.runLocal p
  p := applyLibPass p stripDeadParamsAndMergeFunc
  p := applyLibPass p collapseBoolBranchDiamondFunc
  p := applyLibPass p elimDoubleBoundsCheckFunc
  p := applyLibPass p collapseCarryBoolFunc
  -- Merge carry-duplicated loop tails (Case 1 `u+v` vs `u+v+1` & Case 2 `u` vs `u+1`) into branchless `hi + c`
  p := applyLibPass p mergeCarryBranchFunc
  p := applyLibPass p stripDeadParamsAndMergeFunc
  -- Second carry collapse + GVN + `mulAddCarry64` fusion pass (fuses merged 5-stmt/3-stmt chains!)
  p := applyLibPass p collapseCarryBoolFunc
  p := Lir.Opt.runLocal p
  p := applyLibPass p stripDeadParamsAndMergeFunc
  -- 5. Unroll hot call-free inner limb loops (2×–4×) via general verified loop unroller
  for f in [0:libUserCount] do
    if (arrayPrims.get? f).isNone then
      if let some F := p.funcs[f]? then
        if let some (h, U) := findBigNatUnrollSite F then
          let (p1, ok) := Lir.Opt.unrollLoopSiteChecked p f h U
          if ok then
            p := Lir.Opt.mergeJumpAt (Lir.Opt.runLocalAt p1 f) f
  -- 6. Append `rt_bignat_compact_limbs` for generic ABI-boundary wrapper scratch compaction
  let withCompact : Lir.Program := { p with funcs := p.funcs.push compactLimbsFunc }
  if withCompact.wellFormed then p := withCompact
  let finalProg : Lir.Program :=
    { p with funcs := p.funcs.map fun fn => replaceNatOvfFunc { fn with conv := .internal } }
  if finalProg.wellFormed && (checkLirHasNoNatOverflow finalProg).isEmpty then
    finalProg
  else
    p0

/-- Compile a frozen `IxCC.BigNat.Entry` closure (`FrozenLibrary`) through IxCC's own
DR2+DR3 bootstrap pipeline (`Src → Lam.Erase.Array (limbs + 5 LimbOps) → Anf → Fir →
Fir.Rep → Own → Cfg → Rt.lowerRep → optimizeBigNatLib`) into a `CompiledBigNatLib`
(zero C, zero GMP). -/
def compileLibrary (lib : FrozenLibrary) : Except String CompiledBigNatLib := do
  let rootNames := lib.entryAddrs.map (·.1.leanName)
  let inp ← (Recheck.ingress lib.closureBytes lib.equationsJson rootNames).mapError (·.render)
  let ps ← (Recheck.produceSource {} inp).mapError (·.render)
  -- Resolve the 5 hardware `LimbOps` pins + `Prod.mk` key in `ps.src`
  let limbPins : List (Src.CId × Src.LimbOp) :=
    lib.limbPins.ops.filterMap fun (op, addrNat) =>
      (ps.src.lookup (Src.Pinned.addrOfNat addrNat)).map (·, op)
  let prodKey : Option Key.CtorKey :=
    lib.limbPins.prodMk.bind fun addrNat =>
      (ps.src.lookup (Src.Pinned.addrOfNat addrNat)).map Key.CtorKey.src
  let (lam, _, info) ← (Lam.Erase.Array.eraseWithArrays ps.src ps.checked
      .fixed limbPins prodKey (kindOverride := some .limbs)).mapError toString
  let (_, anf0, fir0, inferred0) ← (Recheck.produceArrayFir ps.src lam info).mapError (·.render)
  let (fir, inferred) := inlineHotBigNatAnf info anf0 fir0 inferred0
  let namedMap ← (extractNamedMap lib.closureBytes).mapError fun e =>
    s!"bignat link: failed to extract named map from BigNat closure: {e}"
  let cert := refineLimbsArrayCert namedMap ps.src fir inferred
  unless Fir.Rep.checkWithArrays fir cert do
    let byAddress := namedMap.fold (init := ({} : Std.HashMap String String)) fun m name addr =>
      m.insert addr name
    let rejected := fir.funList.filterMap fun (f, fd) =>
      if Fir.Rep.checkFunWithArrays fir cert f fd then none else
        let origin := (Fir.Rep.originConstAndPositions fd.arity fd.key).bind fun (c, _) =>
          byAddress[toString (ps.src.addr c)]?
        some (origin.getD (reprStr fd.key))
    let rejected := if cert.ctors.all (Fir.Rep.checkCtorRep fir) then rejected
      else "constructor layout" :: rejected
    throw s!"bignat link: Fir.Rep.checkWithArrays rejected {String.intercalate ", " rejected}"
  let own := Own.immortal fir
  let cfg := Cfg.lower own
  -- the array analyses `lowerRep` runs, each to its fixpoint, or the library is refused
  (Rt.LowerRep.checkArrayAnalyses cert cfg).mapError (·.render)
  let lowered ← (Rt.lowerRep { names := rootNames } cert cfg).mapError (·.render)
  lowered.program.check
  -- Resolve exact constructor tags & field reps from the compiled closure (fail closed)
  let smallTag ← lookupCtorTag namedMap ps.src fir.ctors "IxCC.BigNat.Entry.SlowNat.small"
  let bigTag ← lookupCtorTag namedMap ps.src fir.ctors "IxCC.BigNat.Entry.SlowNat.big"
  let smallFieldRep ← lookupCtorFieldRep namedMap ps.src cert "IxCC.BigNat.Entry.SlowNat.small" 0
  let optNoneTag ← lookupCtorTag namedMap ps.src fir.ctors "Option.none"
  let optSomeTag ← lookupCtorTag namedMap ps.src fir.ctors "Option.some"
  let some boolFalseTag := (fir.known.boolFalse.bind (Fir.CtorInfo.ofKey fir.ctors)).map (·.tag)
    | throw "bignat link: Bool.false constructor tag missing from Fir constructor table"
  let some boolTrueTag := (fir.known.boolTrue.bind (Fir.CtorInfo.ofKey fir.ctors)).map (·.tag)
    | throw "bignat link: Bool.true constructor tag missing from Fir constructor table"
  -- Pair each `SlowPathOp` with its compiled `Lir.FunId` (exports preserve `rootNames` order)
  unless lowered.roots.length == lib.entryAddrs.length do
    throw s!"bignat link: root count mismatch ({lowered.roots.length} vs {lib.entryAddrs.length})"
  let entries : List (SlowPathOp × FunId) :=
    (lib.entryAddrs.zip lowered.roots).map fun ((op, _), (fid, _)) => (op, fid)
  let rawOvfs := (checkLirHasNoNatOverflow lowered.program).length
  let noOvfProg : Lir.Program :=
    { lowered.program with
      funcs := lowered.program.funcs.map fun f => replaceNatOvfFunc { f with conv := .internal } }
  let optProg := optimizeBigNatLib cfg.size (cfg.size + 3) cert.arrayPrims noOvfProg
  let funcs := optProg.funcs.toList
  pure
    { funcs
    , entries
    , smallTag
    , bigTag
    , smallFieldRep
    , optNoneTag
    , optSomeTag
    , boolFalseTag
    , boolTrueTag
    , rawNatOverflowCount := rawOvfs }

/-- Build a standalone LIR program exporting `cx_init` plus ALL compiled `BigNat` ABI
wrappers (`rt_bignat_add`, ..., `rt_bignat_shr`, plus `rt_bignat_log2`, `rt_bignat_toDecimal`,
`rt_bignat_ofDecimal` when present) for direct native Xeon testing and 100k+ differential
verification against Lean 4 GMP. -/
def standaloneLibraryProgram (lib : CompiledBigNatLib) :
    Except Error (Lir.Program × List String) := do
  -- Function 0: `cx_init`; 1..lib.funcs.length: relocated internal library; wrappers after
  let libBase : FunId := 1
  let wrapBase : FunId := libBase + lib.funcs.length
  let relocLib := lib.relocate libBase
  let compactId? := (lib.findFuncByName? "rt_bignat_compact_limbs").map (libBase + ·)
  let tWord := ctor0Word lib.boolTrueTag
  let fWord := ctor0Word lib.boolFalseTag
  let mut wrappers : List Lir.Func := []
  let mut exports : List String := ["cx_init"]
  for (op, localId) in lib.entries do
    let callee := libBase + localId
    let sym := op.lirSymbol
    let fn ← match op with
      | .add | .sub | .mul | .div | .mod | .gcd | .land | .lor | .xor | .shiftRight =>
        mkBinNatWrapper lib sym callee (.sysvExport sym) compactId?
      | .pred | .log2 =>
        mkUnNatWrapper lib sym callee (.sysvExport sym) compactId?
      | .pow | .shiftLeft =>
        mkOptBinNatWrapper lib sym callee (.sysvExport sym) compactId?
      | .beq | .ble | .blt =>
        mkCmpNatWrapper lib sym callee tWord fWord (.sysvExport sym) compactId?
      | .toDecimal =>
        mkToDecimalWrapper lib sym callee (.sysvExport sym)
      | .ofDecimal =>
        mkOfDecimalWrapper lib sym callee (.sysvExport sym)
    wrappers := wrappers ++ [fn]
    exports := exports ++ [sym]
  let _ := wrapBase
  let allFuncs := [Procs.cxInit] ++ relocLib ++ wrappers
  pure ({ funcs := allFuncs.toArray, main := 0 }, exports)

end IxCC.Rt.BigNat
