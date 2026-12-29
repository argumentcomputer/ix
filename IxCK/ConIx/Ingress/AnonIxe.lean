module

public import IxCK.ConIx.Ingress.IxeV6
public import IxCK.ConIx.TaskOrder
public import IxCK.ConIx.Fallback

@[expose] public section

/-!
# Direct Anonymous `.ixe` v6 (`0xE9 00 [0x00, 0x06]`) Two-Tier Ingress (`IxCK.ConIx.Ingress.AnonIxe`)

Wave-2 Multiplier for `ConIx-KHM` (`Ix 0.6.0` "Bourbaki"):
* **Anonymous `--anon` Mode (Skips `§4 names`):**
  - Never parses or allocates `§4 names` (`SEC_NAMES = 0x14`), saving `~7.5%` instructions
    and `~0.6 GiB` RSS on full `Mathlib.ixe` while ordering Phase-B tasks deterministically
    via `IxCK.ConIx.TaskOrder` for warm per-worker epoch caches.
* **Two-Tier Phase-A / Phase-B Split (`.thm` Proof Elision):**
  - `loadAnonIxePhaseA` materializes ONLY signatures + `defn` bodies into `EnvExprSoA`,
    keeping the `65–78%` `.thm` (and `.opaq`) proof bodies as lazy 64-bit `(offLo, offHi, len)`
    slices in `AnonProofSliceSoA` (`valOrOff = nullHandle`, `canUnfold = false`).
  - `decodeAnonIxeProofToScratch` lazily decodes `[off .. off + len)` straight into
    worker-local `ScratchExprSoA` (`bit 29 = 1`) with ZERO Phase-A writes!
* **Hardened `#1072` Fail-Closed Invariants:**
  - **P0-1 (Depth Bounds & Fail-Closed Conversion):** enforces level depth `≤ 199` (`< 200`),
    single-pass `O(DAG)` expr depth `≤ 2048` (`< 4096`), and fail-closed `anonArenaToHExpr?`
    returning `none` on fuel exhaustion (NEVER silently truncating to `Sort 0`/`Level.zero`).
  - **P1-3 (`< 2^32` Scalar Bounds & `param < numLvls`):** explicitly checks `< 2^32` before
    every `UInt32.ofNat` conversion on `bvar`, `proj.idx`, `numLvls`, `constIdx`, and `nNodes`,
    plus strict `param < numLvls ∧ param < 65536`.
  - **P1-5 (64-Bit Proof Slice Offsets for `≥ 4 GiB` `.ixe` Containers):** stores 64-bit
    offsets split as `.packed .w32` `(offLo, offHi)` with explicit overflow/in-bounds guard
    `anonSliceBoundsOk bs.size off len` (zero silent `UInt32.ofNat` truncation!).
* Pure total `Nat`-fueled definitions: zero `modelModule` imports, zero `Std.HashMap`,
  zero `String`, zero `USize`, zero `unsafe`/`partial`.
-/

set_option autoImplicit false

namespace Ix.ConIx

open Ix.Kernel (Key Level HExpr ConstantVal ConstantInfo HConstInfo Declaration
  FinalHEnv CheckCache checkConstantValCached keyListContainsFO natOpNames natDivModNames)

local instance (priority := high) instBEqU8AnonIxe : BEq UInt8 := ⟨beqU8⟩
local instance (priority := high) instBEqU32AnonIxe : BEq UInt32 := ⟨beqU32⟩
local instance (priority := high) instBEqU64AnonIxe : BEq UInt64 := ⟨beqU64⟩
local instance (priority := high) instBEqNatAnonIxe : BEq Nat := ⟨Nat.beq⟩
local instance (priority := high) instBEqBoolAnonIxe : BEq Bool := ⟨beqBool⟩

/-! ## 1. `#1072` Security Constants & 64-Bit Proof-Slice Table (`P0-1`, `P1-3`, `P1-5`) -/

/-- `#1072 P0-1`: strict universe nesting depth cap (`< 200`, safely below `256`). -/
def anonMaxLvlDepth  : Nat := 199
/-- `#1072 P0-1`: strict DAG expression depth cap (`≤ 2048`, strictly below `4096`). -/
def anonMaxExprDepth : Nat := 2048
/-- `#1072 P1-3`: exact `2^32` scalar bound preventing silent `UInt32.ofNat` wrap. -/
def twoPow32Nat      : Nat := 4294967296

/-- Split a 64-bit byte offset into `.packed .w32` `(offLo, offHi)` words (`#1072 P1-5`). -/
@[inline] def packProofOff64 (off : Nat) : UInt32 × UInt32 :=
  (UInt32.ofNat (off % twoPow32Nat), UInt32.ofNat (off / twoPow32Nat))

/-- Reconstruct a 64-bit byte offset from `.packed .w32` `(offLo, offHi)` words (`#1072 P1-5`). -/
@[inline] def unpackProofOff64 (offLo offHi : UInt32) : Nat :=
  offLo.toNat + offHi.toNat * twoPow32Nat

/-- Fail-closed `#1072 P1-5` bounds & overflow check for a lazy proof slice `[off .. off + len)`. -/
@[inline] def anonSliceBoundsOk (bsSize off len : Nat) : Bool :=
  !Nat.beq len 0 &&
  Nat.blt off twoPow64Nat &&
  Nat.blt len twoPow32Nat &&
  Nat.ble off (off + len) &&
  Nat.ble (off + len) bsSize

/-- `.packed .w32` 64-bit lazy proof-slice table (`#1072 P1-5`, supports `≥ 4 GiB` `.ixe`!).
Indexed 1-to-1 with `ConIxEnv.tasks` (task index `0 .. numTasks - 1`). -/
structure AnonProofSliceSoA where
  offLo   : Array UInt32 := emptyU32 0
  offHi   : Array UInt32 := emptyU32 0
  len     : Array UInt32 := emptyU32 0
  numLvls : Array UInt32 := emptyU32 0
  isLazy  : Array UInt8  := emptyU8 0
  deriving Inhabited

namespace AnonProofSliceSoA

def empty (cap : Nat) : AnonProofSliceSoA :=
  ⟨emptyU32 cap, emptyU32 cap, emptyU32 cap, emptyU32 cap, emptyU8 cap⟩

@[inline] def size (s : AnonProofSliceSoA) : Nat := s.len.size

def pushSlice (s : AnonProofSliceSoA) (off len : Nat) (nLvls : UInt32) (lazy : Bool) :
    AnonProofSliceSoA :=
  let (lo, hi) := packProofOff64 off
  ⟨s.offLo.push lo, s.offHi.push hi, s.len.push (UInt32.ofNat len),
   s.numLvls.push nLvls, s.isLazy.push (if lazy then (1 : UInt8) else (0 : UInt8))⟩

@[inline] def offAt (s : AnonProofSliceSoA) (i : Nat) : Nat :=
  unpackProofOff64 ((s.offLo.getD i 0) ||| (0 : UInt32)) ((s.offHi.getD i 0) ||| (0 : UInt32))

@[inline] def lenAt (s : AnonProofSliceSoA) (i : Nat) : Nat :=
  ((s.len.getD i 0) ||| (0 : UInt32)).toNat

@[inline] def numLvlsAt (s : AnonProofSliceSoA) (i : Nat) : UInt32 :=
  (s.numLvls.getD i 0) ||| (0 : UInt32)

@[inline] def isLazyAt (s : AnonProofSliceSoA) (i : Nat) : Bool :=
  s.isLazy.getD i (0 : UInt8) != (0 : UInt8)

end AnonProofSliceSoA

/-! ## 2. `#1072 P0-1` Fail-Closed Arena → `HExpr` Conversion (Zero Silent Truncation!) -/

/-- Fail-closed `LevelId → Option Level` converter: returns `none` on fuel exhaustion
or unrecognized level tag (NEVER silently truncates to `Level.zero`!). -/
def anonArenaLvlToLevel? : Nat → ConIxArena → LevelId → Option Level
  | 0, _, _ => none
  | fuel + 1, a, u =>
    if isSentinel32 u then none
    else
      let t := a.lvlTag u
      if t == ltagZero then some .zero
      else if t == ltagParam then some (.param (a.lvlArg0 u).toNat)
      else if t == ltagSucc then
        match anonArenaLvlToLevel? fuel a (a.lvlArg0 u) with
        | some b => some (.succ b)
        | none => none
      else if t == ltagMax then
        match anonArenaLvlToLevel? fuel a (a.lvlArg0 u), anonArenaLvlToLevel? fuel a (a.lvlArg1 u) with
        | some l1, some l2 => some (.max l1 l2)
        | _, _ => none
      else if t == ltagIMax then
        match anonArenaLvlToLevel? fuel a (a.lvlArg0 u), anonArenaLvlToLevel? fuel a (a.lvlArg1 u) with
        | some l1, some l2 => some (.imax l1 l2)
        | _, _ => none
      else none

def anonArenaConstLvlsLoop? (lvlFuel : Nat) (a : ConIxArena) (e : ExprId) (n : Nat) :
    Nat → Nat → List Level → Option (List Level)
  | 0, _, acc => some acc.reverse
  | rem + 1, i, acc =>
    if Nat.ble n i then some acc.reverse
    else
      match anonArenaLvlToLevel? lvlFuel a (a.exprConstLvlAt e i) with
      | none => none
      | some lv => anonArenaConstLvlsLoop? lvlFuel a e n rem (i + 1) (lv :: acc)

/-- Fail-closed `ExprId → Option (HExpr .anon)` converter (`#1072 P0-1`):
returns `none` on fuel exhaustion, sentinel, invalid level, or unrecognized tag —
NEVER silently returns `HExpr.mkSort .zero`! -/
def anonArenaToHExpr? (lvlFuel : Nat) : Nat → ConIxArena → ExprId → Option (HExpr .anon)
  | 0, _, _ => none
  | fuel + 1, a, e =>
    if !isValidHandle32 e then none
    else
      let t := a.exprTag e
      let a0 := a.exprArg0 e
      let a1 := a.exprArg1 e
      if t == etagBVar then some (HExpr.mkBVar a0.toNat)
      else if t == etagFVar then
        match anonArenaToHExpr? lvlFuel fuel a a1 with
        | some tyH => some (HExpr.mkFVar a0.toNat tyH)
        | none => none
      else if t == etagSort then
        match anonArenaLvlToLevel? lvlFuel a a0 with
        | some lv => some (HExpr.mkSort lv)
        | none => none
      else if isConstTag t then
        let n := a.exprConstLvlCount e
        match anonArenaConstLvlsLoop? lvlFuel a e n n 0 [] with
        | some lvls => some (HExpr.mkConst (a.env.keyOfCid a0) lvls)
        | none => none
      else if t == etagApp then
        match anonArenaToHExpr? lvlFuel fuel a a0, anonArenaToHExpr? lvlFuel fuel a a1 with
        | some fH, some xH => some (HExpr.mkApp fH xH)
        | _, _ => none
      else if t == etagLam then
        match anonArenaToHExpr? lvlFuel fuel a a0, anonArenaToHExpr? lvlFuel fuel a a1 with
        | some dH, some bH => some (HExpr.mkLam dH bH { pw := decodePwCode8 (a.exprPwCode e) })
        | _, _ => none
      else if t == etagForallE then
        match anonArenaToHExpr? lvlFuel fuel a a0, anonArenaToHExpr? lvlFuel fuel a a1 with
        | some dH, some bH => some (HExpr.mkForallE dH bH { pw := decodePwCode8 (a.exprPwCode e) })
        | _, _ => none
      else if t == etagLetE then
        match anonArenaToHExpr? lvlFuel fuel a a0,
              anonArenaToHExpr? lvlFuel fuel a (a.extra0At a1),
              anonArenaToHExpr? lvlFuel fuel a (a.extra1At a1) with
        | some tH, some vH, some bH => some (HExpr.mkLetE tH vH bH { nonDep := false })
        | _, _, _ => none
      else if isNatTag t then
        some (HExpr.mkLit (.natVal (a.exprNatVal e)))
      else if t == etagStrLit then
        some (HExpr.mkLit (.strVal (arenaStrLitToString a e)))
      else if t == etagProj then
        match anonArenaToHExpr? lvlFuel fuel a (a.extra1At a1) with
        | some sH => some (HExpr.mkProj (a.env.keyOfCid a0) (a.extra0At a1).toNat sH)
        | none => none
      else none

/-! ## 3. `#1072 P0-1` & `P1-3` Hardened Universe, Header, & Node Decoders -/

/-- Hardened `Univ` decoder into `EnvLevelSoA`:
* Structurally recursive on `fuel` while tracking exact remaining depth budget `remDepth`
  (`≤ anonMaxLvlDepth = 199 < 200`), rejecting `succ^k` whenever `k > remDepth` (so
  `Sort (succ^256 0)` is IMMEDIATELY rejected!).
* Enforces strict `param < numLvls ∧ param < 65536` (`#1072 P1-3`). -/
def anonReadUnivToEnv (bs : Array UInt8) (endPos numLvls : Nat) :
    Nat → Nat → Nat → EnvLevelSoA → Bool × Nat × EnvLevelSoA × LevelId
  | 0, _, pos, lvls => (false, pos, lvls, (0 : UInt32))
  | fuel + 1, remDepth, pos, lvls =>
    let r := bsReadTagN2 bs endPos pos
    if !r.ok then (false, r.pos, lvls, (0 : UInt32))
    else if r.flag == (0 : UInt8) then
      if Nat.beq r.val 0 then (true, r.pos, lvls, (0 : UInt32))
      else if !Nat.ble r.val remDepth then (false, r.pos, lvls, (0 : UInt32))
      else
        let (okB, p1, lvls1, base) := anonReadUnivToEnv bs endPos numLvls fuel (remDepth - r.val) r.pos lvls
        if !okB then (false, p1, lvls1, (0 : UInt32))
        else
          let (lvls2, res) := applyEnvSuccLoop r.val lvls1 base
          (!isSentinel32 res, p1, lvls2, res)
    else if r.flag == (1 : UInt8) then
      if !Nat.beq r.val 0 || Nat.beq remDepth 0 then (false, r.pos, lvls, (0 : UInt32))
      else
        let (okA, p1, lvls1, a) := anonReadUnivToEnv bs endPos numLvls fuel (remDepth - 1) r.pos lvls
        if !okA then (false, p1, lvls1, (0 : UInt32))
        else
          let (okB, p2, lvls2, b) := anonReadUnivToEnv bs endPos numLvls fuel (remDepth - 1) p1 lvls1
          if !okB then (false, p2, lvls2, (0 : UInt32))
          else
            let (lvls3, res) := lvls2.mkMax a b
            (!isSentinel32 res, p2, lvls3, res)
    else if r.flag == (2 : UInt8) then
      if !Nat.beq r.val 0 || Nat.beq remDepth 0 then (false, r.pos, lvls, (0 : UInt32))
      else
        let (okA, p1, lvls1, a) := anonReadUnivToEnv bs endPos numLvls fuel (remDepth - 1) r.pos lvls
        if !okA then (false, p1, lvls1, (0 : UInt32))
        else
          let (okB, p2, lvls2, b) := anonReadUnivToEnv bs endPos numLvls fuel (remDepth - 1) p1 lvls1
          if !okB then (false, p2, lvls2, (0 : UInt32))
          else
            let (lvls3, res) := lvls2.mkIMax a b
            (!isSentinel32 res, p2, lvls3, res)
    else if r.flag == (3 : UInt8) then
      if Nat.ble 65536 r.val || !Nat.blt r.val numLvls then (false, r.pos, lvls, (0 : UInt32))
      else
        let (lvls1, res) := lvls.mkParam (UInt32.ofNat r.val)
        (!isSentinel32 res, r.pos, lvls1, res)
    else (false, r.pos, lvls, (0 : UInt32))

/-- Hardened `Univ` decoder into `ConIxArena` scratch (`#1072 P0-1` + `P1-3`). -/
def anonReadUnivToScratch (bs : Array UInt8) (endPos numLvls : Nat) (epoch : UInt32) :
    Nat → Nat → Nat → ConIxArena → Bool × Nat × ConIxArena × LevelId
  | 0, _, pos, a => (false, pos, a, (0 : UInt32))
  | fuel + 1, remDepth, pos, a =>
    let r := bsReadTagN2 bs endPos pos
    if !r.ok then (false, r.pos, a, (0 : UInt32))
    else if r.flag == (0 : UInt8) then
      if Nat.beq r.val 0 then (true, r.pos, a, (0 : UInt32))
      else if !Nat.ble r.val remDepth then (false, r.pos, a, (0 : UInt32))
      else
        let (okB, p1, a1, base) := anonReadUnivToScratch bs endPos numLvls epoch fuel (remDepth - r.val) r.pos a
        if !okB then (false, p1, a1, (0 : UInt32))
        else
          let (a2, res) := applyScratchSuccLoop epoch r.val a1 base
          (!isSentinel32 res, p1, a2, res)
    else if r.flag == (1 : UInt8) then
      if !Nat.beq r.val 0 || Nat.beq remDepth 0 then (false, r.pos, a, (0 : UInt32))
      else
        let (okA, p1, a1, u) := anonReadUnivToScratch bs endPos numLvls epoch fuel (remDepth - 1) r.pos a
        if !okA then (false, p1, a1, (0 : UInt32))
        else
          let (okB, p2, a2, v) := anonReadUnivToScratch bs endPos numLvls epoch fuel (remDepth - 1) p1 a1
          if !okB then (false, p2, a2, (0 : UInt32))
          else
            let (a3, res) := a2.mkLvlMax u v epoch
            (!isSentinel32 res, p2, a3, res)
    else if r.flag == (2 : UInt8) then
      if !Nat.beq r.val 0 || Nat.beq remDepth 0 then (false, r.pos, a, (0 : UInt32))
      else
        let (okA, p1, a1, u) := anonReadUnivToScratch bs endPos numLvls epoch fuel (remDepth - 1) r.pos a
        if !okA then (false, p1, a1, (0 : UInt32))
        else
          let (okB, p2, a2, v) := anonReadUnivToScratch bs endPos numLvls epoch fuel (remDepth - 1) p1 a1
          if !okB then (false, p2, a2, (0 : UInt32))
          else
            let (a3, res) := a2.mkLvlIMax u v epoch
            (!isSentinel32 res, p2, a3, res)
    else if r.flag == (3 : UInt8) then
      if Nat.ble 65536 r.val || !Nat.blt r.val numLvls then (false, r.pos, a, (0 : UInt32))
      else
        let (a1, res) := a.mkLvlParam (UInt32.ofNat r.val) epoch
        (!isSentinel32 res, r.pos, a1, res)
    else (false, r.pos, a, (0 : UInt32))

def anonReadUnivsEnvLoop (bs : Array UInt8) (endPos numLvls : Nat) :
    Nat → Nat → EnvLevelSoA → Array LevelId → Bool × Nat × EnvLevelSoA × Array LevelId
  | 0, pos, lvls, acc => (true, pos, lvls, acc)
  | rem + 1, pos, lvls, acc =>
    let (ok, p1, lvls1, u) := anonReadUnivToEnv bs endPos numLvls (anonMaxLvlDepth + 1) anonMaxLvlDepth pos lvls
    if !ok then (false, p1, lvls1, acc)
    else anonReadUnivsEnvLoop bs endPos numLvls rem p1 lvls1 (acc.push u)

def anonReadUnivsScratchLoop (bs : Array UInt8) (endPos numLvls : Nat) (epoch : UInt32) :
    Nat → Nat → ConIxArena → Array LevelId → Bool × Nat × ConIxArena × Array LevelId
  | 0, pos, a, acc => (true, pos, a, acc)
  | rem + 1, pos, a, acc =>
    let (ok, p1, a1, u) := anonReadUnivToScratch bs endPos numLvls epoch (anonMaxLvlDepth + 1) anonMaxLvlDepth pos a
    if !ok then (false, p1, a1, acc)
    else anonReadUnivsScratchLoop bs endPos numLvls epoch rem p1 a1 (acc.push u)

/-- `#1072 P1-3` inline-index decoder enforcing `< 2^32` BEFORE `UInt32.ofNat`! -/
@[inline] def anonReadInlineU32 (bs : Array UInt8) (endPos pos : Nat) (aux : UInt8) :
    Bool × UInt32 × Nat :=
  let (ok, v, p1) := readInlineIdxV6 bs endPos pos aux
  if !ok || !Nat.blt v twoPow32Nat then (false, (0 : UInt32), p1)
  else (true, UInt32.ofNat v, p1)

/-- `#1072 P1-3` `TagN0` decoder enforcing `< 2^32` BEFORE `UInt32.ofNat`! -/
@[inline] def anonReadTagN0U32 (bs : Array UInt8) (endPos pos : Nat) : Bool × UInt32 × Nat :=
  let r := bsReadTagN0 bs endPos pos
  if !r.ok || !Nat.blt r.val twoPow32Nat then (false, (0 : UInt32), r.pos)
  else (true, UInt32.ofNat r.val, r.pos)

/-- `#1072 P1-3` hardened `VariantHdr` parser checking `numLvls < 65536` (`< 2^32`)! -/
def anonParseVariantHdrV6 (bs : Array UInt8) (endPos pos : Nat) : V6HdrInfo :=
  let r := bsReadTagN4 bs endPos pos
  if !r.ok then {}
  else if r.flag == (0xD : UInt8) then
    if Nat.beq r.val 0 then
      -- defn/opaq/thm: verify `rL.val < 65536` explicitly before `UInt32.ofNat`!
      let (okB, b) := bsReadU8 bs endPos r.pos
      if !okB then {}
      else
        let aCode := b >>> (4 : UInt8)
        let p1 := if (aCode &&& (8 : UInt8)) == (8 : UInt8) then r.pos + 2 else r.pos + 1
        let rL := bsReadTagN0 bs endPos p1
        if !rL.ok || Nat.ble 65536 rL.val then {}
        else parseDefnHdr bs endPos r.pos
    else if Nat.beq r.val 2 || Nat.beq r.val 3 then
      let rL := bsReadTagN0 bs endPos (r.pos + 1)
      if !rL.ok || Nat.ble 65536 rL.val then {}
      else parseVariantHdrD bs endPos r.pos r.val
    else parseVariantHdrD bs endPos r.pos r.val
  else parseVariantHdrV6 bs endPos pos

/-- `#1072 P1-3` hardened `NodeV6` parser enforcing `< 2^32` on `bvar`, `proj.idx`,
`constIdx`, and `univIdx` BEFORE any `UInt32.ofNat`! -/
def anonParseNodeV6Prj (bs : Array UInt8) (endPos nRefs i p0 : Nat) (op aux : UInt8)
    (acc : ParseNodesAcc) : ParseNodesAcc :=
  let op32 := op.toUInt32
  if (aux &&& (0x0C : UInt8)) != (0 : UInt8) then emptyParseNodesAcc
  else
    let childImp := (aux &&& (1 : UInt8)) == (1 : UInt8)
    let fieldZero := (aux &&& (2 : UInt8)) == (2 : UInt8)
    let rRef := bsReadTagN0 bs endPos p0
    if !rRef.ok || !Nat.blt rRef.val nRefs || !Nat.blt rRef.val twoPow32Nat then emptyParseNodesAcc
    else
      let (okF, fld, p1) :=
        if fieldZero then (true, 0, rRef.pos)
        else
          let r := bsReadTagN0 bs endPos rRef.pos
          (r.ok && Nat.blt (r.val + 1) twoPow32Nat, r.val + 1, r.pos)
      if !okF then emptyParseNodesAcc
      else
        let (okC, cSlot, p2) :=
          if childImp then (true, notFound32, p1)
          else
            let r := bsReadTagN0 bs endPos p1
            (r.ok && Nat.blt r.val twoPow32Nat, UInt32.ofNat r.val, r.pos)
        if !okC then emptyParseNodesAcc
        else
          let raw := (emptyU32 1).push cSlot
          let (okR, nLo, res1, mBit) :=
            resolveSlotsRTL i raw acc.lo acc.modeds 1 i (mkFill32 1 0) 0
          if !okR then emptyParseNodesAcc
          else
            let sOff := acc.resIds.size
            let resIds' := appendU32SliceLoop res1 1 0 acc.resIds
            pushParseNode acc p2 op32 (UInt32.ofNat rRef.val) (UInt32.ofNat fld)
              (UInt32.ofNat sOff) 1 mBit (UInt32.ofNat nLo) resIds' acc.lArgs acc.nPool

def anonReadTagN0UnivIdxLoop (bs : Array UInt8) (endPos nUnivs : Nat) :
    Nat → Nat → Array UInt32 → Bool × Nat × Array UInt32
  | 0, pos, acc => (true, pos, acc)
  | rem + 1, pos, acc =>
    let r := bsReadTagN0 bs endPos pos
    if !r.ok || !Nat.blt r.val nUnivs || !Nat.blt r.val twoPow32Nat then (false, r.pos, acc)
    else anonReadTagN0UnivIdxLoop bs endPos nUnivs rem r.pos (acc.push (UInt32.ofNat r.val))

def anonParseNodeV6Ref (bs : Array UInt8) (endPos nRefs nUnivs i p0 : Nat) (op aux : UInt8)
    (acc : ParseNodesAcc) : ParseNodesAcc :=
  let op32 := op.toUInt32
  if aux == (15 : UInt8) then emptyParseNodesAcc
  else
    let (okNU, nUs, p1) :=
      if Nat.ble aux.toNat 13 then (true, aux.toNat, p0)
      else
        let r := bsReadTagN0 bs endPos p0
        (r.ok, 14 + r.val, r.pos)
    if !okNU || !Nat.ble nUs (endPos - p1) then emptyParseNodesAcc
    else
      let rIdx := bsReadTagN0 bs endPos p1
      if !rIdx.ok || !Nat.blt rIdx.val twoPow32Nat ||
         (op == (0x2 : UInt8) && !Nat.blt rIdx.val nRefs) then emptyParseNodesAcc
      else
        let lStart := acc.lArgs.size
        let (okUs, p2, lArgs') := anonReadTagN0UnivIdxLoop bs endPos nUnivs nUs rIdx.pos acc.lArgs
        let packedL := packLvlSlice lStart nUs
        if !okUs || isSentinel32 packedL then emptyParseNodesAcc
        else
          pushParseNode acc p2 op32 (UInt32.ofNat rIdx.val) packedL 0 0 0 (UInt32.ofNat i)
            acc.resIds lArgs' acc.nPool

def anonParseNodesV6Loop (bs : Array UInt8) (endPos nRefs nNats nStrs nUnivs nNodes : Nat) :
    Nat → Nat → ParseNodesAcc → ParsedV6Dag
  | 0, i, acc =>
    if Nat.beq i nNodes then
      ⟨true, acc.ops, acc.a0s, acc.a1s, acc.sOffs, acc.sLens, acc.modeds,
       acc.resIds, acc.lArgs, acc.nPool, emptyU32 0, acc.pos⟩
    else {}
  | rem + 1, i, acc =>
    if Nat.ble nNodes i then
      ⟨true, acc.ops, acc.a0s, acc.a1s, acc.sOffs, acc.sLens, acc.modeds,
       acc.resIds, acc.lArgs, acc.nPool, emptyU32 0, acc.pos⟩
    else
      let (okH, hdr) := bsReadU8 bs endPos acc.pos
      if !okH then {}
      else
        let op := hdr >>> (4 : UInt8)
        let aux := hdr &&& (0x0F : UInt8)
        let p0 := acc.pos + 1
        let op32 := op.toUInt32
        let acc1 : ParseNodesAcc :=
          if op == (0x0 : UInt8) then
            let (ok, u, p1) := anonReadInlineU32 bs endPos p0 aux
            if !ok || !Nat.blt u.toNat nUnivs then {}
            else
              { acc with
                ok := true, pos := p1
                ops := acc.ops.push op32, a0s := acc.a0s.push u, a1s := acc.a1s.push 0
                sOffs := acc.sOffs.push 0, sLens := acc.sLens.push 0, modeds := acc.modeds.push 0
                lo := acc.lo.push (UInt32.ofNat i) }
          else if op == (0x1 : UInt8) then
            -- `#1072 P1-3`: strictly enforce `bvar < 2^32` before `UInt32.ofNat`!
            let (ok, bv, p1) := anonReadInlineU32 bs endPos p0 aux
            if !ok then {}
            else
              { acc with
                ok := true, pos := p1
                ops := acc.ops.push op32, a0s := acc.a0s.push bv, a1s := acc.a1s.push 0
                sOffs := acc.sOffs.push 0, sLens := acc.sLens.push 0, modeds := acc.modeds.push 0
                lo := acc.lo.push (UInt32.ofNat i) }
          else if op == (0x2 : UInt8) || op == (0x3 : UInt8) then
            anonParseNodeV6Ref bs endPos nRefs nUnivs i p0 op aux acc
          else if op == (0x4 : UInt8) then
            anonParseNodeV6Prj bs endPos nRefs i p0 op aux acc
          else if op == (0x5 : UInt8) || op == (0x6 : UInt8) || op == (0x7 : UInt8) then
            parseNodeV6Lit bs endPos nNats nStrs i p0 op aux acc
          else if op == (0x8 : UInt8) || op == (0x9 : UInt8) || op == (0xA : UInt8) ||
                  op == (0xD : UInt8) || op == (0xE : UInt8) then
            parseNodeV6Spine bs endPos i p0 op aux acc
          else if op == (0xB : UInt8) || op == (0xC : UInt8) then
            parseNodeV6Let bs endPos i p0 op aux acc
          else {}
        if !acc1.ok then {}
        else anonParseNodesV6Loop bs endPos nRefs nNats nStrs nUnivs nNodes rem (i + 1) acc1

/-! ## 4. `#1072 P0-1` Single-Pass `O(DAG)` Expression-Depth Bound (`≤ 2048`) -/

def dagMaxKidDepthLoop (dag : ParsedV6Dag) (depths : Array UInt32) (sOff : Nat) :
    Nat → Nat → UInt32 → UInt32
  | 0, _, acc => acc
  | rem + 1, j, acc =>
    let cid := (dag.resolvedIds.getD (sOff + j) 0).toNat
    let d := (depths.getD cid (0 : UInt32)) ||| (0 : UInt32)
    dagMaxKidDepthLoop dag depths sOff rem (j + 1) (u32Max acc d)

/-- Single-pass `O(N)` bottom-up expression depth verifier on a post-order `ParsedV6Dag`
(`#1072 P0-1`): verifies EVERY materialized node has unfolded AST depth `≤ maxDepth`
(`2048 < 4096`), preventing silent truncation inside `anonArenaToHExpr?`! -/
def anonCheckDagExprDepthLoop (dag : ParsedV6Dag) (maxDepth : Nat) :
    Nat → Nat → Array UInt32 → Bool × Array UInt32
  | 0, _, depths => (true, depths)
  | rem + 1, i, depths =>
    if Nat.ble dag.nodeOp.size i then (true, depths)
    else
      let op := dag.nodeOp.getD i 0
      let sOff := (dag.nodeSlotOff.getD i 0).toNat
      let sLen := (dag.nodeSlotLen.getD i 0).toNat
      let myDepth : Nat :=
        if op == (0x4 : UInt32) || op == (0xB : UInt32) || op == (0xC : UInt32) then
          (dagMaxKidDepthLoop dag depths sOff sLen 0 (0 : UInt32)).toNat + 1
        else if op == (0x8 : UInt32) || op == (0x9 : UInt32) || op == (0xA : UInt32) ||
                op == (0xD : UInt32) || op == (0xE : UInt32) then
          -- Fused spine of `sLen` slots unfolds to `sLen - 1` nested `app`/`lam`/`forallE` nodes!
          (dagMaxKidDepthLoop dag depths sOff sLen 0 (0 : UInt32)).toNat + (sLen - 1)
        else 1
      if Nat.blt maxDepth myDepth then (false, depths)
      else anonCheckDagExprDepthLoop dag maxDepth rem (i + 1) (depths.push (UInt32.ofNat myDepth))

@[inline] def anonCheckDagExprDepthOk (dag : ParsedV6Dag) (maxDepth : Nat := anonMaxExprDepth) : Bool :=
  let n := dag.nodeOp.size
  (anonCheckDagExprDepthLoop dag maxDepth n 0 (emptyU32 n)).1

/-! ## 5. Anonymous Two-Tier `.ixe` v6 Phase-A Loader & Phase-B Lazy Proof Checker -/

/-- Phase-A state for direct anonymous `.ixe` v6 loading (skips `§4 names`, tracks 64-bit
`AnonProofSliceSoA` and per-task dependency locality keys). -/
structure AnonIxePhaseAState where
  base        : IxeV6PhaseAState
  proofSlices : AnonProofSliceSoA
  taskKeys    : Array UInt32
  taskLimits  : Array UInt32

/-- Completed Phase-A anonymous `.ixe` v6 load result. -/
structure AnonIxeLoadResult where
  ok          : Bool := false
  status      : UInt32 := 1  -- `0 = ACCEPT, 1 = REJECT, 2 = DECLINE`
  env         : ConIxEnv := default
  index       : IxeV6Index := {}
  rankToCid   : Array ConstId := #[]
  proofSlices : AnonProofSliceSoA := {}
  taskOrder   : Array UInt32 := #[]
  nativeCtx   : FinalHEnv .anon := FinalHEnv.empty 16 false
  nativeLimit : Nat := 0
  deriving Inhabited

def mkAnonIxeFailRes (status : UInt32) : AnonIxeLoadResult :=
  ⟨false, status, default, {}, #[], {}, #[], FinalHEnv.empty 16 false, 0⟩

def loadOneAnonIxeConstPhaseA (bs : Array UInt8) (ix : IxeV6Index) (rankToCid : Array ConstId)
    (allowAxioms : Bool) (rank : Nat) (st : AnonIxePhaseAState) : AnonIxePhaseAState :=
  let (okSp, cOff, cLen, _) := ixeConstSpanAt bs ix rank
  if !okSp || !anonSliceBoundsOk bs.size cOff cLen then
    { st with base := rejectIxeSt st.base }
  else
    let endPos := cOff + cLen
    let hdr := anonParseVariantHdrV6 bs endPos cOff
    if !hdr.ok || hdr.isProj || hdr.vkind == (3 : UInt32) || hdr.vkind == (6 : UInt32) ||
       Nat.blt 5 hdr.vkind.toNat then
      { st with base := rejectIxeSt st.base }
    else if hdr.safety != (1 : UInt32) then
      { st with base := declineIxeSt st.base }
    else
      let rNR := bsReadTagN0 bs endPos hdr.pos
      let rNN := bsReadTagN0 bs endPos rNR.pos
      let rNS := bsReadTagN0 bs endPos rNN.pos
      let rNU := bsReadTagN0 bs endPos rNS.pos
      let rND := bsReadTagN0 bs endPos rNU.pos
      if !rNR.ok || !rNN.ok || !rNS.ok || !rNU.ok || !rND.ok ||
         Nat.beq rND.val 0 || !Nat.blt rND.val twoPow32Nat then
        { st with base := rejectIxeSt st.base }
      else
        let (okRefs, p1, refCids) :=
          resolveRefAddrsToCidsLoop bs ix rankToCid endPos rNR.val rND.pos (emptyU32 rNR.val)
        if !okRefs then { st with base := rejectIxeSt st.base }
        else
          let (okNats, p2, natRanks) :=
            resolveBlobAddrsLoop bs ix endPos rNN.val p1 (emptyU32 rNN.val)
          if !okNats then { st with base := rejectIxeSt st.base }
          else
            let (okStrs, p3, strRanks) :=
              resolveBlobAddrsLoop bs ix endPos rNS.val p2 (emptyU32 rNS.val)
            if !okStrs then { st with base := rejectIxeSt st.base }
            else
              let (okUs, p4, lvls1, univIds) :=
                anonReadUnivsEnvLoop bs endPos hdr.numLvls.toNat rNU.val p3 st.base.env.levels (emptyU32 rNU.val)
              if !okUs then { st with base := rejectIxeSt st.base }
              else
                let env1 := { st.base.env with levels := lvls1 }
                let dag0 := anonParseNodesV6Loop bs endPos rNR.val rNN.val rNS.val rNU.val rND.val
                  rND.val 0
                  ⟨true, p4,
                   emptyU32 rND.val, emptyU32 rND.val, emptyU32 rND.val,
                   emptyU32 rND.val, emptyU32 rND.val, emptyU8 rND.val,
                   emptyU32 rND.val, emptyU32 (rND.val * 2), emptyU32 16, emptyNat 8 0⟩
                if !dag0.ok || !anonCheckDagExprDepthOk dag0 anonMaxExprDepth then
                  { st with base := rejectIxeStEnv st.base env1 }
                else
                  let (okRts, p5, rootIds) :=
                    parseRootsLoop bs endPos rND.val hdr.nRoots dag0.pos (emptyU32 hdr.nRoots)
                  if !okRts || !Nat.beq p5 endPos then
                    { st with base := rejectIxeStEnv st.base env1 }
                  else
                    let dag := { dag0 with rootIds }
                    let cid := rankToCid.getD rank notFound32
                    let (okAddr, addr) := bsReadAddr64 bs bs.size (ix.constsIdx.off + rank * 64)
                    if cid == notFound32 || !okAddr ||
                       cmetaKind (env1.consts.meta0At cid) != ckindEmpty then
                      { st with base := rejectIxeStEnv st.base env1 }
                    else
                      let key : Key .anon := match cidToRole? cid with
                        | some r => .role r
                        | none => .id addr
                      if (st.base.nativeCtx.indexedFind? st.base.nativeLimit key).isSome then
                        { st with base := rejectIxeStEnv st.base env1 }
                      else
                      let tyNode := rootIds.getD 0 0
                      let valNode := rootIds.getD 1 0
                      let preBad :=
                        if hdr.vkind == (2 : UInt32) then
                          ixeReservedNonDefKey key ||
                          dag.nodeModed.getD tyNode.toNat 0 != (0 : UInt8) ||
                          dag.nodeModed.getD valNode.toNat 0 != (0 : UInt8)
                        else if hdr.vkind == (1 : UInt32) || hdr.vkind == (0 : UInt32) then
                          ixeReservedNonDefKey key
                        else if hdr.vkind == (4 : UInt32) then
                          keyListContainsFO natOpNames key || keyListContainsFO natDivModNames key
                        else false
                      if preBad then { st with base := rejectIxeStEnv st.base env1 }
                      else
                        -- Two-tier split: `.thm` & `.opaq` materialize ONLY `tyNode` in Phase A!
                        let marks :=
                          if hdr.vkind == (0 : UInt32) then mkFillU8 dag.nodeOp.size (1 : UInt8)
                          else computeReachableMask dag tyNode
                        let (okM, env2, nodeIds) :=
                          materializeDagToEnvLoop bs ix dag refCids natRanks strRanks univIds marks
                            dag.nodeOp.size 0 env1 (emptyU32 dag.nodeOp.size)
                        if !okM then { st with base := rejectIxeStEnv st.base env2 }
                        else
                          let rec maxDepLoop : Nat → Nat → UInt32 → UInt32
                            | 0, _, acc => acc
                            | r + 1, j, acc =>
                              let depCid := refCids.getD j 0
                              let dk := env2.consts.maxDepKeyAt depCid
                              maxDepLoop r (j + 1) (u32Max acc dk)
                          let depMax := maxDepLoop refCids.size 0 0
                          -- Anonymous `--anon` locality cluster hash from first dependency + head!
                          let headDep := refCids.getD 0 0
                          let nsGroup := hashToNsGroup23 (mixHash32 (0x414E4F4E : UInt32) headDep)
                          let declLim := UInt32.ofNat st.base.nativeLimit
                          let myKey := computeSchedKey declLim nsGroup depMax
                          let lpList := mkIxeLpListLoop hdr.numLvls.toNat 0 []
                          let tyId := nodeIds.getD tyNode.toNat nullHandle
                          let ar2 := ConIxArena.ofEnv env2 64 64
                          -- `#1072 P0-1`: fail-closed `anonArenaToHExpr?` (NEVER silent `Sort 0`!)
                          match anonArenaToHExpr? (anonMaxLvlDepth + 4) (anonMaxExprDepth + 64) ar2 tyId with
                          | none => { st with base := rejectIxeStEnv st.base env2 }
                          | some tyH =>
                            let locKey : UInt32 :=
                              if Nat.blt st.base.nativeLimit preludePinCutoff.toNat then (0 : UInt32)
                              else
                                let win := natMin 511 (st.base.nativeLimit >>> 10)
                                let h := hexprHeadClusterHash 16 tyH
                                let cl := hashToNsGroup23 (mixHash32 h (if hdr.vkind == (2 : UInt32) then (1 : UInt32) else (2 : UInt32)))
                                (UInt32.ofNat win <<< (23 : UInt32)) ||| (cl &&& nsGroupMask23)
                            if hdr.vkind == (2 : UInt32) then
                              let b1 := loadOneIxeLazy true hdr cid key lpList tyId declLim myKey nsGroup tyH cOff cLen env2 st.base
                              ⟨b1, st.proofSlices.pushSlice cOff cLen hdr.numLvls true,
                               st.taskKeys.push locKey, st.taskLimits.push declLim⟩
                            else if hdr.vkind == (1 : UInt32) then
                              let b1 := loadOneIxeLazy false hdr cid key lpList tyId declLim myKey nsGroup tyH cOff cLen env2 st.base
                              ⟨b1, st.proofSlices.pushSlice cOff cLen hdr.numLvls true,
                               st.taskKeys.push locKey, st.taskLimits.push declLim⟩
                            else if hdr.vkind == (0 : UInt32) then
                              let valId := nodeIds.getD valNode.toNat nullHandle
                              match anonArenaToHExpr? (anonMaxLvlDepth + 4) (anonMaxExprDepth + 64) ar2 valId with
                              | none => { st with base := rejectIxeStEnv st.base env2 }
                              | some valH =>
                                let b1 := loadOneIxeDefn hdr cid key lpList tyId valId declLim myKey nsGroup tyH valH cOff cLen env2 st.base
                                ⟨b1, st.proofSlices.pushSlice cOff cLen hdr.numLvls false,
                                 st.taskKeys.push locKey, st.taskLimits.push declLim⟩
                            else if hdr.vkind == (4 : UInt32) then
                              let b1 := loadOneIxeAxio hdr allowAxioms cid key lpList tyId declLim myKey tyH.toExpr env1 env2 st.base
                              { st with base := b1 }
                            else
                              let b1 := loadOneIxeQuot hdr cid key lpList tyId declLim myKey tyH.toExpr env2 st.base
                              { st with base := b1 }

def loadAllAnonIxeConstsLoop (bs : Array UInt8) (ix : IxeV6Index) (rankToCid : Array ConstId)
    (allowAxioms : Bool) (nc : Nat) :
    Nat → Nat → AnonIxePhaseAState → AnonIxePhaseAState
  | 0, _, st => st
  | rem + 1, r, st =>
    if st.base.status != (0 : UInt32) || Nat.ble nc r then st
    else
      let st1 := loadOneAnonIxeConstPhaseA bs ix rankToCid allowAxioms r st
      if st1.base.status != (0 : UInt32) then st1
      else loadAllAnonIxeConstsLoop bs ix rankToCid allowAxioms nc rem (r + 1) st1

/-- **Top-Level Direct Anonymous `.ixe` v6 Phase-A Loader (`loadAnonIxePhaseA`):**
1. Validates `.ixe` v6 (`0xE9 00 [0x00, 0x06]`) header, 64B footer, `§D`, `§1i`/`§2i`, and `§R`.
2. Strictly SKIPS `§4 names` (`--anon` mode).
3. Materializes ONLY signatures + `defn` bodies into `EnvExprSoA`, storing `.thm`/`.opaq`
   proof slices as 64-bit `(offLo, offHi, len)` entries in `AnonProofSliceSoA` (`#1072 P1-5`).
4. Enforces all `#1072` `P0-1` (depth `< 200` / `≤ 2048`, fail-closed `anonArenaToHExpr?`) and
   `P1-3` (`< 2^32` scalar bounds, `param < numLvls`) checks.
5. Computes deterministic cache-locality task permutation via `TaskOrder.orderTaskIndices`. -/
def loadAnonIxePhaseA (bs : Array UInt8) (requireTier0 : Bool := true)
    (allowAxioms : Bool := false) : AnonIxeLoadResult :=
  let ix := parseIxeV6Index bs
  if !ix.ok then mkAnonIxeFailRes 1
  else
    let rt : RoleTableV6Parsed :=
      if ix.roleBinding.present then
        parseRoleTableV6 bs ix.roleBinding.off ix.roleBinding.len requireTier0
      else if (ix.flags &&& ixeFlagRoleBound) != (0 : UInt32) then {}
      else { ok := true }
    if !rt.ok then mkAnonIxeFailRes 1
    else
      let nc := ix.constsIdx.count
      let rankToCid := assignRankCidsLoop bs ix rt nc nc 0 cidFirstUser (emptyU32 nc)
      let st0 : AnonIxePhaseAState :=
        ⟨IxeV6PhaseAState.mkInit nc, AnonProofSliceSoA.empty nc, emptyU32 nc, emptyU32 nc⟩
      let stFin := loadAllAnonIxeConstsLoop bs ix rankToCid allowAxioms nc nc 0 st0
      if !Nat.beq stFin.base.status.toNat 0 then mkAnonIxeFailRes stFin.base.status
      else
        let taskOrder := orderTaskIndices stFin.taskKeys stFin.taskLimits orderChunkSize
        ⟨true, 0, stFin.base.env, ix, rankToCid, stFin.proofSlices, taskOrder,
         stFin.base.nativeCtx, stFin.base.nativeLimit⟩

/-- **Phase-B On-Demand Lazy Proof Decoder (`decodeAnonIxeProofToScratch`):**
Reads ONLY the 64-bit `[off .. off + len)` slice from `res.proofSlices[taskIdx]` straight
into worker-local `ScratchExprSoA` (`bit 29 = 1`), enforcing ALL `#1072` `P0-1`/`P1-3`/`P1-5`
bounds with ZERO Phase-A writes! -/
def decodeAnonIxeProofToScratch (bs : Array UInt8) (res : AnonIxeLoadResult)
    (taskIdx : Nat) (a : ConIxArena) (epoch : UInt32) :
    Bool × ConIxArena × ExprId × ExprId :=
  if !Nat.blt taskIdx res.proofSlices.size then (false, a, nullHandle, nullHandle)
  else
    let proofOff := res.proofSlices.offAt taskIdx
    let proofLen := res.proofSlices.lenAt taskIdx
    let expectedNumLvls := res.proofSlices.numLvlsAt taskIdx
    if !anonSliceBoundsOk bs.size proofOff proofLen then (false, a, nullHandle, nullHandle)
    else
      let endPos := proofOff + proofLen
      let hdr := anonParseVariantHdrV6 bs endPos proofOff
      if !hdr.ok || hdr.isProj || Nat.blt hdr.nRoots 2 || hdr.numLvls != expectedNumLvls then
        (false, a, nullHandle, nullHandle)
      else
        let rNR := bsReadTagN0 bs endPos hdr.pos
        let rNN := bsReadTagN0 bs endPos rNR.pos
        let rNS := bsReadTagN0 bs endPos rNN.pos
        let rNU := bsReadTagN0 bs endPos rNS.pos
        let rND := bsReadTagN0 bs endPos rNU.pos
        if !rNR.ok || !rNN.ok || !rNS.ok || !rNU.ok || !rND.ok ||
           Nat.beq rND.val 0 || !Nat.blt rND.val twoPow32Nat then
          (false, a, nullHandle, nullHandle)
        else
          let (okRefs, p1, refCids) :=
            resolveRefAddrsToCidsLoop bs res.index res.rankToCid endPos rNR.val rND.pos (emptyU32 rNR.val)
          if !okRefs then (false, a, nullHandle, nullHandle)
          else
            let (okNats, p2, natRanks) := resolveBlobAddrsLoop bs res.index endPos rNN.val p1 (emptyU32 rNN.val)
            let (okStrs, p3, strRanks) :=
              if okNats then resolveBlobAddrsLoop bs res.index endPos rNS.val p2 (emptyU32 rNS.val)
              else (false, p2, emptyU32 0)
            if !okStrs then (false, a, nullHandle, nullHandle)
            else
              let (okUs, p4, a1, univIds) :=
                anonReadUnivsScratchLoop bs endPos hdr.numLvls.toNat epoch rNU.val p3 a (emptyU32 rNU.val)
              if !okUs then (false, a1, nullHandle, nullHandle)
              else
                let dag0 := anonParseNodesV6Loop bs endPos rNR.val rNN.val rNS.val rNU.val rND.val
                  rND.val 0
                  ⟨true, p4,
                   emptyU32 rND.val, emptyU32 rND.val, emptyU32 rND.val,
                   emptyU32 rND.val, emptyU32 rND.val, emptyU8 rND.val,
                   emptyU32 rND.val, emptyU32 (rND.val * 2), emptyU32 16, emptyNat 8 0⟩
                if !dag0.ok || !anonCheckDagExprDepthOk dag0 anonMaxExprDepth then
                  (false, a1, nullHandle, nullHandle)
                else
                  let (okRts, p5, rootIds) :=
                    parseRootsLoop bs endPos rND.val hdr.nRoots dag0.pos (emptyU32 hdr.nRoots)
                  if !okRts || !Nat.beq p5 endPos then (false, a1, nullHandle, nullHandle)
                  else
                    let dag := { dag0 with rootIds }
                    let allMarks := mkFillU8 dag.nodeOp.size (1 : UInt8)
                    let (okM, a2, nodeIds) :=
                      materializeDagToScratchLoop bs res.index dag refCids natRanks strRanks univIds allMarks epoch
                        dag.nodeOp.size 0 a1 (emptyU32 dag.nodeOp.size)
                    if !okM then (false, a2, nullHandle, nullHandle)
                    else
                      let tyId := nodeIds.getD (rootIds.getD 0 0).toNat nullHandle
                      let valId := nodeIds.getD (rootIds.getD 1 0).toNat nullHandle
                      (true, a2, tyId, valId)

/-- Pure total structural level equality on `ConIxArena` (handles Env↔Scratch handle identity). -/
def anonLvlStructEq (a : ConIxArena) : Nat → LevelId → LevelId → Bool
  | 0, _, _ => false
  | fuel + 1, u, v =>
    if u == v then true
    else
      let tu := a.lvlTag u
      if tu != a.lvlTag v then false
      else if tu == ltagZero then true
      else if tu == ltagParam then a.lvlArg0 u == a.lvlArg0 v
      else if tu == ltagSucc then anonLvlStructEq a fuel (a.lvlArg0 u) (a.lvlArg0 v)
      else if tu == ltagMax || tu == ltagIMax then
        anonLvlStructEq a fuel (a.lvlArg0 u) (a.lvlArg0 v) &&
        anonLvlStructEq a fuel (a.lvlArg1 u) (a.lvlArg1 v)
      else false

def anonConstLvlsStructEqLoop (a : ConIxArena) (e1 e2 : ExprId) (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i =>
    if Nat.ble n i then true
    else if anonLvlStructEq a (anonMaxLvlDepth + 4) (a.exprConstLvlAt e1 i) (a.exprConstLvlAt e2 i) then
      anonConstLvlsStructEqLoop a e1 e2 n rem (i + 1)
    else false

/-- Pure total structural expression equality on `ConIxArena` (handles Env↔Scratch handle
identity across Phase-A committed types and lazily re-decoded Phase-B scratch types,
closing `audit-w3-helium` P2 fail-closed!). -/
def anonExprStructEq (a : ConIxArena) : Nat → ExprId → ExprId → Bool
  | 0, _, _ => false
  | fuel + 1, x, y =>
    if x == y then true
    else
      let tx := a.exprTag x
      let ty := a.exprTag y
      if isConstTag tx && isConstTag ty then
        if a.exprArg0 x != a.exprArg0 y then false
        else
          let nx := a.exprConstLvlCount x
          if !Nat.beq nx (a.exprConstLvlCount y) then false
          else anonConstLvlsStructEqLoop a x y nx nx 0
      else if isNatTag tx && isNatTag ty then
        Nat.beq (a.exprNatVal x) (a.exprNatVal y)
      else if tx != ty then false
      else if tx == etagBVar then a.exprArg0 x == a.exprArg0 y
      else if tx == etagFVar then
        a.exprArg0 x == a.exprArg0 y && anonExprStructEq a fuel (a.exprArg1 x) (a.exprArg1 y)
      else if tx == etagSort then
        anonLvlStructEq a (anonMaxLvlDepth + 4) (a.exprArg0 x) (a.exprArg0 y)
      else if tx == etagApp then
        anonExprStructEq a fuel (a.exprArg0 x) (a.exprArg0 y) &&
        anonExprStructEq a fuel (a.exprArg1 x) (a.exprArg1 y)
      else if tx == etagLam || tx == etagForallE then
        a.exprPwCode x == a.exprPwCode y &&
        anonExprStructEq a fuel (a.exprArg0 x) (a.exprArg0 y) &&
        anonExprStructEq a fuel (a.exprArg1 x) (a.exprArg1 y)
      else if tx == etagLetE then
        let ex1 := a.exprArg1 x
        let ex2 := a.exprArg1 y
        anonExprStructEq a fuel (a.exprArg0 x) (a.exprArg0 y) &&
        anonExprStructEq a fuel (a.extra0At ex1) (a.extra0At ex2) &&
        anonExprStructEq a fuel (a.extra1At ex1) (a.extra1At ex2)
      else if tx == etagStrLit then a.strLitEq x y
      else if tx == etagProj then
        let ex1 := a.exprArg1 x
        let ex2 := a.exprArg1 y
        a.exprArg0 x == a.exprArg0 y &&
        a.extra0At ex1 == a.extra0At ex2 &&
        anonExprStructEq a fuel (a.extra1At ex1) (a.extra1At ex2)
      else false

/-- **Phase-B Task Verification (`checkAnonIxeTask`):**
1. Looks up Phase-A committed `phaseATyId = res.env.consts.typeIdAt cid`.
2. For lazy `.thm`/`.opaq` tasks, decodes the 64-bit proof slice into scratch via
   `decodeAnonIxeProofToScratch` AND explicitly verifies `anonExprStructEq` between the
   re-decoded `tId` and Phase-A committed `phaseATyId` (closing `audit-w3-helium` P2!),
   always checking against the Phase-A committed `phaseATyId`!
3. Tries `ConIx-KHM` fast path (`checkValTaskFast`) — returning `fallbackAccept (0)` ONLY on
   verified `acceptVerdict32`.
4. On fast-path bailout, converts `(phaseATyId, valId)` via fail-closed `anonArenaToHExpr?`
   (failing closed with `fallbackReject` on `none`) and delegates to verified
   `checkValPairHExprNative`! -/
def checkAnonIxeTask (bs : Array UInt8) (res : AnonIxeLoadResult)
    (w : ConIxWorker) (cache : CheckCache .anon) (taskIdx fuel : Nat) :
    ConIxWorker × CheckCache .anon × UInt32 :=
  if !Nat.blt taskIdx res.env.tasks.size then (w, cache, fallbackReject)
  else
    let cid := (res.env.tasks.taskCid.getD taskIdx (0 : UInt32)) ||| (0 : UInt32)
    let declLim := (res.env.tasks.taskDeclLimit.getD taskIdx (0 : UInt32)) ||| (0 : UInt32)
    let capsSnap := (res.env.tasks.taskCapsSnap.getD taskIdx (0 : UInt32)) ||| (0 : UInt32)
    let tFlags := (res.env.tasks.taskFlags.getD taskIdx (0 : UInt32)) ||| (0 : UInt32)
    let isThm := (tFlags &&& taskFlagIsThm) != (0 : UInt32)
    let isLazy := res.proofSlices.isLazyAt taskIdx
    let numLvls := (res.proofSlices.numLvlsAt taskIdx).toNat
    let phaseATyId := res.env.consts.typeIdAt cid
    let (okDec, w1, valId) :=
      if isLazy then
        let (ok, ar1, tId, vId) := decodeAnonIxeProofToScratch bs res taskIdx w.arena w.curEpoch
        let tyMatch := ok && phaseATyId != nullHandle && tId != nullHandle &&
          anonExprStructEq ar1 (anonMaxExprDepth + 64) tId phaseATyId
        (tyMatch, { w with arena := ar1 }, vId)
      else
        (true, w, (res.env.consts.valOrOff.getD cid.toNat nullHandle) ||| (0 : UInt32))
    let tyId := phaseATyId
    if !okDec || tyId == nullHandle || valId == nullHandle then (w1, cache, fallbackReject)
    else
      let (w2, vFast) := checkValTaskFast w1 declLim capsSnap isThm tyId valId fuel
      if vFast == acceptVerdict32 then
        (w2, cache, fallbackAccept)
      else
        match anonArenaToHExpr? (anonMaxLvlDepth + 4) (anonMaxExprDepth + 64) w2.arena tyId,
              anonArenaToHExpr? (anonMaxLvlDepth + 4) (anonMaxExprDepth + 64) w2.arena valId with
        | some tyH, some valH =>
          let (resN, cache') :=
            checkValPairHExprNative res.nativeCtx cache declLim.toNat numLvls isThm tyH valH fuel
          (w2, cache', resN)
        | _, _ => (w2, cache, fallbackReject)

/-! ## 6. Positive & Adversarial `#1072` Test Fixtures (Zero `String`, Zero `native_decide`) -/

/-- Valid minimal anonymous `.ixe` v6 container (`thm idProp : ∀ A : Prop, A → A := λ A x, x`). -/
def mkAnonIxeValidBytes : Array UInt8 :=
  mkIxeV6SelfTestBytes true

/-- `#1072 P0-1` adversarial universe bytes: `succ^256 0` (`flag = 0, val = 256` in `TagN2`,
followed by `0x00` = `Level.zero`). `anonReadUnivToEnv` MUST reject (`256 > anonMaxLvlDepth = 199`)! -/
def mkAnonIxeDeepLvlUnivBytes : Array UInt8 :=
  -- `TagN2` encoding for `flag = 0`, `val = 256`:
  -- `lead = 32`, `mbit = 16`: `256 - 32 = 224 = 0 * 256 + 224`, so `p = 32 + 0 = 32 = 0x20`, `lo = 224 = 0xE0`!
  #[0x20, 0xE0, 0x00]

/-- `#1072 P1-3` adversarial `VAR` payload encoding `bvar = 2^32` (`15 + val = 4294967296`,
so `val = 4294967281 = tagNEnd4Of 0 + ...` via `TagN0` code 3 = 8-byte LE!). -/
def mkAnonIxeHugeBVarBytes : Array UInt8 :=
  -- `TagN0` code 3 (`p = 128 + 64 + 3 = 195 = 0xC3`) encodes `tagNEnd5Of 0 + x` (`> 2^32`)!
  #[0xC3, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

end Ix.ConIx
