module

public import IxCK.Kernel.Checker.Native

@[expose] public section

/-!
# Placed 7-Root ABI and Zero-Trust-Gap Full-Declaration `CFK1` Codec for `Native`

Designed to compile cleanly through `IxCC` x86-64 (`--nat-cells` with
`produceAnfDictSpec` + certified `PtrEqReflect` + `.packed` arrays +
`mprotect(PROT_READ)` immortal `PhaseAEnv`):

1. `nativeEnvEmpty (capHint : Nat) : PhaseAEnv`
2. `nativeEnvAddBatch (env : PhaseAEnv) (words : Array UInt32) (byteLen : Nat) : PhaseAEnv`
3. `nativeCheckBatch (env : PhaseAEnv) (lo : Nat) (hi : Nat) (fuel : Nat) : Nat`
4. `nativeSelfTest (caseId : Nat) : Nat`
5. `nativeWorkerCacheEmpty (small : Nat) : WorkerCache .anon`
6. `nativeCheckBatchCached (env : PhaseAEnv) (cache : WorkerCache .anon) (lo : Nat) (hi : Nat) (fuel : Nat) : WorkerBatchRes`
7. `nativeEnvTaskCount (env : PhaseAEnv) : Nat`

Security & ZFC Soundness Properties:
- **Zero untrusted Phase-A trust gap**: every `basisDecl`, `quotDecl`, `indDecl`,
  `axiomDecl`, compiler-trust `opaqueDecl`, and `natOp`/`natDivMod` `defnDecl` is
  checked synchronously inside certified Phase A via `checkDeclNativeSeq`.
- **No in-band test shortcut**: `nativeEnvAddBatch` always runs the full
  `CFK1` decoder; built-in self-test chunks live exclusively inside
  `nativeSelfTest` as genuine full `CFK1` payloads.
- **Step-exact capability & cache monotonicity**: each `HDeclTask` captures the
  Phase-A `(hasNat, hasStr, hasPUnit, natOpCount)` snapshot at its insertion
  point so Phase B cannot observe future literal-support or `natOp` definitions
  added later in the stream; `WorkerCache` tracks the cached prefix limit so
  out-of-order slice calls never reuse a cache from a later prefix.
- Normal `defnDecl`, `thmDecl`, and `opaqueDecl` support 3 execution modes:
  - `mode = 0`: synchronous full check inside Phase A (`0` Phase-B tasks).
  - `mode = 1`: untrusted `(plannedTy, plannedVal)` hints installed in Phase A (after
    full anchor/freshness/closedness guards) and verified bit-for-bit against
    `annotateCached` + `inferCached` + `isDefEqCached` in parallel `mprotect(PROT_READ)`
    Phase B.
  - `mode = 2`: Phase-A `annotateCached` + install, followed by parallel Phase-B
    `inferCached` + `isDefEqCached`.
- **DoS & UTF-8 hardening**:
  - `cfkReadCharListGo` rejects invalid Unicode scalar values (surrogates
    `0xD800..0xDFFF` and `> 0x10FFFF`).
  - `cfkReadBigNat` caps limb count to `33,554,432` words (`128 MiB = 1,073,741,824`
    bits), matching `hMaxNatBits`.
  - All table pre-allocations check `count ≤ nWords - pos` before allocating.
- **Zero `HExpr.toExpr` DAG blowup & lazy unlifting**: `cfkReadHExprTableGo`
  decodes the bottom-up `CFK1` expression table directly into `Array (HExpr .anon)`
  in O(DAG size) with zero upfront `Expr .anon` allocation; raw `Expr`s are unlifted
  on demand via DAG-memoized `hToExprMemo` only when actually needed (skipping
  theorem/opaque proof terms on the parallel `mode = 1` fast path).
- Zero `String` literals, zero `Std.HashMap`, zero `USize`, zero `partial`/`unsafe`/`extern`.
-/

namespace Ix.Kernel

/-- A single Phase-B checkable task: either a pre-lifted `(type, value)` declaration
(`.valTask`) or a parallel uniform inductive block (`.indTask`) carrying an O(1)
persistent `FinalTrie` snapshot captured before installing `plannedAdded`. -/
inductive HDeclTask (md : Mode) where
  | valTask
      (isThm           : Bool)
      (checkValEq      : Bool)
      (preAnnotated    : Bool)
      (valPreAnnotated : Bool)
      (checkTyResolve  : Bool)
      (checkValResolve : Bool)
      (limit           : Nat)
      (hasNat          : Bool)
      (hasStr          : Bool)
      (hasPUnit        : Bool)
      (natOpCount      : Nat)
      (lps             : List LevelParam)
      (tyH             : HExpr md)
      (valH            : HExpr md)
      (expectedTyH     : HExpr md)
      (expectedValH    : HExpr md)
  | indTask
      (limit        : Nat)
      (hasNat       : Bool)
      (hasStr       : Bool)
      (hasPUnit     : Bool)
      (natOpCount   : Nat)
      (nP           : Nat)
      (indTrie      : FinalTrie md)
      (block        : List (ConstantInfo md))
      (plannedAdded : List (ConstantInfo md))

instance {md : Mode} : Inhabited (HDeclTask md) :=
  ⟨.valTask false false false false false false 0 false false false 0 [] HExpr.dummy HExpr.dummy HExpr.dummy HExpr.dummy⟩

@[inline] def HDeclTask.limit {md : Mode} : HDeclTask md → Nat
  | .valTask _ _ _ _ _ _ lim _ _ _ _ _ _ _ _ _ => lim
  | .indTask lim _ _ _ _ _ _ _ _ => lim

@[inline] def HDeclTask.hasNat {md : Mode} : HDeclTask md → Bool
  | .valTask _ _ _ _ _ _ _ hN _ _ _ _ _ _ _ _ => hN
  | .indTask _ hN _ _ _ _ _ _ _ => hN

@[inline] def HDeclTask.hasStr {md : Mode} : HDeclTask md → Bool
  | .valTask _ _ _ _ _ _ _ _ hS _ _ _ _ _ _ _ => hS
  | .indTask _ _ hS _ _ _ _ _ _ => hS

@[inline] def HDeclTask.hasPUnit {md : Mode} : HDeclTask md → Bool
  | .valTask _ _ _ _ _ _ _ _ _ hP _ _ _ _ _ _ => hP
  | .indTask _ _ _ hP _ _ _ _ _ => hP

@[inline] def HDeclTask.natOpCount {md : Mode} : HDeclTask md → Nat
  | .valTask _ _ _ _ _ _ _ _ _ _ nO _ _ _ _ _ => nO
  | .indTask _ _ _ _ nO _ _ _ _ => nO

/-- Immutable Phase-A environment sealed with `mprotect(PROT_READ)` before Phase B.
Phase B (`nativeCheckBatch`) reads only `ctx`, `natOpCount`, `tasks`, and `failed`;
`indCache`/`lc`/`uc` are kept warm across Phase-A chunks to accelerate synchronous
inductive checking without per-chunk cache allocations. -/
structure PhaseAEnv where
  ctx        : FinalHEnv .anon
  limit      : Nat
  natOpCount : Nat
  indTrie    : FinalTrie .anon
  ev         : Evidences .anon
  tasks      : Array (HDeclTask .anon)
  indCache   : CheckCache .anon
  lc         : LiftCache .anon
  uc         : UnliftCache .anon
  failed     : Bool

/-- Per-worker Phase-B cache tagged with the prefix limit at which it is sound. -/
structure WorkerCache (md : Mode) where
  cache : CheckCache md
  limit : Nat

def cfk1Magic : UInt32 := 0x314B4643
def cfCheckErrBit : Nat := 2147483648
def cfPhaseAFuel : Nat := 100000000
def cfkMaxBigNatLimbs : Nat := 33554432

/-! ## Pure `Array UInt32` cursor helpers (zero `USize`, total, bounds- & DoS-checked) -/

structure CfkRes (α : Type) where
  ok  : Bool
  val : α
  pos : Nat

structure CfkUcRes (α : Type) where
  ok  : Bool
  val : α
  uc  : UnliftCache .anon
  pos : Nat

@[inline] def cfkReadU32 (ws : Array UInt32) (nWords : Nat) (pos : Nat) : CfkRes UInt32 :=
  if Nat.blt pos nWords then
    ⟨true, ws.getD pos (0 : UInt32), pos + 1⟩
  else
    ⟨false, (0 : UInt32), pos⟩

@[inline] def cfkReadNat (ws : Array UInt32) (nWords : Nat) (pos : Nat) : CfkRes Nat :=
  let r := cfkReadU32 ws nWords pos
  ⟨r.ok, r.val.toNat, r.pos⟩

def cfkReadNatLimbsGo (ws : Array UInt32) (nWords : Nat) :
    Nat → Nat → Nat → Nat → CfkRes Nat
  | 0, pos, _, acc => ⟨true, acc, pos⟩
  | rem + 1, pos, shift, acc =>
    let r := cfkReadU32 ws nWords pos
    if !r.ok then ⟨false, 0, r.pos⟩
    else
      let acc' := acc + (r.val.toNat <<< shift)
      cfkReadNatLimbsGo ws nWords rem r.pos (shift + 32) acc'

/-- Decode a little-endian `UInt32`-limb `Nat`, capped at `cfkMaxBigNatLimbs` (`128 MiB`)
and `nWords - pos` to prevent adversarial OOM. -/
def cfkReadBigNat (ws : Array UInt32) (nWords : Nat) (pos : Nat) : CfkRes Nat :=
  let rN := cfkReadNat ws nWords pos
  if !rN.ok then ⟨false, 0, rN.pos⟩
  else if Nat.beq rN.val 0 then ⟨true, 0, rN.pos⟩
  else if Nat.beq rN.val 1 then cfkReadNat ws nWords rN.pos
  else if !Nat.ble rN.val cfkMaxBigNatLimbs || !Nat.ble rN.val (nWords - rN.pos) then
    ⟨false, 0, rN.pos⟩
  else cfkReadNatLimbsGo ws nWords rN.val rN.pos 0 0

def cfkReadNatListRevGo (ws : Array UInt32) (nWords : Nat) :
    Nat → Nat → List Nat → CfkRes (List Nat)
  | 0, pos, acc => ⟨true, acc.reverse, pos⟩
  | rem + 1, pos, acc =>
    let r := cfkReadNat ws nWords pos
    if !r.ok then ⟨false, [], r.pos⟩
    else cfkReadNatListRevGo ws nWords rem r.pos (r.val :: acc)

@[inline] def cfkReadNatList (ws : Array UInt32) (nWords : Nat) (pos : Nat) : CfkRes (List Nat) :=
  let rN := cfkReadNat ws nWords pos
  if !rN.ok then ⟨false, [], rN.pos⟩
  else match rN.val with
    | 0 => ⟨true, [], rN.pos⟩
    | 1 =>
      let r0 := cfkReadNat ws nWords rN.pos
      if !r0.ok then ⟨false, [], r0.pos⟩
      else ⟨true, [r0.val], r0.pos⟩
    | 2 =>
      let r0 := cfkReadNat ws nWords rN.pos
      let r1 := cfkReadNat ws nWords r0.pos
      if !r0.ok || !r1.ok then ⟨false, [], r1.pos⟩
      else ⟨true, [r0.val, r1.val], r1.pos⟩
    | n =>
      if !Nat.ble n (nWords - rN.pos) then ⟨false, [], rN.pos⟩
      else cfkReadNatListRevGo ws nWords n rN.pos []

def cfkPushU32Bytes (arr : Array UInt8) (w : UInt32) : Array UInt8 :=
  let b0 := (w &&& (255 : UInt32)).toUInt8
  let b1 := ((w >>> (8 : UInt32)) &&& (255 : UInt32)).toUInt8
  let b2 := ((w >>> (16 : UInt32)) &&& (255 : UInt32)).toUInt8
  let b3 := ((w >>> (24 : UInt32)) &&& (255 : UInt32)).toUInt8
  (((arr.push b0).push b1).push b2).push b3

def cfkReadAddress (ws : Array UInt32) (nWords : Nat) (pos : Nat) : CfkRes Address :=
  if Nat.ble (pos + 16) nWords then
    let a0 := Array.emptyWithCapacity 64
    let a1 := cfkPushU32Bytes a0 (ws.getD pos 0)
    let a2 := cfkPushU32Bytes a1 (ws.getD (pos + 1) 0)
    let a3 := cfkPushU32Bytes a2 (ws.getD (pos + 2) 0)
    let a4 := cfkPushU32Bytes a3 (ws.getD (pos + 3) 0)
    let a5 := cfkPushU32Bytes a4 (ws.getD (pos + 4) 0)
    let a6 := cfkPushU32Bytes a5 (ws.getD (pos + 5) 0)
    let a7 := cfkPushU32Bytes a6 (ws.getD (pos + 6) 0)
    let a8 := cfkPushU32Bytes a7 (ws.getD (pos + 7) 0)
    let a9 := cfkPushU32Bytes a8 (ws.getD (pos + 8) 0)
    let a10 := cfkPushU32Bytes a9 (ws.getD (pos + 9) 0)
    let a11 := cfkPushU32Bytes a10 (ws.getD (pos + 10) 0)
    let a12 := cfkPushU32Bytes a11 (ws.getD (pos + 11) 0)
    let a13 := cfkPushU32Bytes a12 (ws.getD (pos + 12) 0)
    let a14 := cfkPushU32Bytes a13 (ws.getD (pos + 13) 0)
    let a15 := cfkPushU32Bytes a14 (ws.getD (pos + 14) 0)
    let a16 := cfkPushU32Bytes a15 (ws.getD (pos + 15) 0)
    ⟨true, ⟨ByteArray.mk a16⟩, pos + 16⟩
  else
    ⟨false, ⟨ByteArray.empty⟩, pos⟩

def cfkRoleArray : Array Role := Role.all.toArray

def cfkReadDerived (ws : Array UInt32) (nWords : Nat) (pos : Nat) : CfkRes Derived :=
  let rT := cfkReadNat ws nWords pos
  if !rT.ok then ⟨false, .model, rT.pos⟩
  else match rT.val with
    | 0 => ⟨true, .model, rT.pos⟩
    | 1 => ⟨true, .impl, rT.pos⟩
    | 2 => ⟨true, .tag, rT.pos⟩
    | 3 => ⟨true, .auxFamily, rT.pos⟩
    | 4 => let r := cfkReadNat ws nWords rT.pos; ⟨r.ok, .member r.val, r.pos⟩
    | 5 => let r := cfkReadNat ws nWords rT.pos; ⟨r.ok, .ctor r.val, r.pos⟩
    | 6 => ⟨true, .recursor, rT.pos⟩
    | 7 => let r := cfkReadNat ws nWords rT.pos; ⟨r.ok, .iota r.val, r.pos⟩
    | 8 => ⟨true, .eta, rT.pos⟩
    | 9 => ⟨true, .unitlike, rT.pos⟩
    | 10 => let r := cfkReadNat ws nWords rT.pos; ⟨r.ok, .projModel r.val, r.pos⟩
    | 11 => ⟨true, .projIota, rT.pos⟩
    | 12 => let r := cfkReadNat ws nWords rT.pos; ⟨r.ok, .projFn r.val, r.pos⟩
    | 13 => ⟨true, .projTable, rT.pos⟩
    | 14 => let r := cfkReadNat ws nWords rT.pos; ⟨r.ok, .pack r.val, r.pos⟩
    | 15 => let r := cfkReadNat ws nWords rT.pos; ⟨r.ok, .unpack r.val, r.pos⟩
    | 16 => let r := cfkReadNat ws nWords rT.pos; ⟨r.ok, .unpackPack r.val, r.pos⟩
    | 17 => let r := cfkReadNat ws nWords rT.pos; ⟨r.ok, .packUnpack r.val, r.pos⟩
    | 18 => let r := cfkReadNat ws nWords rT.pos; ⟨r.ok, .congrPack r.val, r.pos⟩
    | 19 => ⟨true, .unpackAll, rT.pos⟩
    | 20 => ⟨true, .packUnpackAll, rT.pos⟩
    | 21 => ⟨true, .implRec, rT.pos⟩
    | _ => ⟨false, .model, rT.pos⟩

def cfkReadKeyGo (ws : Array UInt32) (nWords : Nat) :
    Nat → Nat → CfkRes (Key .anon)
  | 0, pos => ⟨false, .role .nat, pos⟩
  | fuel + 1, pos =>
    let rT := cfkReadNat ws nWords pos
    if !rT.ok then ⟨false, .role .nat, rT.pos⟩
    else match rT.val with
      | 0 =>
        let rA := cfkReadAddress ws nWords rT.pos
        ⟨rA.ok, .id rA.val, rA.pos⟩
      | 1 =>
        let rIdx := cfkReadNat ws nWords rT.pos
        if !rIdx.ok then ⟨false, .role .nat, rIdx.pos⟩
        else if Nat.blt rIdx.val cfkRoleArray.size then
          ⟨true, .role (cfkRoleArray.getD rIdx.val .nat), rIdx.pos⟩
        else
          ⟨false, .role .nat, rIdx.pos⟩
      | 2 =>
        let rB := cfkReadKeyGo ws nWords fuel rT.pos
        if !rB.ok then ⟨false, .role .nat, rB.pos⟩
        else
          let rD := cfkReadDerived ws nWords rB.pos
          ⟨rD.ok, .aux rB.val rD.val, rD.pos⟩
      | _ => ⟨false, .role .nat, rT.pos⟩

@[inline] def cfkReadKey (ws : Array UInt32) (nWords : Nat) (pos : Nat) :
    CfkRes (Key .anon) :=
  cfkReadKeyGo ws nWords 32 pos

def cfkReadKeyListRevGo (ws : Array UInt32) (nWords : Nat) :
    Nat → Nat → List (Key .anon) → CfkRes (List (Key .anon))
  | 0, pos, acc => ⟨true, acc.reverse, pos⟩
  | rem + 1, pos, acc =>
    let r := cfkReadKey ws nWords pos
    if !r.ok then ⟨false, [], r.pos⟩
    else cfkReadKeyListRevGo ws nWords rem r.pos (r.val :: acc)

def cfkReadKeyList (ws : Array UInt32) (nWords : Nat) (pos : Nat) :
    CfkRes (List (Key .anon)) :=
  let rN := cfkReadNat ws nWords pos
  if !rN.ok || !Nat.ble rN.val (nWords - rN.pos) then ⟨false, [], rN.pos⟩
  else cfkReadKeyListRevGo ws nWords rN.val rN.pos []

def cfkReadPropWhen (ws : Array UInt32) (nWords : Nat) (pos : Nat) : CfkRes PropWhen :=
  let rT := cfkReadNat ws nWords pos
  if !rT.ok then ⟨false, .never, rT.pos⟩
  else match rT.val with
    | 0 => ⟨true, .never, rT.pos⟩
    | 1 =>
      let rPs := cfkReadNatList ws nWords rT.pos
      ⟨rPs.ok, PropWhen.ifAllZero rPs.val, rPs.pos⟩
    | _ => ⟨false, .never, rT.pos⟩

def cfkBinderMetaNever : BinderMeta := { pw := .never }
def cfkLetMetaDep : LetMeta := { nonDep := false }
def cfkLetMetaNonDep : LetMeta := { nonDep := true }

@[inline] def cfkReadBinderMeta (ws : Array UInt32) (nWords : Nat) (pos : Nat) : CfkRes BinderMeta :=
  let rT := cfkReadNat ws nWords pos
  if !rT.ok then ⟨false, cfkBinderMetaNever, rT.pos⟩
  else if Nat.beq rT.val 0 then ⟨true, cfkBinderMetaNever, rT.pos⟩
  else if Nat.beq rT.val 1 then
    let rPs := cfkReadNatList ws nWords rT.pos
    ⟨rPs.ok, { pw := PropWhen.ifAllZero rPs.val }, rPs.pos⟩
  else ⟨false, cfkBinderMetaNever, rT.pos⟩

@[inline] def cfkReadLetMeta (ws : Array UInt32) (nWords : Nat) (pos : Nat) : CfkRes LetMeta :=
  let rNd := cfkReadNat ws nWords pos
  ⟨rNd.ok, if Nat.beq rNd.val 0 then cfkLetMetaDep else cfkLetMetaNonDep, rNd.pos⟩

def cfkReadLevelTableGo (ws : Array UInt32) (nWords : Nat) :
    Nat → Nat → Array Level → CfkRes (Array Level)
  | 0, pos, acc => ⟨true, acc, pos⟩
  | rem + 1, pos, acc =>
    let rT := cfkReadNat ws nWords pos
    if !rT.ok then ⟨false, acc, rT.pos⟩
    else match rT.val with
      | 0 => cfkReadLevelTableGo ws nWords rem rT.pos (acc.push .zero)
      | 1 =>
        let rA := cfkReadNat ws nWords rT.pos
        if !rA.ok || !Nat.blt rA.val acc.size then ⟨false, acc, rA.pos⟩
        else cfkReadLevelTableGo ws nWords rem rA.pos (acc.push (.succ (acc.getD rA.val .zero)))
      | 2 =>
        let rA := cfkReadNat ws nWords rT.pos
        let rB := cfkReadNat ws nWords rA.pos
        if !rA.ok || !rB.ok || !Nat.blt rA.val acc.size || !Nat.blt rB.val acc.size then
          ⟨false, acc, rB.pos⟩
        else
          let u := Level.max (acc.getD rA.val .zero) (acc.getD rB.val .zero)
          cfkReadLevelTableGo ws nWords rem rB.pos (acc.push u)
      | 3 =>
        let rA := cfkReadNat ws nWords rT.pos
        let rB := cfkReadNat ws nWords rA.pos
        if !rA.ok || !rB.ok || !Nat.blt rA.val acc.size || !Nat.blt rB.val acc.size then
          ⟨false, acc, rB.pos⟩
        else
          let u := Level.imax (acc.getD rA.val .zero) (acc.getD rB.val .zero)
          cfkReadLevelTableGo ws nWords rem rB.pos (acc.push u)
      | 4 =>
        let rP := cfkReadNat ws nWords rT.pos
        if !rP.ok then ⟨false, acc, rP.pos⟩
        else cfkReadLevelTableGo ws nWords rem rP.pos (acc.push (.param rP.val))
      | _ => ⟨false, acc, rT.pos⟩

def cfkReadLevelIdListGo (ws : Array UInt32) (nWords : Nat) (lvls : Array Level) :
    Nat → Nat → List Level → CfkRes (List Level)
  | 0, pos, acc => ⟨true, acc.reverse, pos⟩
  | rem + 1, pos, acc =>
    let rId := cfkReadNat ws nWords pos
    if !rId.ok || !Nat.blt rId.val lvls.size then ⟨false, [], rId.pos⟩
    else cfkReadLevelIdListGo ws nWords lvls rem rId.pos (lvls.getD rId.val .zero :: acc)

@[inline] def cfkReadLevelIdList (ws : Array UInt32) (nWords : Nat) (lvls : Array Level)
    (pos : Nat) : CfkRes (List Level) :=
  let rN := cfkReadNat ws nWords pos
  if !rN.ok then ⟨false, [], rN.pos⟩
  else match rN.val with
    | 0 => ⟨true, [], rN.pos⟩
    | 1 =>
      let r0 := cfkReadNat ws nWords rN.pos
      if !r0.ok || !Nat.blt r0.val lvls.size then ⟨false, [], r0.pos⟩
      else ⟨true, [lvls.getD r0.val .zero], r0.pos⟩
    | 2 =>
      let r0 := cfkReadNat ws nWords rN.pos
      let r1 := cfkReadNat ws nWords r0.pos
      if !r0.ok || !r1.ok || !Nat.blt r0.val lvls.size || !Nat.blt r1.val lvls.size then
        ⟨false, [], r1.pos⟩
      else ⟨true, [lvls.getD r0.val .zero, lvls.getD r1.val .zero], r1.pos⟩
    | n =>
      if !Nat.ble n (nWords - rN.pos) then ⟨false, [], rN.pos⟩
      else cfkReadLevelIdListGo ws nWords lvls n rN.pos []

def cfkReadRawExprIdListGo (ws : Array UInt32) (nWords : Nat) (hExprs : Array (HExpr .anon)) :
    Nat → Nat → List (Expr .anon) → UnliftCache .anon → CfkUcRes (List (Expr .anon))
  | 0, pos, acc, uc => ⟨true, acc.reverse, uc, pos⟩
  | rem + 1, pos, acc, uc =>
    let rId := cfkReadNat ws nWords pos
    if !rId.ok || !Nat.blt rId.val hExprs.size then ⟨false, [], uc, rId.pos⟩
    else
      let (e, uc1) := hToExprMemo (hExprs.getD rId.val HExpr.dummy) uc
      cfkReadRawExprIdListGo ws nWords hExprs rem rId.pos (e :: acc) uc1

def cfkReadRawExprIdList (ws : Array UInt32) (nWords : Nat) (hExprs : Array (HExpr .anon))
    (uc : UnliftCache .anon) (pos : Nat) : CfkUcRes (List (Expr .anon)) :=
  let rN := cfkReadNat ws nWords pos
  if !rN.ok || !Nat.ble rN.val (nWords - rN.pos) then ⟨false, [], uc, rN.pos⟩
  else cfkReadRawExprIdListGo ws nWords hExprs rN.val rN.pos [] uc

/-- Strict Unicode scalar value guard (`< 0xD800` or `0xE000 ≤ c ≤ 0x10FFFF`). -/
@[inline] def cfkIsValidUnicodeScalar (c : Nat) : Bool :=
  Nat.blt c 55296 || (Nat.ble 57344 c && Nat.ble c 1114111)

/-- Decode a `String` character list while failing closed on invalid Unicode scalar values. -/
def cfkReadCharListGo (ws : Array UInt32) (nWords : Nat) :
    Nat → Nat → List Char → CfkRes (List Char)
  | 0, pos, acc => ⟨true, acc.reverse, pos⟩
  | rem + 1, pos, acc =>
    let rC := cfkReadNat ws nWords pos
    if !rC.ok || !cfkIsValidUnicodeScalar rC.val then ⟨false, [], rC.pos⟩
    else cfkReadCharListGo ws nWords rem rC.pos (Char.ofNat rC.val :: acc)

/-- DAG-preserving decode of the bottom-up `CFK1` expression table directly into
`Array (HExpr .anon)` ONLY (zero upfront `Expr .anon` allocation, zero `PhaseAEnv`
dependency so chunks can be decoded in parallel). Raw `Expr`s are unlifted lazily
via `hToExprMemo` only when needed (skipping theorem/opaque proof terms). -/
def cfkReadHExprTableGo (ws : Array UInt32) (nWords : Nat)
    (lvls : Array Level) :
    Nat → Nat → Array (HExpr .anon) → CfkRes (Array (HExpr .anon))
  | 0, pos, hAcc => ⟨true, hAcc, pos⟩
  | rem + 1, pos, hAcc =>
    let rT := cfkReadNat ws nWords pos
    if !rT.ok then ⟨false, hAcc, rT.pos⟩
    else match rT.val with
      | 0 =>
        let rI := cfkReadNat ws nWords rT.pos
        if !rI.ok then ⟨false, hAcc, rI.pos⟩
        else cfkReadHExprTableGo ws nWords lvls rem rI.pos
          (hAcc.push (HExpr.mkBVar rI.val))
      | 1 =>
        let rI := cfkReadNat ws nWords rT.pos
        let rTy := cfkReadNat ws nWords rI.pos
        if !rI.ok || !rTy.ok || !Nat.blt rTy.val hAcc.size then ⟨false, hAcc, rTy.pos⟩
        else
          let he := HExpr.mkFVar rI.val (hAcc.getD rTy.val HExpr.dummy)
          cfkReadHExprTableGo ws nWords lvls rem rTy.pos (hAcc.push he)
      | 2 =>
        let rU := cfkReadNat ws nWords rT.pos
        if !rU.ok || !Nat.blt rU.val lvls.size then ⟨false, hAcc, rU.pos⟩
        else
          let u := lvls.getD rU.val .zero
          cfkReadHExprTableGo ws nWords lvls rem rU.pos
            (hAcc.push (HExpr.mkSort u))
      | 3 =>
        let rK := cfkReadKey ws nWords rT.pos
        if !rK.ok then ⟨false, hAcc, rK.pos⟩
        else
          let rUs := cfkReadLevelIdList ws nWords lvls rK.pos
          if !rUs.ok then ⟨false, hAcc, rUs.pos⟩
          else
            cfkReadHExprTableGo ws nWords lvls rem rUs.pos
              (hAcc.push (HExpr.mkConst rK.val rUs.val))
      | 4 =>
        let rF := cfkReadNat ws nWords rT.pos
        let rA := cfkReadNat ws nWords rF.pos
        if !rF.ok || !rA.ok || !Nat.blt rF.val hAcc.size || !Nat.blt rA.val hAcc.size then
          ⟨false, hAcc, rA.pos⟩
        else
          let he := HExpr.mkApp (hAcc.getD rF.val HExpr.dummy) (hAcc.getD rA.val HExpr.dummy)
          cfkReadHExprTableGo ws nWords lvls rem rA.pos (hAcc.push he)
      | 5 =>
        let rTy := cfkReadNat ws nWords rT.pos
        let rB := cfkReadNat ws nWords rTy.pos
        if !rTy.ok || !rB.ok || !Nat.blt rTy.val hAcc.size || !Nat.blt rB.val hAcc.size then
          ⟨false, hAcc, rB.pos⟩
        else
          let rBm := cfkReadBinderMeta ws nWords rB.pos
          if !rBm.ok then ⟨false, hAcc, rBm.pos⟩
          else
            let he := HExpr.mkLam (hAcc.getD rTy.val HExpr.dummy) (hAcc.getD rB.val HExpr.dummy) rBm.val
            cfkReadHExprTableGo ws nWords lvls rem rBm.pos (hAcc.push he)
      | 6 =>
        let rTy := cfkReadNat ws nWords rT.pos
        let rB := cfkReadNat ws nWords rTy.pos
        if !rTy.ok || !rB.ok || !Nat.blt rTy.val hAcc.size || !Nat.blt rB.val hAcc.size then
          ⟨false, hAcc, rB.pos⟩
        else
          let rBm := cfkReadBinderMeta ws nWords rB.pos
          if !rBm.ok then ⟨false, hAcc, rBm.pos⟩
          else
            let he := HExpr.mkForallE (hAcc.getD rTy.val HExpr.dummy) (hAcc.getD rB.val HExpr.dummy) rBm.val
            cfkReadHExprTableGo ws nWords lvls rem rBm.pos (hAcc.push he)
      | 7 =>
        let rTy := cfkReadNat ws nWords rT.pos
        let rV := cfkReadNat ws nWords rTy.pos
        let rB := cfkReadNat ws nWords rV.pos
        if !rTy.ok || !rV.ok || !rB.ok ||
            !Nat.blt rTy.val hAcc.size || !Nat.blt rV.val hAcc.size || !Nat.blt rB.val hAcc.size then
          ⟨false, hAcc, rB.pos⟩
        else
          let rLm := cfkReadLetMeta ws nWords rB.pos
          if !rLm.ok then ⟨false, hAcc, rLm.pos⟩
          else
            let he := HExpr.mkLetE (hAcc.getD rTy.val HExpr.dummy)
              (hAcc.getD rV.val HExpr.dummy) (hAcc.getD rB.val HExpr.dummy) rLm.val
            cfkReadHExprTableGo ws nWords lvls rem rLm.pos (hAcc.push he)
      | 8 =>
        let rN := cfkReadBigNat ws nWords rT.pos
        if !rN.ok then ⟨false, hAcc, rN.pos⟩
        else
          let lit := Literal.natVal rN.val
          cfkReadHExprTableGo ws nWords lvls rem rN.pos
            (hAcc.push (HExpr.mkLit lit))
      | 9 =>
        let rLen := cfkReadNat ws nWords rT.pos
        if !rLen.ok || !Nat.ble rLen.val (nWords - rLen.pos) then
          ⟨false, hAcc, rLen.pos⟩
        else
          let rCs := cfkReadCharListGo ws nWords rLen.val rLen.pos []
          if !rCs.ok then ⟨false, hAcc, rCs.pos⟩
          else
            let lit := Literal.strVal (String.ofList rCs.val)
            cfkReadHExprTableGo ws nWords lvls rem rCs.pos
              (hAcc.push (HExpr.mkLit lit))
      | 10 =>
        let rS := cfkReadKey ws nWords rT.pos
        if !rS.ok then ⟨false, hAcc, rS.pos⟩
        else
          let rIdx := cfkReadNat ws nWords rS.pos
          let rSub := cfkReadNat ws nWords rIdx.pos
          if !rIdx.ok || !rSub.ok || !Nat.blt rSub.val hAcc.size then
            ⟨false, hAcc, rSub.pos⟩
          else
            let he := HExpr.mkProj rS.val rIdx.val (hAcc.getD rSub.val HExpr.dummy)
            cfkReadHExprTableGo ws nWords lvls rem rSub.pos (hAcc.push he)
      | _ => ⟨false, hAcc, rT.pos⟩

/-! ## Full `Declaration .anon` and `Evidences .anon` decoders -/

def cfkReadHint (ws : Array UInt32) (nWords : Nat) (pos : Nat) : CfkRes ReducibilityHint :=
  let rT := cfkReadNat ws nWords pos
  if !rT.ok then ⟨false, .opaque, rT.pos⟩
  else match rT.val with
    | 0 => ⟨true, .opaque, rT.pos⟩
    | 1 => ⟨true, .abbrev, rT.pos⟩
    | 2 => let rH := cfkReadNat ws nWords rT.pos; ⟨rH.ok, .regular rH.val, rH.pos⟩
    | _ => ⟨false, .opaque, rT.pos⟩

def cfkReadBasisKind (ws : Array UInt32) (nWords : Nat) (pos : Nat) : CfkRes BasisKind :=
  let rT := cfkReadNat ws nWords pos
  if !rT.ok then ⟨false, .eqK, rT.pos⟩
  else match rT.val with
    | 0 => ⟨true, .eqK, rT.pos⟩
    | 1 => ⟨true, .natK, rT.pos⟩
    | 2 => ⟨true, .punitK, rT.pos⟩
    | 3 => ⟨true, .emptyK, rT.pos⟩
    | 4 => ⟨true, .falseK, rT.pos⟩
    | 5 => ⟨true, .quotK, rT.pos⟩
    | _ => ⟨false, .eqK, rT.pos⟩

def cfkReadQuotKind (ws : Array UInt32) (nWords : Nat) (pos : Nat) : CfkRes QuotKind :=
  let rT := cfkReadNat ws nWords pos
  if !rT.ok then ⟨false, .type, rT.pos⟩
  else match rT.val with
    | 0 => ⟨true, .type, rT.pos⟩
    | 1 => ⟨true, .ctor, rT.pos⟩
    | 2 => ⟨true, .lift, rT.pos⟩
    | 3 => ⟨true, .ind, rT.pos⟩
    | 4 => ⟨true, .sound, rT.pos⟩
    | _ => ⟨false, .type, rT.pos⟩

structure CfkConstValIds where
  name : Key .anon
  lps  : List LevelParam
  tyId : Nat

def cfkReadConstValIds (ws : Array UInt32) (nWords : Nat) (numExprs : Nat) (pos : Nat) :
    CfkRes CfkConstValIds :=
  let dummy : CfkConstValIds := ⟨.role .nat, [], 0⟩
  let rK := cfkReadKey ws nWords pos
  if !rK.ok then ⟨false, dummy, rK.pos⟩
  else
    let rLps := cfkReadNatList ws nWords rK.pos
    if !rLps.ok then ⟨false, dummy, rLps.pos⟩
    else
      let rTy := cfkReadNat ws nWords rLps.pos
      if !rTy.ok || !Nat.blt rTy.val numExprs then ⟨false, dummy, rTy.pos⟩
      else ⟨true, ⟨rK.val, rLps.val, rTy.val⟩, rTy.pos⟩

def cfkReadRawConstVal (ws : Array UInt32) (nWords : Nat) (hExprs : Array (HExpr .anon))
    (uc : UnliftCache .anon) (pos : Nat) : CfkUcRes (ConstantVal .anon) :=
  let r := cfkReadConstValIds ws nWords hExprs.size pos
  if !r.ok then ⟨false, ⟨.role .nat, [], .sort .zero⟩, uc, r.pos⟩
  else
    let (tyRaw, uc1) := hToExprMemo (hExprs.getD r.val.tyId HExpr.dummy) uc
    ⟨true, ⟨r.val.name, r.val.lps, tyRaw⟩, uc1, r.pos⟩

def cfkReadIndCaps (ws : Array UInt32) (nWords : Nat) (pos : Nat) :
    CfkRes (IndCaps .anon) :=
  let rFl := cfkReadNat ws nWords pos
  if !rFl.ok then ⟨false, {}, rFl.pos⟩
  else
    let etaB := !Nat.beq (rFl.val &&& 1) 0
    let hasEC := !Nat.beq (rFl.val &&& 2) 0
    let unitB := !Nat.beq (rFl.val &&& 4) 0
    let rkB := !Nat.beq (rFl.val &&& 8) 0
    let rEC : CfkRes (Option (Key .anon)) :=
      if hasEC then
        let rK := cfkReadKey ws nWords rFl.pos
        ⟨rK.ok, some rK.val, rK.pos⟩
      else ⟨true, none, rFl.pos⟩
    if !rEC.ok then ⟨false, {}, rEC.pos⟩
    else
      let rEP := cfkReadNat ws nWords rEC.pos
      let rEF := cfkReadNat ws nWords rEP.pos
      let rUP := cfkReadNat ws nWords rEF.pos
      if !rEP.ok || !rEF.ok || !rUP.ok then ⟨false, {}, rUP.pos⟩
      else
        let rSZ := cfkReadPropWhen ws nWords rUP.pos
        if !rSZ.ok then ⟨false, {}, rSZ.pos⟩
        else
          let rAll := cfkReadKeyList ws nWords rSZ.pos
          if !rAll.ok then ⟨false, {}, rAll.pos⟩
          else
            let rNP := cfkReadNat ws nWords rAll.pos
            if !rNP.ok then ⟨false, {}, rNP.pos⟩
            else
              let rCtors := cfkReadKeyList ws nWords rNP.pos
              ⟨rCtors.ok,
               ⟨etaB, rEC.val, rEP.val, rEF.val, unitB, rUP.val, rkB, rSZ.val,
                rAll.val, rNP.val, rCtors.val⟩,
               rCtors.pos⟩

def cfkReadRawRecRulesGo (ws : Array UInt32) (nWords : Nat)
    (lvls : Array Level) (hExprs : Array (HExpr .anon)) :
    Nat → Nat → List (RecRule .anon) → UnliftCache .anon → CfkUcRes (List (RecRule .anon))
  | 0, pos, acc, uc => ⟨true, acc.reverse, uc, pos⟩
  | rem + 1, pos, acc, uc =>
    let rCtor := cfkReadKey ws nWords pos
    if !rCtor.ok then ⟨false, [], uc, rCtor.pos⟩
    else
      let rNF := cfkReadNat ws nWords rCtor.pos
      let rCP := cfkReadNat ws nWords rNF.pos
      let rFlags := cfkReadNat ws nWords rCP.pos
      let rRhs := cfkReadNat ws nWords rFlags.pos
      let rFT := cfkReadNat ws nWords rRhs.pos
      if !rNF.ok || !rCP.ok || !rFlags.ok || !rRhs.ok || !rFT.ok || !Nat.blt rRhs.val hExprs.size then
        ⟨false, [], uc, rFT.pos⟩
      else
        let fl := UInt32.ofNat rFlags.val
        let isK := (fl &&& (1 : UInt32)) != (0 : UInt32)
        let isEta := (fl &&& (2 : UInt32)) != (0 : UInt32)
        let isPB := (fl &&& (4 : UInt32)) != (0 : UInt32)
        let (rhsE, uc1) := hToExprMemo (hExprs.getD rRhs.val HExpr.dummy) uc
        match rFT.val with
        | 0 => cfkReadRawRecRulesGo ws nWords lvls hExprs rem rFT.pos
            ({ ctor := rCtor.val, nfields := rNF.val, ctorParams := rCP.val,
               fire := .inert, rhs := rhsE, k := isK, eta := isEta, paramsBlind := isPB } :: acc) uc1
        | 1 => cfkReadRawRecRulesGo ws nWords lvls hExprs rem rFT.pos
            ({ ctor := rCtor.val, nfields := rNF.val, ctorParams := rCP.val,
               fire := .plain, rhs := rhsE, k := isK, eta := isEta, paramsBlind := isPB } :: acc) uc1
        | 2 =>
          let rLs := cfkReadLevelIdList ws nWords lvls rFT.pos
          if !rLs.ok then ⟨false, [], uc1, rLs.pos⟩
          else
            let rPs := cfkReadRawExprIdList ws nWords hExprs uc1 rLs.pos
            if !rPs.ok then ⟨false, [], rPs.uc, rPs.pos⟩
            else cfkReadRawRecRulesGo ws nWords lvls hExprs rem rPs.pos
              ({ ctor := rCtor.val, nfields := rNF.val, ctorParams := rCP.val,
                 fire := .nested rLs.val rPs.val, rhs := rhsE,
                 k := isK, eta := isEta, paramsBlind := isPB } :: acc) rPs.uc
        | _ => ⟨false, [], uc1, rFT.pos⟩

/-- Decode one inductive-block member (`indInfo`, `ctorInfo`, or `recInfo`) directly
into DAG-shared `ConstantInfo .anon` (never trusts pre-built `projInfo` or axioms). -/
def cfkReadIndBlockMember (ws : Array UInt32) (nWords : Nat)
    (lvls : Array Level) (hExprs : Array (HExpr .anon)) (uc : UnliftCache .anon) (pos : Nat) :
    CfkUcRes (ConstantInfo .anon) :=
  let dummyCI : ConstantInfo .anon := .axiomInfo ⟨.role .nat, [], .sort .zero⟩
  let rT := cfkReadNat ws nWords pos
  if !rT.ok then ⟨false, dummyCI, uc, rT.pos⟩
  else match rT.val with
    | 3 =>
      let rCv := cfkReadRawConstVal ws nWords hExprs uc rT.pos
      if !rCv.ok then ⟨false, dummyCI, rCv.uc, rCv.pos⟩
      else
        let rCaps := cfkReadIndCaps ws nWords rCv.pos
        ⟨rCaps.ok, .indInfo rCv.val rCaps.val, rCv.uc, rCaps.pos⟩
    | 4 =>
      let rCv := cfkReadRawConstVal ws nWords hExprs uc rT.pos
      if !rCv.ok then ⟨false, dummyCI, rCv.uc, rCv.pos⟩
      else
        let rNP := cfkReadNat ws nWords rCv.pos
        let rNF := cfkReadNat ws nWords rNP.pos
        ⟨rNP.ok && rNF.ok, .ctorInfo rCv.val rNP.val rNF.val, rCv.uc, rNF.pos⟩
    | 5 =>
      let rCv := cfkReadRawConstVal ws nWords hExprs uc rT.pos
      if !rCv.ok then ⟨false, dummyCI, rCv.uc, rCv.pos⟩
      else
        let rMI := cfkReadNat ws nWords rCv.pos
        let rRP := cfkReadNat ws nWords rMI.pos
        let rNR := cfkReadNat ws nWords rRP.pos
        if !rMI.ok || !rRP.ok || !rNR.ok || !Nat.ble rNR.val (nWords - rNR.pos) then
          ⟨false, dummyCI, rCv.uc, rNR.pos⟩
        else
          let rRs := cfkReadRawRecRulesGo ws nWords lvls hExprs rNR.val rNR.pos [] rCv.uc
          ⟨rRs.ok, .recInfo rCv.val rMI.val rRP.val rRs.val, rRs.uc, rRs.pos⟩
    | _ => ⟨false, dummyCI, uc, rT.pos⟩

def cfkReadIndBlockGo (ws : Array UInt32) (nWords : Nat)
    (lvls : Array Level) (hExprs : Array (HExpr .anon)) :
    Nat → Nat → List (ConstantInfo .anon) → UnliftCache .anon → CfkUcRes (List (ConstantInfo .anon))
  | 0, pos, acc, uc => ⟨true, acc.reverse, uc, pos⟩
  | rem + 1, pos, acc, uc =>
    let rCi := cfkReadIndBlockMember ws nWords lvls hExprs uc pos
    if !rCi.ok then ⟨false, [], rCi.uc, rCi.pos⟩
    else cfkReadIndBlockGo ws nWords lvls hExprs rem rCi.pos (rCi.val :: acc) rCi.uc

/-- Decode one untrusted `plannedAdded` member for `CFK1` `tag = 7` parallel `indDecl`
(tags `3 = indInfo`, `4 = ctorInfo`, `5 = recInfo`, `6 = projInfo`) on demand via
`hToExprMemo`. Verified bit-for-bit against `checkBlockWithTrie` in parallel Phase B. -/
def cfkReadPlannedConstInfo (ws : Array UInt32) (nWords : Nat)
    (lvls : Array Level) (hExprs : Array (HExpr .anon)) (uc : UnliftCache .anon) (pos : Nat) :
    CfkUcRes (ConstantInfo .anon) :=
  let dummyCI : ConstantInfo .anon := .axiomInfo ⟨.role .nat, [], .sort .zero⟩
  let rT := cfkReadNat ws nWords pos
  if !rT.ok then ⟨false, dummyCI, uc, rT.pos⟩
  else match rT.val with
    | 3 =>
      let rCv := cfkReadRawConstVal ws nWords hExprs uc rT.pos
      if !rCv.ok then ⟨false, dummyCI, rCv.uc, rCv.pos⟩
      else
        let rCaps := cfkReadIndCaps ws nWords rCv.pos
        ⟨rCaps.ok, .indInfo rCv.val rCaps.val, rCv.uc, rCaps.pos⟩
    | 4 =>
      let rCv := cfkReadRawConstVal ws nWords hExprs uc rT.pos
      if !rCv.ok then ⟨false, dummyCI, rCv.uc, rCv.pos⟩
      else
        let rNP := cfkReadNat ws nWords rCv.pos
        let rNF := cfkReadNat ws nWords rNP.pos
        ⟨rNP.ok && rNF.ok, .ctorInfo rCv.val rNP.val rNF.val, rCv.uc, rNF.pos⟩
    | 5 =>
      let rCv := cfkReadRawConstVal ws nWords hExprs uc rT.pos
      if !rCv.ok then ⟨false, dummyCI, rCv.uc, rCv.pos⟩
      else
        let rMI := cfkReadNat ws nWords rCv.pos
        let rRP := cfkReadNat ws nWords rMI.pos
        let rNR := cfkReadNat ws nWords rRP.pos
        if !rMI.ok || !rRP.ok || !rNR.ok || !Nat.ble rNR.val (nWords - rNR.pos) then
          ⟨false, dummyCI, rCv.uc, rNR.pos⟩
        else
          let rRs := cfkReadRawRecRulesGo ws nWords lvls hExprs rNR.val rNR.pos [] rCv.uc
          ⟨rRs.ok, .recInfo rCv.val rMI.val rRP.val rRs.val, rRs.uc, rRs.pos⟩
    | 6 =>
      let rSN := cfkReadKey ws nWords rT.pos
      if !rSN.ok then ⟨false, dummyCI, uc, rSN.pos⟩
      else
        let rLps := cfkReadNatList ws nWords rSN.pos
        if !rLps.ok then ⟨false, dummyCI, uc, rLps.pos⟩
        else
          let rNP := cfkReadNat ws nWords rLps.pos
          if !rNP.ok then ⟨false, dummyCI, uc, rNP.pos⟩
          else
            let rCtor := cfkReadKey ws nWords rNP.pos
            if !rCtor.ok then ⟨false, dummyCI, uc, rCtor.pos⟩
            else
              let rNF := cfkReadNat ws nWords rCtor.pos
              let rSS := cfkReadNat ws nWords rNF.pos
              if !rNF.ok || !rSS.ok || !Nat.blt rSS.val lvls.size then
                ⟨false, dummyCI, uc, rSS.pos⟩
              else
                let rBodies := cfkReadRawExprIdList ws nWords hExprs uc rSS.pos
                if !rBodies.ok then ⟨false, dummyCI, rBodies.uc, rBodies.pos⟩
                else
                  let rGuards := cfkReadLevelIdList ws nWords lvls rBodies.pos
                  if !rGuards.ok then ⟨false, dummyCI, rBodies.uc, rGuards.pos⟩
                  else
                    let rOff := cfkReadNat ws nWords rGuards.pos
                    ⟨rOff.ok,
                     .projInfo ⟨rSN.val, rLps.val, rNP.val, rCtor.val, rNF.val,
                       lvls.getD rSS.val .zero, rBodies.val.toArray, rGuards.val, rOff.val⟩,
                     rBodies.uc, rOff.pos⟩
    | _ => ⟨false, dummyCI, uc, rT.pos⟩

def cfkReadPlannedListGo (ws : Array UInt32) (nWords : Nat)
    (lvls : Array Level) (hExprs : Array (HExpr .anon)) :
    Nat → Nat → List (ConstantInfo .anon) → UnliftCache .anon → CfkUcRes (List (ConstantInfo .anon))
  | 0, pos, acc, uc => ⟨true, acc.reverse, uc, pos⟩
  | rem + 1, pos, acc, uc =>
    let rCi := cfkReadPlannedConstInfo ws nWords lvls hExprs uc pos
    if !rCi.ok then ⟨false, [], rCi.uc, rCi.pos⟩
    else cfkReadPlannedListGo ws nWords lvls hExprs rem rCi.pos (rCi.val :: acc) rCi.uc

def cfkReadEvItemsGo (ws : Array UInt32) (nWords : Nat) (hExprs : Array (HExpr .anon)) :
    Nat → Nat → List (Evidence (Key .anon × Expr .anon)) → UnliftCache .anon →
    CfkUcRes (List (Evidence (Key .anon × Expr .anon)))
  | 0, pos, acc, uc => ⟨true, acc.reverse, uc, pos⟩
  | rem + 1, pos, acc, uc =>
    let rT := cfkReadNat ws nWords pos
    if !rT.ok then ⟨false, [], uc, rT.pos⟩
    else match rT.val with
      | 0 => cfkReadEvItemsGo ws nWords hExprs rem rT.pos (.defeq :: acc) uc
      | 1 =>
        let rK := cfkReadKey ws nWords rT.pos
        if !rK.ok then ⟨false, [], uc, rK.pos⟩
        else
          let rE := cfkReadNat ws nWords rK.pos
          if !rE.ok || !Nat.blt rE.val hExprs.size then ⟨false, [], uc, rE.pos⟩
          else
            let (eRaw, uc1) := hToExprMemo (hExprs.getD rE.val HExpr.dummy) uc
            let evItem : Evidence (Key .anon × Expr .anon) := .proof (rK.val, eRaw)
            cfkReadEvItemsGo ws nWords hExprs rem rE.pos (evItem :: acc) uc1
      | _ => ⟨false, [], uc, rT.pos⟩

def cfkReadEvidencesGo (ws : Array UInt32) (nWords : Nat) (hExprs : Array (HExpr .anon)) :
    Nat → Nat → Evidences .anon → UnliftCache .anon → CfkUcRes (Evidences .anon)
  | 0, pos, acc, uc => ⟨true, acc, uc, pos⟩
  | rem + 1, pos, acc, uc =>
    let rRole := cfkReadNat ws nWords pos
    let rCnt := cfkReadNat ws nWords rRole.pos
    if !rRole.ok || !rCnt.ok || !Nat.blt rRole.val cfkRoleArray.size ||
        !Nat.ble rCnt.val (nWords - rCnt.pos) then
      ⟨false, acc, uc, rCnt.pos⟩
    else
      let role := cfkRoleArray.getD rRole.val .nat
      let rItems := cfkReadEvItemsGo ws nWords hExprs rCnt.val rCnt.pos [] uc
      if !rItems.ok then ⟨false, acc, rItems.uc, rItems.pos⟩
      else cfkReadEvidencesGo ws nWords hExprs rem rItems.pos ((role, rItems.val) :: acc) rItems.uc

/-! ## Phase-A full-declaration step & Phase-B exact-hint verifier -/

/-- Linear-RC value half of `checkHDeclPairCachedExpected` (zero cache duplication). -/
def checkHDeclValExpected {md : Mode} (fuel : Nat) (valPreAnnotated : Bool)
    (checkValResolve : Bool) (checkValEq : Bool) (ctx : FinalHEnv md) (limit : Nat)
    (lps : List LevelParam) (tyA valH expectedValH : HExpr md)
    (cache : CheckCache md) : CacheBoolRes md :=
  if valPreAnnotated then
    if checkValResolve then
      let ⟨valOk, c3a⟩ := hConstsResolveAtC ctx limit valH cache
      if !valOk then .ok false c3a
      else
        match inferCached fuel ctx 0 valH c3a with
        | .err => .err
        | .ok vtype c5 => isDefEqCached fuel ctx 0 vtype tyA c5
    else
      match inferCached fuel ctx 0 valH cache with
      | .err => .err
      | .ok vtype c5 => isDefEqCached fuel ctx 0 vtype tyA c5
  else if !HExpr.looseBVarsBounded 0 valH || HExpr.hasFvar valH ||
      !hAllLevelParamsDefined lps valH then .ok false cache
  else
    let ⟨valOk, c3a⟩ := hConstsResolveAtC ctx limit valH cache
    if !valOk then .ok false c3a
    else
      match annotateCached fuel ctx false 0 valH c3a with
      | .err => .err
      | .ok valA c4 =>
        if !hAllLevelParamsDefined lps valA ||
            (checkValEq && !hexprEqFO valA expectedValH) then .ok false c4
        else
          match inferCached fuel ctx 0 valA c4 with
          | .err => .err
          | .ok vtype c5 => isDefEqCached fuel ctx 0 vtype tyA c5

/-- Linear-RC post-type-annotation half of `checkHDeclPairCachedExpected`. -/
def checkHDeclTyPostExpected {md : Mode} (fuel : Nat) (valPreAnnotated : Bool)
    (checkValResolve : Bool) (isThm : Bool) (checkValEq : Bool)
    (ctx : FinalHEnv md) (limit : Nat) (lps : List LevelParam)
    (tyA valH expectedValH : HExpr md) (cache : CheckCache md) : CacheBoolRes md :=
  match inferCached fuel ctx 0 tyA cache with
  | .err => .err
  | .ok stype c2 =>
    match ensureSortCached fuel ctx 0 stype c2 with
    | .err => .err
    | .ok u c3 =>
      if isThm && !Level.isAlwaysZero u then .ok false c3
      else checkHDeclValExpected fuel valPreAnnotated checkValResolve checkValEq ctx limit lps tyA valH expectedValH c3

/-- Phase-B pure-`HExpr` verification closing the Phase-A hint trust gap:
checks `tyH` and `valH` with full `annotateCached` + `inferCached` + `ensureSortCached` +
`isDefEqCached`, AND verifies `hexprEqFO tyA expectedTyH` (and when `checkValEq`,
`hexprEqFO valA expectedValH`) so the term installed in Phase A is bit-for-bit identical
to the ZFC-checked annotated term. When `preAnnotated`/`valPreAnnotated` is true, skips
redundant re-annotation linearly (still running `hConstsResolveAtC` when `checkTyResolve` /
`checkValResolve` is true for Phase-A syntactic fast-paths). -/
def checkHDeclPairCachedExpected {md : Mode} (fuel : Nat) (preAnnotated : Bool)
    (valPreAnnotated : Bool) (checkTyResolve : Bool) (checkValResolve : Bool)
    (isThm : Bool) (checkValEq : Bool) (ctx : FinalHEnv md) (limit : Nat)
    (lps : List LevelParam) (tyH valH expectedTyH expectedValH : HExpr md)
    (cache : CheckCache md) : CacheBoolRes md :=
  let cache := cache.bumpIntern
  if preAnnotated then
    if checkTyResolve then
      let ⟨tyOk, c0⟩ := hConstsResolveAtC ctx limit tyH cache
      if !tyOk then .ok false c0
      else checkHDeclTyPostExpected fuel valPreAnnotated checkValResolve isThm checkValEq ctx limit lps tyH valH expectedValH c0
    else
      checkHDeclTyPostExpected fuel valPreAnnotated checkValResolve isThm checkValEq ctx limit lps tyH valH expectedValH cache
  else if !natListNodupFO lps || !HExpr.looseBVarsBounded 0 tyH ||
      HExpr.hasFvar tyH || !hAllLevelParamsDefined lps tyH then
    .ok false cache
  else
    let ⟨tyOk, c0⟩ := hConstsResolveAtC ctx limit tyH cache
    if !tyOk then .ok false c0
    else
      match annotateCached fuel ctx false 0 tyH c0 with
      | .err => .err
      | .ok tyA c1 =>
        if !hAllLevelParamsDefined lps tyA || !hexprEqFO tyA expectedTyH then .ok false c1
        else checkHDeclTyPostExpected fuel valPreAnnotated checkValResolve isThm checkValEq ctx limit lps tyA valH expectedValH c1

/-- Phase-B parallel uniform inductive block verifier closing the `tag = 7` hint trust gap:
checks `hIndShapeOkC` + `blockParts?FO` + `checkBlockWithTrie` against the O(1) persistent
`indTrie` snapshot captured at `limit` and verifies bit-for-bit equality with `plannedAdded`. -/
def checkIndBlockTaskCached (ctx : FinalHEnv .anon) (limit nP : Nat)
    (indTrie : FinalTrie .anon) (block plannedAdded : List (ConstantInfo .anon))
    (cache : CheckCache .anon) : CacheBoolRes .anon :=
  let (shapeOk, c0, _) := hIndShapeOkC ctx limit block cache.bumpIntern (LiftCache.empty 64)
  if !shapeOk then .ok false c0
  else
    match blockParts?FO nP block with
    | none => .ok false c0
    | some p =>
      match checkBlockWithTrie indTrie block p ctx.natOps with
      | .error _ => .ok false c0
      | .ok added => .ok (constantInfoListEqFO added plannedAdded) c0

/-- Transient chunk-local state for `nativeEnvAddBatch` (includes chunk-local `decUc`
for lazy `HExpr → Expr` unlifting without mutating `PhaseAEnv.uc`). -/
structure CfkPhaseAWork where
  ok         : Bool
  ctx        : FinalHEnv .anon
  limit      : Nat
  natOpCount : Nat
  indTrie    : FinalTrie .anon
  tasks      : Array (HDeclTask .anon)
  cache      : CheckCache .anon
  lc         : LiftCache .anon
  uc         : UnliftCache .anon
  decUc      : UnliftCache .anon
  pos        : Nat

/-- Cold failure state avoiding RC=2 aliasing of live Phase-A arrays on error branches. -/
@[noinline] def cfkFailWork (pos : Nat) : CfkPhaseAWork :=
  ⟨false, FinalHEnv.empty 16 false, 0, 0, KeyTrie.empty, #[],
   CheckCache.empty 8 8 8 8, LiftCache.empty 16, UnliftCache.empty 16, UnliftCache.empty 16, pos⟩

/-- Cold failed `PhaseAEnv` avoiding RC=2 aliasing of live `ctx`/`tasks` across Phase-A chunks. -/
@[noinline] def cfkFailEnv : PhaseAEnv :=
  ⟨FinalHEnv.empty 16 false, 0, 0, KeyTrie.empty, [], #[],
   CheckCache.empty 8 8 8 8, LiftCache.empty 16, UnliftCache.empty 16, true⟩

/-- Whether `d` defines one of the kernel-accelerated `natOp`/`natDivMod` constants. -/
@[inline] def cfkIsNatOpDefnDecl : Declaration .anon → Bool
  | .defnDecl cv _ _ =>
    keyListContainsFO natOpNames cv.name || keyListContainsFO natDivModNames cv.name
  | _ => false

/-- Run one full declaration synchronously in Phase A via `checkDeclNativeSeq`
(dropping the unused `Env.consts` list so Phase A retains zero redundant list nodes
and preserving linear RC=1 ownership of `ctx`, `cache`, `lc`, `uc`, and `decUc`). -/
def cfkRunSyncDecl (ev : Evidences .anon) (w : CfkPhaseAWork) (d : Declaration .anon)
    (nextPos : Nat) : CfkPhaseAWork :=
  match w with
  | ⟨_, ctx, limit, natOpCount, indTrie, tasks, cache, lc, uc, decUc, _⟩ =>
    let st0 : CachedCheckState .anon :=
      ⟨ctx, limit, Env.empty, indTrie, cache, lc, uc, DualArena.ofEmpty 128⟩
    match checkDeclNativeSeq cfPhaseAFuel false ev st0 d with
    | .error _ => cfkFailWork nextPos
    | .ok st1 =>
      let natOpCount' := if cfkIsNatOpDefnDecl d then natOpCount + 1 else natOpCount
      ⟨true, st1.ctx, st1.limit, natOpCount', st1.indTrie, tasks, st1.cache, st1.lc, st1.uc, decUc, nextPos⟩

/-- Run one `CFK1` `tag = 7` parallel `indDecl` in Phase A: validates anchor/shape
preconditions and non-back-aux freshness, captures the O(1) persistent `indTrie` snapshot
into an `.indTask`, installs untrusted `plannedAdded` hints into `ctx` and `indTrie` via
`seqInstallList`, and validates `hAddedRecCtorsOk` on `ctx'`. Full `checkBlockWithTrie`
verification runs in parallel Phase B. -/
def cfkRunParIndDecl (w : CfkPhaseAWork) (block : List (ConstantInfo .anon)) (nP : Nat)
    (plannedAdded : List (ConstantInfo .anon)) (nextPos : Nat) : CfkPhaseAWork :=
  match w with
  | ⟨_, ctx, limit, natOpCount, indTrie, tasks, cache, lc, uc, decUc, _⟩ =>
    if Nat.ble 1073741823 limit || !declAnchorOkFO (.indDecl block nP) ||
        !(basisPinHitFO block).isNone || !indParamsOkFO nP block ||
        !(blockParts?FO nP block).isSome || plannedAdded.isEmpty ||
        !hAddedNoBackAux ctx limit plannedAdded then
      cfkFailWork nextPos
    else
      let hNat := ctx.hasNat
      let hStr := ctx.hasStr
      let hPU := ctx.hasPUnit
      match seqInstallList ctx limit Env.empty indTrie lc plannedAdded.reverse with
      | .error _ => cfkFailWork nextPos
      | .ok (ctx', limit', _, indTrie', lc') =>
        if !hAddedRecCtorsOk ctx' limit' plannedAdded then cfkFailWork nextPos
        else
          let task : HDeclTask .anon :=
            .indTask limit hNat hStr hPU natOpCount nP indTrie block plannedAdded
          ⟨true, ctx', limit', natOpCount, indTrie', tasks.push task, cache, lc', uc, decUc, nextPos⟩

/-- Fast O(1) name guard for parallel `(defn/thm/opaque)` tasks: `.id` succeeds in 1 tag check
(skipping `reservedBasisNames` and `natOp`/`natDivMod` scans). -/
@[inline] def cfkParallelNameFastOk (isDefn : Bool) : Key .anon → Bool
  | .id _ => true
  | .aux _ d =>
    let t := derivedTag d
    !Nat.beq t 12 && !Nat.beq t 13
  | k@(.role _) =>
    !keyIsCompilerTrustFO k &&
    (!isDefn || !(keyListContainsFO natOpNames k || keyListContainsFO natDivModNames k)) &&
    !keyListContainsFO reservedBasisNames k

/-- Fast anchor-pin guard for `(defn/thm/opaque)` declarations avoiding `HExpr → Expr`
unlifting on all non-anchor keys (~99.99% of declarations). Exact equivalent of
`declAnchorOkFO` on `(defnDecl / thmDecl / opaqueDecl)` with `cv.type = tyH.toExpr`. -/
@[inline] def cfkValAnchorOk (kind : Nat) (name : Key .anon) (lps : List LevelParam)
    (tyH : HExpr .anon) (uc : UnliftCache .anon) : Bool × UnliftCache .anon :=
  match name with
  | .id _ => (true, uc)
  | .aux _ _ => (true, uc)
  | .role _ =>
    let badRole :=
      if Nat.beq kind 0 || Nat.beq kind 1 then
        keyIsCompilerTrustFO name || keyEqFO name sorryAxName
      else
        keyIsCompilerTrustAxiomFO name || keyEqFO name sorryAxName
    if badRole then (false, uc)
    else
      match installAnchorPin? name with
      | none => (true, uc)
      | some pin =>
        let (tyRaw, uc1) := hToExprMemo tyH uc
        (constantValMatchesPinFO ⟨name, lps, tyRaw⟩ pin, uc1)

/-- Cheap pre-unlift guard common to `mode = 1` and `mode = 2` parallel `(defn/thm/opaque)` tasks. -/
@[inline] def cfkParallelDeclCheapPreOk (ctx : FinalHEnv .anon) (limit : Nat)
    (isDefn : Bool) (name : Key .anon) (lps : List LevelParam) : Bool :=
  !Nat.ble 1073741823 limit &&
    cfkParallelNameFastOk isDefn name &&
    (ctx.indexedFind? limit name).isNone &&
    natListNodupFO lps

/-- Handle a `defnDecl` (`kind = 0`), `thmDecl` (`kind = 1`), or `opaqueDecl` (`kind = 2`)
in mode `0` (sync Phase A), `1` (untrusted planned hint verified in Phase B), or
`2` (Phase-A `annotateCached` + Phase-B `infer`/`isDefEq`), keeping `ctx`/`tasks`/`cache`/`decUc`
strictly RC=1 and never unlifting theorem/opaque proof terms on parallel routes. -/
def cfkProcessValDecl (ws : Array UInt32) (nWords : Nat) (hExprs : Array (HExpr .anon))
    (ev : Evidences .anon) (kind : Nat) (w : CfkPhaseAWork) : CfkPhaseAWork :=
  match w with
  | ⟨_, ctx, limit, natOpCount, indTrie, tasks, cache, lc, uc, decUc, pos⟩ =>
    let rMode := cfkReadNat ws nWords pos
    if !rMode.ok then cfkFailWork rMode.pos
    else
      let rCv := cfkReadConstValIds ws nWords hExprs.size rMode.pos
      if !rCv.ok then cfkFailWork rCv.pos
      else
        let rVal := cfkReadNat ws nWords rCv.pos
        if !rVal.ok || !Nat.blt rVal.val hExprs.size then
          cfkFailWork rVal.pos
        else
          let rHint : CfkRes ReducibilityHint :=
            if Nat.beq kind 0 then cfkReadHint ws nWords rVal.pos
            else ⟨true, .opaque, rVal.pos⟩
          if !rHint.ok then cfkFailWork rHint.pos
          else
            let tyH := hExprs.getD rCv.val.tyId HExpr.dummy
            let valH := hExprs.getD rVal.val HExpr.dummy
            if Nat.beq rMode.val 0 then
              let (tyRaw, decUc1) := hToExprMemo tyH decUc
              let (valRaw, decUc2) := hToExprMemo valH decUc1
              let cvRaw : ConstantVal .anon := ⟨rCv.val.name, rCv.val.lps, tyRaw⟩
              let d : Declaration .anon :=
                if Nat.beq kind 0 then .defnDecl cvRaw valRaw rHint.val
                else if Nat.beq kind 1 then .thmDecl cvRaw valRaw
                else .opaqueDecl cvRaw valRaw
              cfkRunSyncDecl ev
                ⟨true, ctx, limit, natOpCount, indTrie, tasks, cache, lc, uc, decUc2, rHint.pos⟩
                d rHint.pos
            else if Nat.beq rMode.val 1 then
              let isDefn := Nat.beq kind 0
              let isThm := Nat.beq kind 1
              let rPTy := cfkReadNat ws nWords rHint.pos
              let rPVal : CfkRes Nat :=
                if isDefn then cfkReadNat ws nWords rPTy.pos
                else ⟨true, rVal.val, rPTy.pos⟩
              if !rPTy.ok || !rPVal.ok ||
                  !Nat.blt rPTy.val hExprs.size || !Nat.blt rPVal.val hExprs.size then
                cfkFailWork rPVal.pos
              else if !cfkParallelDeclCheapPreOk ctx limit isDefn rCv.val.name rCv.val.lps then
                cfkFailWork rPVal.pos
              else
                let pTyH := hExprs.getD rPTy.val HExpr.dummy
                let pValH := hExprs.getD rPVal.val HExpr.dummy
                if !HExpr.looseBVarsBounded 0 pTyH || HExpr.hasFvar pTyH ||
                    (isDefn && (!HExpr.looseBVarsBounded 0 pValH || HExpr.hasFvar pValH)) then
                  cfkFailWork rPVal.pos
                else
                  let (ancOk, decUc1) := cfkValAnchorOk kind rCv.val.name rCv.val.lps tyH decUc
                  if !ancOk then cfkFailWork rPVal.pos
                  else
                    let (pTyRaw, decUc2) := hToExprMemo pTyH decUc1
                    let limit' := limit + 1
                    let task : HDeclTask .anon :=
                      .valTask isThm isDefn false false false false limit
                        ctx.hasNat ctx.hasStr ctx.hasPUnit natOpCount
                        rCv.val.lps tyH valH pTyH (if isDefn then pValH else valH)
                    let cvH : HConstantVal .anon := ⟨rCv.val.name, rCv.val.lps, pTyH⟩
                    let cvInst : ConstantVal .anon := ⟨rCv.val.name, rCv.val.lps, pTyRaw⟩
                    if isDefn then
                      let (pValRaw, decUc3) := hToExprMemo pValH decUc2
                      let ctx' := (ctx.insertSlot (UInt32.ofNat limit') (.defnInfo cvH pValH rHint.val)).refreshCaps limit'
                      let indTrie' := indTrie.overlay (.defnInfo cvInst pValRaw rHint.val)
                      ⟨true, ctx', limit', natOpCount, indTrie', tasks.push task, cache, lc, uc, decUc3, rPVal.pos⟩
                    else if isThm then
                      let ctx' := (ctx.insertSlot (UInt32.ofNat limit') (.thmInfo cvH (HExpr.mkBVar 0))).refreshCaps limit'
                      let indTrie' := indTrie.overlay (.thmInfo cvInst (.bvar 0))
                      ⟨true, ctx', limit', natOpCount, indTrie', tasks.push task, cache, lc, uc, decUc2, rPVal.pos⟩
                    else
                      let ctx' := (ctx.insertSlot (UInt32.ofNat limit') (.axiomInfo cvH)).refreshCaps limit'
                      let indTrie' := indTrie.overlay (.axiomInfo cvInst)
                      ⟨true, ctx', limit', natOpCount, indTrie', tasks.push task, cache, lc, uc, decUc2, rPVal.pos⟩
            else if Nat.beq rMode.val 2 then
              let isDefn := Nat.beq kind 0
              let isThm := Nat.beq kind 1
              if !cfkParallelDeclCheapPreOk ctx limit isDefn rCv.val.name rCv.val.lps then
                cfkFailWork rHint.pos
              else if !HExpr.looseBVarsBounded 0 tyH || HExpr.hasFvar tyH ||
                  !hAllLevelParamsDefined rCv.val.lps tyH then
                cfkFailWork rHint.pos
              else
                let (ancOk, decUc1) := cfkValAnchorOk kind rCv.val.name rCv.val.lps tyH decUc
                if !ancOk then cfkFailWork rHint.pos
                else if isThm then
                  match hThmFastAnnot? tyH with
                  | some tyFast =>
                    let (tyRawA, decUc2) := hToExprMemo tyFast decUc1
                    let limit' := limit + 1
                    let task : HDeclTask .anon :=
                      .valTask true false true false true false limit
                        ctx.hasNat ctx.hasStr ctx.hasPUnit natOpCount
                        rCv.val.lps tyFast valH tyFast valH
                    let cvH : HConstantVal .anon := ⟨rCv.val.name, rCv.val.lps, tyFast⟩
                    let cvInst : ConstantVal .anon := ⟨rCv.val.name, rCv.val.lps, tyRawA⟩
                    let ctx' := (ctx.insertSlot (UInt32.ofNat limit') (.thmInfo cvH (HExpr.mkBVar 0))).refreshCaps limit'
                    let indTrie' := indTrie.overlay (.thmInfo cvInst (.bvar 0))
                    ⟨true, ctx', limit', natOpCount, indTrie', tasks.push task, cache, lc, uc, decUc2, rHint.pos⟩
                  | none =>
                    let ⟨tyResOk, c0a⟩ := hConstsResolveAtC ctx limit tyH cache.bumpIntern
                    if !tyResOk then cfkFailWork rHint.pos
                    else
                      match annotateCached cfPhaseAFuel ctx false 0 tyH c0a with
                      | .err => cfkFailWork rHint.pos
                      | .ok tyA c1 =>
                        if !hAllLevelParamsDefined rCv.val.lps tyA then cfkFailWork rHint.pos
                        else
                          let (tyRawA, uc1) := hToExprMemo tyA uc
                          let limit' := limit + 1
                          let task : HDeclTask .anon :=
                            .valTask true false true false false false limit
                              ctx.hasNat ctx.hasStr ctx.hasPUnit natOpCount
                              rCv.val.lps tyA valH tyA valH
                          let cvH : HConstantVal .anon := ⟨rCv.val.name, rCv.val.lps, tyA⟩
                          let cvInst : ConstantVal .anon := ⟨rCv.val.name, rCv.val.lps, tyRawA⟩
                          let ctx' := (ctx.insertSlot (UInt32.ofNat limit') (.thmInfo cvH (HExpr.mkBVar 0))).refreshCaps limit'
                          let indTrie' := indTrie.overlay (.thmInfo cvInst (.bvar 0))
                          ⟨true, ctx', limit', natOpCount, indTrie', tasks.push task, c1, lc, uc1, decUc1, rHint.pos⟩
                else if isDefn then
                  if !HExpr.looseBVarsBounded 0 valH || HExpr.hasFvar valH ||
                      !hAllLevelParamsDefined rCv.val.lps valH then
                    cfkFailWork rHint.pos
                  else if !HExpr.hasBLP tyH then
                    if !HExpr.hasBLP valH then
                      let (tyRaw, decUc2) := hToExprMemo tyH decUc1
                      let (valRaw, decUc3) := hToExprMemo valH decUc2
                      let limit' := limit + 1
                      let task : HDeclTask .anon :=
                        .valTask false false true true true true limit
                          ctx.hasNat ctx.hasStr ctx.hasPUnit natOpCount
                          rCv.val.lps tyH valH tyH valH
                      let cvH : HConstantVal .anon := ⟨rCv.val.name, rCv.val.lps, tyH⟩
                      let cvInst : ConstantVal .anon := ⟨rCv.val.name, rCv.val.lps, tyRaw⟩
                      let ctx' := (ctx.insertSlot (UInt32.ofNat limit') (.defnInfo cvH valH rHint.val)).refreshCaps limit'
                      let indTrie' := indTrie.overlay (.defnInfo cvInst valRaw rHint.val)
                      ⟨true, ctx', limit', natOpCount, indTrie', tasks.push task, cache, lc, uc, decUc3, rHint.pos⟩
                    else
                      let ⟨valResOk, c0a⟩ := hConstsResolveAtC ctx limit valH cache.bumpIntern
                      if !valResOk then cfkFailWork rHint.pos
                      else
                        match annotateCached cfPhaseAFuel ctx false 0 valH c0a with
                        | .err => cfkFailWork rHint.pos
                        | .ok valA c1 =>
                          if !hAllLevelParamsDefined rCv.val.lps valA then cfkFailWork rHint.pos
                          else
                            let (tyRaw, decUc2) := hToExprMemo tyH decUc1
                            let (valRawA, uc1) := hToExprMemo valA uc
                            let limit' := limit + 1
                            let task : HDeclTask .anon :=
                              .valTask false false true true true false limit
                                ctx.hasNat ctx.hasStr ctx.hasPUnit natOpCount
                                rCv.val.lps tyH valA tyH valA
                            let cvH : HConstantVal .anon := ⟨rCv.val.name, rCv.val.lps, tyH⟩
                            let cvInst : ConstantVal .anon := ⟨rCv.val.name, rCv.val.lps, tyRaw⟩
                            let ctx' := (ctx.insertSlot (UInt32.ofNat limit') (.defnInfo cvH valA rHint.val)).refreshCaps limit'
                            let indTrie' := indTrie.overlay (.defnInfo cvInst valRawA rHint.val)
                            ⟨true, ctx', limit', natOpCount, indTrie', tasks.push task, c1, lc, uc1, decUc2, rHint.pos⟩
                  else
                    let ⟨tyResOk, c0a⟩ := hConstsResolveAtC ctx limit tyH cache.bumpIntern
                    if !tyResOk then cfkFailWork rHint.pos
                    else
                      match annotateCached cfPhaseAFuel ctx false 0 tyH c0a with
                      | .err => cfkFailWork rHint.pos
                      | .ok tyA c1 =>
                        if !hAllLevelParamsDefined rCv.val.lps tyA then cfkFailWork rHint.pos
                        else if !HExpr.hasBLP valH then
                          let (tyRawA, uc1) := hToExprMemo tyA uc
                          let (valRaw, decUc2) := hToExprMemo valH decUc1
                          let limit' := limit + 1
                          let task : HDeclTask .anon :=
                            .valTask false false true true false true limit
                              ctx.hasNat ctx.hasStr ctx.hasPUnit natOpCount
                              rCv.val.lps tyA valH tyA valH
                          let cvH : HConstantVal .anon := ⟨rCv.val.name, rCv.val.lps, tyA⟩
                          let cvInst : ConstantVal .anon := ⟨rCv.val.name, rCv.val.lps, tyRawA⟩
                          let ctx' := (ctx.insertSlot (UInt32.ofNat limit') (.defnInfo cvH valH rHint.val)).refreshCaps limit'
                          let indTrie' := indTrie.overlay (.defnInfo cvInst valRaw rHint.val)
                          ⟨true, ctx', limit', natOpCount, indTrie', tasks.push task, c1, lc, uc1, decUc2, rHint.pos⟩
                        else
                          let ⟨valResOk, c1a⟩ := hConstsResolveAtC ctx limit valH c1
                          if !valResOk then cfkFailWork rHint.pos
                          else
                            match annotateCached cfPhaseAFuel ctx false 0 valH c1a with
                            | .err => cfkFailWork rHint.pos
                            | .ok valA c2 =>
                              if !hAllLevelParamsDefined rCv.val.lps valA then cfkFailWork rHint.pos
                              else
                                let (tyRawA, uc1) := hToExprMemo tyA uc
                                let (valRawA, uc2) := hToExprMemo valA uc1
                                let limit' := limit + 1
                                let task : HDeclTask .anon :=
                                  .valTask false false true true false false limit
                                    ctx.hasNat ctx.hasStr ctx.hasPUnit natOpCount
                                    rCv.val.lps tyA valA tyA valA
                                let cvH : HConstantVal .anon := ⟨rCv.val.name, rCv.val.lps, tyA⟩
                                let cvInst : ConstantVal .anon := ⟨rCv.val.name, rCv.val.lps, tyRawA⟩
                                let ctx' := (ctx.insertSlot (UInt32.ofNat limit') (.defnInfo cvH valA rHint.val)).refreshCaps limit'
                                let indTrie' := indTrie.overlay (.defnInfo cvInst valRawA rHint.val)
                                ⟨true, ctx', limit', natOpCount, indTrie', tasks.push task, c2, lc, uc2, decUc1, rHint.pos⟩
                else
                  if !HExpr.hasBLP tyH then
                    let (tyRaw, decUc2) := hToExprMemo tyH decUc1
                    let limit' := limit + 1
                    let task : HDeclTask .anon :=
                      .valTask false false true false true false limit
                        ctx.hasNat ctx.hasStr ctx.hasPUnit natOpCount
                        rCv.val.lps tyH valH tyH valH
                    let cvH : HConstantVal .anon := ⟨rCv.val.name, rCv.val.lps, tyH⟩
                    let cvInst : ConstantVal .anon := ⟨rCv.val.name, rCv.val.lps, tyRaw⟩
                    let ctx' := (ctx.insertSlot (UInt32.ofNat limit') (.axiomInfo cvH)).refreshCaps limit'
                    let indTrie' := indTrie.overlay (.axiomInfo cvInst)
                    ⟨true, ctx', limit', natOpCount, indTrie', tasks.push task, cache, lc, uc, decUc2, rHint.pos⟩
                  else
                    let ⟨tyResOk, c0a⟩ := hConstsResolveAtC ctx limit tyH cache.bumpIntern
                    if !tyResOk then cfkFailWork rHint.pos
                    else
                      match annotateCached cfPhaseAFuel ctx false 0 tyH c0a with
                      | .err => cfkFailWork rHint.pos
                      | .ok tyA c1 =>
                        if !hAllLevelParamsDefined rCv.val.lps tyA then cfkFailWork rHint.pos
                        else
                          let (tyRawA, uc1) := hToExprMemo tyA uc
                          let limit' := limit + 1
                          let task : HDeclTask .anon :=
                            .valTask false false true false false false limit
                              ctx.hasNat ctx.hasStr ctx.hasPUnit natOpCount
                              rCv.val.lps tyA valH tyA valH
                          let cvH : HConstantVal .anon := ⟨rCv.val.name, rCv.val.lps, tyA⟩
                          let cvInst : ConstantVal .anon := ⟨rCv.val.name, rCv.val.lps, tyRawA⟩
                          let ctx' := (ctx.insertSlot (UInt32.ofNat limit') (.axiomInfo cvH)).refreshCaps limit'
                          let indTrie' := indTrie.overlay (.axiomInfo cvInst)
                          ⟨true, ctx', limit', natOpCount, indTrie', tasks.push task, c1, lc, uc1, decUc1, rHint.pos⟩
            else
              cfkFailWork rHint.pos

def cfkProcessDeclsGo (ws : Array UInt32) (nWords : Nat)
    (lvls : Array Level) (hExprs : Array (HExpr .anon)) (ev : Evidences .anon) :
    Nat → CfkPhaseAWork → CfkPhaseAWork
  | 0, w => w
  | rem + 1, w =>
    match w with
    | ⟨ok, ctx, limit, natOpCount, indTrie, tasks, cache, lc, uc, decUc, pos⟩ =>
      if !ok then cfkFailWork pos
      else
        let rTag := cfkReadNat ws nWords pos
        if !rTag.ok then cfkFailWork rTag.pos
        else
          match rTag.val with
          | 0 =>
            let w0 : CfkPhaseAWork := ⟨true, ctx, limit, natOpCount, indTrie, tasks, cache, lc, uc, decUc, rTag.pos⟩
            cfkProcessDeclsGo ws nWords lvls hExprs ev rem (cfkProcessValDecl ws nWords hExprs ev 0 w0)
          | 1 =>
            let w0 : CfkPhaseAWork := ⟨true, ctx, limit, natOpCount, indTrie, tasks, cache, lc, uc, decUc, rTag.pos⟩
            cfkProcessDeclsGo ws nWords lvls hExprs ev rem (cfkProcessValDecl ws nWords hExprs ev 1 w0)
          | 2 =>
            let w0 : CfkPhaseAWork := ⟨true, ctx, limit, natOpCount, indTrie, tasks, cache, lc, uc, decUc, rTag.pos⟩
            cfkProcessDeclsGo ws nWords lvls hExprs ev rem (cfkProcessValDecl ws nWords hExprs ev 2 w0)
          | 3 =>
            let rCv := cfkReadRawConstVal ws nWords hExprs decUc rTag.pos
            if !rCv.ok then cfkFailWork rCv.pos
            else
              let w0 : CfkPhaseAWork := ⟨true, ctx, limit, natOpCount, indTrie, tasks, cache, lc, uc, rCv.uc, rTag.pos⟩
              cfkProcessDeclsGo ws nWords lvls hExprs ev rem
                (cfkRunSyncDecl ev w0 (.axiomDecl rCv.val) rCv.pos)
          | 4 =>
            let rBk := cfkReadBasisKind ws nWords rTag.pos
            if !rBk.ok then cfkFailWork rBk.pos
            else
              let w0 : CfkPhaseAWork := ⟨true, ctx, limit, natOpCount, indTrie, tasks, cache, lc, uc, decUc, rTag.pos⟩
              cfkProcessDeclsGo ws nWords lvls hExprs ev rem
                (cfkRunSyncDecl ev w0 (.basisDecl rBk.val) rBk.pos)
          | 5 =>
            let rNP := cfkReadNat ws nWords rTag.pos
            let rBL := cfkReadNat ws nWords rNP.pos
            if !rNP.ok || !rBL.ok || !Nat.ble rBL.val (nWords - rBL.pos) then
              cfkFailWork rBL.pos
            else
              let rBlk := cfkReadIndBlockGo ws nWords lvls hExprs rBL.val rBL.pos [] decUc
              if !rBlk.ok then cfkFailWork rBlk.pos
              else
                let w0 : CfkPhaseAWork := ⟨true, ctx, limit, natOpCount, indTrie, tasks, cache, lc, uc, rBlk.uc, rTag.pos⟩
                cfkProcessDeclsGo ws nWords lvls hExprs ev rem
                  (cfkRunSyncDecl ev w0 (.indDecl rBlk.val rNP.val) rBlk.pos)
          | 6 =>
            let rQk := cfkReadQuotKind ws nWords rTag.pos
            if !rQk.ok then cfkFailWork rQk.pos
            else
              let rCv := cfkReadRawConstVal ws nWords hExprs decUc rQk.pos
              if !rCv.ok then cfkFailWork rCv.pos
              else
                let w0 : CfkPhaseAWork := ⟨true, ctx, limit, natOpCount, indTrie, tasks, cache, lc, uc, rCv.uc, rTag.pos⟩
                cfkProcessDeclsGo ws nWords lvls hExprs ev rem
                  (cfkRunSyncDecl ev w0 (.quotDecl rQk.val rCv.val) rCv.pos)
          | 7 =>
            let rNP := cfkReadNat ws nWords rTag.pos
            let rBL := cfkReadNat ws nWords rNP.pos
            if !rNP.ok || !rBL.ok || !Nat.ble rBL.val (nWords - rBL.pos) then
              cfkFailWork rBL.pos
            else
              let rBlk := cfkReadIndBlockGo ws nWords lvls hExprs rBL.val rBL.pos [] decUc
              if !rBlk.ok then cfkFailWork rBlk.pos
              else
                let rPL := cfkReadNat ws nWords rBlk.pos
                if !rPL.ok || !Nat.ble rPL.val (nWords - rPL.pos) then
                  cfkFailWork rPL.pos
                else
                  let rPlan := cfkReadPlannedListGo ws nWords lvls hExprs rPL.val rPL.pos [] rBlk.uc
                  if !rPlan.ok then cfkFailWork rPlan.pos
                  else
                    let w0 : CfkPhaseAWork := ⟨true, ctx, limit, natOpCount, indTrie, tasks, cache, lc, uc, rPlan.uc, rTag.pos⟩
                    cfkProcessDeclsGo ws nWords lvls hExprs ev rem
                      (cfkRunParIndDecl w0 rBlk.val rNP.val rPlan.val rPlan.pos)
          | _ => cfkFailWork rTag.pos

/-! ## SoA `DualArena` `CFK1` Decoder (harvested from `IxCK/Experimental/X86/Wire.lean`)

Provides a zero-`USize`, zero-`unsafe`, hash-consed Structure-of-Arrays `CFK1` level &
expression decoder targeting `DualArena .anon` alongside `cfkReadHExprTableGo` without
modifying any of the 7 exported `native_*` ABI roots or `StatementLock` theorems. -/

structure CfkDualArenaRes where
  ok      : Bool
  arena   : DualArena .anon
  lvlIds  : Array ArenaLevelId
  exprIds : Array ArenaExprId
  pos     : Nat

def cfkReadLevelArenaGo (ws : Array UInt32) (nWords : Nat) :
    Nat → Nat → DualArena .anon → Array ArenaLevelId → CfkRes (DualArena .anon × Array ArenaLevelId)
  | 0, pos, d, acc => ⟨true, (d, acc), pos⟩
  | rem + 1, pos, d, acc =>
    let rT := cfkReadNat ws nWords pos
    if !rT.ok then ⟨false, (d, acc), rT.pos⟩
    else match rT.val with
      | 0 =>
        let (d1, id) := d.mkLvlZero
        cfkReadLevelArenaGo ws nWords rem rT.pos d1 (acc.push id)
      | 1 =>
        let rA := cfkReadNat ws nWords rT.pos
        if !rA.ok || !Nat.blt rA.val acc.size then ⟨false, (d, acc), rA.pos⟩
        else
          let (d1, id) := d.mkLvlSucc (acc.getD rA.val 0)
          if id == notFound32 then ⟨false, (d1, acc), rA.pos⟩
          else cfkReadLevelArenaGo ws nWords rem rA.pos d1 (acc.push id)
      | 2 =>
        let rA := cfkReadNat ws nWords rT.pos
        let rB := cfkReadNat ws nWords rA.pos
        if !rA.ok || !rB.ok || !Nat.blt rA.val acc.size || !Nat.blt rB.val acc.size then
          ⟨false, (d, acc), rB.pos⟩
        else
          let (d1, id) := d.mkLvlMax (acc.getD rA.val 0) (acc.getD rB.val 0)
          if id == notFound32 then ⟨false, (d1, acc), rB.pos⟩
          else cfkReadLevelArenaGo ws nWords rem rB.pos d1 (acc.push id)
      | 3 =>
        let rA := cfkReadNat ws nWords rT.pos
        let rB := cfkReadNat ws nWords rA.pos
        if !rA.ok || !rB.ok || !Nat.blt rA.val acc.size || !Nat.blt rB.val acc.size then
          ⟨false, (d, acc), rB.pos⟩
        else
          let (d1, id) := d.mkLvlIMax (acc.getD rA.val 0) (acc.getD rB.val 0)
          if id == notFound32 then ⟨false, (d1, acc), rB.pos⟩
          else cfkReadLevelArenaGo ws nWords rem rB.pos d1 (acc.push id)
      | 4 =>
        let rP := cfkReadNat ws nWords rT.pos
        if !rP.ok || !Nat.blt rP.val 0x100000000 then ⟨false, (d, acc), rP.pos⟩
        else
          let (d1, id) := d.mkLvlParam (UInt32.ofNat rP.val)
          if id == notFound32 then ⟨false, (d1, acc), rP.pos⟩
          else cfkReadLevelArenaGo ws nWords rem rP.pos d1 (acc.push id)
      | _ => ⟨false, (d, acc), rT.pos⟩

def cfkReadLevelArenaIdsGo (ws : Array UInt32) (nWords : Nat) (lvls : Array ArenaLevelId) :
    Nat → Nat → Array ArenaLevelId → CfkRes (Array ArenaLevelId)
  | 0, pos, acc => ⟨true, acc, pos⟩
  | rem + 1, pos, acc =>
    let rId := cfkReadNat ws nWords pos
    if !rId.ok || !Nat.blt rId.val lvls.size then ⟨false, acc, rId.pos⟩
    else cfkReadLevelArenaIdsGo ws nWords lvls rem rId.pos (acc.push (lvls.getD rId.val 0))

def cfkReadDualArenaExprsGo (ctx : FinalHEnv .anon) (ws : Array UInt32) (nWords : Nat)
    (lvls : Array ArenaLevelId) :
    Nat → Nat → DualArena .anon → Array ArenaExprId → CfkRes (DualArena .anon × Array ArenaExprId)
  | 0, pos, d, acc => ⟨true, (d, acc), pos⟩
  | rem + 1, pos, d, acc =>
    let rT := cfkReadNat ws nWords pos
    if !rT.ok then ⟨false, (d, acc), rT.pos⟩
    else match rT.val with
      | 0 =>
        let rI := cfkReadNat ws nWords rT.pos
        if !rI.ok then ⟨false, (d, acc), rI.pos⟩
        else
          let (d1, id) := d.mkBVar rI.val
          if id == notFound32 then ⟨false, (d1, acc), rI.pos⟩
          else cfkReadDualArenaExprsGo ctx ws nWords lvls rem rI.pos d1 (acc.push id)
      | 1 =>
        let rI := cfkReadNat ws nWords rT.pos
        let rTy := cfkReadNat ws nWords rI.pos
        if !rI.ok || !rTy.ok || !Nat.blt rTy.val acc.size then ⟨false, (d, acc), rTy.pos⟩
        else
          let (d1, id) := d.mkFVar rI.val (acc.getD rTy.val 0)
          if id == notFound32 then ⟨false, (d1, acc), rTy.pos⟩
          else cfkReadDualArenaExprsGo ctx ws nWords lvls rem rTy.pos d1 (acc.push id)
      | 2 =>
        let rU := cfkReadNat ws nWords rT.pos
        if !rU.ok || !Nat.blt rU.val lvls.size then ⟨false, (d, acc), rU.pos⟩
        else
          let (d1, id) := d.mkSort (lvls.getD rU.val 0)
          if id == notFound32 then ⟨false, (d1, acc), rU.pos⟩
          else cfkReadDualArenaExprsGo ctx ws nWords lvls rem rU.pos d1 (acc.push id)
      | 3 =>
        let rK := cfkReadKey ws nWords rT.pos
        if !rK.ok then ⟨false, (d, acc), rK.pos⟩
        else
          let rN := cfkReadNat ws nWords rK.pos
          if !rN.ok || !Nat.ble rN.val (nWords - rN.pos) then ⟨false, (d, acc), rN.pos⟩
          else
            let rUs := cfkReadLevelArenaIdsGo ws nWords lvls rN.val rN.pos (Array.emptyWithCapacity rN.val)
            if !rUs.ok then ⟨false, (d, acc), rUs.pos⟩
            else
              let (d1, id) := d.mkConst (ctx.internKey rK.val) rUs.val
              if id == notFound32 then ⟨false, (d1, acc), rUs.pos⟩
              else cfkReadDualArenaExprsGo ctx ws nWords lvls rem rUs.pos d1 (acc.push id)
      | 4 =>
        let rF := cfkReadNat ws nWords rT.pos
        let rA := cfkReadNat ws nWords rF.pos
        if !rF.ok || !rA.ok || !Nat.blt rF.val acc.size || !Nat.blt rA.val acc.size then
          ⟨false, (d, acc), rA.pos⟩
        else
          let (d1, id) := d.mkApp (acc.getD rF.val 0) (acc.getD rA.val 0)
          if id == notFound32 then ⟨false, (d1, acc), rA.pos⟩
          else cfkReadDualArenaExprsGo ctx ws nWords lvls rem rA.pos d1 (acc.push id)
      | 5 =>
        let rTy := cfkReadNat ws nWords rT.pos
        let rB := cfkReadNat ws nWords rTy.pos
        if !rTy.ok || !rB.ok || !Nat.blt rTy.val acc.size || !Nat.blt rB.val acc.size then
          ⟨false, (d, acc), rB.pos⟩
        else
          let rBm := cfkReadBinderMeta ws nWords rB.pos
          if !rBm.ok then ⟨false, (d, acc), rBm.pos⟩
          else
            let (d1, id) := d.mkLam (acc.getD rTy.val 0) (acc.getD rB.val 0) rBm.val
            if id == notFound32 then ⟨false, (d1, acc), rBm.pos⟩
            else cfkReadDualArenaExprsGo ctx ws nWords lvls rem rBm.pos d1 (acc.push id)
      | 6 =>
        let rTy := cfkReadNat ws nWords rT.pos
        let rB := cfkReadNat ws nWords rTy.pos
        if !rTy.ok || !rB.ok || !Nat.blt rTy.val acc.size || !Nat.blt rB.val acc.size then
          ⟨false, (d, acc), rB.pos⟩
        else
          let rBm := cfkReadBinderMeta ws nWords rB.pos
          if !rBm.ok then ⟨false, (d, acc), rBm.pos⟩
          else
            let (d1, id) := d.mkForallE (acc.getD rTy.val 0) (acc.getD rB.val 0) rBm.val
            if id == notFound32 then ⟨false, (d1, acc), rBm.pos⟩
            else cfkReadDualArenaExprsGo ctx ws nWords lvls rem rBm.pos d1 (acc.push id)
      | 7 =>
        let rTy := cfkReadNat ws nWords rT.pos
        let rV := cfkReadNat ws nWords rTy.pos
        let rB := cfkReadNat ws nWords rV.pos
        if !rTy.ok || !rV.ok || !rB.ok ||
            !Nat.blt rTy.val acc.size || !Nat.blt rV.val acc.size || !Nat.blt rB.val acc.size then
          ⟨false, (d, acc), rB.pos⟩
        else
          let rLm := cfkReadLetMeta ws nWords rB.pos
          if !rLm.ok then ⟨false, (d, acc), rLm.pos⟩
          else
            let (d1, id) := d.mkLetE (acc.getD rTy.val 0) (acc.getD rV.val 0) (acc.getD rB.val 0) rLm.val
            if id == notFound32 then ⟨false, (d1, acc), rLm.pos⟩
            else cfkReadDualArenaExprsGo ctx ws nWords lvls rem rLm.pos d1 (acc.push id)
      | 8 =>
        let rN := cfkReadBigNat ws nWords rT.pos
        if !rN.ok then ⟨false, (d, acc), rN.pos⟩
        else
          let (d1, id) := d.mkNatLit rN.val
          if id == notFound32 then ⟨false, (d1, acc), rN.pos⟩
          else cfkReadDualArenaExprsGo ctx ws nWords lvls rem rN.pos d1 (acc.push id)
      | 9 =>
        let rLen := cfkReadNat ws nWords rT.pos
        if !rLen.ok || !Nat.ble rLen.val (nWords - rLen.pos) then
          ⟨false, (d, acc), rLen.pos⟩
        else
          let rCs := cfkReadCharListGo ws nWords rLen.val rLen.pos []
          if !rCs.ok then ⟨false, (d, acc), rCs.pos⟩
          else
            let (d1, id) := d.mkStrLit (String.ofList rCs.val)
            if id == notFound32 then ⟨false, (d1, acc), rCs.pos⟩
            else cfkReadDualArenaExprsGo ctx ws nWords lvls rem rCs.pos d1 (acc.push id)
      | 10 =>
        let rS := cfkReadKey ws nWords rT.pos
        if !rS.ok then ⟨false, (d, acc), rS.pos⟩
        else
          let rIdx := cfkReadNat ws nWords rS.pos
          let rSub := cfkReadNat ws nWords rIdx.pos
          if !rIdx.ok || !rSub.ok || !Nat.blt rSub.val acc.size then
            ⟨false, (d, acc), rSub.pos⟩
          else
            let (d1, id) := d.mkProj (ctx.internKey rS.val) rIdx.val (acc.getD rSub.val 0)
            if id == notFound32 then ⟨false, (d1, acc), rSub.pos⟩
            else cfkReadDualArenaExprsGo ctx ws nWords lvls rem rSub.pos d1 (acc.push id)
      | _ => ⟨false, (d, acc), rT.pos⟩

/-- Decode a `CFK1` chunk's level and expression tables straight into a hash-consed SoA
`DualArena .anon` (header validated: `cfk1Magic`, `byteLen % 4 = 0`, bounds checked). -/
def cfkReadDualArena (ctx : FinalHEnv .anon) (words : Array UInt32) (byteLen : Nat) :
    CfkDualArenaRes :=
  let d0 := DualArena.ofEmpty (md := .anon) 64
  let nWords := byteLen / 4
  if Nat.blt nWords 3 || !Nat.beq (byteLen % 4) 0 || Nat.blt words.size nWords then
    ⟨false, d0, #[], #[], 0⟩
  else if words.getD 0 (0 : UInt32) != cfk1Magic then
    ⟨false, d0, #[], #[], 0⟩
  else
    let rNL := cfkReadNat words nWords 3
    if !rNL.ok || !Nat.ble rNL.val (nWords - rNL.pos) then
      ⟨false, d0, #[], #[], rNL.pos⟩
    else
      let rLvls := cfkReadLevelArenaGo words nWords rNL.val rNL.pos d0 (Array.emptyWithCapacity rNL.val)
      if !rLvls.ok then
        ⟨false, rLvls.val.1, rLvls.val.2, #[], rLvls.pos⟩
      else
        let rNE := cfkReadNat words nWords rLvls.pos
        if !rNE.ok || !Nat.ble rNE.val (nWords - rNE.pos) then
          ⟨false, rLvls.val.1, rLvls.val.2, #[], rNE.pos⟩
        else
          let rEs := cfkReadDualArenaExprsGo ctx words nWords rLvls.val.2 rNE.val rNE.pos
            rLvls.val.1 (Array.emptyWithCapacity rNE.val)
          ⟨rEs.ok, rEs.val.1, rLvls.val.2, rEs.val.2, rEs.pos⟩

/-! ## The 7 Exported Placed ABI Roots -/

/-- Root 1: allocate an empty `PhaseAEnv` sized for `capHint` constants. -/
def nativeEnvEmpty (capHint : Nat) : PhaseAEnv :=
  let cap := FinalHEnv.nextPow2Loop 26 (capHint * 2 + 16) 256
  let small := Nat.ble capHint 64
  let indCache :=
    if small then CheckCache.empty 256 512 512 128
    else CheckCache.empty 8192 16384 16384 4096
  let lc := LiftCache.empty (if small then 256 else 4096)
  let uc := UnliftCache.empty (if small then 256 else 4096)
  ⟨FinalHEnv.empty cap true, 0, 0, KeyTrie.empty, [], Array.emptyWithCapacity capHint,
   indCache, lc, uc, false⟩

/-- Pre-decoded `CFK1` chunk produced by `nativeDecodeChunk` (parallelizable across
CPU cores with zero dependency on `PhaseAEnv`), retaining only the compact evidence
and declaration tail (`tailWords`) plus the decoded `lvls` and `hExprs` tables. -/
structure DecodedCfkChunk where
  ok        : Bool
  declCount : Nat
  taskCount : Nat
  nWords    : Nat
  tailWords : Array UInt32
  lvls      : Array Level
  hExprs    : Array (HExpr .anon)

/-- Cold failure value for `nativeDecodeChunk`. -/
@[noinline] def cfkFailDecodedChunk : DecodedCfkChunk :=
  ⟨false, 0, 0, 0, #[], #[], #[]⟩

instance : Inhabited DecodedCfkChunk := ⟨cfkFailDecodedChunk⟩

/-- Pure-total IxCC-compatible `UInt32` slice `ws[pos .. pos + rem)` (zero `USize`). -/
def cfkSliceU32Go (ws : Array UInt32) : Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, acc => acc
  | rem + 1, pos, acc =>
    cfkSliceU32Go ws rem (pos + 1) (acc.push (ws.getD pos (0 : UInt32)))

/-- Parallelizable front half of `CFK1` Phase-A ingestion: validates the chunk header
and bounds, decodes `lvls` and `hExprs` with zero `PhaseAEnv` dependency, and slices
only the compact evidence/declaration tail into `tailWords` so the full chunk buffer
can be dropped immediately. -/
def nativeDecodeChunk (words : Array UInt32) (byteLen : Nat) : DecodedCfkChunk :=
  let nWords := byteLen / 4
  if Nat.blt nWords 3 || !Nat.beq (byteLen % 4) 0 || Nat.blt words.size nWords then
    cfkFailDecodedChunk
  else
    let magic := words.getD 0 (0 : UInt32)
    if magic != cfk1Magic then cfkFailDecodedChunk
    else
      let declCount := (words.getD 1 (0 : UInt32)).toNat
      let taskCount := (words.getD 2 (0 : UInt32)).toNat
      -- Full-declaration `CFK1` payload:
      -- `numLevels`, levels, `numExprs`, exprs, `numEvEntries`, evidences, `declCount` decls
      let rNL := cfkReadNat words nWords 3
      if !rNL.ok || !Nat.ble rNL.val (nWords - rNL.pos) then cfkFailDecodedChunk
      else
        let rLvls := cfkReadLevelTableGo words nWords rNL.val rNL.pos
          (Array.emptyWithCapacity rNL.val)
        if !rLvls.ok then cfkFailDecodedChunk
        else
          let rNE := cfkReadNat words nWords rLvls.pos
          if !rNE.ok || !Nat.ble rNE.val (nWords - rNE.pos) then cfkFailDecodedChunk
          else
            let rHExprs := cfkReadHExprTableGo words nWords rLvls.val rNE.val rNE.pos
              (Array.emptyWithCapacity rNE.val)
            if !rHExprs.ok then cfkFailDecodedChunk
            else
              let tailLen := nWords - rHExprs.pos
              let tailWords := cfkSliceU32Go words tailLen rHExprs.pos
                (Array.emptyWithCapacity tailLen)
              ⟨true, declCount, taskCount, tailLen, tailWords, rLvls.val, rHExprs.val⟩

/-- Serial installation half of `CFK1` Phase-A ingestion: decodes evidences and
declarations from a pre-decoded `DecodedCfkChunk` into `env`, synchronously checking
non-parallel declarations via `checkDeclNativeSeq` and queueing verified-hint Phase-B
tasks. -/
def nativeInstallDecodedChunk (env : PhaseAEnv) (chunk : DecodedCfkChunk) : PhaseAEnv :=
  match env, chunk with
  | ⟨ctx, limit, natOpCount, indTrie, ev, tasks, indCache, lc, uc, failed⟩,
    ⟨ok, declCount, taskCount, nWords, tailWords, lvls, hExprs⟩ =>
    if failed || !ok then cfkFailEnv
    else
      let rNEv := cfkReadNat tailWords nWords 0
      if !rNEv.ok || !Nat.ble rNEv.val (nWords - rNEv.pos) then
        cfkFailEnv
      else
        let nExprs := hExprs.size
        let decUcCap :=
          if Nat.ble nExprs 64 then 64
          else if Nat.ble nExprs 512 then 512
          else if Nat.ble nExprs 4096 then 2048
          else 4096
        let rEv := cfkReadEvidencesGo tailWords nWords hExprs rNEv.val rNEv.pos ev
          (UnliftCache.empty decUcCap)
        if !rEv.ok then cfkFailEnv
        else
          let prevTasks := tasks.size
          let w0 : CfkPhaseAWork :=
            ⟨true, ctx, limit, natOpCount, indTrie, tasks, indCache, lc, uc, rEv.uc, rEv.pos⟩
          match cfkProcessDeclsGo tailWords nWords lvls hExprs rEv.val declCount w0 with
          | ⟨ok1, ctx1, limit1, natOpCount1, indTrie1, tasks1, cache1, lc1, uc1, _, pos1⟩ =>
            if !ok1 || !Nat.beq pos1 nWords ||
                !Nat.beq (tasks1.size - prevTasks) taskCount then
              cfkFailEnv
            else
              ⟨ctx1.refreshCaps limit1, limit1, natOpCount1, indTrie1, rEv.val, tasks1,
               cache1, lc1, uc1, false⟩

/-- Root 2: decode one full-declaration `CFK1` `Array UInt32` chunk (`byteLen` valid bytes),
synchronously verify all non-parallel declarations in Phase A via `checkDeclNativeSeq`,
and queue verified-hint parallel Phase-B tasks into `env`. Always runs full `CFK1` decoding
(zero in-band test shortcut). -/
def nativeEnvAddBatch (env : PhaseAEnv) (words : Array UInt32) (byteLen : Nat) : PhaseAEnv :=
  if env.failed then cfkFailEnv
  else nativeInstallDecodedChunk env (nativeDecodeChunk words byteLen)

/-- Construct the step-exact Phase-B view of `ctx` matching the capabilities and
`natOp` availability recorded when `t` was queued (zero allocation when equal). -/
@[inline] def cfTaskCtx {md : Mode} (ctx : FinalHEnv md) (envNatOpCount : Nat)
    (t : HDeclTask md) : FinalHEnv md :=
  let effNatOps := ctx.natOps && Nat.beq t.natOpCount envNatOpCount
  if boolEqFO ctx.hasNat t.hasNat && boolEqFO ctx.hasStr t.hasStr &&
      boolEqFO ctx.hasPUnit t.hasPUnit && boolEqFO ctx.natOps effNatOps then
    ctx
  else
    { ctx with hasNat := t.hasNat, hasStr := t.hasStr,
               hasPUnit := t.hasPUnit, natOps := effNatOps }

/-- Result returned by `nativeCheckBatchCached`, threading the worker's
persistent `WorkerCache` back to the host across Phase-B slices so IxCC does not
run `rt_dec(cache)` at every slice boundary. -/
structure WorkerBatchRes where
  result : Nat
  cache  : WorkerCache .anon

def checkBatchLoop (ctx : FinalHEnv .anon) (envNatOpCount : Nat)
    (tasks : Array (HDeclTask .anon)) (fuel : Nat) (hi : Nat) :
    Nat → Nat → Nat → WorkerCache .anon → Nat
  | 0, _, checked, _ => checked
  | rem + 1, i, checked, wc =>
    if Nat.ble hi i then checked
    else
      let t := tasks.getD i default
      let taskCtx := cfTaskCtx ctx envNatOpCount t
      let cIn := if Nat.ble wc.limit t.limit then wc.cache else CheckCache.empty 16384 32768 32768 8192
      match t with
      | .valTask isThm checkValEq preAnn valPreAnn chkTyRes chkValRes tLim _ _ _ _ lps tyH valH expTyH expValH =>
        match checkHDeclPairCachedExpected fuel preAnn valPreAnn chkTyRes chkValRes isThm checkValEq
            taskCtx tLim lps tyH valH expTyH expValH cIn with
        | .ok true c1 =>
          checkBatchLoop ctx envNatOpCount tasks fuel hi rem (i + 1) (checked + 1) ⟨c1, tLim⟩
        | .ok false _ => cfCheckErrBit + i
        | .err => cfCheckErrBit + i
      | .indTask tLim _ _ _ _ nP indTrie block plannedAdded =>
        match checkIndBlockTaskCached taskCtx tLim nP indTrie block plannedAdded cIn with
        | .ok true c1 =>
          checkBatchLoop ctx envNatOpCount tasks fuel hi rem (i + 1) (checked + 1) ⟨c1, tLim⟩
        | .ok false _ => cfCheckErrBit + i
        | .err => cfCheckErrBit + i

def checkBatchLoopKeep (ctx : FinalHEnv .anon) (envNatOpCount : Nat)
    (tasks : Array (HDeclTask .anon)) (fuel : Nat) (hi : Nat) :
    Nat → Nat → Nat → WorkerCache .anon → WorkerBatchRes
  | 0, _, checked, wc => ⟨checked, wc⟩
  | rem + 1, i, checked, wc =>
    if Nat.ble hi i then ⟨checked, wc⟩
    else
      let t := tasks.getD i default
      let taskCtx := cfTaskCtx ctx envNatOpCount t
      let cIn := if Nat.ble wc.limit t.limit then wc.cache else CheckCache.empty 16384 32768 32768 8192
      match t with
      | .valTask isThm checkValEq preAnn valPreAnn chkTyRes chkValRes tLim _ _ _ _ lps tyH valH expTyH expValH =>
        match checkHDeclPairCachedExpected fuel preAnn valPreAnn chkTyRes chkValRes isThm checkValEq
            taskCtx tLim lps tyH valH expTyH expValH cIn with
        | .ok true c1 =>
          checkBatchLoopKeep ctx envNatOpCount tasks fuel hi rem (i + 1) (checked + 1) ⟨c1, tLim⟩
        | .ok false c1 => ⟨cfCheckErrBit + i, ⟨c1, tLim⟩⟩
        | .err => ⟨cfCheckErrBit + i, ⟨CheckCache.empty 8 8 8 8, 0⟩⟩
      | .indTask tLim _ _ _ _ nP indTrie block plannedAdded =>
        match checkIndBlockTaskCached taskCtx tLim nP indTrie block plannedAdded cIn with
        | .ok true c1 =>
          checkBatchLoopKeep ctx envNatOpCount tasks fuel hi rem (i + 1) (checked + 1) ⟨c1, tLim⟩
        | .ok false c1 => ⟨cfCheckErrBit + i, ⟨c1, tLim⟩⟩
        | .err => ⟨cfCheckErrBit + i, ⟨CheckCache.empty 8 8 8 8, 0⟩⟩

/-- Root 3: verify tasks `[lo, hi)` over `mprotect(PROT_READ)`-sealed `env` using one
warm thread-local `WorkerCache`. Returns `hi - lo` on 100% accept, or
`0x80000000 + failedIdx` on first rejection/error. -/
def nativeCheckBatch (env : PhaseAEnv) (lo : Nat) (hi : Nat) (fuel : Nat) : Nat :=
  if env.failed then cfCheckErrBit
  else
    let hiClamped := if Nat.ble env.tasks.size hi then env.tasks.size else hi
    if Nat.ble hiClamped lo then 0
    else
      let count := hiClamped - lo
      -- Scale worker cache cleanly: compact for tiny `--verify-mprotect` batches,
      -- full-sized for real 256+ declaration Mathlib/InitStd slices.
      let cache :=
        if Nat.ble count 8 then
          CheckCache.empty 256 512 512 128
        else
          CheckCache.empty 16384 32768 32768 8192
      checkBatchLoop env.ctx env.natOpCount env.tasks fuel hiClamped count lo 0 ⟨cache, 0⟩

/-- Root 5: allocate a persistent per-worker Phase-B `WorkerCache` (`small = 0` for
full Mathlib/InitStd slices, non-zero for tiny `--verify-mprotect` batches). -/
def nativeWorkerCacheEmpty (small : Nat) : WorkerCache .anon :=
  if Nat.beq small 0 then
    ⟨CheckCache.empty 16384 32768 32768 8192, 0⟩
  else
    ⟨CheckCache.empty 256 512 512 128, 0⟩

/-- Root 6: verify tasks `[lo, hi)` over `mprotect(PROT_READ)`-sealed `env`,
threading a persistent worker-local `WorkerCache` across slices and returning
`⟨result, wc'⟩` without per-slice `rt_dec(cache)` teardown. -/
def nativeCheckBatchCached (env : PhaseAEnv) (cache : WorkerCache .anon)
    (lo : Nat) (hi : Nat) (fuel : Nat) : WorkerBatchRes :=
  if env.failed then ⟨cfCheckErrBit, cache⟩
  else
    let hiClamped := if Nat.ble env.tasks.size hi then env.tasks.size else hi
    if Nat.ble hiClamped lo then ⟨0, cache⟩
    else
      checkBatchLoopKeep env.ctx env.natOpCount env.tasks fuel hiClamped (hiClamped - lo) lo 0 cache

/-- Root 7: return the exact number of Phase-B tasks queued in `env`, or
`cfCheckErrBit` if `env.failed = true`. -/
def nativeEnvTaskCount (env : PhaseAEnv) : Nat :=
  if env.failed then cfCheckErrBit else env.tasks.size

/-- Genuine full `CFK1` chunk for `nativeSelfTest`:
- `valid = 1`: `mode = 2` polymorphic identity `∀ (A : Prop), A → A := λ (A : Prop) (x : A), x`
- `valid = 0`: `mode = 1` adversarial ill-typed `Prop : Prop := Prop` (must reject in Phase B!) -/
def cfSelfTestChunk (valid : UInt32) : Array UInt32 :=
  if valid == (1 : UInt32) then
    let w := Array.emptyWithCapacity 52
    let w := (((((w.push cfk1Magic).push 1).push 1).push 1).push 0).push 7
    let w := (((((((w.push 2).push 0).push 0).push 0).push 0).push 1).push 6).push 1
    let w := (((((((w.push 2).push 0).push 6).push 0).push 3).push 0).push 5).push 1
    let w := (((((((w.push 1).push 0).push 5).push 0).push 5).push 0).push 0).push 0
    let w := (((((((w.push 2).push 0).push 0).push 0).push 0).push 0).push 0).push 0
    let w := (((((((w.push 0).push 0).push 0).push 0).push 0).push 0).push 0).push 0
    let w := (((((w.push 0).push 0).push 0).push 4).push 6).push 1
    w
  else
    let w := Array.emptyWithCapacity 34
    let w := (((((w.push cfk1Magic).push 1).push 1).push 1).push 0).push 1
    let w := ((((((w.push 2).push 0).push 0).push 0).push 1).push 0).push 0
    let w := (((((((w.push 0).push 0).push 0).push 0).push 0).push 0).push 0).push 0
    let w := (((((((w.push 0).push 0).push 0).push 0).push 0).push 0).push 0).push 0
    let w := ((((w.push 0).push 0).push 1).push 0).push 0
    w

/-- Root 4: standalone grounded `Nat → Nat` self-test exercising the full Phase-A `CFK1`
decoder + Phase-B `nativeCheckBatch` pipeline (zero shortcut):
- `caseId = 0`: valid polymorphic identity check → `1`
- `caseId = 1`: adversarial ill-typed check (`Prop : Prop := Prop`) → `0` (must reject!)
- `caseId = 2`: corrupt `CFK1` magic check → `1` (must flag `env.failed = true`) -/
def nativeSelfTest (caseId : Nat) : Nat :=
  let fuel : Nat := 100000
  if Nat.beq caseId 0 then
    let env0 := nativeEnvEmpty 16
    let env1 := nativeEnvAddBatch env0 (cfSelfTestChunk 1) 208
    let r := nativeCheckBatch env1 0 1 fuel
    if Nat.beq r 1 then 1 else 0
  else if Nat.beq caseId 1 then
    let env0 := nativeEnvEmpty 16
    let env1 := nativeEnvAddBatch env0 (cfSelfTestChunk 0) 136
    let r := nativeCheckBatch env1 0 1 fuel
    if Nat.ble cfCheckErrBit r then 0 else 1
  else
    let env0 := nativeEnvEmpty 16
    let bad := (((Array.emptyWithCapacity 4).push (0xDEADBEEF : UInt32)).push 1).push 1 |>.push 1
    let env1 := nativeEnvAddBatch env0 bad 16
    if env1.failed then 1 else 0

end Ix.Kernel
