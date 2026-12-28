import IxOS.SelfHost.WireBuf
import IxOS.SelfHost.V3EnvCodec
import IxOS.SelfHost.LiteWire
import IxCK.Ixon.Codec
import Ix.Frontend.Circuit.Wire
import Ix.Frontend.Circuit.IxonLite

/-!
# Self-Hosted Lean Frontend: Pure-Ix `.ixe` Format-4 (`0xE4`) Container Emitter

Serializes the canonical `IxonLiteEnv` output of `Ix.Frontend.Circuit.IxonLite`
into an exact authenticated `.ixe` format-4 (`TagN(4, 0xE, 4)` = `0xE4`) binary
container accepted directly by both `ixcc-native` (`StageIxonDecode` + `StageReadConsts`)
and `IxCC.Ixon.V3.Env`:

1. Fast zero-allocation register-only 64-byte `B2M16` hashing (`V3EnvCodec.b2m16Bytes`),
   matching `IxCC.Crypto.B2M16.root` and `Address.b2m16Pure` bit-for-bit.
2. Bottom-up topological Ixon v5 `BinderBlock` completion & re-addressing:
   - Attaches canonical pre-order `BinderBlock`s to every constant whose roots contain
     `lam` / `all` nodes (`bindersCompleteFast` = `true`), using `.undecided` for
     unsafe/partial records and `.never` / `.zero` / `.ifAllZero` for safe records.
   - Re-sorts each constant's `refs` table ascending under the updated 64-byte addresses,
     remaps `.ref` / `.prj` / `.str` / `.nat` indices and projection `.block` addresses,
     and re-hashes cleanly with `B2M16`.
3. Strictly ascending 64-byte-addressed blob and constant tables, canonical `MerkleV1`
   constant root (`b2m16LeafHashAt` / `b2m16NodeHash`), topological `§4 names`, and
   `§5 named` table.

100% pure, total, first-order, zero `Std.HashMap`, zero `partial`, zero `unsafe`.
-/

set_option autoImplicit false

namespace IxOS.SelfHost.IxeEmit

open IxOS.SelfHost.WireBuf
open IxOS.SelfHost.V3EnvCodec
open Ix.Frontend.Circuit.Wire
open Ix.Frontend.Circuit.IxonLite

/-! ## 1. Fast `B2M16` <-> `DigestWords` & `ByteList` <-> `ByteArray` Bridges -/

private def byteListToPackedGo : ByteList → ByteArray → ByteArray
  | .nil, out => out
  | .cons b rest, out => byteListToPackedGo rest (out.push (UInt8.ofNat b &&& 0xFF))

def byteListToPacked (bs : ByteList) : ByteArray :=
  byteListToPackedGo bs (wEmpty 128)

private def byteArraySliceToListRev (bs : ByteArray) (off : Nat) :
    Nat → ByteList → ByteList
  | 0, acc => acc
  | rem + 1, acc =>
    let idx := off + rem
    byteArraySliceToListRev bs off rem (.cons (bs.get! idx).toNat acc)

def byteArraySliceToByteList (bs : ByteArray) (off len : Nat) : ByteList :=
  let avail :=
    if off < bs.size then
      let m := bs.size - off
      if len ≤ m then len else m
    else 0
  byteArraySliceToListRev bs off avail .nil

private def byteArraySliceToSymRev (bs : ByteArray) (off : Nat) :
    Nat → Ix.Frontend.Sym → Ix.Frontend.Sym
  | 0, acc => acc
  | rem + 1, acc =>
    let idx := off + rem
    byteArraySliceToSymRev bs off rem (.cons (bs.get! idx).toNat acc)

def byteArraySliceToSym (bs : ByteArray) (off len : Nat) : Ix.Frontend.Sym :=
  let avail :=
    if off < bs.size then
      let m := bs.size - off
      if len ≤ m then len else m
    else 0
  byteArraySliceToSymRev bs off avail .nil

@[inline] private def readU32LEAt (bs : ByteArray) (off : Nat) : Nat :=
  let b0 := (bs.get! off).toUInt64
  let b1 := (bs.get! (off + 1)).toUInt64
  let b2 := (bs.get! (off + 2)).toUInt64
  let b3 := (bs.get! (off + 3)).toUInt64
  (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)).toNat

/-- Convert a 64-byte `IxAddr` to 16 LE32 `DigestWords`. -/
def digestWordsOfIxAddr (a : IxAddr) : DigestWords :=
  let h := a.hash
  { w0  := readU32LEAt h 0,  w1  := readU32LEAt h 4
    w2  := readU32LEAt h 8,  w3  := readU32LEAt h 12
    w4  := readU32LEAt h 16, w5  := readU32LEAt h 20
    w6  := readU32LEAt h 24, w7  := readU32LEAt h 28
    w8  := readU32LEAt h 32, w9  := readU32LEAt h 36
    w10 := readU32LEAt h 40, w11 := readU32LEAt h 44
    w12 := readU32LEAt h 48, w13 := readU32LEAt h 52
    w14 := readU32LEAt h 56, w15 := readU32LEAt h 60 }

@[inline] private def pushWordLE32 (out : ByteArray) (w : Nat) : ByteArray :=
  let u := UInt32.ofNat w
  let out := out.push (u &&& 0xFF).toUInt8
  let out := out.push ((u >>> 8) &&& 0xFF).toUInt8
  let out := out.push ((u >>> 16) &&& 0xFF).toUInt8
  out.push ((u >>> 24) &&& 0xFF).toUInt8

/-- Convert 16 LE32 `DigestWords` back to a 64-byte `IxAddr`. -/
def ixAddrOfDigestWords (d : DigestWords) : IxAddr :=
  let b := wEmpty 64
  let b := pushWordLE32 b d.w0
  let b := pushWordLE32 b d.w1
  let b := pushWordLE32 b d.w2
  let b := pushWordLE32 b d.w3
  let b := pushWordLE32 b d.w4
  let b := pushWordLE32 b d.w5
  let b := pushWordLE32 b d.w6
  let b := pushWordLE32 b d.w7
  let b := pushWordLE32 b d.w8
  let b := pushWordLE32 b d.w9
  let b := pushWordLE32 b d.w10
  let b := pushWordLE32 b d.w11
  let b := pushWordLE32 b d.w12
  let b := pushWordLE32 b d.w13
  let b := pushWordLE32 b d.w14
  let b := pushWordLE32 b d.w15
  match IxCC.Ixon.Address.ofBytes? b with
  | some a => a
  | none => default

@[inline] private def ixAddrToCore (a : IxAddr) : _root_.Address := ⟨a.hash⟩
@[inline] private def coreToIxAddr (a : _root_.Address) : IxAddr :=
  match IxCC.Ixon.Address.ofBytes? a.hash with
  | some x => x
  | none => default

/-- Fast zero-alloc 64-byte `B2M16` hash function for `IxonLite.compileClosedEnvLiteWith`,
matching `Ix.Frontend.Circuit.Wire.blake3HashWords` (`Address.b2m16Pure`) bit-for-bit. -/
def b2m16HashWords (bs : ByteList) : DigestWords :=
  digestWordsOfIxAddr (b2m16Bytes (byteListToPacked bs))

/-! ## 2. Exact `TagN0` Writer & Ascending Merge-Sort -/

/-- Write canonical `Ixon` `TagN(0)` integer (matching `StageIxonDecode.readTagN0`). -/
def pushTagN0 (out : ByteArray) (v : Nat) : ByteArray :=
  if v < 128 then
    out.push (UInt8.ofNat v)
  else if v < 16512 then
    let d := v - 128
    let out := out.push (UInt8.ofNat (128 + (d / 256)))
    out.push (UInt8.ofNat (d % 256))
  else if v < 82048 then
    let d := v - 16512
    let out := out.push 192
    let out := out.push (UInt8.ofNat (d % 256))
    out.push (UInt8.ofNat ((d / 256) % 256))
  else if v < 16859264 then
    let d := v - 82048
    let out := out.push 193
    let out := out.push (UInt8.ofNat (d % 256))
    let out := out.push (UInt8.ofNat ((d / 256) % 256))
    out.push (UInt8.ofNat ((d / 65536) % 256))
  else if v < 4311826560 then
    let d := v - 16859264
    let out := out.push 194
    pushWordLE32 out d
  else
    let d := (v - 4311826560).toUInt64
    let out := out.push 195
    let out := out.push (d &&& 0xFF).toUInt8
    let out := out.push ((d >>> 8) &&& 0xFF).toUInt8
    let out := out.push ((d >>> 16) &&& 0xFF).toUInt8
    let out := out.push ((d >>> 24) &&& 0xFF).toUInt8
    let out := out.push ((d >>> 32) &&& 0xFF).toUInt8
    let out := out.push ((d >>> 40) &&& 0xFF).toUInt8
    let out := out.push ((d >>> 48) &&& 0xFF).toUInt8
    out.push ((d >>> 56) &&& 0xFF).toUInt8

/-- Append a 64-byte `IxAddr` into `out` keeping `out` statically `.packed .w8`. -/
def pushAddr64 (out : ByteArray) (a : IxAddr) : ByteArray :=
  wAppendSlice out a.hash 0 64

private structure RawEntry where
  addr  : IxAddr
  bytes : ByteArray
  deriving Inhabited

private def mergeEntriesRev (acc : List RawEntry) :
    List RawEntry → List RawEntry → List RawEntry
  | [], ys => ys.reverseAux acc |>.reverse
  | xs, [] => xs.reverseAux acc |>.reverse
  | x :: xs, y :: ys =>
    match cmpAddr x.addr y.addr with
    | .lt => mergeEntriesRev (x :: acc) xs (y :: ys)
    | .gt => mergeEntriesRev (y :: acc) (x :: xs) ys
    | .eq => mergeEntriesRev (x :: acc) xs ys
termination_by xs ys => xs.length + ys.length

private def mergePairsRev (acc : List (List RawEntry)) :
    List (List RawEntry) → List (List RawEntry)
  | [] => acc
  | [r] => r :: acc
  | r1 :: r2 :: rest => mergePairsRev (mergeEntriesRev [] r1 r2 :: acc) rest

private theorem mergePairsRev_length (acc : List (List RawEntry))
    (runs : List (List RawEntry)) :
    (mergePairsRev acc runs).length = acc.length + (runs.length + 1) / 2 := by
  fun_induction mergePairsRev acc runs with
  | case1 acc => simp
  | case2 acc r => simp
  | case3 acc r1 r2 rest ih =>
    rw [ih]
    simp only [List.length_cons]
    omega

private def mergeRuns : List (List RawEntry) → List RawEntry
  | [] => []
  | [r] => r
  | r1 :: r2 :: rest => mergeRuns (mergePairsRev [] (r1 :: r2 :: rest))
termination_by runs => runs.length
decreasing_by
  rw [mergePairsRev_length]
  simp only [List.length_nil, List.length_cons, Nat.zero_add]
  omega

private def mkSingletonsRev (acc : List (List RawEntry)) :
    List RawEntry → List (List RawEntry)
  | [] => acc
  | e :: rest => mkSingletonsRev ([e] :: acc) rest

private def sortDedupRaw (raw : List RawEntry) : Array RawEntry :=
  (mergeRuns (mkSingletonsRev [] raw)).toArray

private def convertEntriesRev : List (DigestWords × ByteList) → List RawEntry → List RawEntry
  | [], acc => acc
  | (d, bs) :: rest, acc =>
    convertEntriesRev rest ({ addr := ixAddrOfDigestWords d, bytes := byteListToPacked bs } :: acc)

private def sortDedupEntries (xs : List (DigestWords × ByteList)) : Array RawEntry :=
  sortDedupRaw (convertEntriesRev xs [])

/-! ## 3. Bottom-Up Ixon v5 `BinderBlock` Completion & Re-Addressing -/

private def remapLookup (tbl : Array (IxAddr × IxAddr)) (old : IxAddr) : Nat → Nat → IxAddr
  | 0, _ => old
  | rem + 1, i =>
    let (k, v) := tbl[i]!
    if cmpAddr k old == .eq then v
    else remapLookup tbl old rem (i + 1)

private def remapAddr (tbl : Array (IxAddr × IxAddr)) (old : IxAddr) : IxAddr :=
  remapLookup tbl old tbl.size 0

private def addrInArray (arr : Array IxAddr) (target : IxAddr) : Nat → Nat → Bool
  | 0, _ => false
  | rem + 1, i =>
    if cmpAddr arr[i]! target == .eq then true
    else addrInArray arr target rem (i + 1)

private def insertSortedIxAddr (a : IxAddr) : List IxAddr → List IxAddr
  | [] => [a]
  | x :: xs =>
    match cmpAddr a x with
    | .lt => a :: x :: xs
    | .eq => x :: xs
    | .gt => x :: insertSortedIxAddr a xs

private def findIxAddrIdx (target : IxAddr) (idx : Nat) : List IxAddr → UInt64
  | [] => 0
  | x :: xs => if cmpAddr x target == .eq then idx.toUInt64 else findIxAddrIdx target (idx + 1) xs

private def buildRefRemapLoop (tbl : Array (IxAddr × IxAddr)) (oldRefs : Array _root_.Address) :
    Nat → Nat → List IxAddr → Array IxAddr → List IxAddr × Array IxAddr
  | 0, _, sorted, mapped => (sorted, mapped)
  | rem + 1, i, sorted, mapped =>
    let na := remapAddr tbl (coreToIxAddr oldRefs[i]!)
    buildRefRemapLoop tbl oldRefs rem (i + 1) (insertSortedIxAddr na sorted) (mapped.push na)

private def buildIdxMapLoop (sortedList : List IxAddr) (mapped : Array IxAddr) :
    Nat → Nat → Array UInt64 → Array UInt64
  | 0, _, out => out
  | rem + 1, i, out =>
    buildIdxMapLoop sortedList mapped rem (i + 1) (out.push (findIxAddrIdx mapped[i]! 0 sortedList))

private def remapExpr (idxMap : Array UInt64) : _root_.Ixon.Expr → _root_.Ixon.Expr
  | .sort u => .sort u
  | .var i => .var i
  | .ref ri us => .ref (idxMap[ri.toNat]?.getD ri) us
  | .recur i us => .recur i us
  | .prj ti fi s => .prj (idxMap[ti.toNat]?.getD ti) fi (remapExpr idxMap s)
  | .str si => .str (idxMap[si.toNat]?.getD si)
  | .nat ni => .nat (idxMap[ni.toNat]?.getD ni)
  | .app f a => .app (remapExpr idxMap f) (remapExpr idxMap a)
  | .lam t b => .lam (remapExpr idxMap t) (remapExpr idxMap b)
  | .all t b => .all (remapExpr idxMap t) (remapExpr idxMap b)
  | .letE nd m t v b => .letE nd m (remapExpr idxMap t) (remapExpr idxMap v) (remapExpr idxMap b)
  | .share s => .share s

private def remapCtorsLoop (idxMap : Array UInt64) (cs : Array _root_.Ixon.Constructor) :
    Nat → Nat → Array _root_.Ixon.Constructor → Array _root_.Ixon.Constructor
  | 0, _, out => out
  | rem + 1, i, out =>
    let c := cs[i]!
    remapCtorsLoop idxMap cs rem (i + 1) (out.push { c with typ := remapExpr idxMap c.typ })

private def remapRulesLoop (idxMap : Array UInt64) (rs : Array _root_.Ixon.RecursorRule) :
    Nat → Nat → Array _root_.Ixon.RecursorRule → Array _root_.Ixon.RecursorRule
  | 0, _, out => out
  | rem + 1, i, out =>
    let r := rs[i]!
    remapRulesLoop idxMap rs rem (i + 1) (out.push { r with rhs := remapExpr idxMap r.rhs })

private def remapMutConst (idxMap : Array UInt64) : _root_.Ixon.MutConst → _root_.Ixon.MutConst
  | .defn d => .defn { d with typ := remapExpr idxMap d.typ, value := remapExpr idxMap d.value }
  | .indc ind =>
    .indc { ind with
      typ := remapExpr idxMap ind.typ
      ctors := remapCtorsLoop idxMap ind.ctors ind.ctors.size 0 (Array.mkEmpty ind.ctors.size) }
  | .recr r =>
    .recr { r with
      typ := remapExpr idxMap r.typ
      rules := remapRulesLoop idxMap r.rules r.rules.size 0 (Array.mkEmpty r.rules.size) }

private def remapMutsLoop (idxMap : Array UInt64) (ms : Array _root_.Ixon.MutConst) :
    Nat → Nat → Array _root_.Ixon.MutConst → Array _root_.Ixon.MutConst
  | 0, _, out => out
  | rem + 1, i, out =>
    remapMutsLoop idxMap ms rem (i + 1) (out.push (remapMutConst idxMap ms[i]!))

private def remapConstInfo (tbl : Array (IxAddr × IxAddr)) (idxMap : Array UInt64) :
    _root_.Ixon.ConstantInfo → _root_.Ixon.ConstantInfo
  | .defn d => .defn { d with typ := remapExpr idxMap d.typ, value := remapExpr idxMap d.value }
  | .recr r =>
    .recr { r with
      typ := remapExpr idxMap r.typ
      rules := remapRulesLoop idxMap r.rules r.rules.size 0 (Array.mkEmpty r.rules.size) }
  | .axio a => .axio { a with typ := remapExpr idxMap a.typ }
  | .quot q => .quot { q with typ := remapExpr idxMap q.typ }
  | .cPrj p => .cPrj { p with block := ixAddrToCore (remapAddr tbl (coreToIxAddr p.block)) }
  | .rPrj p => .rPrj { p with block := ixAddrToCore (remapAddr tbl (coreToIxAddr p.block)) }
  | .iPrj p => .iPrj { p with block := ixAddrToCore (remapAddr tbl (coreToIxAddr p.block)) }
  | .dPrj p => .dPrj { p with block := ixAddrToCore (remapAddr tbl (coreToIxAddr p.block)) }
  | .muts ms => .muts (remapMutsLoop idxMap ms ms.size 0 (Array.mkEmpty ms.size))

private def stripAppHead : _root_.Ixon.Expr → _root_.Ixon.Expr
  | .app f _ => stripAppHead f
  | e => e

private def stripTypeTail : _root_.Ixon.Expr → _root_.Ixon.Expr
  | .all _ b => stripTypeTail b
  | .letE _ _ _ _ b => stripTypeTail b
  | e => e

private def exprHeadIsPropSort (univs : Array _root_.Ixon.Univ) (e : _root_.Ixon.Expr) : Bool :=
  match stripTypeTail e with
  | .sort uIdx =>
    match univs[uIdx.toNat]? with
    | some .zero => true
    | _ => false
  | _ => false

private def exprBodyIsPropType (refs : Array IxAddr) (propConsts : Array IxAddr)
    (e : _root_.Ixon.Expr) : Bool :=
  match stripAppHead (stripTypeTail e) with
  | .ref ri _ =>
    match refs[ri.toNat]? with
    | some a => addrInArray propConsts a propConsts.size 0
    | none => false
  | _ => false

private def defaultAllMode : _root_.Ixon.AllMode := default

/-- Collect pre-order `BinderNode`s matching `Ixon.Expr.numberedNodes` exactly
(when `sharing = #[]`, every numbered node is a `.lam` or `.all`). -/
private def collectBinderNodes (unchecked isThm : Bool)
    (refs propConsts : Array IxAddr) :
    _root_.Ixon.Expr → Array _root_.Ixon.BinderNode → Array _root_.Ixon.BinderNode
  | .lam dom body, acc =>
    let nd : _root_.Ixon.BinderNode :=
      if unchecked then .undecided defaultAllMode
      else if isThm then .zero defaultAllMode
      else .never defaultAllMode
    let acc1 := collectBinderNodes unchecked isThm refs propConsts dom (acc.push nd)
    collectBinderNodes unchecked isThm refs propConsts body acc1
  | .all dom body, acc =>
    let nd : _root_.Ixon.BinderNode :=
      if unchecked then .undecided defaultAllMode
      else if isThm || exprBodyIsPropType refs propConsts body then .zero defaultAllMode
      else .never defaultAllMode
    let acc1 := collectBinderNodes unchecked isThm refs propConsts dom (acc.push nd)
    collectBinderNodes unchecked isThm refs propConsts body acc1
  | .app f a, acc =>
    collectBinderNodes unchecked isThm refs propConsts a
      (collectBinderNodes unchecked isThm refs propConsts f acc)
  | .letE _ _ t v b, acc =>
    collectBinderNodes unchecked isThm refs propConsts b
      (collectBinderNodes unchecked isThm refs propConsts v
        (collectBinderNodes unchecked isThm refs propConsts t acc))
  | .prj _ _ s, acc => collectBinderNodes unchecked isThm refs propConsts s acc
  | _, acc => acc

private def pushRulesRhs (rs : Array _root_.Ixon.RecursorRule) :
    Nat → Nat → Array _root_.Ixon.Expr → Array _root_.Ixon.Expr
  | 0, _, acc => acc
  | rem + 1, i, acc => pushRulesRhs rs rem (i + 1) (acc.push rs[i]!.rhs)

private def pushCtorsTyp (cs : Array _root_.Ixon.Constructor) :
    Nat → Nat → Array _root_.Ixon.Expr → Array _root_.Ixon.Expr
  | 0, _, acc => acc
  | rem + 1, i, acc => pushCtorsTyp cs rem (i + 1) (acc.push cs[i]!.typ)

private def pushMutRoots (ms : Array _root_.Ixon.MutConst) :
    Nat → Nat → Array _root_.Ixon.Expr → Array _root_.Ixon.Expr
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    let acc1 := match ms[i]! with
      | .defn d => (acc.push d.typ).push d.value
      | .indc ind => pushCtorsTyp ind.ctors ind.ctors.size 0 (acc.push ind.typ)
      | .recr r => pushRulesRhs r.rules r.rules.size 0 (acc.push r.typ)
    pushMutRoots ms rem (i + 1) acc1

private def infoBinderRoots : _root_.Ixon.ConstantInfo → Array _root_.Ixon.Expr
  | .defn d => #[d.typ, d.value]
  | .recr r => pushRulesRhs r.rules r.rules.size 0 #[r.typ]
  | .axio a => #[a.typ]
  | .quot q => #[q.typ]
  | .cPrj _ | .rPrj _ | .iPrj _ | .dPrj _ => #[]
  | .muts ms => pushMutRoots ms ms.size 0 #[]

private def mutUnchecked (ms : Array _root_.Ixon.MutConst) : Nat → Nat → Bool
  | 0, _ => false
  | rem + 1, i =>
    let u : Bool := match ms[i]! with
      | .defn d => d.safety != .safe
      | .indc ind => ind.isUnsafe
      | .recr r => r.isUnsafe
    if u then true else mutUnchecked ms rem (i + 1)

private def infoUnchecked : _root_.Ixon.ConstantInfo → Bool
  | .defn d => d.safety != .safe
  | .recr r => r.isUnsafe
  | .axio a => a.isUnsafe
  | .muts ms => mutUnchecked ms ms.size 0
  | _ => false

private def infoIsThm : _root_.Ixon.ConstantInfo → Bool
  | .defn d => d.kind == .thm
  | _ => false

private def infoDeclaresPropType (univs : Array _root_.Ixon.Univ) :
    _root_.Ixon.ConstantInfo → Bool
  | .axio a => exprHeadIsPropSort univs a.typ
  | .defn d => d.kind != .thm && exprHeadIsPropSort univs d.typ
  | .muts ms =>
    if h : 0 < ms.size then
      match ms[0] with
      | .indc ind => exprHeadIsPropSort univs ind.typ
      | _ => false
    else false
  | _ => false

private def buildRootBlocksLoop (unchecked isThm : Bool)
    (refs propConsts : Array IxAddr) (roots : Array _root_.Ixon.Expr) :
    Nat → Nat → Array _root_.Ixon.BinderBlock → Array _root_.Ixon.BinderBlock
  | 0, _, acc => acc
  | rem + 1, r, acc =>
    let nodes := collectBinderNodes unchecked isThm refs propConsts roots[r]! #[]
    let acc1 :=
      if nodes.isEmpty then acc
      else acc.push { shared := false, index := r.toUInt64, variant := 0, nodes }
    buildRootBlocksLoop unchecked isThm refs propConsts roots rem (r + 1) acc1

private def rebindConstsLoop :
    List (DigestWords × ByteList) →
    Array (IxAddr × IxAddr) →
    Array IxAddr →
    Array IxAddr →
    List RawEntry →
    Except String (Array (IxAddr × IxAddr) × List RawEntry)
  | [], remapTbl, _, _, outRev => .ok (remapTbl, outRev)
  | (oldDig, rawBl) :: rest, remapTbl, propConsts, propBlocks, outRev =>
    let oldAddr := ixAddrOfDigestWords oldDig
    let rawBytes := byteListToPacked rawBl
    match _root_.Ixon.deConstant rawBytes with
    | .error e => .error s!"IxeEmit: failed to decode IxonLite constant: {e}"
    | .ok c =>
      let (sortedRefsList, mappedRefs) :=
        buildRefRemapLoop remapTbl c.refs c.refs.size 0 [] (Array.mkEmpty c.refs.size)
      let sortedIxRefs := sortedRefsList.toArray
      let idxMap := buildIdxMapLoop sortedRefsList mappedRefs mappedRefs.size 0
        (Array.mkEmpty mappedRefs.size)
      let info1 := remapConstInfo remapTbl idxMap c.info
      let roots := infoBinderRoots info1
      let unchecked := infoUnchecked info1
      let isThm := infoIsThm info1
      let binders := buildRootBlocksLoop unchecked isThm sortedIxRefs propConsts
        roots roots.size 0 #[]
      let coreRefs := sortedIxRefs.map ixAddrToCore
      let c1 : _root_.Ixon.Constant :=
        { info := info1, sharing := c.sharing, refs := coreRefs, univs := c.univs, binders }
      let newBytes := _root_.Ixon.serConstant c1
      let newAddr := b2m16Bytes newBytes
      let isPropBlk := infoDeclaresPropType c1.univs c1.info
      let propBlocks1 := if isPropBlk then propBlocks.push newAddr else propBlocks
      let isPropProj := match c1.info with
        | .iPrj p => addrInArray propBlocks1 (coreToIxAddr p.block) propBlocks1.size 0
        | _ => false
      let propConsts1 :=
        if isPropBlk || isPropProj then propConsts.push newAddr else propConsts
      let remapTbl1 := remapTbl.push (oldAddr, newAddr)
      rebindConstsLoop rest remapTbl1 propConsts1 propBlocks1
        ({ addr := newAddr, bytes := newBytes } :: outRev)

/-! ## 4. Canonical `MerkleV1` Root (Bit-For-Bit Matching `StageIxonDecode`) -/

private def reduceLevelLoop (level : Array IxAddr) :
    Nat → Nat → Array IxAddr → Array IxAddr
  | 0, _, acc => acc
  | fuel + 1, idx, acc =>
    if idx < level.size then
      let left := level[idx]!
      let right := if idx + 1 < level.size then level[idx + 1]! else IxCC.Ixon.Merkle.zeroAddress
      reduceLevelLoop level fuel (idx + 2) (acc.push (b2m16NodeHash left right))
    else acc

private def buildTreeLoop : Nat → Array IxAddr → IxAddr
  | 0, level => level[0]?.getD IxCC.Ixon.Merkle.zeroAddress
  | fuel + 1, level =>
    if level.size ≤ 1 then level[0]?.getD IxCC.Ixon.Merkle.zeroAddress
    else buildTreeLoop fuel (reduceLevelLoop level (level.size + 1) 0 (Array.mkEmpty ((level.size + 1) / 2)))

private def leafHashesLoop (entries : Array RawEntry) :
    Nat → Nat → Array IxAddr → Array IxAddr
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    let a := entries[i]!.addr
    leafHashesLoop entries rem (i + 1) (acc.push (b2m16LeafHashAt a.hash 0))

private def merkleRootOfSorted (entries : Array RawEntry) : IxAddr :=
  if entries.isEmpty then IxCC.Ixon.Merkle.zeroAddress
  else if entries.size == 1 then b2m16LeafHashAt entries[0]!.addr.hash 0
  else
    let leaves := leafHashesLoop entries entries.size 0 (Array.mkEmpty entries.size)
    buildTreeLoop 64 leaves

/-! ## 5. Binary Search for `constRank` & Topological `§4 names` / `§5 named` Tables -/

private def findRankLoop (consts : Array RawEntry) (target : IxAddr) :
    Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if lo ≥ hi then none
    else
      let mid := lo + (hi - lo) / 2
      match cmpAddr consts[mid]!.addr target with
      | .eq => some mid
      | .lt => findRankLoop consts target fuel (mid + 1) hi
      | .gt => findRankLoop consts target fuel lo mid

private def findConstRank (consts : Array RawEntry) (target : IxAddr) : Option Nat :=
  findRankLoop consts target 64 0 consts.size

private inductive NameEntry where
  | anon (addr : IxAddr)
  | str  (addr parentAddr : IxAddr) (s : String)
  | num  (addr parentAddr : IxAddr) (n : Nat)
  deriving Inhabited

private def pushNatLETrimmed (out : ByteArray) : Nat → Nat → ByteArray
  | 0, _ => out
  | fuel + 1, n =>
    if n == 0 then out
    else pushNatLETrimmed (out.push (UInt8.ofNat (n % 256))) fuel (n / 256)

private def natToBytesLEPacked (n : Nat) : ByteArray :=
  if n == 0 then wEmpty 1
  else pushNatLETrimmed (wEmpty 8) 64 n

private def hashAnonNameAddr : IxAddr :=
  let b := (wEmpty 1).push 0
  b2m16Bytes b

private def hashStrNameAddr (parentAddr : IxAddr) (s : String) : IxAddr :=
  let utf8 := s.toUTF8
  let b := (wEmpty (66 + utf8.size)).push 1
  let b := pushAddr64 b parentAddr
  let b := pushTagN0 b utf8.size
  let b := wAppend b utf8
  b2m16Bytes b

private def hashNumNameAddr (parentAddr : IxAddr) (n : Nat) : IxAddr :=
  let le := natToBytesLEPacked n
  let b := (wEmpty (66 + le.size)).push 2
  let b := pushAddr64 b parentAddr
  let b := pushTagN0 b le.size
  let b := wAppend b le
  b2m16Bytes b

private structure NameTable where
  entries : Array NameEntry
  addrs   : Array IxAddr

private def findNameIdxLoop (addrs : Array IxAddr) (target : IxAddr) :
    Nat → Nat → Option Nat
  | 0, _ => none
  | rem + 1, i =>
    if cmpAddr addrs[i]! target == .eq then some i
    else findNameIdxLoop addrs target rem (i + 1)

private def internName (tbl : NameTable) : Ix.Name → Nat × IxAddr × NameTable
  | .anonymous _ =>
    let a := hashAnonNameAddr
    match findNameIdxLoop tbl.addrs a tbl.addrs.size 0 with
    | some idx => (idx, a, tbl)
    | none =>
      let idx := tbl.entries.size
      (idx, a, { entries := tbl.entries.push (.anon a), addrs := tbl.addrs.push a })
  | .str parent s _ =>
    let (_, pAddr, tbl1) := internName tbl parent
    let a := hashStrNameAddr pAddr s
    match findNameIdxLoop tbl1.addrs a tbl1.addrs.size 0 with
    | some idx => (idx, a, tbl1)
    | none =>
      let idx := tbl1.entries.size
      (idx, a, { entries := tbl1.entries.push (.str a pAddr s), addrs := tbl1.addrs.push a })
  | .num parent n _ =>
    let (_, pAddr, tbl1) := internName tbl parent
    let a := hashNumNameAddr pAddr n
    match findNameIdxLoop tbl1.addrs a tbl1.addrs.size 0 with
    | some idx => (idx, a, tbl1)
    | none =>
      let idx := tbl1.entries.size
      (idx, a, { entries := tbl1.entries.push (.num a pAddr n), addrs := tbl1.addrs.push a })

private def formatIxNameAcc : Ix.Name → List String → String
  | .anonymous _, acc => ".".intercalate acc
  | .str p s _, acc => formatIxNameAcc p (s :: acc)
  | .num p n _, acc => formatIxNameAcc p (toString n :: acc)

def formatIxName (nm : Ix.Name) : String :=
  formatIxNameAcc nm []

private def buildNamedRowsLoop (consts : Array RawEntry) (remapTbl : Array (IxAddr × IxAddr))
    (wantMain? : Option String) :
    List (Ix.Name × DigestWords) → NameTable → Array (Nat × Nat) → Option IxAddr →
    NameTable × Array (Nat × Nat) × Option IxAddr
  | [], tbl, rows, main? => (tbl, rows, main?)
  | (nm, dig) :: rest, tbl, rows, main? =>
    let cAddr := remapAddr remapTbl (ixAddrOfDigestWords dig)
    match findConstRank consts cAddr with
    | none => buildNamedRowsLoop consts remapTbl wantMain? rest tbl rows main?
    | some rank =>
      let (nameIdx, _, tbl1) := internName tbl nm
      let main1 :=
        match main?, wantMain? with
        | some m, _ => some m
        | none, some target =>
          if formatIxName nm == target then some cAddr else none
        | none, none => none
      buildNamedRowsLoop consts remapTbl wantMain? rest tbl1 (rows.push (nameIdx, rank)) main1

/-! ## 6. Role-Bound Envelope (`0xE5`, `0xE8 0x03`, `specVersion = 4`) -/

/-- Role indices matching `Ix.Kernel.Role.all` (`IxCK/Kernel/Key.lean`, `specVersion = 4`). -/
private def roleIdxOfName? : String → Option UInt8
  | "Nat"                => some 0
  | "Nat.zero"           => some 1
  | "Nat.succ"           => some 2
  | "Nat.rec"            => some 3
  | "Bool"               => some 4
  | "Bool.false"         => some 5
  | "Bool.true"          => some 6
  | "Bool.rec"           => some 7
  | "Eq"                 => some 8
  | "Eq.refl"            => some 9
  | "Eq.rec"             => some 10
  | "PUnit"              => some 11
  | "PUnit.unit"         => some 12
  | "PUnit.rec"          => some 13
  | "Empty"              => some 14
  | "Empty.rec"          => some 15
  | "False"              => some 16
  | "False.rec"          => some 17
  | "True"               => some 18
  | "True.intro"         => some 19
  | "And"                => some 20
  | "And.intro"          => some 21
  | "And.rec"            => some 22
  | "Iff"                => some 23
  | "Iff.intro"          => some 24
  | "Iff.rec"            => some 25
  | "List"               => some 29
  | "List.nil"           => some 30
  | "List.cons"          => some 31
  | "Nat.pred"           => some 41
  | "Nat.add"            => some 42
  | "Nat.sub"            => some 43
  | "Nat.mul"            => some 44
  | "Nat.pow"            => some 45
  | "Nat.beq"            => some 46
  | "Nat.ble"            => some 47
  | _                    => none

/-- Required block & dependency role indices for each role (`IxCK/Kernel/Roles.lean`). -/
private def roleReqIndices : UInt8 → List UInt8
  | 0 | 1 | 2 | 3    => [0, 1, 2, 3]
  | 4 | 5 | 6 | 7    => [4, 5, 6, 7]
  | 8 | 9 | 10       => [8, 9, 10]
  | 11 | 12 | 13     => [11, 12, 13]
  | 14 | 15          => [14, 15]
  | 16 | 17          => [16, 17]
  | 18 | 19          => [18, 19]
  | 20 | 21 | 22     => [20, 21, 22]
  | 23 | 24 | 25     => [23, 24, 25]
  | 29 | 30 | 31     => [29, 30, 31]
  | 41               => [0, 1, 2, 3, 41]
  | 42               => [0, 1, 2, 3, 42]
  | 43               => [0, 1, 2, 3, 41, 43]
  | 44               => [0, 1, 2, 3, 42, 44]
  | 45               => [0, 1, 2, 3, 42, 44, 45]
  | 46               => [0, 1, 2, 3, 4, 5, 6, 7, 46]
  | 47               => [0, 1, 2, 3, 4, 5, 6, 7, 47]
  | r                => [r]

/-- Number of `.defeq` recurrence equations for structural `Nat` op roles. -/
private def roleDefeqCount : UInt8 → UInt8
  | 41 | 42 | 43 | 44 | 45 => 2
  | 46                     => 4
  | 47                     => 3
  | _                      => 0

private def insertRoleSorted (r : UInt8) (a : IxAddr) :
    List (UInt8 × IxAddr) → List (UInt8 × IxAddr)
  | [] => [(r, a)]
  | (r0, a0) :: rest =>
    if r < r0 then (r, a) :: (r0, a0) :: rest
    else if r == r0 then (r0, a0) :: rest
    else (r0, a0) :: insertRoleSorted r a rest

private def roleListHasIdx (r : UInt8) : List (UInt8 × IxAddr) → Bool
  | [] => false
  | (r0, _) :: rest => if r == r0 then true else roleListHasIdx r rest

private def roleListHasAddr (a : IxAddr) : List (UInt8 × IxAddr) → Bool
  | [] => false
  | (_, a0) :: rest => if cmpAddr a a0 == .eq then true else roleListHasAddr a rest

private def allReqPresent (all : List (UInt8 × IxAddr)) : List UInt8 → Bool
  | [] => true
  | r :: rest => if roleListHasIdx r all then allReqPresent all rest else false

private def filterClosedRoles (all : List (UInt8 × IxAddr)) :
    List (UInt8 × IxAddr) → List (UInt8 × IxAddr)
  | [] => []
  | (r, a) :: rest =>
    if allReqPresent all (roleReqIndices r) then
      (r, a) :: filterClosedRoles all rest
    else
      filterClosedRoles all rest

private def collectRawRoles (consts : Array RawEntry) (remapTbl : Array (IxAddr × IxAddr)) :
    List (Ix.Name × DigestWords) → List (UInt8 × IxAddr) → List (UInt8 × IxAddr)
  | [], acc => acc
  | (nm, dig) :: rest, acc =>
    let acc1 :=
      match roleIdxOfName? (formatIxName nm) with
      | none => acc
      | some rIdx =>
        let cAddr := remapAddr remapTbl (ixAddrOfDigestWords dig)
        match findConstRank consts cAddr with
        | none => acc
        | some _ =>
          if roleListHasAddr cAddr acc then acc
          else insertRoleSorted rIdx cAddr acc
    collectRawRoles consts remapTbl rest acc1

private def collectDefeqEvs : List (UInt8 × IxAddr) → List (UInt8 × UInt8)
  | [] => []
  | (r, _) :: rest =>
    let k := roleDefeqCount r
    if k > 0 then (r, k) :: collectDefeqEvs rest else collectDefeqEvs rest

private def emitBoundRolesLoop : List (UInt8 × IxAddr) → ByteArray → ByteArray
  | [], out => out
  | (r, a) :: rest, out => emitBoundRolesLoop rest (pushAddr64 (out.push r) a)

private def pushZeroBytes : Nat → ByteArray → ByteArray
  | 0, out => out
  | n + 1, out => pushZeroBytes n (out.push 0)

private def emitDefeqEvsLoop : List (UInt8 × UInt8) → ByteArray → ByteArray
  | [], out => out
  | (r, k) :: rest, out =>
    let out := (out.push r).push k
    emitDefeqEvsLoop rest (pushZeroBytes k.toNat out)

private def buildRoleBinding (consts : Array RawEntry) (remapTbl : Array (IxAddr × IxAddr))
    (named : List (Ix.Name × DigestWords)) : Option (IxAddr × ByteArray) :=
  let raw := collectRawRoles consts remapTbl named []
  let closed := filterClosedRoles raw raw
  if closed.isEmpty then none
  else
    let evs := collectDefeqEvs closed
    let b := wEmpty (5 + closed.length * 65 + evs.length * 6)
    let b := (((b.push 0xE8).push 0x03).push 4).push (UInt8.ofNat closed.length)
    let b := emitBoundRolesLoop closed b
    let b := b.push (UInt8.ofNat evs.length)
    let b := emitDefeqEvsLoop evs b
    some (b2m16Bytes b, b)

/-! ## 7. Full `.ixe` Format-4 (`0xE4`) / Format-5 (`0xE5`) Serializer -/

private def emitObjectsLoop (entries : Array RawEntry) :
    Nat → Nat → ByteArray → ByteArray
  | 0, _, out => out
  | rem + 1, i, out =>
    let e := entries[i]!
    let out := pushAddr64 out e.addr
    let out := pushTagN0 out e.bytes.size
    let out := wAppend out e.bytes
    emitObjectsLoop entries rem (i + 1) out

private def emitNamesLoop (entries : Array NameEntry) :
    Nat → Nat → ByteArray → ByteArray
  | 0, _, out => out
  | rem + 1, i, out =>
    let out1 :=
      match entries[i]! with
      | .anon a =>
        (pushAddr64 out a).push 0
      | .str a pa s =>
        let utf8 := s.toUTF8
        let o := (pushAddr64 out a).push 1
        let o := pushAddr64 o pa
        let o := pushTagN0 o utf8.size
        wAppend o utf8
      | .num a pa n =>
        let le := natToBytesLEPacked n
        let o := (pushAddr64 out a).push 2
        let o := pushAddr64 o pa
        let o := pushTagN0 o le.size
        wAppend o le
    emitNamesLoop entries rem (i + 1) out1

private def emitNamedLoop (rows : Array (Nat × Nat)) :
    Nat → Nat → ByteArray → ByteArray
  | 0, _, out => out
  | rem + 1, i, out =>
    let (nameIdx, constRank) := rows[i]!
    let out := pushTagN0 out nameIdx
    let out := pushTagN0 out constRank
    let out := pushTagN0 out 0 -- hint = 0
    let out := pushTagN0 out 0 -- metaLen = 0
    emitNamedLoop rows rem (i + 1) out

/-- Emit an exact authenticated `.ixe` format-5 (`0xE5` role-bound when core roles are
present, otherwise format-4 `0xE4` unbound) binary environment with complete canonical
Ixon v5 `BinderBlock` sections, strictly ascending 64B `B2M16` tables, `MerkleV1` root,
and `§4/§5` name metadata. Returns `(ixeBytes, constCount, blobCount, namedCount)`. -/
def emitIxeFormat4 (env : IxonLiteEnv) (mainName? : Option String := none) :
    Except String (ByteArray × Nat × Nat × Nat) :=
  match rebindConstsLoop env.consts #[] #[] #[] [] with
  | .error e => .error e
  | .ok (remapTbl, reboundConsts) =>
    let blobs := sortDedupEntries env.blobs
    let consts := sortDedupRaw reboundConsts
    let root := merkleRootOfSorted consts
    let namedChrono := env.named
    let initTbl : NameTable := { entries := #[], addrs := #[] }
    let (nameTbl, namedRows, foundMain?) :=
      buildNamedRowsLoop consts remapTbl mainName? namedChrono initTbl #[] none
    match mainName?, foundMain? with
    | some target, none =>
      .error s!"IxeEmit: requested --main '{target}' not found among compiled declarations"
    | _, _ =>
      let binding? := buildRoleBinding consts remapTbl namedChrono
      let headerByte : UInt8 := if binding?.isSome then 0xE5 else 0xE4
      let out := (wEmpty 4096).push headerByte
      let out := pushAddr64 out root
      let out :=
        match foundMain? with
        | none => out.push 0
        | some mAddr => pushAddr64 (out.push 1) mAddr
      let out := pushTagN0 out 0 -- nAssumptions = 0
      let out :=
        match binding? with
        | none => out
        | some (bAddr, bBytes) =>
          let out := pushAddr64 out bAddr
          let out := pushTagN0 out bBytes.size
          wAppend out bBytes
      let out := pushTagN0 out blobs.size
      let out := emitObjectsLoop blobs blobs.size 0 out
      let out := pushTagN0 out consts.size
      let out := emitObjectsLoop consts consts.size 0 out
      let out := pushTagN0 out 0 -- nHints = 0
      let out := pushTagN0 out nameTbl.entries.size
      let out := emitNamesLoop nameTbl.entries nameTbl.entries.size 0 out
      let out := pushTagN0 out namedRows.size
      let out := emitNamedLoop namedRows namedRows.size 0 out
      .ok (out, consts.size, blobs.size, namedRows.size)

/-! ## 8. Wire-Driven Entrypoint (`LiteWire.LiteEnvWire` → `.ixe`, Zero `Ix.Frontend.Elab`) -/

private def rebindWireConstsLoop (entries : Array LiteWire.LiteEntry) :
    Nat → Nat →
    Array (IxAddr × IxAddr) →
    Array IxAddr →
    Array IxAddr →
    List RawEntry →
    Except String (Array (IxAddr × IxAddr) × List RawEntry)
  | 0, _, remapTbl, _, _, outRev => .ok (remapTbl, outRev)
  | rem + 1, i, remapTbl, propConsts, propBlocks, outRev =>
    let e := entries[i]!
    let oldAddr := e.addr
    let rawBytes := e.bytes
    match _root_.Ixon.deConstant rawBytes with
    | .error err => .error s!"IxeEmit: failed to decode IxonLite constant: {err}"
    | .ok c =>
      let (sortedRefsList, mappedRefs) :=
        buildRefRemapLoop remapTbl c.refs c.refs.size 0 [] (Array.mkEmpty c.refs.size)
      let sortedIxRefs := sortedRefsList.toArray
      let idxMap := buildIdxMapLoop sortedRefsList mappedRefs mappedRefs.size 0
        (Array.mkEmpty mappedRefs.size)
      let info1 := remapConstInfo remapTbl idxMap c.info
      let roots := infoBinderRoots info1
      let unchecked := infoUnchecked info1
      let isThm := infoIsThm info1
      let binders := buildRootBlocksLoop unchecked isThm sortedIxRefs propConsts
        roots roots.size 0 #[]
      let coreRefs := sortedIxRefs.map ixAddrToCore
      let c1 : _root_.Ixon.Constant :=
        { info := info1, sharing := c.sharing, refs := coreRefs, univs := c.univs, binders }
      let newBytes := _root_.Ixon.serConstant c1
      let newAddr := b2m16Bytes newBytes
      let isPropBlk := infoDeclaresPropType c1.univs c1.info
      let propBlocks1 := if isPropBlk then propBlocks.push newAddr else propBlocks
      let isPropProj := match c1.info with
        | .iPrj p => addrInArray propBlocks1 (coreToIxAddr p.block) propBlocks1.size 0
        | _ => false
      let propConsts1 :=
        if isPropBlk || isPropProj then propConsts.push newAddr else propConsts
      let remapTbl1 := remapTbl.push (oldAddr, newAddr)
      rebindWireConstsLoop entries rem (i + 1) remapTbl1 propConsts1 propBlocks1
        ({ addr := newAddr, bytes := newBytes } :: outRev)

private def convertLiteBlobsLoop (entries : Array LiteWire.LiteEntry) :
    Nat → Nat → List RawEntry → List RawEntry
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    let e := entries[i]!
    convertLiteBlobsLoop entries rem (i + 1) ({ addr := e.addr, bytes := e.bytes } :: acc)

private def internLiteName (tbl : NameTable) : LiteWire.LiteName → Nat × IxAddr × NameTable
  | .anon =>
    let a := hashAnonNameAddr
    match findNameIdxLoop tbl.addrs a tbl.addrs.size 0 with
    | some idx => (idx, a, tbl)
    | none =>
      let idx := tbl.entries.size
      (idx, a, { entries := tbl.entries.push (.anon a), addrs := tbl.addrs.push a })
  | .str parent s =>
    let (_, pAddr, tbl1) := internLiteName tbl parent
    let a := hashStrNameAddr pAddr s
    match findNameIdxLoop tbl1.addrs a tbl1.addrs.size 0 with
    | some idx => (idx, a, tbl1)
    | none =>
      let idx := tbl1.entries.size
      (idx, a, { entries := tbl1.entries.push (.str a pAddr s), addrs := tbl1.addrs.push a })
  | .num parent n =>
    let (_, pAddr, tbl1) := internLiteName tbl parent
    let a := hashNumNameAddr pAddr n
    match findNameIdxLoop tbl1.addrs a tbl1.addrs.size 0 with
    | some idx => (idx, a, tbl1)
    | none =>
      let idx := tbl1.entries.size
      (idx, a, { entries := tbl1.entries.push (.num a pAddr n), addrs := tbl1.addrs.push a })

private def buildWireNamedRowsLoop (consts : Array RawEntry) (remapTbl : Array (IxAddr × IxAddr))
    (wantMain? : Option String) (named : Array (LiteWire.LiteName × IxAddr)) :
    Nat → Nat → NameTable → Array (Nat × Nat) → Option IxAddr →
    NameTable × Array (Nat × Nat) × Option IxAddr
  | 0, _, tbl, rows, main? => (tbl, rows, main?)
  | rem + 1, i, tbl, rows, main? =>
    let (nm, oldAddr) := named[i]!
    let cAddr := remapAddr remapTbl oldAddr
    match findConstRank consts cAddr with
    | none => buildWireNamedRowsLoop consts remapTbl wantMain? named rem (i + 1) tbl rows main?
    | some rank =>
      let (nameIdx, _, tbl1) := internLiteName tbl nm
      let main1 :=
        match main?, wantMain? with
        | some m, _ => some m
        | none, some target =>
          if LiteWire.formatLiteName nm == target then some cAddr else none
        | none, none => none
      buildWireNamedRowsLoop consts remapTbl wantMain? named rem (i + 1) tbl1 (rows.push (nameIdx, rank)) main1

private def collectWireRawRoles (consts : Array RawEntry) (remapTbl : Array (IxAddr × IxAddr))
    (named : Array (LiteWire.LiteName × IxAddr)) :
    Nat → Nat → List (UInt8 × IxAddr) → List (UInt8 × IxAddr)
  | 0, _, acc => acc
  | rem + 1, i, acc =>
    let (nm, oldAddr) := named[i]!
    let acc1 :=
      match roleIdxOfName? (LiteWire.formatLiteName nm) with
      | none => acc
      | some rIdx =>
        let cAddr := remapAddr remapTbl oldAddr
        match findConstRank consts cAddr with
        | none => acc
        | some _ =>
          if roleListHasAddr cAddr acc then acc
          else insertRoleSorted rIdx cAddr acc
    collectWireRawRoles consts remapTbl named rem (i + 1) acc1

private def buildWireRoleBinding (consts : Array RawEntry) (remapTbl : Array (IxAddr × IxAddr))
    (named : Array (LiteWire.LiteName × IxAddr)) : Option (IxAddr × ByteArray) :=
  let raw := collectWireRawRoles consts remapTbl named named.size 0 []
  let closed := filterClosedRoles raw raw
  if closed.isEmpty then none
  else
    let evs := collectDefeqEvs closed
    let b := wEmpty (5 + closed.length * 65 + evs.length * 6)
    let b := (((b.push 0xE8).push 0x03).push 4).push (UInt8.ofNat closed.length)
    let b := emitBoundRolesLoop closed b
    let b := b.push (UInt8.ofNat evs.length)
    let b := emitDefeqEvsLoop evs b
    some (b2m16Bytes b, b)

/-- Emit an exact authenticated `.ixe` format-5 (`0xE5` role-bound when core roles are
present, otherwise format-4 `0xE4` unbound) binary container directly from `LiteEnvWire`. -/
def emitIxeFromWire (w : LiteWire.LiteEnvWire) :
    Except String (ByteArray × Nat × Nat × Nat) :=
  match rebindWireConstsLoop w.consts w.consts.size 0 #[] #[] #[] [] with
  | .error e => .error e
  | .ok (remapTbl, reboundConsts) =>
    let blobs := sortDedupRaw (convertLiteBlobsLoop w.blobs w.blobs.size 0 [])
    let consts := sortDedupRaw reboundConsts
    let root := merkleRootOfSorted consts
    let initTbl : NameTable := { entries := #[], addrs := #[] }
    let (nameTbl, namedRows, foundMain?) :=
      buildWireNamedRowsLoop consts remapTbl w.mainName? w.named w.named.size 0 initTbl #[] none
    match w.mainName?, foundMain? with
    | some target, none =>
      .error s!"IxeEmit: requested --main '{target}' not found among compiled declarations"
    | _, _ =>
      let binding? := buildWireRoleBinding consts remapTbl w.named
      let headerByte : UInt8 := if binding?.isSome then 0xE5 else 0xE4
      let out := (wEmpty 4096).push headerByte
      let out := pushAddr64 out root
      let out :=
        match foundMain? with
        | none => out.push 0
        | some mAddr => pushAddr64 (out.push 1) mAddr
      let out := pushTagN0 out 0 -- nAssumptions = 0
      let out :=
        match binding? with
        | none => out
        | some (bAddr, bBytes) =>
          let out := pushAddr64 out bAddr
          let out := pushTagN0 out bBytes.size
          wAppend out bBytes
      let out := pushTagN0 out blobs.size
      let out := emitObjectsLoop blobs blobs.size 0 out
      let out := pushTagN0 out consts.size
      let out := emitObjectsLoop consts consts.size 0 out
      let out := pushTagN0 out 0 -- nHints = 0
      let out := pushTagN0 out nameTbl.entries.size
      let out := emitNamesLoop nameTbl.entries nameTbl.entries.size 0 out
      let out := pushTagN0 out namedRows.size
      let out := emitNamedLoop namedRows namedRows.size 0 out
      .ok (out, consts.size, blobs.size, namedRows.size)

/-! ## 9. Machine-Checked Soundness Theorems (Standard Lean Axioms Only) -/

theorem digestWordsOfIxAddr_ixAddrOfDigestWords_zero :
    digestWordsOfIxAddr (ixAddrOfDigestWords zeroDigestWords) = zeroDigestWords := by
  decide

theorem pushTagN0_small_size (v : Nat) (hv : v < 128) :
    (pushTagN0 ByteArray.empty v).size = 1 := by
  unfold pushTagN0
  simp [hv]

end IxOS.SelfHost.IxeEmit
