import IxOS.Format

/-!
# ELF64 Relocatable Object (`.o`) → `.ixsip` Compiler / Packager (`IxOS.ElfPack`)

Compiles a shell-less x86-64 ELF64 relocatable object `.o`—emitted either by
`ixcc compile <closure.ixe> -o <prog.o>` or by a freestanding C/asm SIP toolchain—into a
validated, position-independent `.ixsip` binary image (`IxOS.Format.IxSipImage`):

1. **Zero external dependencies & 100% `IxCC`-compilable (zero `NatLib`, zero opaques)**:
   Pure `Init` Lean ELF64 parser (`ET_REL`, `EM_X86_64`) using branchless `UInt64`/`UInt8`
   word operations, structural / `UInt64`-bounded recursion, single-pass `.strtab` resolution,
   Braun-tree symbol indexing, and single-pass `O(textLen + R log R)` relocation patching.
2. **Canonical position-independent `.text` + `.rodata`**:
   - Maps `R_X86_64_PLT32` (4) and `R_X86_64_PC32` (2) relocations targeting the 17 fixed
     runtime service stubs (`ixos_yield`, `ixos_slab_alloc`, `ixos_slab_free`, `ixos_ipc_send`,
     `ixos_ipc_recv`, `ixos_freeze_arena`, `ixos_drop_arena`, `ixos_io`, `ixos_exit`,
     `ixos_lookup_entry`, `ixos_spawn`, `ixos_kill`, `ixos_load_code`, `ixos_open_chan`,
     `ixos_spawn_typed`, `ixos_ipc_recv_any`, `ixos_open_chan_peer`) into canonical
     `E8 00 00 00 00` placeholders + strictly sorted `StubReloc` entries;
   - Statically resolves internal `.text`-to-`.text` PC32 calls and `.text`-to-`.rodata`
     RIP-relative references using the canonical page-aligned layout
     `rodataOffset = alignUp text.length 4096` (so `.rodata` sits on its own `PROT_READ`
     page at a fixed position-independent displacement from `.text` in both `ixosd` and
     standalone ELF64 executables);
   - Fails closed on any unknown external symbol, unsupported relocation type, overlapping
     relocation, or invalid `call rel32` site.
3. **Multi-entrypoint export & zero-`NatLib` encoder**:
   - Supports explicit `--entry sym=targetHex[:pure|monadic]` specs (plus optional `--init sym`
     for `cx_init`), or auto-exports global `STT_FUNC` symbols in `.text`.
   - Validates the resulting `IxSipImage` through `validateImageFast` (equivalent to
     `IxOS.Format.validateImage`, in `O(textLen + relocCount)` time and `O(1)` stack) and
     provides `encodeImageFast` / `encodeImageBytes` for zero-`NatLib` `.ixsip` serialization.
-/

set_option autoImplicit false

namespace IxOS.ElfPack

open IxOS
open IxOS.Format

/-! ## Pure `UInt64` / `UInt8` Word, List, String & Braun-Tree Primitives (Zero `NatLib`) -/

/-- Branchless `UInt8` equality (zero `NatLib`). -/
def u8Eq (a b : UInt8) : Bool :=
  match (a ^^^ b).toNat with
  | 0 => true
  | _ + 1 => false

/-- Branchless `UInt64` equality (zero `NatLib`). -/
def u64Eq (a b : UInt64) : Bool :=
  match (a ^^^ b).toNat with
  | 0 => true
  | _ + 1 => false

/-- Branchless full-range unsigned `UInt64` strict less-than (`0 .. 2^64 - 1`, zero `NatLib`). -/
def u64Lt (a b : UInt64) : Bool :=
  let ha := a >>> 63
  let hb := b >>> 63
  if u64Eq ha hb then
    u64Eq ((b - a) >>> 63) 0 && !u64Eq a b
  else
    u64Eq ha 0

/-- Branchless full-range unsigned `UInt64` less-than-or-equal (zero `NatLib`). -/
def u64Le (a b : UInt64) : Bool :=
  !u64Lt b a

theorem u64_sub_one_lt {x : UInt64} (h : 0 < x.toNat) : (x - 1).toNat < x.toNat := by
  have hle : (1 : UInt64) ≤ x := UInt64.le_iff_toNat_le.mpr h
  rw [UInt64.toNat_sub_of_le x 1 hle]
  exact Nat.sub_lt h Nat.zero_lt_one

/-- Align `n` upward to a multiple of `align` (power-of-2 / positive), pure `UInt64` (zero `NatLib`). -/
def alignUpU64 (n align : UInt64) : UInt64 :=
  if u64Eq align 0 then n else (((n + align) - 1) / align) * align

/-- Align `n` upward to a multiple of `align` (power-of-2 / positive). -/
def alignUp (n align : Nat) : Nat :=
  if align == 0 then n else ((n + align - 1) / align) * align

def revAcc {α : Type} (acc : List α) : List α → List α
  | [] => acc
  | x :: xs => revAcc (x :: acc) xs

def listRev {α : Type} (xs : List α) : List α :=
  revAcc [] xs

def appRev {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => appRev xs (x :: ys)

def listApp {α : Type} (xs ys : List α) : List α :=
  appRev (revAcc [] xs) ys

private def listLenU64Go {α : Type} (acc : UInt64) : List α → UInt64
  | [] => acc
  | _ :: xs => listLenU64Go (acc + 1) xs

def listLenU64 {α : Type} (xs : List α) : UInt64 :=
  listLenU64Go 0 xs

def allBool {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => if p x then allBool p xs else false

def anyBool {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => if p x then true else anyBool p xs

def repeatByteRev (b : UInt8) (rem : UInt64) (acc : List UInt8) : List UInt8 :=
  match _h : rem.toNat with
  | 0 => acc
  | _ + 1 => repeatByteRev b (rem - 1) (b :: acc)
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (by rw [_h]; exact Nat.succ_pos _)

def dropU64 (n : UInt64) : List UInt8 → List UInt8
  | [] => []
  | b :: rest =>
    if u64Eq n 0 then b :: rest
    else dropU64 (n - 1) rest

def takeU64Rev (n : UInt64) (acc : List UInt8) :
    List UInt8 → Option (List UInt8 × List UInt8)
  | [] => if u64Eq n 0 then some (acc, []) else none
  | b :: rest =>
    if u64Eq n 0 then some (acc, b :: rest)
    else takeU64Rev (n - 1) (b :: acc) rest

private theorem revAcc_eq {α : Type} (acc xs : List α) :
    revAcc acc xs = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp [revAcc, ih, List.reverse_cons, List.append_assoc]

private theorem appRev_eq {α : Type} (xs ys : List α) :
    appRev xs ys = xs.reverse ++ ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih => simp [appRev, ih, List.reverse_cons, List.append_assoc]

private theorem listApp_eq {α : Type} (xs ys : List α) :
    listApp xs ys = xs ++ ys := by
  simp [listApp, appRev_eq, revAcc_eq]

private theorem ba_append_eq (a b : ByteArray) :
    ByteArray.mk (a.data.toList ++ b.data.toList).toArray = a ++ b := by
  apply ByteArray.ext
  rw [ByteArray.data_append]
  simp

/-- Extract raw UTF-8 bytes of a `String` as `List UInt8` (zero `NatLib`). -/
def bytesOfStr (s : String) : List UInt8 :=
  s.toByteArray.data.toList

private def sanitizeAsciiByte (b : UInt8) : UInt8 :=
  match (b >>> 7).toNat with
  | 0 => b
  | _ + 1 => 63

private def sanitizeAsciiRev (acc : List UInt8) : List UInt8 → List UInt8
  | [] => acc
  | b :: rest => sanitizeAsciiRev (sanitizeAsciiByte b :: acc) rest

private def sanitizeAscii (bs : List UInt8) : List UInt8 :=
  revAcc [] (sanitizeAsciiRev [] bs)

private theorem sanitizeAsciiByte_lt (b : UInt8) : (sanitizeAsciiByte b).toNat < 128 := by
  unfold sanitizeAsciiByte
  cases h : (b >>> 7).toNat with
  | zero =>
    have hshr : (b >>> 7).toNat = b.toNat / 128 := by
      rw [UInt8.toNat_shiftRight]
      exact Nat.shiftRight_eq_div_pow b.toNat 7
    rw [hshr] at h
    exact (Nat.div_eq_zero_iff_lt (by decide : 0 < 128)).mp h
  | succ _ =>
    dsimp only
    decide

private theorem sanitizeAsciiRev_eq (acc bs : List UInt8) :
    sanitizeAsciiRev acc bs = (bs.map sanitizeAsciiByte).reverse ++ acc := by
  induction bs generalizing acc with
  | nil => simp [sanitizeAsciiRev]
  | cons b rest ih => simp [sanitizeAsciiRev, ih, List.map_cons, List.reverse_cons, List.append_assoc]

private theorem sanitizeAscii_eq (bs : List UInt8) :
    sanitizeAscii bs = bs.map sanitizeAsciiByte := by
  simp [sanitizeAscii, revAcc_eq, sanitizeAsciiRev_eq]

private theorem flatMap_utf8EncodeChar_ascii (bs : List UInt8) (h : ∀ b ∈ bs, b.toNat < 128) :
    List.flatMap String.utf8EncodeChar (bs.map fun b => Char.ofNat b.toNat) = bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    have hb : b.toNat < 128 := h b (List.mem_cons_self ..)
    have hch : (Char.ofNat b.toNat).val.toNat = b.toNat := by
      have hval : Nat.isValidChar b.toNat := Or.inl (Nat.lt_trans hb (by decide))
      simp [Char.ofNat, hval, Char.ofNatAux]
    have henc : String.utf8EncodeChar (Char.ofNat b.toNat) = [b] := by
      unfold String.utf8EncodeChar
      rw [hch]
      have hle : b.toNat ≤ 127 := Nat.le_of_lt_succ hb
      simp only [hle, ↓reduceIte, UInt8.ofNat_toNat]
    simp [List.flatMap_cons, henc, ih (fun x hx => h x (List.mem_cons_of_mem b hx))]

private theorem utf8Encode_ascii (bs : List UInt8) (h : ∀ b ∈ bs, b.toNat < 128) :
    (bs.map fun b => Char.ofNat b.toNat).utf8Encode = ByteArray.mk bs.toArray := by
  unfold List.utf8Encode
  rw [flatMap_utf8EncodeChar_ascii bs h]
  apply ByteArray.ext
  simp

/-- 2-constructor non-Nat-shaped tag keeping multi-call helpers out-of-line in `IxCC`. -/
private inductive Step2 where
  | stop
  | go (dummy : UInt64) (next : Step2)

private def strOfBytesGo (f : Step2) (bs : List UInt8) : String :=
  match f with
  | .stop =>
    String.ofByteArray (ByteArray.mk (sanitizeAscii bs).toArray)
      (ByteArray.IsValidUTF8.intro ((sanitizeAscii bs).map fun b => Char.ofNat b.toNat)
        (by
          rw [utf8Encode_ascii (sanitizeAscii bs)]
          intro b hb
          rw [sanitizeAscii_eq, List.mem_map] at hb
          rcases hb with ⟨x, _, rfl⟩
          exact sanitizeAsciiByte_lt x))
  | .go _ s =>
    let r := strOfBytesGo s bs
    String.ofByteArray r.toByteArray r.isValidUTF8

/-- Construct a valid UTF-8 `String` from `List UInt8` (7-bit ASCII preserved verbatim,
bytes ≥ 128 mapped to `'?'`; erased `IsValidUTF8` proof, zero `NatLib`, zero `panic!`). -/
def strOfBytes (bs : List UInt8) : String :=
  strOfBytesGo .stop bs

private def strConcatGo (accRev : List UInt8)
    (hacc : ∃ m : List Char, ByteArray.mk (listRev accRev).toArray = m.utf8Encode) :
    List String → String
  | [] =>
    String.ofByteArray (ByteArray.mk (listRev accRev).toArray)
      (by rcases hacc with ⟨m, hm⟩; exact ByteArray.IsValidUTF8.intro m hm)
  | s :: rest =>
    strConcatGo (revAcc accRev s.toByteArray.data.toList)
      (by
        rcases hacc with ⟨m1, hm1⟩
        rcases s.isValidUTF8 with ⟨m2, hm2⟩
        refine ⟨m1 ++ m2, ?_⟩
        rw [List.utf8Encode_append, ← hm1, ← hm2, ← ba_append_eq]
        congr 2
        simp [listRev, revAcc_eq])
      rest

/-- Single-pass `O(n)` concatenation of a `List String` preserving arbitrary UTF-8 (zero `NatLib`). -/
def strConcat (xs : List String) : String :=
  strConcatGo [] ⟨[], by apply ByteArray.ext; rfl⟩ xs

private def bytesEq : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | a :: as, b :: bs => if u8Eq a b then bytesEq as bs else false
  | _, _ => false

/-- Exact byte-level `String` equality (zero `NatLib`). -/
def strEq (a b : String) : Bool :=
  bytesEq (bytesOfStr a) (bytesOfStr b)

private def strIsEmpty (s : String) : Bool :=
  match bytesOfStr s with
  | [] => true
  | _ :: _ => false

private def bytesStartsWith : List UInt8 → List UInt8 → Bool
  | _, [] => true
  | [], _ :: _ => false
  | h :: hs, p :: ps => if u8Eq h p then bytesStartsWith hs ps else false

private def strStartsWith (s pfx : String) : Bool :=
  bytesStartsWith (bytesOfStr s) (bytesOfStr pfx)

private def strEndsWith (s sfx : String) : Bool :=
  bytesStartsWith (listRev (bytesOfStr s)) (listRev (bytesOfStr sfx))

private def u64ToDecGo (rem n : UInt64) (acc : List UInt8) : List UInt8 :=
  match _h : rem.toNat with
  | 0 => acc
  | _ + 1 =>
    if u64Eq n 0 then acc
    else
      let d : UInt8 := (48 : UInt8) + (n % 10).toUInt8
      u64ToDecGo (rem - 1) (n / 10) (d :: acc)
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (by rw [_h]; exact Nat.succ_pos _)

private def u64ToDecStrGo (f : Step2) (n : UInt64) : String :=
  match f with
  | .stop => strOfBytes (if u64Eq n 0 then [48] else u64ToDecGo 20 n [])
  | .go _ s =>
    let r := u64ToDecStrGo s n
    String.ofByteArray r.toByteArray r.isValidUTF8

/-- Format a `UInt64` as ASCII decimal (zero `NatLib`, kept out-of-line). -/
def u64ToDecStr (n : UInt64) : String :=
  u64ToDecStrGo .stop n

private def i64ToDecStr (u : UInt64) : String :=
  if u64Eq (u >>> 63) 0 then u64ToDecStr u
  else strConcat ["-", u64ToDecStr ((0 : UInt64) - u)]

private def hexNibByte (nib : UInt64) : UInt8 :=
  let n := nib &&& 0xF
  if u64Lt n 10 then (48 : UInt8) + n.toUInt8 else (87 : UInt8) + n.toUInt8

private def u64ToHexGo (rem n : UInt64) (acc : List UInt8) : List UInt8 :=
  match _h : rem.toNat with
  | 0 => acc
  | _ + 1 =>
    if u64Eq n 0 then acc
    else u64ToHexGo (rem - 1) (n >>> 4) (hexNibByte n :: acc)
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (by rw [_h]; exact Nat.succ_pos _)

private def u64ToHexStr (n : UInt64) : String :=
  strOfBytes (if u64Eq n 0 then [48] else u64ToHexGo 16 n [])

/-- Pure-structural Braun tree for `O(log N)` lookup by `UInt64` index (zero `NatLib`). -/
private inductive Braun (α : Type) where
  | empty
  | node (val : α) (left right : Braun α)

private def braunCons {α : Type} (x : α) : Braun α → Braun α
  | .empty => .node x .empty .empty
  | .node v l r => .node x (braunCons v r) l

private def braunOfRevList {α : Type} (acc : Braun α) : List α → Braun α
  | [] => acc
  | x :: xs => braunOfRevList (braunCons x acc) xs

private def braunOfList {α : Type} (xs : List α) : Braun α :=
  braunOfRevList .empty (listRev xs)

private def braunGet? {α : Type} : Braun α → UInt64 → Option α
  | .empty, _ => none
  | .node v l r, idx =>
    if u64Eq idx 0 then some v
    else
      let idx1 := idx - 1
      if u64Eq (idx1 &&& 1) 0 then braunGet? l (idx1 >>> 1)
      else braunGet? r (idx1 >>> 1)

/-- Bottom-up merge sort (`O(N log N)` time, `O(1)` merge stack, zero `NatLib`). -/
private def mergeRev {α : Type} (le : α → α → Bool) (accRev : List α) :
    List α → List α → List α
  | [], ys => revAcc accRev ys
  | x :: xs, ys =>
    let rec go (accRev : List α) : List α → List α
      | [] => revAcc (x :: accRev) xs
      | y :: ys =>
        if le x y then mergeRev le (x :: accRev) xs (y :: ys)
        else go (y :: accRev) ys
    go accRev ys

private def mergeLists {α : Type} (le : α → α → Bool) (xs ys : List α) : List α :=
  listRev (mergeRev le [] xs ys)

private def mergePairs {α : Type} (le : α → α → Bool) (acc : List (List α)) :
    List (List α) → List (List α)
  | [] => acc
  | [x] => x :: acc
  | x :: y :: rest => mergePairs le (mergeLists le x y :: acc) rest

private def mergeAllGo {α : Type} (le : α → α → Bool) (fuel : UInt64)
    (runs : List (List α)) : List α :=
  match runs with
  | [] => []
  | [r] => r
  | r1 :: r2 :: more =>
    match _h : fuel.toNat with
    | 0 => r1
    | _ + 1 => mergeAllGo le (fuel - 1) (mergePairs le [] (r1 :: r2 :: more))
termination_by fuel.toNat
decreasing_by exact u64_sub_one_lt (by rw [_h]; exact Nat.succ_pos _)

private def initRuns {α : Type} (acc : List (List α)) : List α → List (List α)
  | [] => acc
  | x :: xs => initRuns ([x] :: acc) xs

private def sortList {α : Type} (le : α → α → Bool) (xs : List α) : List α :=
  mergeAllGo le 64 (initRuns [] xs)

/-! ## Canonical Runtime Stub Mapping -/

/-- Map the 17 canonical IxOS runtime stub C symbol names to `StubId` (zero `NatLib`). -/
def stubOfSymbol? (s : String) : Option StubId :=
  let bs := bytesOfStr s
  if bytesEq bs (bytesOfStr "ixos_yield") then some .yield
  else if bytesEq bs (bytesOfStr "ixos_slab_alloc") then some .slabAlloc
  else if bytesEq bs (bytesOfStr "ixos_slab_free") then some .slabFree
  else if bytesEq bs (bytesOfStr "ixos_ipc_send") then some .ipcSend
  else if bytesEq bs (bytesOfStr "ixos_ipc_recv") then some .ipcRecv
  else if bytesEq bs (bytesOfStr "ixos_freeze_arena") then some .freezeArena
  else if bytesEq bs (bytesOfStr "ixos_drop_arena") then some .dropArena
  else if bytesEq bs (bytesOfStr "ixos_io") then some .io
  else if bytesEq bs (bytesOfStr "ixos_exit") then some .exit
  else if bytesEq bs (bytesOfStr "ixos_lookup_entry") then some .lookupEntry
  else if bytesEq bs (bytesOfStr "ixos_spawn") then some .spawn
  else if bytesEq bs (bytesOfStr "ixos_kill") then some .kill
  else if bytesEq bs (bytesOfStr "ixos_load_code") then some .loadCode
  else if bytesEq bs (bytesOfStr "ixos_open_chan") then some .openChan
  else if bytesEq bs (bytesOfStr "ixos_spawn_typed") then some .spawnTyped
  else if bytesEq bs (bytesOfStr "ixos_ipc_recv_any") then some .ipcRecvAny
  else if bytesEq bs (bytesOfStr "ixos_open_chan_peer") then some .openChanPeer
  else none

/-! ## Zero-`NatLib` `IxSipImage` Validator & Encoder -/

private def digestEq (a b : Digest) : Bool :=
  u64Eq a.w0 b.w0 && u64Eq a.w1 b.w1 && u64Eq a.w2 b.w2 && u64Eq a.w3 b.w3

private def entriesDistinctAddrsFast : List EntrySpec → Bool
  | [] => true
  | e :: rest =>
    !(anyBool (fun e' => digestEq e'.targetAddr e.targetAddr) rest) &&
    entriesDistinctAddrsFast rest

private def relocsStrictlyDisjointFast : List StubReloc → Bool
  | [] => true
  | [_] => true
  | r1 :: r2 :: rest =>
    if u64Le (r1.textOffset.toUInt64 + 5) r2.textOffset.toUInt64 then
      relocsStrictlyDisjointFast (r2 :: rest)
    else false

private def checkRelocsFromFast (cur : UInt64) (rem : List UInt8) : List StubReloc → Bool
  | [] => true
  | r :: rs =>
    let off := r.textOffset.toUInt64
    if u64Lt off cur then false
    else
      match dropU64 (off - cur) rem with
      | b0 :: b1 :: b2 :: b3 :: b4 :: rest =>
        if u8Eq b0 callRel32Opcode && u8Eq b1 0 && u8Eq b2 0 && u8Eq b3 0 && u8Eq b4 0 then
          checkRelocsFromFast (off + 5) rest rs
        else false
      | _ => false

/-- `O(textLen + relocCount)`, `O(1)`-stack, zero-`NatLib` structural validator matching
`IxOS.Format.validateImage`. -/
def validateImageFast (img : IxSipImage) : Bool :=
  let textLen := listLenU64 img.text
  let hasEntries := match img.entries with | [] => false | _ :: _ => true
  u64Eq img.version.toUInt64 currentVersion.toUInt64 &&
  u64Lt 0 textLen &&
  u64Le textLen 1073741824 &&
  u64Lt img.initOffset.toUInt64 textLen &&
  hasEntries &&
  entriesDistinctAddrsFast img.entries &&
  allBool (fun e => u64Lt e.textOffset.toUInt64 textLen) img.entries &&
  u64Lt 0 img.minStackBytes.toUInt64 &&
  u64Eq (img.minStackBytes.toUInt64 &&& 15) 0 &&
  allBool (fun t => t.firstOrder) img.boundaryTypes &&
  (if allBool (fun e => u8Eq e.kind.toUInt8 EntryKind.pure.toUInt8) img.entries
    then allBool (fun r => r.stub.isPureAllowed) img.relocs
    else true) &&
  relocsStrictlyDisjointFast img.relocs &&
  checkRelocsFromFast 0 img.text img.relocs

def pushU16LERev (v : UInt16) (acc : List UInt8) : List UInt8 :=
  ((v >>> 8) &&& 0xFF).toUInt8 :: (v &&& 0xFF).toUInt8 :: acc

def pushU32LERev (v : UInt32) (acc : List UInt8) : List UInt8 :=
  ((v >>> 24) &&& 0xFF).toUInt8 ::
  ((v >>> 16) &&& 0xFF).toUInt8 ::
  ((v >>> 8) &&& 0xFF).toUInt8 ::
  (v &&& 0xFF).toUInt8 :: acc

def pushU64LERev (v : UInt64) (acc : List UInt8) : List UInt8 :=
  let acc1 := pushU32LERev (v &&& 0xFFFFFFFF).toUInt32 acc
  pushU32LERev (v >>> 32).toUInt32 acc1

private def pushDigestRev (d : Digest) (acc : List UInt8) : List UInt8 :=
  pushU64LERev d.w3 (pushU64LERev d.w2 (pushU64LERev d.w1 (pushU64LERev d.w0 acc)))

private def pushRelocsRev (acc : List UInt8) : List StubReloc → List UInt8
  | [] => acc
  | r :: rs => pushRelocsRev (r.stub.toUInt8 :: pushU32LERev r.textOffset acc) rs

private def pushBoundaryTypesRev (acc : List UInt8) : List CanonicalTypeAbi → List UInt8
  | [] => acc
  | t :: ts =>
    let fb : UInt8 := if t.firstOrder then 1 else 0
    let acc1 := pushU32LERev (UInt32.ofNat t.abiVersion) (fb :: pushDigestRev t.typeAddr acc)
    pushBoundaryTypesRev acc1 ts

private def pushParamsRev (acc : List UInt8) : List ParamSpec → List UInt8
  | [] => acc
  | p :: ps => pushParamsRev (pushDigestRev p.typeAddr (p.tag :: acc)) ps

private def pushEntriesRev (acc : List UInt8) : List EntrySpec → List UInt8
  | [] => acc
  | e :: es =>
    let a1 := pushDigestRev e.targetAddr acc
    let a2 := pushU32LERev e.textOffset a1
    let a3 := e.kind.toUInt8 :: a2
    let a4 := pushU32LERev (listLenU64 e.params).toUInt32 a3
    let a5 := pushParamsRev a4 e.params
    let a6 := pushDigestRev e.retType a5
    pushEntriesRev a6 es

private def pushProofBodyRev (acc : List UInt8) : AdmissionProof → List UInt8
  | .devUnsigned => acc
  | .recheckCert claim cert =>
    let a1 := revAcc (pushU32LERev (listLenU64 claim).toUInt32 acc) claim
    revAcc (pushU32LERev (listLenU64 cert).toUInt32 a1) cert
  | .starkProof claim vk proof =>
    let a1 := revAcc (pushU32LERev (listLenU64 claim).toUInt32 acc) claim
    let a2 := pushDigestRev vk a1
    revAcc (pushU32LERev (listLenU64 proof).toUInt32 a2) proof

/-- Single-pass `O(N)`, `O(1)`-stack, zero-`NatLib` `.ixsip` wire encoder matching
`IxOS.Format.encodeImage` byte-for-byte. -/
def encodeImageFast (img : IxSipImage) : List UInt8 :=
  let a0 := revAcc [] magicBytes
  let a1 := pushU16LERev img.version a0
  let a2 := img.policy.toUInt8 :: img.isa.toUInt8 :: a1
  let a3 := pushU32LERev img.initOffset a2
  let a4 := pushU32LERev img.minStackBytes a3
  let a5 := pushDigestRev img.envRoot a4
  let a6 := pushU32LERev (listLenU64 img.entries).toUInt32 a5
  let a7 := pushU32LERev (listLenU64 img.text).toUInt32 a6
  let a8 := pushU32LERev (listLenU64 img.rodata).toUInt32 a7
  let a9 := pushU32LERev (listLenU64 img.relocs).toUInt32 a8
  let a10 := pushU32LERev (listLenU64 img.boundaryTypes).toUInt32 a9
  let a11 := 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: img.proof.tag :: a10
  let a12 := revAcc a11 img.text
  let a13 := revAcc a12 img.rodata
  let a14 := pushRelocsRev a13 img.relocs
  let a15 := pushBoundaryTypesRev a14 img.boundaryTypes
  let a16 := pushEntriesRev a15 img.entries
  let a17 := pushProofBodyRev a16 img.proof
  listRev a17

/-- Encode an `IxSipImage` directly to a `ByteArray` (zero `NatLib`, `O(N)` time, `O(1)` stack). -/
def encodeImageBytes (img : IxSipImage) : ByteArray :=
  ByteArray.mk (encodeImageFast img).toArray

/-! ## Little-Endian Sequential Readers Over `List UInt8` -/

private def readU8Head : List UInt8 → Option (UInt8 × List UInt8)
  | b :: rest => some (b, rest)
  | [] => none

private def readU16Head : List UInt8 → Option (UInt64 × List UInt8)
  | b0 :: b1 :: rest =>
    some (b0.toUInt64 ||| (b1.toUInt64 <<< 8), rest)
  | _ => none

private def readU32Head : List UInt8 → Option (UInt64 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    some (
      b0.toUInt64 |||
      (b1.toUInt64 <<< 8) |||
      (b2.toUInt64 <<< 16) |||
      (b3.toUInt64 <<< 24),
      rest)
  | _ => none

private def readU64Head (bs : List UInt8) : Option (UInt64 × List UInt8) :=
  match readU32Head bs with
  | none => none
  | some (lo, r1) =>
    match readU32Head r1 with
    | none => none
    | some (hi, r2) => some (lo ||| (hi <<< 32), r2)

private def sliceList (bs : List UInt8) (totalLen off len : UInt64) : Option (List UInt8) :=
  if u64Lt totalLen off || u64Lt (totalLen - off) len then none
  else
    match takeU64Rev len [] (dropU64 off bs) with
    | none => none
    | some (rev, _) => some (listRev rev)

private def readCStringHead (accRev : List UInt8) : List UInt8 → List UInt8
  | [] => listRev accRev
  | b :: rest =>
    if u8Eq b 0 then listRev accRev
    else readCStringHead (b :: accRev) rest

private def indexOffsGo (idx : UInt64) (acc : List (UInt64 × UInt64)) :
    List UInt64 → List (UInt64 × UInt64)
  | [] => listRev acc
  | off :: rest => indexOffsGo (idx + 1) ((off, idx) :: acc) rest

private def walkStrTab (curOff : UInt64) (curBytes : List UInt8)
    (acc : List (UInt64 × String)) : List (UInt64 × UInt64) → List (UInt64 × String)
  | [] => acc
  | (off, idx) :: rest =>
    let curBytes' := dropU64 (off - curOff) curBytes
    let name := strOfBytes (readCStringHead [] curBytes')
    walkStrTab off curBytes' ((idx, name) :: acc) rest

private def stripIdxNames (acc : List String) : List (UInt64 × String) → List String
  | [] => listRev acc
  | (_, s) :: rest => stripIdxNames (s :: acc) rest

/-- Resolve a list of string-table offsets in a single forward pass over `strBytes`
(`O(strBytes.length + N log N + totalNameLen)`, handling duplicates and suffix sharing). -/
private def resolveCStrings (strBytes : List UInt8) (offs : List UInt64) : List String :=
  let indexed := indexOffsGo 0 [] offs
  let byOff := sortList (fun a b => u64Le a.1 b.1) indexed
  let resolved := walkStrTab 0 strBytes [] byOff
  let byIdx := sortList (fun a b => u64Le a.1 b.1) resolved
  stripIdxNames [] byIdx

/-! ## Minimal ELF64 Structures -/

structure ElfShdr where
  nameOff   : UInt64
  shType    : UInt64
  flags     : UInt64
  addr      : UInt64
  offset    : UInt64
  size      : UInt64
  link      : UInt64
  info      : UInt64
  addralign : UInt64
  entsize   : UInt64
  name      : String := ""
  deriving Repr, Inhabited

structure ElfSym where
  name    : String
  info    : UInt64
  shndx   : UInt64
  value   : UInt64
  size    : UInt64
  deriving Repr, Inhabited

def ElfSym.bind (s : ElfSym) : UInt64 := s.info >>> 4
def ElfSym.symType (s : ElfSym) : UInt64 := s.info &&& 0xF

structure ElfRela where
  offset : UInt64
  symIdx : UInt64
  rType  : UInt64
  /-- Raw 64-bit two's-complement signed addend (`r_addend`). -/
  addend : UInt64
  deriving Repr, Inhabited

/-- User-supplied entrypoint export specification for `packElfObject`. -/
structure ExportRequest where
  symbol     : String
  targetAddr : Digest
  kind       : EntryKind := .monadic
  params     : List ParamSpec := []
  retType    : Digest := Digest.ofNats 0 0 0 1
  deriving Repr, Inhabited

/-- Packager options for `.o` → `.ixsip`. -/
structure PackOptions where
  envRoot       : Digest := Digest.ofNats 0xE0 0xE1 0xE2 0xE3
  isa           : IsaTier := .x86_64_base
  policy        : CompilePolicyTag := .plainRc
  minStackBytes : UInt32 := 65536
  initSymbol?   : Option String := some "cx_init"
  exports       : List ExportRequest := []
  boundaryTypes : List CanonicalTypeAbi := []
  proof         : AdmissionProof := .devUnsigned
  deriving Repr, Inhabited

private def devDigestLoop (h0 h1 h2 h3 : UInt64) : List UInt8 → Digest
  | [] => { w0 := h0, w1 := h1, w2 := h2, w3 := h3 }
  | b :: rest =>
    let v := b.toUInt64
    let h0' := (h0 ^^^ v) * 0x100000001b3
    let h1' := (h1 ^^^ (v + 0x31)) * 0x100000001b3
    let h2' := (h2 ^^^ (v + 0x67)) * 0x100000001b3
    let h3' := (h3 ^^^ (v + 0x9d)) * 0x100000001b3
    devDigestLoop h0' h1' h2' h3' rest

/-- Simple deterministic FNV-1a-style 256-bit placeholder digest from a symbol name
(used only when `--entry` omits an explicit 64-hex `targetAddr` during Stage 1 dev). -/
def devDigestOfName (name : String) : Digest :=
  devDigestLoop
    0xcbf29ce484222325 0x84222325cbf29ce4 0x100000001b301234 0x9e3779b97f4a7c15
    (bytesOfStr name)

/-! ## ELF64 Section, Symbol & Relocation Parsers -/

private def parseShdrsGo (rem extra : UInt64) (cur : List UInt8) (accRev : List ElfShdr) :
    Except String (List ElfShdr) :=
  match _h : rem.toNat with
  | 0 => .ok (listRev accRev)
  | _ + 1 =>
    match readU32Head cur with
    | none => .error "truncated shdr name"
    | some (nameOff, c1) =>
      match readU32Head c1 with
      | none => .error "truncated shdr type"
      | some (shType, c2) =>
        match readU64Head c2 with
        | none => .error "truncated shdr flags"
        | some (flags, c3) =>
          match readU64Head c3 with
          | none => .error "truncated shdr addr"
          | some (addr, c4) =>
            match readU64Head c4 with
            | none => .error "truncated shdr offset"
            | some (offset, c5) =>
              match readU64Head c5 with
              | none => .error "truncated shdr size"
              | some (size, c6) =>
                match readU32Head c6 with
                | none => .error "truncated shdr link"
                | some (link, c7) =>
                  match readU32Head c7 with
                  | none => .error "truncated shdr info"
                  | some (info, c8) =>
                    match readU64Head c8 with
                    | none => .error "truncated shdr align"
                    | some (addralign, c9) =>
                      match readU64Head c9 with
                      | none => .error "truncated shdr entsize"
                      | some (entsize, c10) =>
                        let sh : ElfShdr :=
                          { nameOff, shType, flags, addr, offset, size, link, info, addralign, entsize }
                        parseShdrsGo (rem - 1) extra (dropU64 extra c10) (sh :: accRev)
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (by rw [_h]; exact Nat.succ_pos _)

private def collectShdrNameOffs (acc : List UInt64) : List ElfShdr → List UInt64
  | [] => listRev acc
  | s :: rest => collectShdrNameOffs (s.nameOff :: acc) rest

private def attachShdrNames (acc : List ElfShdr) : List ElfShdr → List String → List ElfShdr
  | [], _ => listRev acc
  | s :: ss, [] => attachShdrNames ({ s with name := "" } :: acc) ss []
  | s :: ss, n :: ns => attachShdrNames ({ s with name := n } :: acc) ss ns

private def parseShdrs (objList : List UInt8) (objLen shoff shentsize shnum shstrndx : UInt64) :
    Except String (List ElfShdr) :=
  if u64Lt shentsize 64 then .error "ELF64 shentsize < 64"
  else
    let cur := dropU64 shoff objList
    match parseShdrsGo shnum (shentsize - 64) cur [] with
    | .error e => .error e
    | .ok raw =>
      let rawTree := braunOfList raw
      match braunGet? rawTree shstrndx with
      | none => .error "invalid e_shstrndx"
      | some strSec =>
        match sliceList objList objLen strSec.offset strSec.size with
        | none => .error "truncated .shstrtab"
        | some strBytes =>
          let names := resolveCStrings strBytes (collectShdrNameOffs [] raw)
          .ok (attachShdrNames [] raw names)

private structure RawSym where
  nameOff : UInt64
  info    : UInt64
  shndx   : UInt64
  value   : UInt64
  size    : UInt64

private def parseSymsGo (rem extra : UInt64) (cur : List UInt8) (accRev : List RawSym) :
    Except String (List RawSym) :=
  match _h : rem.toNat with
  | 0 => .ok (listRev accRev)
  | _ + 1 =>
    match readU32Head cur with
    | none => .error "truncated sym name"
    | some (nameOff, c1) =>
      match readU8Head c1 with
      | none => .error "truncated sym entry"
      | some (infoB, c2) =>
        match readU8Head c2 with -- skip st_other
        | none => .error "truncated sym entry"
        | some (_, c3) =>
          match readU16Head c3 with
          | none => .error "truncated sym shndx"
          | some (shndx, c4) =>
            match readU64Head c4 with
            | none => .error "truncated sym value"
            | some (value, c5) =>
              match readU64Head c5 with
              | none => .error "truncated sym size"
              | some (size, c6) =>
                let sym : RawSym := { nameOff, info := infoB.toUInt64, shndx, value, size }
                parseSymsGo (rem - 1) extra (dropU64 extra c6) (sym :: accRev)
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (by rw [_h]; exact Nat.succ_pos _)

private def collectSymNameOffs (acc : List UInt64) : List RawSym → List UInt64
  | [] => listRev acc
  | s :: rest => collectSymNameOffs (s.nameOff :: acc) rest

private def attachSymNames (acc : List ElfSym) : List RawSym → List String → List ElfSym
  | [], _ => listRev acc
  | s :: ss, [] =>
    attachSymNames ({ name := "", info := s.info, shndx := s.shndx, value := s.value, size := s.size } :: acc) ss []
  | s :: ss, n :: ns =>
    attachSymNames ({ name := n, info := s.info, shndx := s.shndx, value := s.value, size := s.size } :: acc) ss ns

private def parseSyms (objList : List UInt8) (objLen : UInt64)
    (shdrTree : Braun ElfShdr) (symSec : ElfShdr) : Except String (List ElfSym) :=
  if u64Lt symSec.entsize 24 then .error "invalid .symtab entsize"
  else
    match braunGet? shdrTree symSec.link with
    | none => .error "invalid .symtab sh_link"
    | some strSec =>
      match sliceList objList objLen strSec.offset strSec.size with
      | none => .error "truncated .strtab"
      | some strBytes =>
        let count := symSec.size / symSec.entsize
        let cur := dropU64 symSec.offset objList
        match parseSymsGo count (symSec.entsize - 24) cur [] with
        | .error e => .error e
        | .ok raw =>
          let names := resolveCStrings strBytes (collectSymNameOffs [] raw)
          .ok (attachSymNames [] raw names)

private def parseRelasGo (rem extra : UInt64) (cur : List UInt8) (accRev : List ElfRela) :
    Except String (List ElfRela) :=
  match _h : rem.toNat with
  | 0 => .ok (listRev accRev)
  | _ + 1 =>
    match readU64Head cur with
    | none => .error "truncated rela offset"
    | some (offset, c1) =>
      match readU64Head c1 with
      | none => .error "truncated rela info"
      | some (rinfo, c2) =>
        match readU64Head c2 with
        | none => .error "truncated rela addend"
        | some (addend, c3) =>
          let rel : ElfRela :=
            { offset, symIdx := rinfo >>> 32, rType := rinfo &&& 0xFFFFFFFF, addend }
          parseRelasGo (rem - 1) extra (dropU64 extra c3) (rel :: accRev)
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (by rw [_h]; exact Nat.succ_pos _)

private def parseRelas (objList : List UInt8) (relaSec : ElfShdr) :
    Except String (List ElfRela) :=
  if u64Lt relaSec.entsize 24 then .error "invalid .rela.text entsize"
  else
    let count := relaSec.size / relaSec.entsize
    parseRelasGo count (relaSec.entsize - 24) (dropU64 relaSec.offset objList) []

/-! ## Exact Signed 64-Bit Displacement Check & Single-Pass `.text` Patcher -/

/-- Exact signed 32-bit displacement encoding for `(pos : UInt64) + signed(addend) - (relOff : UInt64)`.
Returns `some w` (32-bit two's complement) iff the mathematical `Int` result lies in
`[-2^31, 2^31 - 1]`, else `none` (zero `Int`, zero `NatLib`). -/
private def rel32SignedU64 (pos addend relOff : UInt64) : Option UInt32 :=
  let limPos : UInt64 := 0x80000000
  if u64Eq (addend >>> 63) 0 then
    -- addend >= 0: delta = (pos + addend) - relOff
    let pSum := pos + addend
    if u64Lt pSum pos then
      -- P = 2^64 + pSum >= 2^64 > relOff, so delta = (2^64 - relOff) + pSum > 0
      if u64Eq relOff 0 then none
      else
        let gap := (0 : UInt64) - relOff
        if u64Lt gap limPos && u64Lt pSum (limPos - gap) then
          some (gap + pSum).toUInt32
        else none
    else
      if u64Le relOff pSum then
        let diff := pSum - relOff
        if u64Lt diff limPos then some diff.toUInt32 else none
      else
        let neg := relOff - pSum
        if u64Le neg limPos then some ((0 : UInt32) - neg.toUInt32) else none
  else
    -- addend < 0: aNeg = -addend in [1, 2^63], delta = pos - (relOff + aNeg)
    let aNeg : UInt64 := (0 : UInt64) - addend
    let nSum := relOff + aNeg
    if u64Lt nSum relOff then
      -- N = 2^64 + nSum >= 2^64 > pos, so -delta = (2^64 - pos) + nSum > 0
      if u64Eq pos 0 then none
      else
        let gap := (0 : UInt64) - pos
        if u64Le gap limPos && u64Le nSum (limPos - gap) then
          some ((0 : UInt32) - (gap + nSum).toUInt32)
        else none
    else
      if u64Le nSum pos then
        let diff := pos - nSum
        if u64Lt diff limPos then some diff.toUInt32 else none
      else
        let neg := nSum - pos
        if u64Le neg limPos then some ((0 : UInt32) - neg.toUInt32) else none

private inductive TextPatch where
  | stub (callOff relOff addend : UInt64) (symName : String)
  | writeU32 (relOff : UInt64) (val : UInt32)

private def TextPatch.startOff : TextPatch → UInt64
  | .stub callOff _ _ _ => callOff
  | .writeU32 relOff _ => relOff

private def lookupRodataOff (shndx : UInt64) : List (UInt64 × UInt64) → Option UInt64
  | [] => none
  | (i, off) :: rest => if u64Eq i shndx then some off else lookupRodataOff shndx rest

private def collectRelocPatches (shdrTree : Braun ElfShdr) (symTree : Braun ElfSym)
    (textIdx textLen rodataBaseOff : UInt64) (rodataOffsets : List (UInt64 × UInt64))
    (patchesRev : List TextPatch) (stubsRev : List StubReloc) :
    List ElfRela → Except String (List TextPatch × List StubReloc)
  | [] => .ok (patchesRev, stubsRev)
  | rel :: rest =>
    match braunGet? symTree rel.symIdx with
    | none => .error (strConcat ["relocation symIdx ", u64ToDecStr rel.symIdx, " out of bounds"])
    | some sym =>
      if !u64Eq rel.rType 2 && !u64Eq rel.rType 4 then
        .error (strConcat [
          "unsupported x86-64 relocation type ", u64ToDecStr rel.rType,
          " against symbol '", sym.name,
          "' (compile with -fPIE -fno-optimize-sibling-calls, without -fno-plt)"])
      else if u64Lt textLen 4 || u64Lt (textLen - 4) rel.offset then
        .error (strConcat ["relocation offset ", u64ToDecStr rel.offset, " out of .text bounds"])
      else if u64Eq sym.shndx 0 then
        match stubOfSymbol? sym.name with
        | none =>
          .error (strConcat [
            "forbidden external symbol '", sym.name,
            "' (only the 17 ixos_* runtime stubs are allowed)"])
        | some stub =>
          if u64Eq rel.offset 0 then
            .error (strConcat ["stub call to '", sym.name, "' at offset 0 lacks 0xE8 opcode"])
          else
            let callOff := rel.offset - 1
            let p := TextPatch.stub callOff rel.offset rel.addend sym.name
            let sr : StubReloc := { textOffset := callOff.toUInt32, stub := stub }
            collectRelocPatches shdrTree symTree textIdx textLen rodataBaseOff rodataOffsets
              (p :: patchesRev) (sr :: stubsRev) rest
      else if u64Eq sym.shndx textIdx then
        match rel32SignedU64 sym.value rel.addend rel.offset with
        | none => .error (strConcat ["internal .text reloc to '", sym.name, "' overflows Int32"])
        | some w =>
          collectRelocPatches shdrTree symTree textIdx textLen rodataBaseOff rodataOffsets
            (TextPatch.writeU32 rel.offset w :: patchesRev) stubsRev rest
      else
        match lookupRodataOff sym.shndx rodataOffsets with
        | some secOffInRodata =>
          let base1 := rodataBaseOff + secOffInRodata
          let base2 := base1 + sym.value
          if u64Lt base1 rodataBaseOff || u64Lt base2 base1 then
            .error (strConcat ["rodata reloc to '", sym.name, "' overflows Int32"])
          else
            match rel32SignedU64 base2 rel.addend rel.offset with
            | none => .error (strConcat ["rodata reloc to '", sym.name, "' overflows Int32"])
            | some w =>
              collectRelocPatches shdrTree symTree textIdx textLen rodataBaseOff rodataOffsets
                (TextPatch.writeU32 rel.offset w :: patchesRev) stubsRev rest
        | none =>
          let secName := match braunGet? shdrTree sym.shndx with
            | some sh => sh.name
            | none => strConcat ["#", u64ToDecStr sym.shndx]
          .error (strConcat [
            "unsupported relocation to section '", secName, "' (symbol '", sym.name,
            "'); SIPs may only reference .text, .rodata, or ixos_* stubs"])

private def applyTextPatches (curOff : UInt64) (accRev : List UInt8) (rem : List UInt8) :
    List TextPatch → Except String (List UInt8)
  | [] => .ok (appRev accRev rem)
  | p :: rest =>
    let start := p.startOff
    if u64Lt start curOff then
      .error "overlapping relocations in .rela.text"
    else
      match takeU64Rev (start - curOff) accRev rem with
      | none => .error "relocation offset out of .text bounds"
      | some (acc', rem') =>
        match p with
        | .stub callOff relOff addend symName =>
          match rem' with
          | op :: _ :: _ :: _ :: _ :: after =>
            if !u8Eq op callRel32Opcode then
              .error (strConcat [
                "stub relocation for '", symName, "' at ", u64ToDecStr relOff,
                " must follow 0xE8 (call rel32; compile with -fno-optimize-sibling-calls), found 0x",
                u64ToHexStr op.toUInt64])
            else if !u64Eq addend ((0 : UInt64) - 4) then
              .error (strConcat [
                "stub call to '", symName, "' has non-canonical addend ",
                i64ToDecStr addend, " (expected -4)"])
            else
              applyTextPatches (callOff + 5) (0 :: 0 :: 0 :: 0 :: op :: acc') after rest
          | _ => .error (strConcat ["relocation offset ", u64ToDecStr relOff, " out of .text bounds"])
        | .writeU32 relOff w =>
          match rem' with
          | _ :: _ :: _ :: _ :: after =>
            let b0 := (w &&& 0xFF).toUInt8
            let b1 := ((w >>> 8) &&& 0xFF).toUInt8
            let b2 := ((w >>> 16) &&& 0xFF).toUInt8
            let b3 := ((w >>> 24) &&& 0xFF).toUInt8
            applyTextPatches (relOff + 4) (b3 :: b2 :: b1 :: b0 :: acc') after rest
          | _ => .error (strConcat ["relocation offset ", u64ToDecStr relOff, " out of .text bounds"])

/-! ## Section Scan & Entrypoint Discovery -/

private structure ScanState where
  textIdx?        : Option UInt64 := none
  symIdx?         : Option UInt64 := none
  relaTextIdx?    : Option UInt64 := none
  rodataOffsets   : List (UInt64 × UInt64) := []
  mergedRodataRev : List UInt8 := []
  mergedRodataLen : UInt64 := 0

private def scanShdrs (objList : List UInt8) (objLen idx : UInt64) (st : ScanState) :
    List ElfShdr → Except String ScanState
  | [] => .ok st
  | s :: rest =>
    if strEq s.name ".text" && u64Eq s.shType 1 then
      scanShdrs objList objLen (idx + 1) { st with textIdx? := some idx } rest
    else if u64Eq s.shType 2 then
      scanShdrs objList objLen (idx + 1) { st with symIdx? := some idx } rest
    else if strEq s.name ".rela.text" && u64Eq s.shType 4 then
      scanShdrs objList objLen (idx + 1) { st with relaTextIdx? := some idx } rest
    else if (strEq s.name ".rela.rodata" || strStartsWith s.name ".rela.rodata.") &&
            u64Eq s.shType 4 && u64Lt 0 s.size then
      .error (strConcat [
        "unsupported relocations in '", s.name,
        "' (jump tables or pointer tables in .rodata are forbidden; compile with -fno-jump-tables)"])
    else if (strEq s.name ".rodata" || strStartsWith s.name ".rodata.") &&
            u64Eq s.shType 1 && u64Lt 0 s.size then
      let al := if u64Eq s.addralign 0 then 1 else s.addralign
      let padded := alignUpU64 st.mergedRodataLen al
      let padBytes := padded - st.mergedRodataLen
      let revPadded := repeatByteRev 0 padBytes st.mergedRodataRev
      match sliceList objList objLen s.offset s.size with
      | none => .error (strConcat ["truncated section ", s.name])
      | some secBytes =>
        let revNext := revAcc revPadded secBytes
        let st' : ScanState :=
          { st with
            rodataOffsets := (idx, padded) :: st.rodataOffsets
            mergedRodataRev := revNext
            mergedRodataLen := padded + s.size }
        scanShdrs objList objLen (idx + 1) st' rest
    else
      scanShdrs objList objLen (idx + 1) st rest

private def findTextSym (textIdx : UInt64) (name : String) : List ElfSym → Option ElfSym
  | [] => none
  | s :: rest =>
    if u64Eq s.shndx textIdx && strEq s.name name then some s
    else findTextSym textIdx name rest

private def buildExplicitExports (textIdx : UInt64) (syms : List ElfSym)
    (entriesRev : List EntrySpec) (namesRev : List (String × Digest)) :
    List ExportRequest → Except String (List EntrySpec × List (String × Digest))
  | [] => .ok (listRev entriesRev, listRev namesRev)
  | req :: rest =>
    match findTextSym textIdx req.symbol syms with
    | none => .error (strConcat ["exported symbol '", req.symbol, "' not found in .text"])
    | some sym =>
      let entry : EntrySpec :=
        { targetAddr := req.targetAddr
          textOffset := sym.value.toUInt32
          kind := req.kind
          params := req.params
          retType := req.retType }
      buildExplicitExports textIdx syms (entry :: entriesRev) ((req.symbol, req.targetAddr) :: namesRev) rest

private def buildAutoExports (textIdx : UInt64) (autoKind : EntryKind)
    (entriesRev : List EntrySpec) (namesRev : List (String × Digest)) :
    List ElfSym → List EntrySpec × List (String × Digest)
  | [] => (listRev entriesRev, listRev namesRev)
  | sym :: rest =>
    if u64Eq sym.shndx textIdx && u64Eq sym.bind 1 && u64Eq sym.symType 2 &&
       !strIsEmpty sym.name && !strEq sym.name "cx_init" && !strEq sym.name "cx_drop" &&
       !strEndsWith sym.name ".placed" then
      let ta := devDigestOfName sym.name
      let entry : EntrySpec :=
        { targetAddr := ta
          textOffset := sym.value.toUInt32
          kind := autoKind
          params := []
          retType := { w0 := 0, w1 := 0, w2 := 0, w3 := 1 } }
      buildAutoExports textIdx autoKind (entry :: entriesRev) ((sym.name, ta) :: namesRev) rest
    else
      buildAutoExports textIdx autoKind entriesRev namesRev rest

/-! ## Top-Level `.o` → `.ixsip` Packager -/

/-- Compile/package an x86-64 ELF64 relocatable object byte list into a validated `.ixsip` image
(avoids single-cell `ByteArray` size caps under 64 KiB `--ixos-slab` SIP execution).
Returns `(image, resolvedEntryNames)` where `resolvedEntryNames` pairs each exported symbol
with its 256-bit `targetAddr` for CLI diagnostics. -/
def packElfList (objList : List UInt8) (opts : PackOptions) :
    Except String (IxSipImage × List (String × Digest)) := do
  let objLen := listLenU64 objList
  if u64Lt objLen 64 then throw "file too small for ELF64 header"
  let (eType, eMachine, shoff, shentsize, shnum, shstrndx) ←
    match objList with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: rest6 =>
      if !u8Eq b0 0x7F || !u8Eq b1 0x45 || !u8Eq b2 0x4C || !u8Eq b3 0x46 then
        .error "not an ELF file (bad magic)"
      else if !u8Eq b4 2 || !u8Eq b5 1 then
        .error "expected ELF64 little-endian"
      else
        let r16 := dropU64 10 rest6
        match readU16Head r16 with
        | none => .error "truncated e_type"
        | some (eType, r18) =>
          match readU16Head r18 with
          | none => .error "truncated e_machine"
          | some (eMachine, r20) =>
            if !u64Eq eType 1 then
              .error (strConcat ["expected ET_REL (1), got ", u64ToDecStr eType])
            else if !u64Eq eMachine 62 then
              .error (strConcat ["expected EM_X86_64 (62), got ", u64ToDecStr eMachine])
            else
              let r40 := dropU64 20 r20
              match readU64Head r40 with
              | none => .error "truncated e_shoff"
              | some (shoff, r48) =>
                let r58 := dropU64 10 r48
                match readU16Head r58 with
                | none => .error "truncated e_shentsize"
                | some (shentsize, r60) =>
                  match readU16Head r60 with
                  | none => .error "truncated e_shnum"
                  | some (shnum, r62) =>
                    match readU16Head r62 with
                    | none => .error "truncated e_shstrndx"
                    | some (shstrndx, _) =>
                      .ok (eType, eMachine, shoff, shentsize, shnum, shstrndx)
    | _ => .error "file too small for ELF64 header"
  let _ := (eType, eMachine)

  let shdrs ← parseShdrs objList objLen shoff shentsize shnum shstrndx
  let shdrTree := braunOfList shdrs
  let scan ← scanShdrs objList objLen 0 {} shdrs

  let some textIdx := scan.textIdx? | throw "missing .text section"
  let some symIdx := scan.symIdx? | throw "missing .symtab section"
  let some textSec := braunGet? shdrTree textIdx | throw "missing .text section"
  let some symSec := braunGet? shdrTree symIdx | throw "missing .symtab section"
  let some textSlice := sliceList objList objLen textSec.offset textSec.size
    | throw "truncated .text"
  if u64Eq textSec.size 0 then throw "empty .text section"

  let syms ← parseSyms objList objLen shdrTree symSec
  let symTree := braunOfList syms
  let rodataBaseOff := alignUpU64 textSec.size 4096

  let (textPatched, stubRelocs) ←
    match scan.relaTextIdx? with
    | none => .ok (textSlice, [])
    | some rIdx =>
      match braunGet? shdrTree rIdx with
      | none => .ok (textSlice, [])
      | some relaSec => do
        let relas ← parseRelas objList relaSec
        let (patchesRev, stubsRev) ←
          collectRelocPatches shdrTree symTree textIdx textSec.size rodataBaseOff
            scan.rodataOffsets [] [] relas
        let sortedPatches := sortList (fun a b => u64Le a.startOff b.startOff) patchesRev
        let patched ← applyTextPatches 0 [] textSlice sortedPatches
        let sortedStubs :=
          sortList (fun a b => u64Le a.textOffset.toUInt64 b.textOffset.toUInt64) stubsRev
        .ok (patched, sortedStubs)

  let initOff : UInt32 :=
    match opts.initSymbol? with
    | some initName =>
      match findTextSym textIdx initName syms with
      | some s => s.value.toUInt32
      | none => 0
    | none => 0

  let (entries, resolvedNames) ←
    match opts.exports with
    | [] =>
      let autoKind : EntryKind :=
        if allBool (fun r => r.stub.isPureAllowed) stubRelocs then .pure else .monadic
      .ok (buildAutoExports textIdx autoKind [] [] syms)
    | exps =>
      buildExplicitExports textIdx syms [] [] exps

  match entries with
  | [] => throw "no exported entrypoints found in .text (pass --entry <sym>[=<hex64>])"
  | _ :: _ => pure ()

  let img : IxSipImage :=
    { version := currentVersion
      isa := opts.isa
      policy := opts.policy
      initOffset := initOff
      minStackBytes := opts.minStackBytes
      envRoot := opts.envRoot
      entries := entries
      text := textPatched
      rodata := listRev scan.mergedRodataRev
      relocs := stubRelocs
      boundaryTypes := opts.boundaryTypes
      proof := opts.proof }

  if !validateImageFast img then
    throw "packaged .ixsip image failed IxOS.Format.validateImage (check stack alignment, pure-stub rules, or duplicate targetAddr)"

  return (img, resolvedNames)

/-- Compile/package an x86-64 ELF64 relocatable object `.o` (`ByteArray`) into a validated `.ixsip`
image. Thin wrapper over `packElfList`. -/
def packElfObject (objBytes : ByteArray) (opts : PackOptions) :
    Except String (IxSipImage × List (String × Digest)) :=
  packElfList objBytes.data.toList opts

end IxOS.ElfPack
