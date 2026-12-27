import IxOS.Abi

/-!
# `IxOS.Shell` — 100% Pure-Ix Capability-Native Shell & Content-Addressed Catalog/Store

Implements BOTH the unprivileged **Catalog/Store SIP** (`runCatalogActor`) and the
**Capability-Native Interactive Shell SIP** (`runShellActor`) in 100% pure Ix (compiled via
`ix` -> `ixcc --ixos` -> `ixos-compile pack` with zero C in either SIP!).

## Design & Invariants
- **`IxCC`-native pure `Init` subset (zero `NatLib`):** Every string, decimal, hex, path,
  tokenization, and `readdir` table formatter operates over `List UInt8` using branchless
  `IxOS.Fs.{u8Eq, u64Eq, u64Lt}` and tail-recursive `UInt64` loops proved terminating via
  `u64_sub_one_lt`. `String` construction carries erased `ByteArray.IsValidUTF8` proofs so
  UTF-8 literals (such as `—`) are preserved verbatim with zero runtime validation cost.
- **Single-table packed ASCII templates (`PackStr` + `fmtMsg`):** Compile-time elaboration
  macros (`pk!`, `p!`, `pw!`) pack constant ASCII strings 8 chars per 56-bit immediate
  `UInt64` (`< 2^63`). All 18 Catalog seed entries live in `catalogTablePack`, all Shell
  messages/templates/badges/errnos live in `shellMsgPack` (formatted with `'^'` substitution
  via `fmtMsg`), well-known `Hash256`s live in `wellKnownHashes`, and command dispatch scans
  `cmdWordsPack`, keeping `ix_catalog.o` + `ix_shell.o` compact (`< 400 KiB` combined).
- **Exact extended `ixos_actor_entry` ABI:** `ExtendedActorEvent` (`tags 0..7`) and
  `ExtendedActorStep` (`tags 0..23`) match `IxOS/tender/tender.c` constructor-for-constructor.
- **O(1)-arena streamed Store loading (> 64 KiB):** `runCatalogActor` streams `.ixsip`
  packages in 4,093-byte chunks (`readStoreChunk`), and `runShellActor` clones each chunk
  into its own writable heap before `recvChan` so each `PF_R` IPC arena is dropped
  immediately (never holding > 1 `PF_R` arena regardless of binary size up to 2 MiB!).
- **Least-privilege launching & concurrent zero-copy pipelines:** `run` defaults to an
  attenuated read-only `DirCap` (or `--mock` virtual MockFS), enforces `lock` on `--rw`,
  and `pipe` composes linear chains (`src -> xform* -> sink`), dynamic parameterized stages
  (`ix-cat`, `ix-grep`, `ix-save-to` via `StreamConfig`), and zero-copy `PF_R` `tee` fan-out
  (`-> tee sinkA , sinkB`) using 100% race-free backwards spawning.
-/

set_option autoImplicit false

namespace IxOS.Shell

open IxOS.Fs
open IxOS.Abi

/-! ## 1. Extended `ixos_actor_entry` Actor ABI (`tags 0..7` / `0..23`) -/

/-- Extended actor event matching `IxOS/tender/tender.c` `ixos_actor_entry` (`evTag 0..7`). -/
inductive ExtendedActorEvent (Obj : Type) where
  | init
  | okWord    (val : UInt64)
  | okObj     (obj : Obj) (info : UInt64)
  | err       (code : UInt64)
  | okReply   (rep : FsResp) (info : UInt64)
  | okCfg     (cfg : StreamConfig) (info : UInt64)
  | okBytes   (bs : ByteArray) (info : UInt64)
  | okCatResp (resp : CatalogResp) (info : UInt64)

/-- Extended actor step matching `IxOS/tender/tender.c` `ixos_actor_entry` (`tag 0..27`
in exact constructor order). -/
inductive ExtendedActorStep (S A B : Type) where
  | exit              (code : UInt64)
  | yield             (next : S)
  | log               (code v0 v1 : UInt64) (next : S)
  | sendFrozen        (chanIdx : UInt64) (val : A) (next : S)
  | sendOwned         (chanIdx : UInt64) (val : A) (next : S)
  | recv              (chanIdx : UInt64) (next : S)
  | callWord          (slotIdx arg retOwned : UInt64) (next : S)
  | callFrozen        (slotIdx : UInt64) (val : B) (retOwned : UInt64) (next : S)
  | callOwned         (slotIdx : UInt64) (val : B) (retOwned : UInt64) (next : S)
  | sendStream        (chanIdx : UInt64) (val : A) (next : S)
  | consoleReadLine   (next : S)
  | consoleWrite      (text : String) (next : S)
  | lookupEntry       (target : Hash256) (next : S)
  | readStoreChunk    (name : String) (offset : UInt64) (next : S)
  | loadCodeChunks    (chunks : List ByteArray) (next : S)
  | openChan          (typeHash : Hash256) (cap : UInt64) (next : S)
  | killSip           (sid : UInt64) (next : S)
  | spawnTyped        (target : Hash256) (args : List DynSpawnArg) (next : S)
  | callPureFrozen    (target argType retType : Hash256) (val : FsResp) (next : S)
  | sendChan          (cid : UInt64) (typeHash : Hash256) (val : A) (next : S)
  | recvChan          (cid : UInt64) (typeHash : Hash256) (evTag : UInt64) (next : S)
  | spawnRaw          (target : Hash256) (a0 a1 a2 : UInt64) (next : S)
  | sendCatChan       (cid : UInt64) (typeHash : Hash256) (val : CatalogReq) (next : S)
  | getBootInfo       (next : S)
  | stageCodeChunk    (chunk : ByteArray) (flags : UInt64) (next : S)
  | dropCaps          (mask : UInt64) (next : S)
  | queryMonitorStats (next : S)
  | spawnTypedCaps    (target : Hash256) (capMask : UInt64) (args : List DynSpawnArg) (next : S)

abbrev CatalogEvent := ExtendedActorEvent CatalogReq
abbrev ShellEvent   := ExtendedActorEvent FsReq

abbrev CatalogStep (S : Type) := ExtendedActorStep S CatalogResp FsResp
abbrev ShellStep   (S : Type) := ExtendedActorStep S FsReq FsResp

/-! ## 2. Pure-Ix `IxCC`-Safe List, String, Packed ASCII, Decimal, Hex64 & Path Helpers -/

private theorem u64_sub_one_lt {x : UInt64} (h : 0 < x.toNat) : (x - 1).toNat < x.toNat := by
  have hle : (1 : UInt64) ≤ x := UInt64.le_iff_toNat_le.mpr h
  rw [UInt64.toNat_sub_of_le x 1 hle]
  simp
  omega

private theorem u64Eq_eq_decide (a b : UInt64) : u64Eq a b = decide (a = b) := by
  unfold u64Eq
  by_cases h : a = b
  · subst h
    have hz : (a ^^^ a).toNat = 0 := by
      rw [UInt64.toNat_xor]
      apply Nat.eq_of_testBit_eq
      intro i
      simp
    simp
  · have hne : (a ^^^ b).toNat ≠ 0 := by
      intro hz
      apply h
      apply UInt64.toNat_inj.mp
      apply Nat.eq_of_testBit_eq
      intro i
      have htb : (a ^^^ b).toNat.testBit i = false := by simp [hz]
      rw [UInt64.toNat_xor, Nat.testBit_xor] at htb
      cases ha : a.toNat.testBit i <;> cases hb : b.toNat.testBit i <;> simp_all
    cases hx : (a ^^^ b).toNat with
    | zero => exact absurd hx hne
    | succ _ => simp [h]

private theorem u64Lt_eq_decide {a b : UInt64} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    u64Lt a b = decide (a.toNat < b.toNat) := by
  unfold u64Lt
  rw [u64Eq_eq_decide, u64Eq_eq_decide]
  have hshift : ∀ x : UInt64, (x >>> (63 : UInt64)).toNat = x.toNat / 2 ^ 63 := by
    intro x
    rw [UInt64.toNat_shiftRight]
    have h63 : (63 : UInt64).toNat % 64 = 63 := by decide
    rw [h63, Nat.shiftRight_eq_div_pow]
  by_cases heq : a = b
  · subst heq; simp
  · have hneNat : a.toNat ≠ b.toNat := fun h => heq (UInt64.toNat_inj.mp h)
    by_cases hlt : a.toNat < b.toNat
    · have hle : a ≤ b := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hlt)
      have hsub : (b - a).toNat = b.toNat - a.toNat := UInt64.toNat_sub_of_le b a hle
      have hdiv : ((b - a) >>> (63 : UInt64)).toNat = 0 := by
        rw [hshift, hsub]; exact Nat.div_eq_of_lt (by omega)
      have hzero : (b - a) >>> (63 : UInt64) = 0 := UInt64.toNat_inj.mp hdiv
      simp [heq, hlt, hzero]
    · have hgt : b.toNat < a.toNat := by omega
      have hsub : (b - a).toNat = 2 ^ 64 - a.toNat + b.toNat := by
        rw [UInt64.toNat_sub, Nat.mod_eq_of_lt (by omega)]
      have hdiv : ((b - a) >>> (63 : UInt64)).toNat ≠ 0 := by
        rw [hshift, hsub]
        have hpos : 1 ≤ (2 ^ 64 - a.toNat + b.toNat) / 2 ^ 63 :=
          Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 63) |>.mpr (by omega)
        omega
      have hnz : (b - a) >>> (63 : UInt64) ≠ 0 := fun hz => hdiv (by rw [hz]; rfl)
      simp [heq, hlt, hnz]

private def revAcc {α : Type} (acc : List α) : List α → List α
  | [] => acc
  | x :: xs => revAcc (x :: acc) xs

private def listRev {α : Type} (xs : List α) : List α :=
  revAcc [] xs

private def appRev {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => appRev xs (x :: ys)

private def listApp {α : Type} (xs ys : List α) : List α :=
  appRev (revAcc [] xs) ys

private def listLenU64Go {α : Type} (acc : UInt64) : List α → UInt64
  | [] => acc
  | _ :: xs => listLenU64Go (acc + 1) xs

private def listLenU64 {α : Type} (xs : List α) : UInt64 :=
  listLenU64Go 0 xs

/-- Bounded structural length test: returns `true` iff `limit < xs.length`, stopping early
after `limit + 1` elements (tail-recursive, O(1) stack, zero `NatLib`, zero overflow). -/
def listLenExceeds {α : Type} (limit : UInt64) : List α → Bool
  | [] => false
  | _ :: rest =>
    if u64Eq limit 0 then true
    else listLenExceeds (limit - 1) rest

theorem listLenExceeds_iff {α : Type} (limit : UInt64) (xs : List α) :
    listLenExceeds limit xs = true ↔ limit.toNat < xs.length := by
  induction xs generalizing limit with
  | nil => simp [listLenExceeds]
  | cons _ rest ih =>
    unfold listLenExceeds
    rw [u64Eq_eq_decide]
    by_cases hz : limit = 0
    · subst hz; simp
    · have hpos : 0 < limit.toNat := by
        cases h : limit.toNat with
        | zero => exact absurd (UInt64.toNat_inj.mp h) hz
        | succ _ => omega
      have hsub : (limit - 1).toNat = limit.toNat - 1 := by
        have hle : (1 : UInt64) ≤ limit := UInt64.le_iff_toNat_le.mpr hpos
        rw [UInt64.toNat_sub_of_le limit 1 hle]; rfl
      simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons, ih, hsub]
      omega

private def nthU64 (xs : List UInt64) (idx : UInt64) : UInt64 :=
  match xs with
  | [] => 0
  | x :: rest => if u64Eq idx 0 then x else nthU64 rest (idx - 1)

private def repeatByteGo (b : UInt8) (rem : UInt64) (acc : List UInt8) : List UInt8 :=
  match _h : rem.toNat with
  | 0 => acc
  | _ + 1 => repeatByteGo b (rem - 1) (b :: acc)
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (by omega)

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
  if u64Lt b.toUInt64 128 then b else 63

private def sanitizeAsciiRev (acc : List UInt8) : List UInt8 → List UInt8
  | [] => acc
  | b :: rest => sanitizeAsciiRev (sanitizeAsciiByte b :: acc) rest

private def sanitizeAscii (bs : List UInt8) : List UInt8 :=
  revAcc [] (sanitizeAsciiRev [] bs)

private theorem sanitizeAsciiByte_lt (b : UInt8) : (sanitizeAsciiByte b).toNat < 128 := by
  unfold sanitizeAsciiByte
  split
  · rename_i h
    by_cases hlt : b.toNat < 128
    · exact hlt
    · exfalso
      unfold u64Lt u64Eq at h
      have hb256 : b.toNat < 256 := b.toBitVec.isLt
      have h64 : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
      have h128 : (128 : UInt64).toNat = 128 := by decide
      cases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hlt) with
      | inl heq =>
        have hbeq : b.toUInt64 = 128 := UInt64.toNat_inj.mp (by omega)
        rw [hbeq] at h
        simp at h
      | inr hgt =>
        have hsub : ((128 : UInt64) - b.toUInt64).toNat = 2 ^ 64 - b.toNat + 128 := by
          rw [UInt64.toNat_sub, h64, h128, Nat.mod_eq_of_lt (by omega)]
        have hshr : ((128 : UInt64) - b.toUInt64).toNat >>> 63 = 1 := by
          rw [hsub, Nat.shiftRight_eq_div_pow]; omega
        simp [hshr] at h
  · decide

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

/-- 2-constructor non-Nat-shaped structural tag for non-tail self-recursive out-of-line
helpers (keeps `IxCC`'s `SmallInline` from duplicating multi-call or table-holding helpers
with zero `WellFounded.fix`, zero `natPred`, zero arm duplication, and 1 immediate branch). -/
private inductive Step2 where
  | stop
  | go (dummy : UInt64) (next : Step2)

private def strOfBytesGo (f : Step2) (bs : List UInt8) : String :=
  match f with
  | Step2.stop =>
    String.ofByteArray (ByteArray.mk (sanitizeAscii bs).toArray)
      (ByteArray.IsValidUTF8.intro ((sanitizeAscii bs).map fun b => Char.ofNat b.toNat)
        (by
          rw [utf8Encode_ascii (sanitizeAscii bs)]
          intro b hb
          rw [sanitizeAscii_eq, List.mem_map] at hb
          rcases hb with ⟨x, _, rfl⟩
          exact sanitizeAsciiByte_lt x))
  | Step2.go _ s =>
    let r := strOfBytesGo s bs
    String.ofByteArray r.toByteArray r.isValidUTF8

/-- Construct a valid UTF-8 `String` from `List UInt8` (ASCII preserved verbatim, bytes `≥ 128`
mapped to `'?'`; erased `IsValidUTF8` proof, zero `NatLib`, kept out-of-line). -/
def strOfBytes (bs : List UInt8) : String :=
  strOfBytesGo Step2.stop bs

/-! ### Compact 7-Bit Packed ASCII Strings (8 chars per 56-bit immediate `UInt64`) -/

/-- Packed 7-bit ASCII string cell (8 ASCII bytes per immediate `UInt64`, up to 128 chars per
`w16` cell) to avoid per-byte `Array.set` code bloat in `IxCC`. -/
inductive PackStr where
  | nil
  | w1 (a : UInt64)
  | w2 (a b : UInt64)
  | w4 (a b c d : UInt64)
  | w8 (a b c d e f g h : UInt64) (rest : PackStr)
  | w16 (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : UInt64) (rest : PackStr)

private theorem mask7_toUInt8_lt (w : UInt64) : ((w &&& 0x7F).toUInt8).toNat < 128 := by
  have h1 : (w &&& 0x7F).toNat ≤ (0x7F : UInt64).toNat := by
    rw [UInt64.toNat_and]
    exact Nat.and_le_right
  have h2 : (0x7F : UInt64).toNat = 127 := by decide
  rw [UInt64.toNat_toUInt8, Nat.mod_eq_of_lt (by omega)]
  omega

private def unpackWGo (rem w : UInt64) (accRev : List UInt8) : List UInt8 :=
  match _h : rem.toNat with
  | 0 => accRev
  | _ + 1 =>
    if u64Eq w 0 then accRev
    else unpackWGo (rem - 1) (w >>> 7) (((w &&& 0x7F).toUInt8) :: accRev)
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (by omega)

private theorem unpackWGo_lt (rem w : UInt64) (accRev : List UInt8)
    (hacc : ∀ b ∈ accRev, b.toNat < 128) :
    ∀ b ∈ unpackWGo rem w accRev, b.toNat < 128 := by
  fun_induction unpackWGo rem w accRev with
  | case1 => exact hacc
  | case2 => exact hacc
  | case3 rem w accRev _ _ _ ih =>
    apply ih
    intro b hb
    cases hb with
    | head => exact mask7_toUInt8_lt w
    | tail _ hmem => exact hacc b hmem

private def unpack4 (a b c d : UInt64) (accRev : List UInt8) : List UInt8 :=
  unpackWGo 8 d (unpackWGo 8 c (unpackWGo 8 b (unpackWGo 8 a accRev)))

private theorem unpack4_lt (a b c d : UInt64) (accRev : List UInt8)
    (hacc : ∀ x ∈ accRev, x.toNat < 128) :
    ∀ x ∈ unpack4 a b c d accRev, x.toNat < 128 :=
  unpackWGo_lt 8 d _ (unpackWGo_lt 8 c _ (unpackWGo_lt 8 b _ (unpackWGo_lt 8 a accRev hacc)))

private def unpackPackRev (accRev : List UInt8) : PackStr → List UInt8
  | PackStr.nil => accRev
  | PackStr.w1 a => unpackWGo 8 a accRev
  | PackStr.w2 a b => unpackWGo 8 b (unpackWGo 8 a accRev)
  | PackStr.w4 a b c d => unpack4 a b c d accRev
  | PackStr.w8 a b c d e f g h rest =>
    unpackPackRev (unpack4 e f g h (unpack4 a b c d accRev)) rest
  | PackStr.w16 a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 rest =>
    let r1 := unpack4 a4 a5 a6 a7 (unpack4 a0 a1 a2 a3 accRev)
    let r2 := unpack4 b4 b5 b6 b7 (unpack4 b0 b1 b2 b3 r1)
    unpackPackRev r2 rest

private theorem unpackPackRev_lt (p : PackStr) (accRev : List UInt8)
    (hacc : ∀ b ∈ accRev, b.toNat < 128) :
    ∀ b ∈ unpackPackRev accRev p, b.toNat < 128 := by
  induction p generalizing accRev with
  | nil => exact hacc
  | w1 a => exact unpackWGo_lt 8 a accRev hacc
  | w2 a b => exact unpackWGo_lt 8 b _ (unpackWGo_lt 8 a accRev hacc)
  | w4 a b c d => exact unpack4_lt a b c d accRev hacc
  | w8 a b c d e f g h rest ih =>
    exact ih _ (unpack4_lt e f g h _ (unpack4_lt a b c d accRev hacc))
  | w16 a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 rest ih =>
    exact ih _ (unpack4_lt b4 b5 b6 b7 _ (unpack4_lt b0 b1 b2 b3 _
      (unpack4_lt a4 a5 a6 a7 _ (unpack4_lt a0 a1 a2 a3 accRev hacc))))

private def unpackBytes (p : PackStr) : List UInt8 :=
  listRev (unpackPackRev [] p)

/-- Decode a compact `PackStr` into a valid UTF-8 `String` (tail-recursive, zero `NatLib`). -/
def unpackStr (p : PackStr) : String :=
  let bs := listRev (unpackPackRev [] p)
  String.ofByteArray (ByteArray.mk bs.toArray)
    (ByteArray.IsValidUTF8.intro (bs.map fun b => Char.ofNat b.toNat)
      (by
        rw [utf8Encode_ascii bs]
        intro b hb
        have hmem : b ∈ unpackPackRev [] p := by
          simpa [bs, listRev, revAcc_eq] using hb
        exact unpackPackRev_lt p [] (fun _ h => nomatch h) b hmem))

private def bytesEqWord8 (w : UInt64) : List UInt8 → Bool
  | [] => u64Eq w 0
  | b :: rest =>
    if u64Eq w 0 then false
    else if u8Eq b ((w &&& 0x7F).toUInt8) then bytesEqWord8 (w >>> 7) rest
    else false

private def eqWord8Go (f : Step2) (s : String) (w : UInt64) : Bool :=
  match f with
  | Step2.stop => bytesEqWord8 w (bytesOfStr s)
  | Step2.go _ next => !(eqWord8Go next s w)

private def eqWord8 (s : String) (w : UInt64) : Bool :=
  eqWord8Go Step2.stop s w

-- Compile-time elaboration helpers (expanded away before kernel/Ixon sees any term).
private def packOneWord (bs : List UInt8) : UInt64 :=
  let rec go (sh acc : UInt64) : List UInt8 → UInt64
    | [] => acc
    | b :: rest => go (sh + 7) (acc ||| ((b.toUInt64 &&& 0x7F) <<< sh)) rest
  go 0 0 bs

private def packBytesToWords : List UInt8 → List UInt64
  | [] => []
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    packOneWord [b0, b1, b2, b3, b4, b5, b6, b7] :: packBytesToWords rest
  | rem => [packOneWord rem]

private def checkAsciiNonNul : List UInt8 → Bool
  | [] => true
  | b :: rest => (b != 0 && b < 128) && checkAsciiNonNul rest

private def mkNumTerm (v : UInt64) : Lean.TSyntax `term :=
  Lean.Syntax.mkNumLit (toString v.toNat)

private def mkPackSyntax : List UInt64 → Lean.MacroM (Lean.TSyntax `term)
  | [] => `(PackStr.nil)
  | [a] => `(PackStr.w1 $(mkNumTerm a))
  | [a, b] => `(PackStr.w2 $(mkNumTerm a) $(mkNumTerm b))
  | [a, b, c] => `(PackStr.w4 $(mkNumTerm a) $(mkNumTerm b) $(mkNumTerm c) 0)
  | [a, b, c, d] => `(PackStr.w4 $(mkNumTerm a) $(mkNumTerm b) $(mkNumTerm c) $(mkNumTerm d))
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 ::
    b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest => do
    let r ← mkPackSyntax rest
    `(PackStr.w16 $(mkNumTerm a0) $(mkNumTerm a1) $(mkNumTerm a2) $(mkNumTerm a3)
                  $(mkNumTerm a4) $(mkNumTerm a5) $(mkNumTerm a6) $(mkNumTerm a7)
                  $(mkNumTerm b0) $(mkNumTerm b1) $(mkNumTerm b2) $(mkNumTerm b3)
                  $(mkNumTerm b4) $(mkNumTerm b5) $(mkNumTerm b6) $(mkNumTerm b7) $r)
  | a :: b :: c :: d :: e :: f :: g :: h :: rest => do
    let r ← mkPackSyntax rest
    `(PackStr.w8 $(mkNumTerm a) $(mkNumTerm b) $(mkNumTerm c) $(mkNumTerm d)
                 $(mkNumTerm e) $(mkNumTerm f) $(mkNumTerm g) $(mkNumTerm h) $r)
  | [a, b, c, d, e] =>
    `(PackStr.w8 $(mkNumTerm a) $(mkNumTerm b) $(mkNumTerm c) $(mkNumTerm d)
                 $(mkNumTerm e) 0 0 0 PackStr.nil)
  | [a, b, c, d, e, f] =>
    `(PackStr.w8 $(mkNumTerm a) $(mkNumTerm b) $(mkNumTerm c) $(mkNumTerm d)
                 $(mkNumTerm e) $(mkNumTerm f) 0 0 PackStr.nil)
  | [a, b, c, d, e, f, g] =>
    `(PackStr.w8 $(mkNumTerm a) $(mkNumTerm b) $(mkNumTerm c) $(mkNumTerm d)
                 $(mkNumTerm e) $(mkNumTerm f) $(mkNumTerm g) 0 PackStr.nil)

local syntax:max "pk!" str : term
local macro_rules
  | `(pk! $s:str) => do
    let bs := s.getString.toByteArray.data.toList
    if !checkAsciiNonNul bs then
      Lean.Macro.throwError "pk! requires non-NUL 7-bit ASCII string"
    mkPackSyntax (packBytesToWords bs)

local syntax:max "p!" str : term
local macro_rules
  | `(p! $s:str) => do
    let bs := s.getString.toByteArray.data.toList
    if !checkAsciiNonNul bs then
      Lean.Macro.throwError "p! requires non-NUL 7-bit ASCII string"
    let p ← mkPackSyntax (packBytesToWords bs)
    `(unpackStr $p)

local syntax:max "pw!" str : term
local macro_rules
  | `(pw! $s:str) => do
    let bs := s.getString.toByteArray.data.toList
    if !checkAsciiNonNul bs || bs.length > 8 then
      Lean.Macro.throwError "pw! requires <= 8 non-NUL 7-bit ASCII bytes"
    pure (mkNumTerm (packOneWord bs))

/-- Single shared UTF-8 em-dash literal (`—`) reused by banner and error messages. -/
private def emDash : String := "—"

private def strAppendGo (f : Step2) (a b : String) : String :=
  match f with
  | Step2.stop =>
    String.ofByteArray
      (ByteArray.mk (listApp a.toByteArray.data.toList b.toByteArray.data.toList).toArray)
      (by
        rw [listApp_eq, ba_append_eq]
        exact (a ++ b).isValidUTF8)
  | Step2.go _ s =>
    let r := strAppendGo s a b
    String.ofByteArray r.toByteArray r.isValidUTF8

/-- Concatenate two `String`s preserving arbitrary UTF-8 (zero `NatLib`, kept out-of-line). -/
def strAppend (a b : String) : String :=
  strAppendGo Step2.stop a b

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

/-- Single-pass O(n) concatenation of a `List String` preserving arbitrary UTF-8 (zero `NatLib`). -/
def strConcat (xs : List String) : String :=
  strConcatGo [] ⟨[], by apply ByteArray.ext; rfl⟩ xs

private def bytesEq : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | a :: as, b :: bs => if u8Eq a b then bytesEq as bs else false
  | _, _ => false

/-- Exact byte-level `String` equality (zero `NatLib`). -/
def strEq (a b : String) : Bool :=
  bytesEq (bytesOfStr a) (bytesOfStr b)

/-- True iff `s` is the empty string (zero `NatLib`). -/
def strIsEmpty (s : String) : Bool :=
  match bytesOfStr s with
  | [] => true
  | _ :: _ => false

private def asciiLowerU64 (b : UInt8) : UInt64 :=
  let n := b.toUInt64
  if u64Lt 64 n && u64Lt n 91 then n + 32 else n

/-- Convert ASCII uppercase `'A'..'Z'` (`65..90`) to lowercase `'a'..'z'` (`97..122`). -/
def asciiLowerByte (b : UInt8) : UInt8 :=
  (asciiLowerU64 b).toUInt8

private def bytesStartsWithCI : List UInt8 → List UInt8 → Bool
  | _, [] => true
  | [], _ :: _ => false
  | h :: hs, p :: ps =>
    if u64Eq (asciiLowerU64 h) (asciiLowerU64 p) then bytesStartsWithCI hs ps else false

/-- Case-insensitive ASCII prefix test (zero `NatLib`). -/
def strStartsWithCI (s pfx : String) : Bool :=
  bytesStartsWithCI (bytesOfStr s) (bytesOfStr pfx)

private def bytesContainsCI (hay needle : List UInt8) : Bool :=
  match needle with
  | [] => true
  | _ =>
    match hay with
    | [] => false
    | _ :: rest =>
      if bytesStartsWithCI hay needle then true else bytesContainsCI rest needle

/-- Case-insensitive ASCII substring search (zero `NatLib`). -/
def strContainsCI (hay needle : String) : Bool :=
  bytesContainsCI (bytesOfStr hay) (bytesOfStr needle)

/-- Right-pad `s` with ASCII spaces to at least `width` bytes. -/
def padRight (s : String) (width : UInt64) : String :=
  let len := listLenU64 (bytesOfStr s)
  if u64Lt len width then
    strAppend s (strOfBytes (repeatByteGo 32 (width - len) []))
  else s

/-- Left-pad `s` with ASCII spaces to at least `width` bytes. -/
def padLeft (s : String) (width : UInt64) : String :=
  let len := listLenU64 (bytesOfStr s)
  if u64Lt len width then
    strAppend (strOfBytes (repeatByteGo 32 (width - len) [])) s
  else s

private def u64ToDecGo (rem n : UInt64) (acc : List UInt8) : List UInt8 :=
  match _h : rem.toNat with
  | 0 => acc
  | _ + 1 =>
    if u64Eq n 0 then acc
    else
      let d : UInt8 := (48 : UInt8) + (n % 10).toUInt8
      u64ToDecGo (rem - 1) (n / 10) (d :: acc)
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (by omega)

/-- Format a `UInt64` as ASCII decimal bytes (zero `NatLib`). -/
def u64ToDecBytes (n : UInt64) : List UInt8 :=
  if u64Eq n 0 then [48] else u64ToDecGo 20 n []

private def u64ToDecStrGo (f : Step2) (n : UInt64) : String :=
  match f with
  | Step2.stop => strOfBytes (u64ToDecBytes n)
  | Step2.go _ s => let r := u64ToDecStrGo s n; strAppend r r

/-- Format a `UInt64` as an ASCII decimal `String` (zero `NatLib`, kept out-of-line). -/
def u64ToDecStr (n : UInt64) : String :=
  u64ToDecStrGo Step2.stop n

/-- `floor((2^63 - 1) / 10) = 922337203685477580 < 2^63` (immediate 63-bit constant). -/
private def maxU63Div10 : UInt64 := 922337203685477580

private def parseU64Go (acc : UInt64) : List UInt8 → Option UInt64
  | [] => some acc
  | b :: rest =>
    let n := b.toUInt64
    if u64Lt 47 n && u64Lt n 58 then
      let d := n - 48
      if u64Lt maxU63Div10 acc then none
      else if u64Eq acc maxU63Div10 && u64Lt 7 d then none
      else parseU64Go (acc * 10 + d) rest
    else none

/-- Parse a non-empty unsigned ASCII decimal `UInt64` strictly `< 2^63` from bytes
(overflow-checked, zero `NatLib`). Rejects empty input, non-digits, and any value `≥ 2^63`. -/
def parseU64Bytes (bs : List UInt8) : Option UInt64 :=
  match bs with
  | [] => none
  | _ :: _ => parseU64Go 0 bs

theorem parseU64Bytes_nil : parseU64Bytes [] = none := rfl

private theorem parseU64Go_lt (acc : UInt64) (hacc : acc.toNat < 2 ^ 63)
    (bs : List UInt8) (v : UInt64) (h : parseU64Go acc bs = some v) :
    v.toNat < 2 ^ 63 := by
  induction bs generalizing acc with
  | nil =>
    simp only [parseU64Go, Option.some.injEq] at h
    subst h
    exact hacc
  | cons b rest ih =>
    unfold parseU64Go at h
    dsimp only at h
    have hb256 : b.toNat < 256 := b.toBitVec.isLt
    have hb64 : b.toUInt64.toNat = b.toNat := UInt8.toNat_toUInt64 b
    have hmax : maxU63Div10.toNat = 922337203685477580 := by decide
    have h1 : u64Lt 47 b.toUInt64 = decide (47 < b.toNat) := by
      rw [u64Lt_eq_decide (by decide) (by omega), hb64]; rfl
    have h2 : u64Lt b.toUInt64 58 = decide (b.toNat < 58) := by
      rw [u64Lt_eq_decide (by omega) (by decide), hb64]; rfl
    rw [h1, h2] at h
    by_cases hdig : 47 < b.toNat ∧ b.toNat < 58
    · simp only [hdig.1, hdig.2, decide_true, Bool.and_self, ↓reduceIte] at h
      have hd : (b.toUInt64 - 48).toNat = b.toNat - 48 := by
        have hle : (48 : UInt64) ≤ b.toUInt64 :=
          UInt64.le_iff_toNat_le.mpr (by rw [hb64]; show 48 ≤ b.toNat; omega)
        rw [UInt64.toNat_sub_of_le b.toUInt64 48 hle, hb64]; rfl
      have h3 : u64Lt maxU63Div10 acc = decide (922337203685477580 < acc.toNat) := by
        rw [u64Lt_eq_decide (by omega) hacc, hmax]
      rw [h3] at h
      by_cases hgt : 922337203685477580 < acc.toNat
      · simp [hgt] at h
      · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte] at h
        have h4 : u64Lt 7 (b.toUInt64 - 48) = decide (7 < b.toNat - 48) := by
          rw [u64Lt_eq_decide (by decide) (by omega), hd]; rfl
        have h5 : u64Eq acc maxU63Div10 = decide (acc.toNat = 922337203685477580) := by
          rw [u64Eq_eq_decide]
          by_cases he : acc = maxU63Div10
          · subst he; simp [hmax]
          · have hne : acc.toNat ≠ 922337203685477580 := fun hn =>
              he (UInt64.toNat_inj.mp (by omega))
            simp [he, hne]
        rw [h4, h5] at h
        by_cases hcap : acc.toNat = 922337203685477580 ∧ 7 < b.toNat - 48
        · simp [hcap.1, hcap.2] at h
        · have hcond : (decide (acc.toNat = 922337203685477580) && decide (7 < b.toNat - 48)) = false := by
            cases hca : decide (acc.toNat = 922337203685477580) <;>
            cases hcb : decide (7 < b.toNat - 48) <;> simp_all
          rw [hcond] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          have hmul : (acc * 10).toNat = acc.toNat * 10 := by
            rw [UInt64.toNat_mul]
            have h10 : (10 : UInt64).toNat = 10 := rfl
            rw [h10, Nat.mod_eq_of_lt (by omega)]
          have hadd : (acc * 10 + (b.toUInt64 - 48)).toNat = acc.toNat * 10 + (b.toNat - 48) := by
            rw [UInt64.toNat_add, hmul, hd, Nat.mod_eq_of_lt (by omega)]
          have hnext : (acc * 10 + (b.toUInt64 - 48)).toNat < 2 ^ 63 := by omega
          exact ih (acc * 10 + (b.toUInt64 - 48)) hnext h
    · have hcond : (decide (47 < b.toNat) && decide (b.toNat < 58)) = false := by
        by_cases ha : 47 < b.toNat <;> by_cases hb : b.toNat < 58 <;> simp_all
      rw [hcond] at h
      simp at h

/-- Every value accepted by `parseU64Bytes` is strictly `< 2^63` (zero `UInt64` wraparound
or IxCC 63-bit immediate overflow). -/
theorem parseU64Bytes_lt (bs : List UInt8) (v : UInt64)
    (h : parseU64Bytes bs = some v) : v.toNat < 2 ^ 63 := by
  cases bs with
  | nil => simp [parseU64Bytes] at h
  | cons b rest => exact parseU64Go_lt 0 (by decide) (b :: rest) v h

private def hexDigitByte (nib : UInt64) : UInt8 :=
  let n := nib &&& 0xF
  if u64Lt n 10 then (48 : UInt8) + n.toUInt8 else (87 : UInt8) + n.toUInt8

private def u64ToHexNGo (rem x : UInt64) (acc : List UInt8) : List UInt8 :=
  match _h : rem.toNat with
  | 0 => acc
  | _ + 1 => u64ToHexNGo (rem - 1) (x >>> 4) (hexDigitByte x :: acc)
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (by omega)

/-- Format a `UInt64` as 16 lowercase hexadecimal ASCII bytes (zero `NatLib`). -/
def u64ToHex16Bytes (v : UInt64) : List UInt8 :=
  u64ToHexNGo 16 v []

private def u64ToHex16StrGo (f : Step2) (v : UInt64) : String :=
  match f with
  | Step2.stop => strOfBytes (u64ToHex16Bytes v)
  | Step2.go _ s => let r := u64ToHex16StrGo s v; strAppend r r

/-- Format a `UInt64` as a 16-char lowercase hexadecimal `String` (kept out-of-line). -/
def u64ToHex16Str (v : UInt64) : String :=
  u64ToHex16StrGo Step2.stop v

private def hashShortStrGo (f : Step2) (h : Hash256) : String :=
  match f with
  | Step2.stop =>
    strOfBytes (listApp (u64ToHexNGo 8 h.h0 []) (46 :: 46 :: u64ToHexNGo 4 h.h7 []))
  | Step2.go _ s => let r := hashShortStrGo s h; strAppend r r

/-- Short `xxxxxxxx..xxxx` display of a 256-bit `Hash256` (kept out-of-line). -/
def hashShortStr (h : Hash256) : String :=
  hashShortStrGo Step2.stop h

private def hashFullStrGo (f : Step2) (h : Hash256) : String :=
  match f with
  | Step2.stop =>
    let b :=
      u64ToHexNGo 8 h.h0 (u64ToHexNGo 8 h.h1 (u64ToHexNGo 8 h.h2 (u64ToHexNGo 8 h.h3
        (u64ToHexNGo 8 h.h4 (u64ToHexNGo 8 h.h5 (u64ToHexNGo 8 h.h6 (u64ToHexNGo 8 h.h7 [])))))))
    strOfBytes b
  | Step2.go _ s => let r := hashFullStrGo s h; strAppend r r

/-- Full 64-char lowercase hexadecimal display of a 256-bit `Hash256` (kept out-of-line). -/
def hashFullStr (h : Hash256) : String :=
  hashFullStrGo Step2.stop h

private def hexNibbleOpt (b : UInt8) : Option UInt64 :=
  let n := b.toUInt64
  if u64Lt 47 n && u64Lt n 58 then some (n - 48)
  else if u64Lt 96 n && u64Lt n 103 then some (n - 87)
  else if u64Lt 64 n && u64Lt n 71 then some (n - 55)
  else none

private def parseHex8 (rem acc : UInt64) : List UInt8 → Option (UInt64 × List UInt8)
  | [] => if u64Eq rem 0 then some (acc, []) else none
  | b :: rest =>
    if u64Eq rem 0 then some (acc, b :: rest)
    else match hexNibbleOpt b with
      | none => none
      | some d => parseHex8 (rem - 1) ((acc <<< 4) ||| d) rest

private def parseHexLanes (rem : UInt64) (acc : List UInt64) (bs : List UInt8) :
    Option (List UInt64) :=
  match _h : rem.toNat with
  | 0 => match bs with | [] => some (listRev acc) | _ :: _ => none
  | _ + 1 =>
    match parseHex8 8 0 bs with
    | none => none
    | some (lane, rest) => parseHexLanes (rem - 1) (lane :: acc) rest
termination_by rem.toNat
decreasing_by exact u64_sub_one_lt (by omega)

/-- Parse a 64-character hexadecimal string into an immediate-safe `Hash256`. -/
def parseHashHex (s : String) : Option Hash256 :=
  match parseHexLanes 8 [] (bytesOfStr s) with
  | some [h0, h1, h2, h3, h4, h5, h6, h7] => some (Hash256.mk8 h0 h1 h2 h3 h4 h5 h6 h7)
  | _ => none

private def nthSliceGo (sep : UInt8) (idx : UInt64) (accRev : List UInt8) :
    List UInt8 → List UInt8
  | [] => listRev accRev
  | b :: rest =>
    if u8Eq b sep then
      if u64Eq idx 0 then listRev accRev
      else nthSliceGo sep (idx - 1) [] rest
    else if u64Eq idx 0 then nthSliceGo sep 0 (b :: accRev) rest
    else nthSliceGo sep idx accRev rest

/-- Single packed ASCII template table for ALL Shell messages, templates (`^` placeholders),
badges, capability descriptions & POSIX errnos (delimited by `'~'` = byte 126). -/
private def shellMsgPack : PackStr := pk!"EPERM~ENOENT~ENOMEM~EACCES~EEXIST~ENOTDIR~EISDIR~EINVAL~EPIPE~ENOTEMPTY~ELOOP~[compute]     ~[ix:fs-actor] ~[ix:fs-pure]  ~[ix:src]      ~[ix:xform]    ~[ix:wc]       ~[ix:sink]     ~[ix:src-dyn]  ~[ix:xfm-dyn]  ~[ix:sink-dyn] ~[ix:tee]      ~none (compute-only)
~DirCap (FsReq/FsResp)
~PF_R FsResp (pure)
~DirCap(ro) -> StreamOut (StreamMsg)
~StreamIn -> StreamOut (StreamMsg)
~StreamIn -> TextStats (StreamMsg)
~StreamIn -> DirCap (StreamMsg/FsReq)
~DirCap(ro) + StreamConfig -> StreamOut
~StreamIn + StreamConfig -> StreamOut
~StreamIn + StreamConfig -> DirCap
~StreamIn -> (StreamOutA, StreamOutB) zero-copy
~IxOS Capability-Native Shell (100% Pure Ix):
  Session:  caps | where | lock | wait | help | quit
  FS:       ls [p] | enter <d> | up | root | info [p] | mkdir <d>
            read <f> | write <f> <text...> | mv <o> <n> | rm <f> | rmdir <d>
            analyze <f> (zero-copy PF_R pure Ix analyzer)
  Apps:     apps | find <kw> | inspect <n> | load <n> | alias <n> <old> | kill <sid>
            run <app|hash64> [--ro [dir] | --rw [dir] | --mock] [args...]
  Streams:  pipe <src> [arg] -> <mid> [arg] [-> ...] [--ro [dir] | --rw [dir]]
            pipe <src> [arg] [-> <xfm> [arg]] -> tee <sinkA> [a] , <sinkB> [b] [--rw]
~~.~/~, ~
~ERR#^~  dir          -  ^/
~  file  ^B  ^
~  (empty directory)
~  (no matches)
~  ^ failed: ^
~  error: catalog IPC failed
~  error: FS IPC failed
~  error: FS mintSubdir IPC failed
~  error: unexpected catalog response
~  error: could not load ix-analyze from Store
~  error: could not load pipeline stage from Store
~  error: pure Ix analyzeResp call failed
~  error: failed to open MockFS channels
~  error: failed to spawn MockFS SIP
~  error: failed to open done channel
~  error: failed to open StreamMsg channel
~  error: spawn_typed failed for pipeline stage
~  denied: shell session is locked read-only (cannot grant --rw)
~  write denied: shell session is locked read-only
~  mkdir denied: read-only session
~  remove denied: read-only session
~  mv denied: read-only session
~  session attenuated to read-only (ro) for all subsequent writes & runs
~  scope -> /
~  scope -> ^
~  ^ (^)
~  usage: enter <dir>
~  usage: mkdir <dir>
~  usage: rm <file> | rmdir <dir>
~  usage: mv <old> <new>
~  usage: write <file> <text...>
~  usage: read <file>
~  usage: analyze <file>
~  usage: inspect <name>
~  usage: load <name>
~  usage: alias <new> <existing>
~  usage: kill <sipId>
~  usage: run <app|hash64> [--ro [dir] | --rw [dir] | --mock] [args...]
~  usage: pipe <src> [arg] -> <stage2> [arg] [-> ...] [--ro | --rw]
~  usage: pipe <src> [-> <xform>] -> tee <sinkA> , <sinkB> [--rw]
~  error: tee needs two sinks separated by ','
~  error: pipeline needs at least 2 stages
~  error: pipeline supports at most 6 stages
~  type error: first stage '^' is not a Stream source
~  type error: middle stage '^' is not a Stream transform
~  type error: '^' is not a Stream tee
~  type error: sink stage '^' is not a Stream sink
~  error: stage '^' requires an argument
~  ready '^' (code=^)
~  load failed for '^'
~  '^' is not loaded in Monitor or Store
~  not found: ^
~  unknown app '^'
~  unknown app '^' (^)
~  aliased '^' -> ^
~  alias failed: ^
~  alias failed
~  '^' is a pure FsResp function ^ invoke via 'analyze <file>'
~  '^' is a typed Stream stage ^ compose via 'pipe <src> -> ...'
~  unknown stage '^' (^)
~  created /^/
~  removed /^
~  moved /^ -> /^
~  wrote ^B atomically to /^
~  path=/^ kind=^ size=^B
~  cannot mint DirCap for '^': ^
~  cannot mint ^ DirCap: ^
~  killed sip=^
~  kill failed for sip=^
~  spawn failed for '^'
~  spawn_typed rejected for '^'
~IxOS Capability Shell (100% Pure Ix) ready ^ type 'help', 'caps', 'ls', 'apps', 'pipe', or 'quit'
~IxOS Capability Shell exited cleanly.
~ixos [^:^]> ~  Capabilities held by this Shell session:
    fs.dir   = ^ (^) chans=(^,^) proto=IxCC.FsReq/FsResp
    catalog  = chans=(^,^) Store+Discovery SIP (100% Pure Ix)
    account  = ^
~  name   = ^
  target = ^
  caps   = ^  status = ^~loaded (code=^)
~in-store (^)
~not loaded
~~^^  [PF_R slab=0x^ size=^B^]
~ chunks=^~DirCap(/^, ^)~  [store] fetching '^' for '^'...
~  [admit] loaded '^' (^B) -> code=^
~  [admit] streamed '^' (^B in ^ chunks) -> code=^
~  [ix:pure] /^ (zero-copy PF_R slab=0x^): bytes=^ words=^ lines=^ sum=^
~  [run] '^' cap=none (compute-only) -> sip=^
~  [run] '^' granted ^ -> sip=^
~  [done] '^' exited code=^^
~ (^)~  unknown command '^' ^ type 'help' or 'run ^'
~  ^^^^  ^
~ => (^(sip=^)~, ^(sip=^))~^^(sip=^)~ -> ~  [pipe] ^ [Chan StreamMsg cap=2^]
~, sink=^~  [pipe-done]^
~ ^=^^^~(^)~ls~enter~info~mkdir~remove~mv~write~read~analyze read~MockFS(virtual-ram, ro)~source~sink~ix-analyze~ix_analyze.ixsip~<hash>~ix-tee~loaded   ~in-store ~missing  ~rw~ro~dir~file~,~[ix:xfm-pair] ~StreamIn + StreamConfig(pair) -> StreamOut
~  error: stage '^' requires two arguments
~[ix:src-pair] ~[ix:src-lit]  ~[ix:fs-dyn]   ~[ix:fs-pair]  ~DirCap(ro) + StreamConfig(pair) -> StreamOut
~StreamConfig(text) -> StreamOut (zero-FS)
~DirCap + StreamConfig -> stdout (FsReq/FsResp)
~DirCap + StreamConfig(pair) -> stdout (FsReq/FsResp)
~  error: stage '^' received unexpected extra argument
~  error: pipeline stage has too many arguments
~  error: invalid numeric argument for '^'
"

private def fmtSplitRev (args : List String) (curRev : List UInt8) (acc : List String) :
    List UInt8 → List String
  | [] => listRev (strOfBytes (listRev curRev) :: acc)
  | b :: rest =>
    if u8Eq b 94 then
      let piece := strOfBytes (listRev curRev)
      match args with
      | s :: more => fmtSplitRev more [] (s :: piece :: acc) rest
      | [] => fmtSplitRev [] [] (piece :: acc) rest
    else fmtSplitRev args (b :: curRev) acc rest

private def fmtMsgGo (f : Step2) (tmplId : UInt64) (args : List String) : String :=
  match f with
  | Step2.stop =>
    strConcat (fmtSplitRev args [] [] (nthSliceGo 126 tmplId [] (unpackBytes shellMsgPack)))
  | Step2.go _ s => let r := fmtMsgGo s tmplId args; strAppend r r

private def fmtMsg (tmplId : UInt64) (args : List String) : String :=
  fmtMsgGo Step2.stop tmplId args

private def shellMsg (idx : UInt64) : String :=
  fmtMsgGo Step2.stop idx []

-- Named indices into `shellMsgPack` (verified by unit tests!).
private def mHelp            : UInt64 := 33
private def mEmpty           : UInt64 := 34
private def mDot             : UInt64 := 35
private def mSlash           : UInt64 := 36
private def mNl              : UInt64 := 38
private def mErrHash         : UInt64 := 39
private def mRdDir           : UInt64 := 40
private def mRdFile          : UInt64 := 41
private def mEmptyDir        : UInt64 := 42
private def mNoMatches       : UInt64 := 43
private def mOpFailed        : UInt64 := 44
private def mErrCatIpc       : UInt64 := 45
private def mErrFsIpc        : UInt64 := 46
private def mErrMintIpc      : UInt64 := 47
private def mErrCatUnexp     : UInt64 := 48
private def mErrLoadAnalyze  : UInt64 := 49
private def mErrLoadStage    : UInt64 := 50
private def mErrAnalyzeCall  : UInt64 := 51
private def mErrMockChan     : UInt64 := 52
private def mErrMockSpawn    : UInt64 := 53
private def mErrDoneChan     : UInt64 := 54
private def mErrStreamChan   : UInt64 := 55
private def mErrPipeSpawn    : UInt64 := 56
private def mDenyRw          : UInt64 := 57
private def mDenyWrite       : UInt64 := 58
private def mDenyMkdir       : UInt64 := 59
private def mDenyRm          : UInt64 := 60
private def mDenyMv          : UInt64 := 61
private def mLocked          : UInt64 := 62
private def mScopeRoot       : UInt64 := 63
private def mScopeFmt        : UInt64 := 64
private def mWhereFmt        : UInt64 := 65
private def mUseEnter        : UInt64 := 66
private def mUseMkdir        : UInt64 := 67
private def mUseRm           : UInt64 := 68
private def mUseMv           : UInt64 := 69
private def mUseWrite        : UInt64 := 70
private def mUseRead         : UInt64 := 71
private def mUseAnalyze      : UInt64 := 72
private def mUseInspect      : UInt64 := 73
private def mUseLoad         : UInt64 := 74
private def mUseAlias        : UInt64 := 75
private def mUseKill         : UInt64 := 76
private def mUseRun          : UInt64 := 77
private def mUsePipeLin      : UInt64 := 78
private def mUsePipeTee      : UInt64 := 79
private def mErrTeeComma     : UInt64 := 80
private def mErrPipeMin      : UInt64 := 81
private def mErrPipeMax      : UInt64 := 82
private def mTyNotSrc        : UInt64 := 83
private def mTyNotMid        : UInt64 := 84
private def mTyNotTee        : UInt64 := 85
private def mTyNotSink       : UInt64 := 86
private def mDynNeedArg      : UInt64 := 87
private def mReadyFmt        : UInt64 := 88
private def mLoadFailFmt     : UInt64 := 89
private def mNotLoadedFmt    : UInt64 := 90
private def mNotFoundFmt     : UInt64 := 91
private def mUnkAppFmt       : UInt64 := 92
private def mUnkAppNoteFmt   : UInt64 := 93
private def mAliasedFmt      : UInt64 := 94
private def mAliasFailFmt    : UInt64 := 95
private def mAliasFail       : UInt64 := 96
private def mPureFnFmt       : UInt64 := 97
private def mStreamStageFmt  : UInt64 := 98
private def mUnkStageFmt     : UInt64 := 99
private def mCreatedFmt      : UInt64 := 100
private def mRemovedFmt      : UInt64 := 101
private def mMovedFmt        : UInt64 := 102
private def mWroteFmt        : UInt64 := 103
private def mInfoFmt         : UInt64 := 104
private def mMintForFmt      : UInt64 := 105
private def mMintPipeFmt     : UInt64 := 106
private def mKilledFmt       : UInt64 := 107
private def mKillFailFmt     : UInt64 := 108
private def mSpawnFailFmt    : UInt64 := 109
private def mSpawnRejFmt     : UInt64 := 110
private def mBannerFmt       : UInt64 := 111
private def mExitedClean     : UInt64 := 112
private def mPromptFmt       : UInt64 := 113
private def mCapsFmt         : UInt64 := 114
private def mInspectFmt      : UInt64 := 115
private def mStLoadedCodeFmt : UInt64 := 116
private def mStInStoreFmt    : UInt64 := 117
private def mStNotLoaded     : UInt64 := 118
private def mReadFooterFmt   : UInt64 := 120
private def mChunksFmt       : UInt64 := 121
private def mDirCapFmt       : UInt64 := 122
private def mFetchFmt        : UInt64 := 123
private def mAdmit1Fmt       : UInt64 := 124
private def mAdmitNFmt       : UInt64 := 125
private def mAnalyzeFmt      : UInt64 := 126
private def mRunComputeFmt   : UInt64 := 127
private def mRunGrantFmt     : UInt64 := 128
private def mRunDoneFmt      : UInt64 := 129
private def mSpParenFmt      : UInt64 := 130
private def mUnknownCmdFmt   : UInt64 := 131
private def mCatRowFmt       : UInt64 := 132
private def mPipeTeeAFmt     : UInt64 := 133
private def mPipeTeeBFmt     : UInt64 := 134
private def mPipeStageFmt    : UInt64 := 135
private def mArrowSp         : UInt64 := 136
private def mPipeBannerFmt   : UInt64 := 137
private def mPipeSinkTagFmt  : UInt64 := 138
private def mPipeDoneFmt     : UInt64 := 139
private def mPipeDoneItemFmt : UInt64 := 140
private def mParenFmt        : UInt64 := 141
private def mOpLs            : UInt64 := 142
private def mOpEnter         : UInt64 := 143
private def mOpInfo          : UInt64 := 144
private def mOpMkdir         : UInt64 := 145
private def mOpRemove        : UInt64 := 146
private def mOpMv            : UInt64 := 147
private def mOpWrite         : UInt64 := 148
private def mOpRead          : UInt64 := 149
private def mOpAnalyzeRead   : UInt64 := 150
private def mMockDesc        : UInt64 := 151
private def mLblSource       : UInt64 := 152
private def mLblSink         : UInt64 := 153
private def mIxAnalyzeName   : UInt64 := 154
private def mIxAnalyzeFile   : UInt64 := 155
private def mHashLabel       : UInt64 := 156
private def mIxTeeName       : UInt64 := 157
private def mStLoaded        : UInt64 := 158
private def mStInStore       : UInt64 := 159
private def mStMissing       : UInt64 := 160
private def mRw              : UInt64 := 161
private def mRo              : UInt64 := 162
private def mDir             : UInt64 := 163
private def mFile            : UInt64 := 164
private def mComma           : UInt64 := 165
private def mBadgeXfmPair    : UInt64 := 166
private def mDescXfmPair     : UInt64 := 167
private def mPairNeedArgs    : UInt64 := 168
private def mBadgeSrcPair    : UInt64 := 169
private def mBadgeSrcLit     : UInt64 := 170
private def mBadgeFsDyn      : UInt64 := 171
private def mBadgeFsPair     : UInt64 := 172
private def mDescSrcPair     : UInt64 := 173
private def mDescSrcLit      : UInt64 := 174
private def mDescFsDyn       : UInt64 := 175
private def mDescFsPair      : UInt64 := 176
def mStageExtraArg           : UInt64 := 177
def mStageTooManyArgs        : UInt64 := 178
def mBadComputeArg           : UInt64 := 179

private def errnoNameGo (f : Step2) (e : UInt64) : String :=
  match f with
  | Step2.stop =>
    if u64Eq e 1       then shellMsg 0
    else if u64Eq e 2  then shellMsg 1
    else if u64Eq e 12 then shellMsg 2
    else if u64Eq e 13 then shellMsg 3
    else if u64Eq e 17 then shellMsg 4
    else if u64Eq e 20 then shellMsg 5
    else if u64Eq e 21 then shellMsg 6
    else if u64Eq e 22 then shellMsg 7
    else if u64Eq e 32 then shellMsg 8
    else if u64Eq e 39 then shellMsg 9
    else if u64Eq e 40 then shellMsg 10
    else fmtMsg mErrHash [u64ToDecStr e]
  | Step2.go _ s => let r := errnoNameGo s e; strAppend r r

/-- Human-readable POSIX error code name matching `ixos_shell_sip.c` (kept out-of-line). -/
def errnoName (e : UInt64) : String :=
  errnoNameGo Step2.stop e

private def joinScopePathGo (f : Step2) (scope arg : String) : String :=
  match f with
  | Step2.stop =>
    if strIsEmpty arg || eqWord8 arg pw!"." then
      if strIsEmpty scope then shellMsg mDot else scope
    else
      match bytesOfStr arg with
      | b :: rest =>
        if u8Eq b 47 then
          match rest with
          | [] => shellMsg mDot
          | _ :: _ => strOfBytes rest
        else if strIsEmpty scope then arg
        else strConcat [scope, shellMsg mSlash, arg]
      | [] => if strIsEmpty scope then shellMsg mDot else scope
  | Step2.go _ s => let r := joinScopePathGo s scope arg; strAppend r r

/-- Resolve `arg` relative to the Shell's current `scope` (`""` for root `"/"`, out-of-line). -/
def joinScopePath (scope arg : String) : String :=
  joinScopePathGo Step2.stop scope arg

private def dropUntilSlash : List UInt8 → List UInt8
  | [] => []
  | b :: rest => if u8Eq b 47 then rest else dropUntilSlash rest

/-- Move up one directory component from `scope` (`"docs/sub"` -> `"docs"`, `"docs"` -> `""`). -/
def scopeUp (scope : String) : String :=
  strOfBytes (listRev (dropUntilSlash (listRev (bytesOfStr scope))))

/-- Render `scope` with a leading `'/'` (`""` -> `"/"`, `"docs"` -> `"/docs"`). -/
def scopeDisplay (scope : String) : String :=
  strAppend (shellMsg mSlash) scope

private def splitTokensGo (curRev : List UInt8) (acc : List String) :
    List UInt8 → List String
  | [] =>
    match curRev with
    | [] => listRev acc
    | _ :: _ => listRev (strOfBytes (listRev curRev) :: acc)
  | b :: rest =>
    if isSpaceByte b then
      match curRev with
      | [] => splitTokensGo [] acc rest
      | _ :: _ => splitTokensGo [] (strOfBytes (listRev curRev) :: acc) rest
    else splitTokensGo (b :: curRev) acc rest

/-- Split an input line into whitespace-delimited tokens (zero `NatLib`). -/
def splitTokens (line : List UInt8) : List String :=
  splitTokensGo [] [] line

private def isHorizSpace (b : UInt8) : Bool :=
  u8Eq b 32 || u8Eq b 9

private def skipHoriz : List UInt8 → List UInt8
  | [] => []
  | b :: rest => if isHorizSpace b then skipHoriz rest else b :: rest

private def takeNonHorizRev (acc : List UInt8) : List UInt8 → List UInt8 × List UInt8
  | [] => (acc, [])
  | b :: rest =>
    if isHorizSpace b then (acc, b :: rest)
    else takeNonHorizRev (b :: acc) rest

private def stripTrailNewlinesRev : List UInt8 → List UInt8
  | [] => []
  | b :: rest =>
    if u8Eq b 10 || u8Eq b 13 then stripTrailNewlinesRev rest else b :: rest

/-- Split `write <file> <text...>` preserving raw spaces in `<text...>` while stripping trailing
`\r`/`\n` (matches `ixos_shell_sip.c` `split_write_cmd`). -/
def splitWriteCmd (line : List UInt8) : Option (String × String) :=
  let clean := listRev (stripTrailNewlinesRev (listRev line))
  let afterLead := skipHoriz clean
  let (_, afterCmd) := takeNonHorizRev [] afterLead
  let afterSp1 := skipHoriz afterCmd
  match afterSp1 with
  | [] => none
  | _ :: _ =>
    let (fileRev, afterFile) := takeNonHorizRev [] afterSp1
    let textBytes := skipHoriz afterFile
    some (strOfBytes (listRev fileRev), strOfBytes textBytes)

private def splitField (bs : List UInt8) : List UInt8 × List UInt8 :=
  let (fRev, rest) := takeNonHorizRev [] bs
  match rest with
  | b :: tail => if isHorizSpace b then (listRev fRev, tail) else (listRev fRev, rest)
  | [] => (listRev fRev, [])

private def formatReaddirLine (line : List UInt8) : String :=
  let clean := listRev (stripTrailNewlinesRev (listRev line))
  match clean with
  | [] => shellMsg mEmpty
  | kindByte :: _ =>
    let (_, afterKind) := splitField clean
    let (szBytes, nameBytes) := splitField afterKind
    if u8Eq kindByte 68 then fmtMsg mRdDir [strOfBytes nameBytes]
    else fmtMsg mRdFile [padLeft (strOfBytes szBytes) 7, strOfBytes nameBytes]

private def formatReaddirGo (curRev : List UInt8) (acc : List String) :
    List UInt8 → List String
  | [] =>
    let row := formatReaddirLine (listRev curRev)
    listRev (if strIsEmpty row then acc else row :: acc)
  | b :: rest =>
    if u8Eq b 10 then
      let row := formatReaddirLine (listRev curRev)
      formatReaddirGo [] (if strIsEmpty row then acc else row :: acc) rest
    else formatReaddirGo (b :: curRev) acc rest

/-- Format `FsReq.readdir` response payload (`"<F|D> <size> <name>\n"`) into the aligned table
matching `ixos_shell_sip.c`. -/
def formatReaddir (data : ByteArray) : String :=
  let rows := formatReaddirGo [] [] data.data.toList
  match rows with
  | [] => shellMsg mEmptyDir
  | _ :: _ => strConcat rows

private def lastByteOf (bs : List UInt8) (dflt : UInt8) : UInt8 :=
  match bs with
  | [] => dflt
  | b :: rest => lastByteOf rest b

/-! ## 3. 100% Pure-Ix Catalog / Store Actor (`runCatalogActor`) -/

private def catalogTablePack : PackStr := pk!"ix-read|ix fs reader pure-ix zero-copy stream|100% Ix actor: streams hello.txt via DirCap or MockFS|ix_reader.ixsip
ix-write|ix fs writer pure-ix atomic|100% Ix actor: atomically writes & verifies ix_note.txt (needs --rw)|ix_writer.ixsip
ix-bigfile|ix fs chunked multi-slab stream|100% Ix actor: writes & streams 10KB multi-chunk big_ix.txt (--rw)|ix_bigfile.ixsip
ix-analyze|ix fs pure zero-copy wc|100% Ix pure fn: zero-copy PF_R file stats (use: analyze <file>)|ix_analyze.ixsip
ix-src-hello|ix stream pipe src fs hello|100% Ix source: streams hello.txt -> Chan StreamMsg|ix_streams.ixsip
ix-src-big|ix stream pipe src fs big multi-chunk|100% Ix source: streams 10KB big_ix.txt (3 chunks) -> Stream|ix_streams.ixsip
ix-upper|ix stream pipe xform upper ascii|100% Ix transform: Stream -> ASCII uppercase -> Stream|ix_streams.ixsip
ix-pass|ix stream pipe xform zero-copy passthrough|100% Ix transform: zero-copy PF_R ArenaId passthrough|ix_streams.ixsip
ix-wc|ix stream pipe sink stats wc|100% Ix sink: streaming TextStats + EOF checksum verifier|ix_streams.ixsip
ix-save|ix stream pipe sink fs write|100% Ix sink: writes Stream -> out_stream.txt (needs --rw)|ix_streams.ixsip
ix-cat|ix stream pipe src fs cat dyn|100% Ix dynamic source: streams any <path> -> Stream|ix_streams.ixsip
ix-grep|ix stream pipe xform filter grep dyn|100% Ix dynamic filter: keeps lines matching <pattern>|ix_streams.ixsip
ix-save-to|ix stream pipe sink fs write dyn|100% Ix dynamic sink: writes Stream -> any <path> (--rw)|ix_streams.ixsip
ix-tee|ix stream pipe tee fanout zero-copy|100% Ix fan-out: zero-copy PF_R tee to 2 downstream sinks|ix_streams.ixsip
ix-print|ix coreutils stream pipe sink print stdout console cat|100% Ix sink: prints Stream to console stdout|ix_print.ixsip
ix-nl|ix coreutils stream pipe xform nl number lines|100% Ix transform: prefixes each line with 1-indexed line number|ix_nl.ixsip
ix-head|ix coreutils stream pipe xform head lines slice dyn|100% Ix filter: emits first <N> lines of Stream|ix_head.ixsip
ix-tail|ix coreutils stream pipe xform tail lines slice dyn|100% Ix filter: emits last <N> lines of Stream|ix_tail.ixsip
ix-lines|ix coreutils stream pipe xform lines slice range pair|100% Ix filter: emits 1-indexed inclusive line range <start> <end>|ix_lines.ixsip
ix-grepn|ix coreutils stream pipe xform grep search match line number dyn|100% Ix filter: keeps matching lines prefixed with line number|ix_grepn.ixsip
ix-grepv|ix coreutils stream pipe xform grep invert exclude filter dyn|100% Ix filter: keeps lines NOT matching <pattern>|ix_grepv.ixsip
ix-lower|ix coreutils stream pipe xform lower ascii lowercase|100% Ix transform: Stream -> ASCII lowercase -> Stream|ix_lower.ixsip
ix-replace|ix coreutils stream pipe xform replace sed edit substitute pair|100% Ix transform: literal substring find-and-replace <old> <new>|ix_replace.ixsip
ix-cut|ix coreutils stream pipe xform cut field column delim csv pair|100% Ix filter: extracts 1-indexed field by 1-byte delim <delim> <N>|ix_cut.ixsip
ix-uniq|ix coreutils stream pipe xform uniq dedup duplicate lines|100% Ix filter: collapses adjacent duplicate lines in Stream|ix_uniq.ixsip
ix-cksum|ix coreutils stream pipe sink cksum hash fnv checksum|100% Ix sink: streaming 64-bit FNV-1a checksum + byte/line count|ix_cksum.ixsip
ix-tree|ix coreutils fs actor tree dir find list recursive|100% Ix actor: capability-scoped recursive directory tree via DirCap or MockFS|ix_tree.ixsip
ix-append|ix coreutils stream pipe sink fs append write dyn|100% Ix dynamic sink: appends Stream to <path> without truncating (--rw)|ix_append.ixsip
ix-concat|ix coreutils stream pipe src fs concat cat pair|100% Ix source: concatenates <fileA> then <fileB> into one Stream|ix_concat.ixsip
ix-echo|ix coreutils stream pipe src echo literal text|100% Ix zero-FS source: emits unescaped <text> literal into Stream|ix_echo.ixsip
ix-touch|ix coreutils fs actor touch create file dyn|100% Ix actor: creates empty <path> if missing without truncating existing (--rw)|ix_touch.ixsip
ix-cp|ix coreutils fs actor cp copy file pair|100% Ix actor: multi-chunk file copy <src> <dst> via DirCap (--rw)|ix_cp.ixsip
ix-hexdump|ix coreutils stream pipe xform hexdump hex binary inspect|100% Ix transform: canonical 16-byte/line hex + ASCII dump of Stream|ix_hexdump.ixsip
ix-mkdirp|ix coreutils fs actor mkdirp mkdir dir create dyn|100% Ix actor: creates nested directory path <a/b/c> via DirCap (--rw)|ix_mkdirp.ixsip
ix-du|ix coreutils fs actor du disk usage size dir recursive|100% Ix actor: bounded post-order cumulative directory usage via DirCap or MockFS|ix_du.ixsip
ix-count|ix coreutils stream pipe sink count wc lines words bytes|100% Ix sink: prints streaming lines/words/bytes summary to stdout|ix_count.ixsip
ix-rmr|ix coreutils fs actor rmr rm delete recursive dir dyn|100% Ix actor: bounded post-order recursive delete of <path> (--rw)|ix_rmr.ixsip
ix-cmp|ix coreutils fs actor cmp compare diff bytes pair|100% Ix actor: streaming byte-by-byte compare of <fileA> vs <fileB>|ix_cmp.ixsip
ix-diff|ix coreutils fs actor diff compare lines patch pair|100% Ix actor: bounded line-by-line diff of <fileA> vs <fileB>|ix_diff.ixsip
ix-find|ix coreutils fs actor find search files dir recursive dyn|100% Ix actor: bounded deterministic filename search via DirCap or MockFS|ix_find.ixsip
ix-rg|ix coreutils fs actor rg grep search recursive files dyn|100% Ix actor: bounded recursive multi-file grep via DirCap or MockFS|ix_rg.ixsip
ix-dellines|ix coreutils stream pipe xform dellines edit delete range pair|100% Ix filter: deletes 1-indexed inclusive line range <start> <end>|ix_dellines.ixsip
ix-tr|ix coreutils stream pipe xform tr translate replace chars pair|100% Ix transform: single-pass byte transliteration <from> <to>|ix_tr.ixsip
ix-sort|ix coreutils stream pipe xform sort order lines merge|100% Ix transform: bounded O(1)-stack lexicographical line sort|ix_sort.ixsip
ix-bytes|ix coreutils stream pipe xform bytes slice offset range pair|100% Ix filter: extracts 0-indexed byte range <offset> <len>|ix_bytes.ixsip
ix-fib|ix ixcc math compute store|100% Ix StepMachine fib(n) (no FS cap; on-demand Store load)|ix_fib.ixsip
fib|math compute fibonacci|Compute Fibonacci(n) natively (arg: n; no FS cap)|
primes|math compute sieve|Count primes <= limit cooperatively (arg: limit; no FS cap)|
sleeper|sched background kill|Background worker holding 1 slab until terminated via kill|
"

private def catalogSpecs : List (UInt64 × Hash256) :=
  [ (capFsActor, ixReadAddr), (capFsActor, ixWriteAddr),
    (capFsActor, ixBigFileAddr), (capFsPure, ixAnalyzeAddr),
    (capStreamSrc, ixSrcHelloAddr), (capStreamSrc, ixSrcBigAddr),
    (capStreamXform, ixUpperAddr), (capStreamXform, ixPassAddr),
    (capStreamWc, ixWcAddr), (capStreamFsSink, ixSaveAddr),
    (capStreamSrcDyn, ixCatAddr), (capStreamXformDyn, ixGrepAddr),
    (capStreamSinkDyn, ixSaveToAddr), (capStreamTee, ixTeeAddr),
    (capStreamWc, ixPrintAddr),
    (capStreamXform, ixNlAddr),
    (capStreamXformDyn, ixHeadAddr),
    (capStreamXformDyn, ixTailAddr),
    (capStreamXformPair, ixLinesAddr),
    (capStreamXformDyn, ixGrepnAddr),
    (capStreamXformDyn, ixGrepvAddr),
    (capStreamXform, ixLowerAddr),
    (capStreamXformPair, ixReplaceAddr),
    (capStreamXformPair, ixCutAddr),
    (capStreamXform, ixUniqAddr),
    (capStreamWc, ixCksumAddr),
    (capFsActor, ixTreeAddr),
    (capStreamSinkDyn, ixAppendAddr),
    (capStreamSrcPair, ixConcatAddr),
    (capStreamSrcLit, ixEchoAddr),
    (capFsActorDyn, ixTouchAddr),
    (capFsActorPair, ixCpAddr),
    (capStreamXform, ixHexdumpAddr),
    (capFsActorDyn, ixMkdirpAddr),
    (capFsActor, ixDuAddr),
    (capStreamWc, ixCountAddr),
    (capFsActorDyn, ixRmrAddr),
    (capFsActorPair, ixCmpAddr),
    (capFsActorPair, ixDiffAddr),
    (capFsActorDyn, ixFindAddr),
    (capFsActorDyn, ixRgAddr),
    (capStreamXformPair, ixDellinesAddr),
    (capStreamXformPair, ixTrAddr),
    (capStreamXform, ixSortAddr),
    (capStreamXformPair, ixBytesAddr),
    (capCompute, ixFibAddr), (capCompute, fibAddr),
    (capCompute, primesAddr), (capCompute, sleeperAddr) ]

private def splitBytesBy (sep : UInt8) (curRev : List UInt8) (acc : List (List UInt8)) :
    List UInt8 → List (List UInt8)
  | [] => listRev (listRev curRev :: acc)
  | b :: rest =>
    if u8Eq b sep then splitBytesBy sep [] (listRev curRev :: acc) rest
    else splitBytesBy sep (b :: curRev) acc rest

private def buildCatalogRows (acc : List CatalogEntry) :
    List (List UInt8) → List (UInt64 × Hash256) → List CatalogEntry
  | row :: rows, (capKind, target) :: specs =>
    match splitBytesBy 124 [] [] row with
    | [n, t, s, f] =>
      let e : CatalogEntry :=
        { name := strOfBytes n, tags := strOfBytes t, summary := strOfBytes s,
          storeFile := strOfBytes f, target, capKind, codeId := codeNotLoaded }
      buildCatalogRows (e :: acc) rows specs
    | _ => buildCatalogRows acc rows specs
  | _, _ => listRev acc

/-- Seeded catalog of all 49 IxOS demo, system & `ix-coreutils` apps (decoded from ONE compact `PackStr`). -/
def seedCatalog : List CatalogEntry :=
  buildCatalogRows [] (splitBytesBy 10 [] [] (unpackBytes catalogTablePack)) catalogSpecs

/-- Maximum `CatalogEntry` items emitted per `CatalogResp.entries` IPC message so both the
64 KiB IPC slab and the Shell's 4,093-byte `consoleWrite` chunk budget stay bounded for
arbitrarily large catalogs. -/
private def catalogPageSize : UInt64 := 16

/-- Continuation status code in `CatalogResp.entries` indicating more pages follow on `ch1`. -/
private def catStatusMore : UInt64 := 100

/-- Maximum byte length allowed for a user-defined alias name in `CatalogReq.addAlias`
(keeps every `formatCatalogEntries` page strictly below the 4,093B `consoleWrite` slab limit). -/
def maxAliasNameBytes : UInt64 := 64

/-- Maximum total entries allowed in the live Catalog table (49 seeded + up to 15 aliases). -/
def maxCatalogEntries : UInt64 := 64

/-- State machine for `runCatalogActor` (constructor 0 `init` is nullary). -/
inductive CatalogState where
  | init
  | waitReq      (table : List CatalogEntry)
  | refresh      (table : List CatalogEntry) (status : UInt64) (note : String)
                 (todo : List CatalogEntry) (doneRev : List CatalogEntry)
                 (pageCount : UInt64) (quitAfter : Bool)
  | waitSend     (table : List CatalogEntry) (quitAfter : Bool)
  | waitSendPage (table : List CatalogEntry) (status : UInt64) (note : String)
                 (remTodo : List CatalogEntry) (quitAfter : Bool)
  | fetchRead    (table : List CatalogEntry) (storeFile : String) (offset seq : UInt64)
  | fetchSend    (table : List CatalogEntry) (storeFile : String) (nextOff nextSeq : UInt64)
                 (isLast : Bool)
  | done         (code : UInt64)

private def catFindExact (name : String) : List CatalogEntry → Option CatalogEntry
  | [] => none
  | e :: rest => if strEq e.name name then some e else catFindExact name rest

private def catFilterPrefix (pfx : String) (acc : List CatalogEntry) :
    List CatalogEntry → List CatalogEntry
  | [] => listRev acc
  | e :: rest =>
    catFilterPrefix pfx (if strStartsWithCI e.name pfx then e :: acc else acc) rest

private def catEntryMatches (kw : String) (e : CatalogEntry) : Bool :=
  strContainsCI e.name kw || strContainsCI e.tags kw ||
  strContainsCI e.summary kw || strContainsCI (hashFullStr e.target) kw

private def catFilterSearch (kw : String) (acc : List CatalogEntry) :
    List CatalogEntry → List CatalogEntry
  | [] => listRev acc
  | e :: rest =>
    catFilterSearch kw (if catEntryMatches kw e then e :: acc else acc) rest

private def catStartRefresh (table : List CatalogEntry) (status : UInt64) (note : String)
    (todo : List CatalogEntry) (quitAfter : Bool) : CatalogStep CatalogState :=
  match todo with
  | [] =>
    ExtendedActorStep.sendFrozen 1 (CatalogResp.entries status note [])
      (CatalogState.waitSend table quitAfter)
  | e :: rest =>
    ExtendedActorStep.lookupEntry e.target
      (CatalogState.refresh table status note (e :: rest) [] 0 quitAfter)

/-- Pure request handler for `runCatalogActor` (`CatalogState.waitReq`). -/
def catHandleReq (table : List CatalogEntry) (req : CatalogReq) :
    CatalogStep CatalogState :=
  match req with
  | CatalogReq.list _ =>
    catStartRefresh table 0 p!"" table false
  | CatalogReq.search kw =>
    catStartRefresh table 0 p!"" (catFilterSearch kw [] table) false
  | CatalogReq.resolve name =>
    match catFindExact name table with
    | some e => catStartRefresh table 0 p!"" [e] false
    | none =>
      if strIsEmpty name then
        catStartRefresh table 2 p!"not in catalog" [] false
      else
        match catFilterPrefix name [] table with
        | [e] => catStartRefresh table 0 p!"" [e] false
        | _ :: _ :: _ => catStartRefresh table 3 p!"ambiguous prefix; try 'find'" [] false
        | [] => catStartRefresh table 2 p!"not in catalog" [] false
  | CatalogReq.addAlias newName existingName =>
    if strIsEmpty newName then
      catStartRefresh table errInval p!"alias name empty" [] false
    else if listLenExceeds maxAliasNameBytes (bytesOfStr newName) then
      catStartRefresh table errInval p!"alias name too long (max 64B)" [] false
    else if listLenExceeds (maxCatalogEntries - 1) table then
      catStartRefresh table errNoMem p!"catalog full (max 64 entries)" [] false
    else
      match catFindExact existingName table with
      | none => catStartRefresh table errNoEnt p!"source app not found" [] false
      | some src =>
        let entry' := { src with name := newName }
        let table' := listApp table [entry']
        catStartRefresh table' 0 p!"" [entry'] false
  | CatalogReq.fetchStream storeFile =>
    if strIsEmpty storeFile then
      ExtendedActorStep.sendFrozen 1 (CatalogResp.storeChunk 0 1 errNoEnt ByteArray.empty)
        (CatalogState.waitSend table false)
    else
      ExtendedActorStep.readStoreChunk storeFile 0 (CatalogState.fetchRead table storeFile 0 0)
  | CatalogReq.quit _ =>
    catStartRefresh table 0 p!"" [] true

/-- `CatalogReq.addAlias` rejects an empty alias name with `errInval` and leaves `table` unchanged. -/
theorem catHandleReq_addAlias_rejects_empty (table : List CatalogEntry)
    (newName existingName : String) (h : strIsEmpty newName = true) :
    catHandleReq table (CatalogReq.addAlias newName existingName) =
      ExtendedActorStep.sendFrozen 1 (CatalogResp.entries errInval p!"alias name empty" [])
        (CatalogState.waitSend table false) := by
  simp [catHandleReq, h, catStartRefresh]

/-- `CatalogReq.addAlias` rejects any alias name exceeding `maxAliasNameBytes` (64B) with
`errInval` and leaves `table` unchanged. -/
theorem catHandleReq_addAlias_rejects_long_name (table : List CatalogEntry)
    (newName existingName : String)
    (h : maxAliasNameBytes.toNat < (bytesOfStr newName).length) :
    catHandleReq table (CatalogReq.addAlias newName existingName) =
      ExtendedActorStep.sendFrozen 1 (CatalogResp.entries errInval p!"alias name too long (max 64B)" [])
        (CatalogState.waitSend table false) := by
  have hne : strIsEmpty newName = false := by
    unfold strIsEmpty
    cases hbs : bytesOfStr newName with
    | nil => rw [hbs] at h; simp at h
    | cons _ _ => rfl
  have hex : listLenExceeds maxAliasNameBytes (bytesOfStr newName) = true :=
    (listLenExceeds_iff maxAliasNameBytes (bytesOfStr newName)).mpr h
  simp [catHandleReq, hne, hex, catStartRefresh]

/-- `CatalogReq.addAlias` rejects table growth once `table.length ≥ maxCatalogEntries` (64)
with `errNoMem` and leaves `table` unchanged. -/
theorem catHandleReq_addAlias_rejects_full (table : List CatalogEntry)
    (newName existingName : String)
    (hne : strIsEmpty newName = false)
    (hlen : (bytesOfStr newName).length ≤ maxAliasNameBytes.toNat)
    (hfull : maxCatalogEntries.toNat ≤ table.length) :
    catHandleReq table (CatalogReq.addAlias newName existingName) =
      ExtendedActorStep.sendFrozen 1 (CatalogResp.entries errNoMem p!"catalog full (max 64 entries)" [])
        (CatalogState.waitSend table false) := by
  have hnotlong : listLenExceeds maxAliasNameBytes (bytesOfStr newName) = false := by
    cases hres : listLenExceeds maxAliasNameBytes (bytesOfStr newName) with
    | false => rfl
    | true =>
      have hgt := (listLenExceeds_iff maxAliasNameBytes (bytesOfStr newName)).mp hres
      omega
  have hex : listLenExceeds (maxCatalogEntries - 1) table = true := by
    apply (listLenExceeds_iff (maxCatalogEntries - 1) table).mpr
    have h63 : (maxCatalogEntries - 1).toNat = 63 := by decide
    have h64 : maxCatalogEntries.toNat = 64 := by decide
    omega
  simp [catHandleReq, hne, hnotlong, hex, catStartRefresh]

/-- 100% Pure-Ix Catalog & Store SIP actor entrypoint:
- `ch0` = `chanRecv CatalogReq`, `ch1` = `chanSend CatalogResp` (no `done` channel).
- Checks live Monitor load status via `lookupEntry` (`tag 12`) for every returned entry.
- Streams arbitrary `.ixsip` binaries up to 2 MiB in 4,093-byte chunks via `readStoreChunk`
  (`tag 13`). Exits cleanly on `CatalogReq.quit`. -/
def runCatalogActor (st : CatalogState) (ev : CatalogEvent) : CatalogStep CatalogState :=
  match st with
  | CatalogState.init =>
    ExtendedActorStep.recv 0 (CatalogState.waitReq seedCatalog)
  | CatalogState.waitReq table =>
    match ev with
    | ExtendedActorEvent.okObj req _ => catHandleReq table req
    | _ => ExtendedActorStep.exit 0
  | CatalogState.refresh table status note todo doneRev pageCount quitAfter =>
    let cid : UInt64 :=
      match ev with
      | ExtendedActorEvent.okWord w => w
      | _ => codeNotLoaded
    match todo with
    | [] =>
      ExtendedActorStep.sendFrozen 1 (CatalogResp.entries status note (listRev doneRev))
        (CatalogState.waitSend table quitAfter)
    | e :: rest =>
      let doneRev' := { e with codeId := cid } :: doneRev
      let pageCount' := pageCount + 1
      match rest with
      | [] =>
        ExtendedActorStep.sendFrozen 1 (CatalogResp.entries status note (listRev doneRev'))
          (CatalogState.waitSend table quitAfter)
      | nextE :: more =>
        if u64Eq pageCount' catalogPageSize then
          ExtendedActorStep.sendFrozen 1 (CatalogResp.entries catStatusMore note (listRev doneRev'))
            (CatalogState.waitSendPage table status note (nextE :: more) quitAfter)
        else
          ExtendedActorStep.lookupEntry nextE.target
            (CatalogState.refresh table status note (nextE :: more) doneRev' pageCount' quitAfter)
  | CatalogState.waitSend table quitAfter =>
    if quitAfter then ExtendedActorStep.exit 0
    else
      match ev with
      | ExtendedActorEvent.okWord _ => ExtendedActorStep.recv 0 (CatalogState.waitReq table)
      | _ => ExtendedActorStep.exit 0
  | CatalogState.waitSendPage table status note remTodo quitAfter =>
    match ev with
    | ExtendedActorEvent.okWord _ =>
      match remTodo with
      | [] => ExtendedActorStep.recv 0 (CatalogState.waitReq table)
      | nextE :: more =>
        ExtendedActorStep.lookupEntry nextE.target
          (CatalogState.refresh table status note (nextE :: more) [] 0 quitAfter)
    | _ => ExtendedActorStep.exit 0
  | CatalogState.fetchRead table storeFile offset seq =>
    match ev with
    | ExtendedActorEvent.okBytes data _ =>
      let got := byteArrayLenU64 data
      if u64Eq got 0 then
        let stCode : UInt64 := if u64Eq seq 0 then errNoEnt else 0
        ExtendedActorStep.sendFrozen 1 (CatalogResp.storeChunk seq 1 stCode ByteArray.empty)
          (CatalogState.fetchSend table storeFile offset seq true)
      else
        let last : Bool := u64Lt got maxChunkBytes || u64Eq seq 511
        let isLastU : UInt64 := if last then 1 else 0
        ExtendedActorStep.sendFrozen 1 (CatalogResp.storeChunk seq isLastU 0 data)
          (CatalogState.fetchSend table storeFile (offset + got) (seq + 1) last)
    | ExtendedActorEvent.err code =>
      let stCode : UInt64 := if u64Eq code 0 then errNoEnt else code
      ExtendedActorStep.sendFrozen 1 (CatalogResp.storeChunk seq 1 stCode ByteArray.empty)
        (CatalogState.fetchSend table storeFile offset seq true)
    | _ => ExtendedActorStep.exit 91
  | CatalogState.fetchSend table storeFile nextOff nextSeq isLast =>
    match ev with
    | ExtendedActorEvent.okWord _ =>
      if isLast then
        ExtendedActorStep.recv 0 (CatalogState.waitReq table)
      else
        ExtendedActorStep.readStoreChunk storeFile nextOff
          (CatalogState.fetchRead table storeFile nextOff nextSeq)
    | _ => ExtendedActorStep.exit 92
  | CatalogState.done code =>
    ExtendedActorStep.exit code

/-! ## 4. 100% Pure-Ix Capability-Native Shell Actor (`runShellActor`) -/

/-- Persistent Shell session context (active capability handles, account, scope & rw mode). -/
structure ShellCtx where
  fsReqCid   : UInt64
  fsRespCid  : UInt64
  catReqCid  : UInt64
  catRespCid : UInt64
  account    : UInt64
  sessionRw  : Bool
  scope      : String

/-- Parsed stage name + optional runtime parameters (`ix-cat <file>`, `ix-replace <old> <new>`, etc.). -/
structure PipeStageReq where
  name : String
  arg  : String
  arg2 : String := ""

/-- Structural role of a stage inside a linear or zero-copy `tee` pipeline. -/
inductive PipeRole where
  | src
  | xform
  | sinkLinear
  | tee
  | teeSinkA
  | teeSinkB

/-- Resolved stage ready to load, wire, and spawn. -/
structure PipeStage where
  role  : PipeRole
  arg   : String
  arg2  : String
  entry : CatalogEntry

/-- Compact immutable pipeline configuration (3 fields). -/
structure PipeCfg where
  wantRw  : Bool
  isTee   : Bool
  fullDir : String

/-- Compact minted `DirCap` handles for source and up to two FS sinks. -/
structure PipeCaps where
  srcReq    : UInt64
  srcResp   : UInt64
  sinkAReq  : UInt64
  sinkAResp : UInt64
  sinkBReq  : UInt64
  sinkBResp : UInt64

/-- Continuation after receiving a `CatalogResp`. -/
inductive CatCont where
  | listApps
  | inspectApp  (query : String)
  | loadApp     (query : String)
  | aliasApp    (newName : String)
  | runResolve  (appName : String) (restToks : List String)
  | pipeResolve (cfg : PipeCfg) (pending : List (PipeRole × PipeStageReq))
                (resolvedRev : List PipeStage)
  | shutdown

/-- Continuation after receiving `(FsResp, slabPtr)`. -/
inductive FsCont where
  | ls
  | enter       (nextPath : String)
  | info        (path : String)
  | mkdir       (path : String)
  | rm          (path : String)
  | mv          (p1 p2 : String)
  | write       (path : String)
  | readChunk   (path : String) (off chunks firstSlab totalSz : UInt64) (lastByte : UInt8)
  | analyzeRead (path : String)
  | runMint     (target : Hash256) (name fullDir : String) (wantRw : Bool) (cfgOpt : Option StreamConfig)
  | pipeMint    (cfg : PipeCfg) (stages : List PipeStage) (caps : PipeCaps) (mintRole : UInt64)
  | shutdown

/-- Continuation after `ensureLoaded` finishes. -/
inductive LoadCont where
  | loadCmd      (query name : String)
  | analyze      (path : String)
  | runAfterLoad (target : Hash256) (name : String) (capKind : UInt64) (restToks : List String)
  | pipeLoad     (cfg : PipeCfg) (stages loadTodo : List PipeStage)

/-- Continuation after a `consoleWrite` completes. -/
inductive WriteNext where
  | toPrompt
  | yieldThenPrompt
  | recvMoreApps
  | readNextChunk        (path : String) (off chunks firstSlab totalSz : UInt64) (lastByte : UInt8)
  | loadLookupAfterAdmit (target : Hash256) (k : LoadCont)
  | waitRunDone          (name : String) (doneCid : UInt64)
  | waitPipeDones        (waitDones : List (String × UInt64))
  | startShutdown
  | exitZero

inductive BootPhase where
  | waitInfo
  | waitCatReq  (fsReq fsResp acc : UInt64)
  | waitCatResp (fsReq fsResp acc catReq : UInt64)
  | waitSpawn   (ctx : ShellCtx)

inductive LoadPhase where
  | lookup      (target : Hash256) (name storeFile : String) (k : LoadCont)
  | fetchWrite  (target : Hash256) (storeFile : String) (k : LoadCont)
  | fetchSend   (target : Hash256) (storeFile : String) (k : LoadCont)
  | fetchRecv   (target : Hash256) (storeFile : String)
                (totalBytes nChunks : UInt64) (fetchOk : Bool) (k : LoadCont)
  | fetchStaged (target : Hash256) (storeFile : String)
                (totalBytes nChunks : UInt64) (k : LoadCont)
  | fetchAbort  (k : LoadCont)
  | admit       (target : Hash256) (storeFile : String) (totalBytes nChunks : UInt64) (k : LoadCont)
  | finalLookup (k : LoadCont)

inductive RunPhase where
  | rawSpawn   (name : String)
  | mockReq    (target : Hash256) (name : String) (cfgOpt : Option StreamConfig)
  | mockResp   (target : Hash256) (name : String) (mreq : UInt64) (cfgOpt : Option StreamConfig)
  | mockSpawn  (target : Hash256) (name : String) (mreq mresp : UInt64) (cfgOpt : Option StreamConfig)
  | openDone   (target : Hash256) (name grantDesc : String) (cReq cResp : UInt64) (cfgOpt : Option StreamConfig)
  | actorSpawn (name grantDesc : String) (doneCid : UInt64)
  | actorDone  (name : String)

inductive PipePhase where
  | openStream  (cfg : PipeCfg) (stages : List PipeStage) (caps : PipeCaps)
                (remS : UInt64) (sChRev : List UInt64)
  | openDone    (cfg : PipeCfg) (stages : List PipeStage) (caps : PipeCaps)
                (sChs : List UInt64) (remD : UInt64) (dChRev : List UInt64)
  | spawn       (cfg : PipeCfg) (stages : List PipeStage)
                (spawnTodo : List (String × Hash256 × List DynSpawnArg))
                (waitDones : List (String × UInt64)) (spawnedSips : List UInt64)
  | killCleanup (sips : List UInt64)
  | waitDone    (waitDones doneCodes : List (String × UInt64)) (curName : String)

inductive UtilPhase where
  | analyzePure (path : String) (slabPtr : UInt64)
  | killWait    (sid : UInt64)
  | waitLoop    (rem : UInt64)

/-- Compact top-level Shell state machine (12 constructors; constructor 0 `init` is nullary). -/
inductive ShellState where
  | init
  | boot        (bp : BootPhase)
  | prompt      (ctx : ShellCtx)
  | promptWrite (ctx : ShellCtx)
  | waitLine    (ctx : ShellCtx)
  | writeThen   (ctx : ShellCtx) (next : WriteNext)
  | catRpc      (ctx : ShellCtx) (sent : Bool) (k : CatCont)
  | fsRpc       (ctx : ShellCtx) (sent : Bool) (k : FsCont)
  | load        (ctx : ShellCtx) (lp : LoadPhase)
  | run         (ctx : ShellCtx) (rp : RunPhase)
  | pipe        (ctx : ShellCtx) (pp : PipePhase)
  | util        (ctx : ShellCtx) (up : UtilPhase)

-- Mutually recursive `Hash256` lookup table (kept strictly out-of-line by `IxCC`!).
private def hFsReq     : UInt64 := 0
private def hFsResp    : UInt64 := 1
private def hStreamMsg : UInt64 := 2
private def hStreamCfg : UInt64 := 3
private def hCatReq    : UInt64 := 4
private def hCatResp   : UInt64 := 5
private def hNatWord   : UInt64 := 6
private def hIxCatalog : UInt64 := 7
private def hMockFs    : UInt64 := 8
private def hIxAnalyze : UInt64 := 9

private def wellKnownHashes : List Hash256 :=
  [ fsReqHash, fsRespHash, streamMsgHash, streamConfigHash,
    catalogReqHash, catalogRespHash, natWordHash,
    ixCatalogAddr, mockFsAddr, ixAnalyzeAddr ]

private def nthHashGo (idx : UInt64) : List Hash256 → Hash256
  | [] => ixAnalyzeAddr
  | h :: rest => if u64Eq idx 0 then h else nthHashGo (idx - 1) rest

private def hashByIdGo (f : Step2) (id : UInt64) : Hash256 :=
  match f with
  | Step2.stop => nthHashGo id wellKnownHashes
  | Step2.go _ s =>
    let a := hashByIdGo s id
    { a with h0 := a.h0 ^^^ 1 }

private def hashById (id : UInt64) : Hash256 :=
  hashByIdGo Step2.stop id

/-- Non-tail barrier on `ShellStep ShellState` so `Step2`-guarded out-of-line action builders
and phase steppers are never duplicated by `IxCC`'s `SmallInline`. -/
private def forceStep (r : ShellStep ShellState) : ShellStep ShellState :=
  match r with
  | ExtendedActorStep.exit c => ExtendedActorStep.exit (c ^^^ 1)
  | x => x

private def actSayGo (f : Step2) (ctx : ShellCtx) (msg : String) : ShellStep ShellState :=
  match f with
  | Step2.stop =>
    ExtendedActorStep.consoleWrite msg (ShellState.writeThen ctx WriteNext.toPrompt)
  | Step2.go _ s => forceStep (actSayGo s ctx msg)

private def actSay (ctx : ShellCtx) (msg : String) : ShellStep ShellState :=
  actSayGo Step2.stop ctx msg

private def actSayMGo (f : Step2) (ctx : ShellCtx) (m0 : UInt64) : ShellStep ShellState :=
  match f with
  | Step2.stop => actSay ctx (shellMsg m0)
  | Step2.go _ s => forceStep (actSayMGo s ctx m0)

private def actSayM (ctx : ShellCtx) (m0 : UInt64) : ShellStep ShellState :=
  actSayMGo Step2.stop ctx m0

private def actSay1Go (f : Step2) (ctx : ShellCtx) (m0 : UInt64) (a : String) :
    ShellStep ShellState :=
  match f with
  | Step2.stop => actSay ctx (fmtMsg m0 [a])
  | Step2.go _ s => forceStep (actSay1Go s ctx m0 a)

private def actSay1 (ctx : ShellCtx) (m0 : UInt64) (a : String) : ShellStep ShellState :=
  actSay1Go Step2.stop ctx m0 a

private def actSay2Go (f : Step2) (ctx : ShellCtx) (m0 : UInt64) (a b : String) :
    ShellStep ShellState :=
  match f with
  | Step2.stop => actSay ctx (fmtMsg m0 [a, b])
  | Step2.go _ s => forceStep (actSay2Go s ctx m0 a b)

private def actSay2 (ctx : ShellCtx) (m0 : UInt64) (a b : String) : ShellStep ShellState :=
  actSay2Go Step2.stop ctx m0 a b

private def actSay3Go (f : Step2) (ctx : ShellCtx) (m0 : UInt64) (a b c : String) :
    ShellStep ShellState :=
  match f with
  | Step2.stop => actSay ctx (fmtMsg m0 [a, b, c])
  | Step2.go _ s => forceStep (actSay3Go s ctx m0 a b c)

private def actSay3 (ctx : ShellCtx) (m0 : UInt64) (a b c : String) : ShellStep ShellState :=
  actSay3Go Step2.stop ctx m0 a b c

private def actSayF (ctx : ShellCtx) (m0 : UInt64) (args : List String) : ShellStep ShellState :=
  actSay ctx (fmtMsg m0 args)

private def actSayErrGo (f : Step2) (ctx : ShellCtx) (opM e : UInt64) : ShellStep ShellState :=
  match f with
  | Step2.stop => actSay2 ctx mOpFailed (shellMsg opM) (errnoName e)
  | Step2.go _ s => forceStep (actSayErrGo s ctx opM e)

private def actSayErr (ctx : ShellCtx) (opM e : UInt64) : ShellStep ShellState :=
  actSayErrGo Step2.stop ctx opM e

private def actSayThenGo (f : Step2) (ctx : ShellCtx) (msg : String) (next : WriteNext) :
    ShellStep ShellState :=
  match f with
  | Step2.stop => ExtendedActorStep.consoleWrite msg (ShellState.writeThen ctx next)
  | Step2.go _ s => forceStep (actSayThenGo s ctx msg next)

private def actSayThen (ctx : ShellCtx) (msg : String) (next : WriteNext) : ShellStep ShellState :=
  actSayThenGo Step2.stop ctx msg next

private def actPromptGo (f : Step2) (ctx : ShellCtx) : ShellStep ShellState :=
  match f with
  | Step2.stop =>
    let p := fmtMsg mPromptFmt [scopeDisplay ctx.scope, shellMsg (if ctx.sessionRw then mRw else mRo)]
    ExtendedActorStep.consoleWrite p (ShellState.promptWrite ctx)
  | Step2.go _ s => forceStep (actPromptGo s ctx)

private def actPrompt (ctx : ShellCtx) : ShellStep ShellState :=
  actPromptGo Step2.stop ctx

private def actCatRpcGo (f : Step2) (ctx : ShellCtx) (req : CatalogReq) (k : CatCont) :
    ShellStep ShellState :=
  match f with
  | Step2.stop =>
    ExtendedActorStep.sendCatChan ctx.catReqCid (hashById hCatReq) req
      (ShellState.catRpc ctx false k)
  | Step2.go _ s => forceStep (actCatRpcGo s ctx req k)

private def actCatRpc (ctx : ShellCtx) (req : CatalogReq) (k : CatCont) : ShellStep ShellState :=
  actCatRpcGo Step2.stop ctx req k

private def actFsRpcGo (f : Step2) (ctx : ShellCtx) (req : FsReq) (k : FsCont) :
    ShellStep ShellState :=
  match f with
  | Step2.stop =>
    ExtendedActorStep.sendChan ctx.fsReqCid (hashById hFsReq) req
      (ShellState.fsRpc ctx false k)
  | Step2.go _ s => forceStep (actFsRpcGo s ctx req k)

private def actFsRpc (ctx : ShellCtx) (req : FsReq) (k : FsCont) : ShellStep ShellState :=
  actFsRpcGo Step2.stop ctx req k

private def actEnsureLoadGo (f : Step2) (ctx : ShellCtx) (target : Hash256)
    (name storeFile : String) (k : LoadCont) : ShellStep ShellState :=
  match f with
  | Step2.stop =>
    ExtendedActorStep.lookupEntry target
      (ShellState.load ctx (LoadPhase.lookup target name storeFile k))
  | Step2.go _ s => forceStep (actEnsureLoadGo s ctx target name storeFile k)

private def actEnsureLoad (ctx : ShellCtx) (target : Hash256) (name storeFile : String)
    (k : LoadCont) : ShellStep ShellState :=
  actEnsureLoadGo Step2.stop ctx target name storeFile k

private def actOpenChanGo (f : Step2) (hid cap : UInt64) (next : ShellState) :
    ShellStep ShellState :=
  match f with
  | Step2.stop => ExtendedActorStep.openChan (hashById hid) cap next
  | Step2.go _ s => forceStep (actOpenChanGo s hid cap next)

private def actOpenChan (hid cap : UInt64) (next : ShellState) : ShellStep ShellState :=
  actOpenChanGo Step2.stop hid cap next

private def actRecvChanGo (f : Step2) (cid hid evTag : UInt64) (next : ShellState) :
    ShellStep ShellState :=
  match f with
  | Step2.stop => ExtendedActorStep.recvChan cid (hashById hid) evTag next
  | Step2.go _ s => forceStep (actRecvChanGo s cid hid evTag next)

private def actRecvChan (cid hid evTag : UInt64) (next : ShellState) : ShellStep ShellState :=
  actRecvChanGo Step2.stop cid hid evTag next

/-! ### Shell Formatting & Capability Helpers -/

private def capKindBadge (k : UInt64) : String :=
  if u64Eq k capStreamXformPair then shellMsg mBadgeXfmPair
  else if u64Eq k capStreamSrcPair then shellMsg mBadgeSrcPair
  else if u64Eq k capStreamSrcLit then shellMsg mBadgeSrcLit
  else if u64Eq k capFsActorDyn then shellMsg mBadgeFsDyn
  else if u64Eq k capFsActorPair then shellMsg mBadgeFsPair
  else shellMsg (11 + if u64Lt k 11 then k else 0)

private def capKindDesc (k : UInt64) : String :=
  if u64Eq k capStreamXformPair then shellMsg mDescXfmPair
  else if u64Eq k capStreamSrcPair then shellMsg mDescSrcPair
  else if u64Eq k capStreamSrcLit then shellMsg mDescSrcLit
  else if u64Eq k capFsActorDyn then shellMsg mDescFsDyn
  else if u64Eq k capFsActorPair then shellMsg mDescFsPair
  else shellMsg (22 + if u64Lt k 11 then k else 0)

private def isStreamCapKind (k : UInt64) : Bool := u64Lt 2 k && u64Lt k 14
private def isSrcCapKind    (k : UInt64) : Bool :=
  u64Eq k capStreamSrc || u64Eq k capStreamSrcDyn ||
  u64Eq k capStreamSrcPair || u64Eq k capStreamSrcLit
private def isXformCapKind  (k : UInt64) : Bool :=
  u64Eq k capStreamXform || u64Eq k capStreamXformDyn || u64Eq k capStreamXformPair
private def isSinkCapKind   (k : UInt64) : Bool :=
  u64Eq k capStreamWc || u64Eq k capStreamFsSink || u64Eq k capStreamSinkDyn
private def isFsSinkCapKind (k : UInt64) : Bool := u64Eq k capStreamFsSink || u64Eq k capStreamSinkDyn
def isDynCapKind    (k : UInt64) : Bool :=
  u64Eq k capStreamSrcDyn || u64Eq k capStreamXformDyn || u64Eq k capStreamSinkDyn
def isPairCapKind   (k : UInt64) : Bool :=
  u64Eq k capStreamXformPair || u64Eq k capStreamSrcPair

private def formatCatalogEntryLine (e : CatalogEntry) : String :=
  let stStr :=
    if !u64Eq e.codeId codeNotLoaded then shellMsg mStLoaded
    else if !strIsEmpty e.storeFile  then shellMsg mStInStore
    else                                  shellMsg mStMissing
  fmtMsg mCatRowFmt [padRight e.name 13, capKindBadge e.capKind, stStr, hashShortStr e.target, e.summary]

private def formatCatalogEntriesGo (acc : List String) : List CatalogEntry → List String
  | [] => listRev acc
  | e :: rest => formatCatalogEntriesGo (formatCatalogEntryLine e :: acc) rest

private def formatCatalogEntries (items : List CatalogEntry) : String :=
  match items with
  | [] => shellMsg mNoMatches
  | _ :: _ => strConcat (formatCatalogEntriesGo [] items)

private def startsWithDash (s : String) : Bool :=
  match bytesOfStr s with
  | b :: _ => u8Eq b 45
  | [] => false

private def argSend (cid hid : UInt64) : DynSpawnArg := DynSpawnArg.chanSend cid (hashById hid)
private def argRecv (cid hid : UInt64) : DynSpawnArg := DynSpawnArg.chanRecv cid (hashById hid)

/-! ### `pipe` Command Parser & Phase Drivers -/

private def splitCommasBytes (curRev : List UInt8) (acc : List String) :
    List UInt8 → List String
  | [] =>
    match curRev with
    | [] => listRev acc
    | _ :: _ => listRev (strOfBytes (listRev curRev) :: acc)
  | b :: rest =>
    if u8Eq b 40 || u8Eq b 41 then
      splitCommasBytes curRev acc rest
    else if u8Eq b 44 then
      let cm := shellMsg mComma
      match curRev with
      | [] => splitCommasBytes [] (cm :: acc) rest
      | _ :: _ => splitCommasBytes [] (cm :: strOfBytes (listRev curRev) :: acc) rest
    else splitCommasBytes (b :: curRev) acc rest

private def normalizeTeeToksGo (acc : List String) : List String → List String
  | [] => listRev acc
  | t :: rest => normalizeTeeToksGo (revAcc acc (splitCommasBytes [] [] (bytesOfStr t))) rest

private def extractPipeFlags (acc : List String) :
    List String → List String × Bool × String
  | [] => (listRev acc, false, shellMsg mDot)
  | t :: rest =>
    if eqWord8 t pw!"--ro" || eqWord8 t pw!"--rw" then
      let wantRw := eqWord8 t pw!"--rw"
      let capDir :=
        match rest with
        | d :: _ => if startsWithDash d then shellMsg mDot else d
        | [] => shellMsg mDot
      (listRev acc, wantRw, capDir)
    else extractPipeFlags (t :: acc) rest

private def splitByWord8 (sepW : UInt64) (curRev : List String) (acc : List (List String)) :
    List String → List (List String)
  | [] =>
    match curRev with
    | [] => listRev acc
    | _ :: _ => listRev (listRev curRev :: acc)
  | t :: rest =>
    if eqWord8 t sepW then
      match curRev with
      | [] => splitByWord8 sepW [] acc rest
      | _ :: _ => splitByWord8 sepW [] (listRev curRev :: acc) rest
    else splitByWord8 sepW (t :: curRev) acc rest

private def parseStageReq : List String → Option PipeStageReq
  | [n] => some { name := n, arg := shellMsg mEmpty, arg2 := shellMsg mEmpty }
  | [n, a] => some { name := n, arg := a, arg2 := shellMsg mEmpty }
  | [n, a, b] => some { name := n, arg := a, arg2 := b }
  | _ => none

private def parseStageReqs (asLinear isFirst : Bool) (acc : List (PipeRole × PipeStageReq)) :
    List (List String) → Option (List (PipeRole × PipeStageReq))
  | [] => some (listRev acc)
  | [lastSeg] =>
    if asLinear && isFirst then none
    else
      match parseStageReq lastSeg with
      | none => none
      | some sr =>
        let role :=
          if asLinear then PipeRole.sinkLinear
          else if isFirst then PipeRole.src else PipeRole.xform
        some (listRev ((role, sr) :: acc))
  | seg :: rest =>
    match parseStageReq seg with
    | none => none
    | some sr =>
      let role := if isFirst then PipeRole.src else PipeRole.xform
      parseStageReqs asLinear false ((role, sr) :: acc) rest

/-- Parse a `pipe` command token stream into `(PipeCfg, List (PipeRole × PipeStageReq))` or a
`shellMsgPack` error index. Preserves `(`, `)`, and `,` intact in all linear/upstream stage
arguments; applies `splitCommasBytes` (`(` / `)` stripping and `,` splitting) ONLY to the
`tee` / `ix-tee` fan-out target list. Rejects any stage with `> 3` tokens (`> 2` arguments). -/
def parsePipeCmd (ctx : ShellCtx) (toksAfterPipe : List String) :
    Sum (PipeCfg × List (PipeRole × PipeStageReq)) UInt64 :=
  let (pipeToks, wantRw, capDir) := extractPipeFlags [] toksAfterPipe
  let segs := splitByWord8 pw!"->" [] [] pipeToks
  let fullDir := joinScopePath ctx.scope capDir
  match listRev segs with
  | [] => Sum.inr mUsePipeLin
  | lastSeg :: initRev =>
    match lastSeg with
    | head :: teeTail =>
      if eqWord8 head pw!"tee" || eqWord8 head pw!"ix-tee" then
        let upSegs := listRev initRev
        let nUp := listLenU64 upSegs
        if u64Eq nUp 0 || u64Lt 3 nUp then Sum.inr mUsePipeTee
        else
          let teeNorm := normalizeTeeToksGo [] teeTail
          match splitByWord8 pw!"," [] [] teeNorm with
          | [segA, segB] =>
            match parseStageReqs false true [] upSegs, parseStageReq segA, parseStageReq segB with
            | some upReqs, some reqA, some reqB =>
              let teeReq : PipeRole × PipeStageReq :=
                (PipeRole.tee, { name := shellMsg mIxTeeName, arg := shellMsg mEmpty, arg2 := shellMsg mEmpty })
              let allReqs :=
                listApp upReqs [teeReq, (PipeRole.teeSinkA, reqA), (PipeRole.teeSinkB, reqB)]
              Sum.inl ({ wantRw, isTee := true, fullDir }, allReqs)
            | _, _, _ => Sum.inr mStageTooManyArgs
          | _ => Sum.inr mErrTeeComma
      else
        let nSegs := listLenU64 segs
        if u64Lt nSegs 2 then Sum.inr mErrPipeMin
        else if u64Lt 6 nSegs then Sum.inr mErrPipeMax
        else
          match parseStageReqs true true [] segs with
          | none => Sum.inr mStageTooManyArgs
          | some reqs => Sum.inl ({ wantRw, isTee := false, fullDir }, reqs)
    | [] => Sum.inr mUsePipeLin

private def pipeHasFsSink : List PipeStage → Bool
  | [] => false
  | s :: rest =>
    match s.role with
    | PipeRole.sinkLinear | PipeRole.teeSinkA | PipeRole.teeSinkB =>
      if isFsSinkCapKind s.entry.capKind then true else pipeHasFsSink rest
    | _ => pipeHasFsSink rest

private def pipeSinkNeedsFs (role : PipeRole) : List PipeStage → Bool
  | [] => false
  | s :: rest =>
    let matchRole :=
      match role, s.role with
      | PipeRole.sinkLinear, PipeRole.sinkLinear => true
      | PipeRole.teeSinkA, PipeRole.teeSinkA => true
      | PipeRole.teeSinkB, PipeRole.teeSinkB => true
      | _, _ => false
    if matchRole then isFsSinkCapKind s.entry.capKind else pipeSinkNeedsFs role rest

/-- Validate resolved pipeline stages for role compatibility and exact argument arity:
- 2-arg pair stages (`capStreamXformPair`, `capStreamSrcPair`) require both `arg` and `arg2`.
- 1-arg dynamic stages (`capStreamSrcDyn`, `capStreamXformDyn`, `capStreamSinkDyn`) require `arg`
  and reject non-empty `arg2`.
- Literal source (`capStreamSrcLit`, `ix-echo`) accepts 0 or 1 arg and rejects non-empty `arg2`.
- All 0-arg stages (`capStreamSrc`, `capStreamXform`, `capStreamWc`, `capStreamFsSink`,
  `capStreamTee`) reject non-empty `arg` or `arg2`. -/
def validatePipeStages : List PipeStage → Option (UInt64 × String)
  | [] => none
  | s :: rest =>
    let k := s.entry.capKind
    let roleErr : Option (UInt64 × String) :=
      match s.role with
      | PipeRole.src => if isSrcCapKind k then none else some (mTyNotSrc, s.entry.name)
      | PipeRole.xform => if isXformCapKind k then none else some (mTyNotMid, s.entry.name)
      | PipeRole.tee => if u64Eq k capStreamTee then none else some (mTyNotTee, s.entry.name)
      | PipeRole.sinkLinear | PipeRole.teeSinkA | PipeRole.teeSinkB =>
        if isSinkCapKind k then none else some (mTyNotSink, s.entry.name)
    match roleErr with
    | some e => some e
    | none =>
      if isPairCapKind k then
        if strIsEmpty s.arg || strIsEmpty s.arg2 then some (mPairNeedArgs, s.entry.name)
        else validatePipeStages rest
      else if isDynCapKind k then
        if strIsEmpty s.arg then some (mDynNeedArg, s.entry.name)
        else if !strIsEmpty s.arg2 then some (mStageExtraArg, s.entry.name)
        else validatePipeStages rest
      else if u64Eq k capStreamSrcLit then
        if !strIsEmpty s.arg2 then some (mStageExtraArg, s.entry.name)
        else validatePipeStages rest
      else
        if !strIsEmpty s.arg || !strIsEmpty s.arg2 then some (mStageExtraArg, s.entry.name)
        else validatePipeStages rest

/-- Any 0-arg pipeline stage receiving a non-empty positional argument is rejected by
`validatePipeStages` (never silently dropped). -/
theorem validatePipeStages_rejects_zero_arg_extra (s : PipeStage) (rest : List PipeStage)
    (hnotPair : isPairCapKind s.entry.capKind = false)
    (hnotDyn : isDynCapKind s.entry.capKind = false)
    (hnotLit : u64Eq s.entry.capKind capStreamSrcLit = false)
    (hextra : strIsEmpty s.arg = false ∨ strIsEmpty s.arg2 = false) :
    (validatePipeStages (s :: rest)).isSome = true := by
  unfold validatePipeStages
  dsimp only
  split
  · rfl
  · cases hextra with
    | inl h1 => simp [hnotPair, hnotDyn, hnotLit, h1]
    | inr h2 => simp [hnotPair, hnotDyn, hnotLit, h2]

/-- Any 1-arg dynamic or literal pipeline stage receiving a non-empty second argument (`arg2`)
is rejected by `validatePipeStages` (never silently dropped). -/
theorem validatePipeStages_rejects_one_arg_extra (s : PipeStage) (rest : List PipeStage)
    (hnotPair : isPairCapKind s.entry.capKind = false)
    (harg2 : strIsEmpty s.arg2 = false) :
    (validatePipeStages (s :: rest)).isSome = true := by
  unfold validatePipeStages
  dsimp only
  split
  · rfl
  · simp only [hnotPair, Bool.false_eq_true, ↓reduceIte]
    by_cases hdyn : isDynCapKind s.entry.capKind = true
    · simp only [hdyn, ↓reduceIte]
      cases h1 : strIsEmpty s.arg <;> simp [harg2]
    · simp only [hdyn, Bool.false_eq_true, ↓reduceIte]
      by_cases hlit : u64Eq s.entry.capKind capStreamSrcLit = true
      · simp [hlit, harg2]
      · simp [hlit, harg2]

private def buildSinkArgs (inCh fsReq fsResp : UInt64) (doneArg : DynSpawnArg)
    (k : UInt64) (arg : String) : List DynSpawnArg :=
  if u64Eq k capStreamWc then
    [argRecv inCh hStreamMsg, doneArg]
  else
    let base := [argRecv inCh hStreamMsg, argRecv fsResp hFsResp, argSend fsReq hFsReq]
    if u64Eq k capStreamSinkDyn then
      listApp base [DynSpawnArg.frozen (StreamConfig.file arg) (hashById hStreamCfg), doneArg]
    else listApp base [doneArg]

private def buildStageArgs (caps : PipeCaps) (streamChs doneChs : List UInt64)
    (idx : UInt64) (s : PipeStage) : List DynSpawnArg :=
  let k := s.entry.capKind
  let doneArg := argSend (nthU64 doneChs idx) hNatWord
  match s.role with
  | PipeRole.src =>
    if u64Eq k capStreamSrcLit then
      [argSend (nthU64 streamChs 0) hStreamMsg,
       DynSpawnArg.frozen (StreamConfig.pattern s.arg) (hashById hStreamCfg),
       doneArg]
    else
      let base := [argSend caps.srcReq hFsReq, argRecv caps.srcResp hFsResp,
                   argSend (nthU64 streamChs 0) hStreamMsg]
      if u64Eq k capStreamSrcPair then
        listApp base [DynSpawnArg.frozen (StreamConfig.pair s.arg s.arg2) (hashById hStreamCfg), doneArg]
      else if u64Eq k capStreamSrcDyn then
        listApp base [DynSpawnArg.frozen (StreamConfig.file s.arg) (hashById hStreamCfg), doneArg]
      else listApp base [doneArg]
  | PipeRole.xform =>
    let base := [argRecv (nthU64 streamChs (idx - 1)) hStreamMsg,
                 argSend (nthU64 streamChs idx) hStreamMsg]
    if u64Eq k capStreamXformPair then
      listApp base [DynSpawnArg.frozen (StreamConfig.pair s.arg s.arg2) (hashById hStreamCfg), doneArg]
    else if u64Eq k capStreamXformDyn then
      listApp base [DynSpawnArg.frozen (StreamConfig.pattern s.arg) (hashById hStreamCfg), doneArg]
    else listApp base [doneArg]
  | PipeRole.tee =>
    [ argRecv (nthU64 streamChs (idx - 1)) hStreamMsg,
      argSend (nthU64 streamChs idx) hStreamMsg,
      argSend (nthU64 streamChs (idx + 1)) hStreamMsg,
      doneArg ]
  | PipeRole.sinkLinear | PipeRole.teeSinkA =>
    buildSinkArgs (nthU64 streamChs (idx - 1)) caps.sinkAReq caps.sinkAResp doneArg k s.arg
  | PipeRole.teeSinkB =>
    buildSinkArgs (nthU64 streamChs (idx - 1)) caps.sinkBReq caps.sinkBResp doneArg k s.arg

private def buildSpawnTodoRev (caps : PipeCaps) (streamChs doneChs : List UInt64)
    (idx : UInt64) (acc : List (String × Hash256 × List DynSpawnArg))
    (doneAcc : List (String × UInt64)) :
    List PipeStage → List (String × Hash256 × List DynSpawnArg) × List (String × UInt64)
  | [] => (acc, doneAcc)
  | s :: rest =>
    let args := buildStageArgs caps streamChs doneChs idx s
    let dcid := nthU64 doneChs idx
    buildSpawnTodoRev caps streamChs doneChs (idx + 1)
      ((s.entry.name, s.entry.target, args) :: acc)
      ((s.entry.name, dcid) :: doneAcc)
      rest

private def formatPipeBannerGo (isFirst : Bool) (acc : List String) :
    List PipeStage → List UInt64 → List String
  | [], _ => listRev acc
  | s :: ss, sid :: sids =>
    let sidStr := u64ToDecStr sid
    let piece :=
      match s.role with
      | PipeRole.teeSinkA => fmtMsg mPipeTeeAFmt [s.entry.name, sidStr]
      | PipeRole.teeSinkB => fmtMsg mPipeTeeBFmt [s.entry.name, sidStr]
      | _ =>
        let sep := shellMsg (if isFirst then mEmpty else mArrowSp)
        fmtMsg mPipeStageFmt [sep, s.entry.name, sidStr]
    formatPipeBannerGo false (piece :: acc) ss sids
  | _, [] => listRev acc

private def formatPipeBanner (cfg : PipeCfg) (stages : List PipeStage)
    (spawnedSips : List UInt64) : String :=
  let body := strConcat (formatPipeBannerGo true [] stages spawnedSips)
  let sinkTag :=
    if pipeHasFsSink stages then
      fmtMsg mPipeSinkTagFmt [shellMsg (if cfg.wantRw then mRw else mRo)]
    else shellMsg mEmpty
  fmtMsg mPipeBannerFmt [body, sinkTag]

private def formatPipeDoneGo (acc : List String) : List (String × UInt64) → List String
  | [] => listRev acc
  | (name, code) :: rest =>
    let errPart := if u64Eq code 0 then shellMsg mEmpty else fmtMsg mParenFmt [errnoName code]
    formatPipeDoneGo (fmtMsg mPipeDoneItemFmt [name, u64ToDecStr code, errPart] :: acc) rest

private def pipeStartSpawnNext (ctx : ShellCtx) (cfg : PipeCfg) (stages : List PipeStage)
    (spawnTodo : List (String × Hash256 × List DynSpawnArg))
    (waitDones : List (String × UInt64)) (spawnedSips : List UInt64) : ShellStep ShellState :=
  match spawnTodo with
  | [] =>
    actSayThen ctx (formatPipeBanner cfg stages spawnedSips)
      (WriteNext.waitPipeDones waitDones)
  | (_, target, args) :: rest =>
    ExtendedActorStep.spawnTyped target args
      (ShellState.pipe ctx (PipePhase.spawn cfg stages rest waitDones spawnedSips))

private def pipeStartWaitNext (ctx : ShellCtx)
    (waitDones doneCodes : List (String × UInt64)) : ShellStep ShellState :=
  match waitDones with
  | [] => actSay1 ctx mPipeDoneFmt (strConcat (formatPipeDoneGo [] doneCodes))
  | (name, dcid) :: rest =>
    actRecvChan dcid hNatWord 1
      (ShellState.pipe ctx (PipePhase.waitDone rest doneCodes name))

private def pipeStartOpenChannels (ctx : ShellCtx) (cfg : PipeCfg) (stages : List PipeStage)
    (caps : PipeCaps) : ShellStep ShellState :=
  let nStages := listLenU64 stages
  let needS := nStages - 1
  if u64Eq needS 0 then
    actOpenChan hNatWord 1
      (ShellState.pipe ctx (PipePhase.openDone cfg stages caps [] nStages []))
  else
    actOpenChan hStreamMsg 2
      (ShellState.pipe ctx (PipePhase.openStream cfg stages caps needS []))

private def pipeMintSinkB (ctx : ShellCtx) (cfg : PipeCfg) (stages : List PipeStage)
    (caps : PipeCaps) : ShellStep ShellState :=
  if cfg.isTee && pipeSinkNeedsFs PipeRole.teeSinkB stages then
    actFsRpc ctx (DirCap.mintSubdirReq cfg.fullDir cfg.wantRw)
      (FsCont.pipeMint cfg stages caps 2)
  else pipeStartOpenChannels ctx cfg stages caps

private def pipeMintSinkA (ctx : ShellCtx) (cfg : PipeCfg) (stages : List PipeStage)
    (caps : PipeCaps) : ShellStep ShellState :=
  let needA :=
    if cfg.isTee then pipeSinkNeedsFs PipeRole.teeSinkA stages
    else pipeSinkNeedsFs PipeRole.sinkLinear stages
  if needA then
    actFsRpc ctx (DirCap.mintSubdirReq cfg.fullDir cfg.wantRw)
      (FsCont.pipeMint cfg stages caps 1)
  else pipeMintSinkB ctx cfg stages caps

private def pipeSrcNeedsFs : List PipeStage → Bool
  | s :: _ => !u64Eq s.entry.capKind capStreamSrcLit
  | [] => false

private def pipeLoadNext (ctx : ShellCtx) (cfg : PipeCfg) (stages loadTodo : List PipeStage) :
    ShellStep ShellState :=
  match loadTodo with
  | [] =>
    let caps0 : PipeCaps := { srcReq := 0, srcResp := 0, sinkAReq := 0, sinkAResp := 0,
                              sinkBReq := 0, sinkBResp := 0 }
    if pipeSrcNeedsFs stages then
      actFsRpc ctx (DirCap.mintSubdirReq cfg.fullDir false)
        (FsCont.pipeMint cfg stages caps0 0)
    else pipeMintSinkA ctx cfg stages caps0
  | s :: rest =>
    actEnsureLoad ctx s.entry.target s.entry.name s.entry.storeFile
      (LoadCont.pipeLoad cfg stages rest)

private def pipeResolveNextGo (f : Step2) (ctx : ShellCtx) (cfg : PipeCfg)
    (pending : List (PipeRole × PipeStageReq)) (resolvedRev : List PipeStage) :
    ShellStep ShellState :=
  match f with
  | Step2.stop =>
    match pending with
    | [] =>
      let stages := listRev resolvedRev
      match validatePipeStages stages with
      | some (mId, nm) => actSay1 ctx mId nm
      | none =>
        if pipeHasFsSink stages && cfg.wantRw && !ctx.sessionRw then actSayM ctx mDenyRw
        else pipeLoadNext ctx cfg stages stages
    | (_, sr) :: _ =>
      actCatRpc ctx (CatalogReq.resolve sr.name)
        (CatCont.pipeResolve cfg pending resolvedRev)
  | Step2.go _ s => forceStep (pipeResolveNextGo s ctx cfg pending resolvedRev)

private def pipeResolveNext (ctx : ShellCtx) (cfg : PipeCfg)
    (pending : List (PipeRole × PipeStageReq)) (resolvedRev : List PipeStage) :
    ShellStep ShellState :=
  pipeResolveNextGo Step2.stop ctx cfg pending resolvedRev

/-! ### `run` & Continuation Handlers -/

private def isRunFlagTok (t : String) : Bool :=
  eqWord8 t pw!"--mock" || eqWord8 t pw!"--ro" || eqWord8 t pw!"--rw"

private def countNonFlagsGo (acc : UInt64) : List String → UInt64
  | [] => acc
  | t :: rest => countNonFlagsGo (if isRunFlagTok t then acc else acc + 1) rest

private def parseRunFlagsGo (allowDir : Bool) (needArgs : UInt64)
    (useMock wantRw expectDir : Bool) (capDir : String)
    (posRev : List String) : List String → Bool × Bool × String × List String
  | [] => (useMock, wantRw, capDir, listRev posRev)
  | t :: rest =>
    if expectDir && allowDir && !startsWithDash t &&
       u64Lt needArgs (listLenU64 posRev + countNonFlagsGo 0 (t :: rest)) then
      parseRunFlagsGo allowDir needArgs useMock wantRw false t posRev rest
    else if eqWord8 t pw!"--mock" then
      parseRunFlagsGo allowDir needArgs true wantRw false capDir posRev rest
    else if eqWord8 t pw!"--ro" || eqWord8 t pw!"--rw" then
      parseRunFlagsGo allowDir needArgs useMock (eqWord8 t pw!"--rw") allowDir capDir posRev rest
    else parseRunFlagsGo allowDir needArgs useMock wantRw false capDir (t :: posRev) rest

/-- Parse `run` flags (`--mock`, `--ro [dir]`, `--rw [dir]`) and positional arguments.
When `allowDir = false` (compute-only apps), `--ro`/`--rw` never consume a following
positional argument as `capDir` (e.g. `run ix-fib --rw 10` keeps `10` in `args`). -/
def parseRunFlagsFor (allowDir : Bool) (needArgs : UInt64) (toks : List String) :
    Bool × Bool × String × List String :=
  parseRunFlagsGo allowDir needArgs false false false (shellMsg mDot) [] toks

/-- Parse 0..3 unsigned `< 2^63` decimal arguments for `capCompute` apps (fails closed on
non-numeric input, values `≥ 2^63`, or `> 3` arguments; zero `NatLib`). -/
def parseComputeArgs : List String → Option (UInt64 × UInt64 × UInt64)
  | [] => some (0, 0, 0)
  | [x] =>
    match parseU64Bytes (bytesOfStr x) with
    | some a0 => some (a0, 0, 0)
    | none => none
  | [x, y] =>
    match parseU64Bytes (bytesOfStr x), parseU64Bytes (bytesOfStr y) with
    | some a0, some a1 => some (a0, a1, 0)
    | _, _ => none
  | [x, y, z] =>
    match parseU64Bytes (bytesOfStr x), parseU64Bytes (bytesOfStr y), parseU64Bytes (bytesOfStr z) with
    | some a0, some a1, some a2 => some (a0, a1, a2)
    | _, _, _ => none
  | _ => none

private def launchRunAfterLoadGo (f : Step2) (ctx : ShellCtx) (target : Hash256) (name : String)
    (capKind : UInt64) (restToks : List String) : ShellStep ShellState :=
  match f with
  | Step2.stop =>
    let allowDir : Bool := !u64Eq capKind capCompute
    let needArgs : UInt64 :=
      if u64Eq capKind capFsActorPair then 2
      else if u64Eq capKind capFsActorDyn then 1
      else 0
    let (useMock, wantRw, capDir, args) := parseRunFlagsFor allowDir needArgs restToks
    if u64Eq capKind capCompute then
      match parseComputeArgs args with
      | some (a0, a1, a2) =>
        ExtendedActorStep.spawnRaw target a0 a1 a2
          (ShellState.run ctx (RunPhase.rawSpawn name))
      | none => actSay1 ctx mBadComputeArg name
    else if u64Eq capKind capFsActorDyn then
      match args with
      | a :: _ =>
        let cfgOpt := some (StreamConfig.pattern a)
        if useMock then
          actOpenChan hFsReq 4 (ShellState.run ctx (RunPhase.mockReq target name cfgOpt))
        else if wantRw && !ctx.sessionRw then actSayM ctx mDenyRw
        else
          let fullDir := joinScopePath ctx.scope capDir
          actFsRpc ctx (DirCap.mintSubdirReq fullDir wantRw)
            (FsCont.runMint target name fullDir wantRw cfgOpt)
      | [] => actSay1 ctx mDynNeedArg name
    else if u64Eq capKind capFsActorPair then
      match args with
      | a :: b :: _ =>
        let cfgOpt := some (StreamConfig.pair a b)
        if useMock then
          actOpenChan hFsReq 4 (ShellState.run ctx (RunPhase.mockReq target name cfgOpt))
        else if wantRw && !ctx.sessionRw then actSayM ctx mDenyRw
        else
          let fullDir := joinScopePath ctx.scope capDir
          actFsRpc ctx (DirCap.mintSubdirReq fullDir wantRw)
            (FsCont.runMint target name fullDir wantRw cfgOpt)
      | _ => actSay1 ctx mPairNeedArgs name
    else if useMock then
      actOpenChan hFsReq 4 (ShellState.run ctx (RunPhase.mockReq target name none))
    else if wantRw && !ctx.sessionRw then actSayM ctx mDenyRw
    else
      let fullDir := joinScopePath ctx.scope capDir
      actFsRpc ctx (DirCap.mintSubdirReq fullDir wantRw)
        (FsCont.runMint target name fullDir wantRw none)
  | Step2.go _ s => forceStep (launchRunAfterLoadGo s ctx target name capKind restToks)

private def launchRunAfterLoad (ctx : ShellCtx) (target : Hash256) (name : String)
    (capKind : UInt64) (restToks : List String) : ShellStep ShellState :=
  launchRunAfterLoadGo Step2.stop ctx target name capKind restToks

private def handleLoadedGo (f : Step2) (ctx : ShellCtx) (k : LoadCont) (ok : Bool) (cid : UInt64) :
    ShellStep ShellState :=
  match f with
  | Step2.stop =>
    match k with
    | LoadCont.loadCmd query name =>
      if ok then actSay2 ctx mReadyFmt name (u64ToDecStr cid)
      else actSay1 ctx mLoadFailFmt query
    | LoadCont.analyze path =>
      if ok then actFsRpc ctx (DirCap.readReq path 0 maxChunkBytes) (FsCont.analyzeRead path)
      else actSayM ctx mErrLoadAnalyze
    | LoadCont.runAfterLoad target name capKind restToks =>
      if ok then launchRunAfterLoad ctx target name capKind restToks
      else actSay1 ctx mNotLoadedFmt name
    | LoadCont.pipeLoad cfg stages loadTodo =>
      if ok then pipeLoadNext ctx cfg stages loadTodo
      else actSayM ctx mErrLoadStage
  | Step2.go _ s => forceStep (handleLoadedGo s ctx k ok cid)

private def handleLoaded (ctx : ShellCtx) (k : LoadCont) (ok : Bool) (cid : UInt64) :
    ShellStep ShellState :=
  handleLoadedGo Step2.stop ctx k ok cid

private def handleCatRespGo (f : Step2) (ctx : ShellCtx) (k : CatCont) (resp : CatalogResp) :
    ShellStep ShellState :=
  match f with
  | Step2.stop =>
    match k with
    | CatCont.shutdown => actFsRpc ctx DirCap.quitReq FsCont.shutdown
    | CatCont.listApps =>
      match resp with
      | CatalogResp.entries st _ items =>
        if u64Eq st catStatusMore then
          actSayThen ctx (formatCatalogEntries items) WriteNext.recvMoreApps
        else
          actSay ctx (formatCatalogEntries items)
      | _ => actSayM ctx mErrCatUnexp
    | CatCont.inspectApp query =>
      match resp with
      | CatalogResp.entries st _ [e] =>
        if u64Eq st 0 then
          let stLine :=
            if !u64Eq e.codeId codeNotLoaded then fmtMsg mStLoadedCodeFmt [u64ToDecStr e.codeId]
            else if !strIsEmpty e.storeFile then fmtMsg mStInStoreFmt [e.storeFile]
            else shellMsg mStNotLoaded
          actSayF ctx mInspectFmt [e.name, hashFullStr e.target, capKindDesc e.capKind, stLine]
        else actSay1 ctx mNotFoundFmt query
      | _ => actSay1 ctx mNotFoundFmt query
    | CatCont.loadApp query =>
      match resp with
      | CatalogResp.entries st _ [e] =>
        if u64Eq st 0 then
          actEnsureLoad ctx e.target e.name e.storeFile (LoadCont.loadCmd query e.name)
        else actSay1 ctx mUnkAppFmt query
      | _ => actSay1 ctx mUnkAppFmt query
    | CatCont.aliasApp newName =>
      match resp with
      | CatalogResp.entries st note items =>
        match items with
        | [e] =>
          if u64Eq st 0 then actSay2 ctx mAliasedFmt newName (hashShortStr e.target)
          else actSay1 ctx mAliasFailFmt note
        | _ => actSay1 ctx mAliasFailFmt note
      | _ => actSayM ctx mAliasFail
    | CatCont.runResolve appName restToks =>
      match resp with
      | CatalogResp.entries st note items =>
        match items with
        | [e] =>
          if u64Eq st 0 then
            if u64Eq e.capKind capFsPure then
              actSay2 ctx mPureFnFmt e.name emDash
            else if isStreamCapKind e.capKind then
              actSay2 ctx mStreamStageFmt e.name emDash
            else
              actEnsureLoad ctx e.target e.name e.storeFile
                (LoadCont.runAfterLoad e.target e.name e.capKind restToks)
          else actSay2 ctx mUnkAppNoteFmt appName note
        | _ => actSay2 ctx mUnkAppNoteFmt appName note
      | _ => actSayM ctx mErrCatIpc
    | CatCont.pipeResolve cfg pending resolvedRev =>
      match pending with
      | [] => pipeResolveNext ctx cfg pending resolvedRev
      | (role, sr) :: rest =>
        match resp with
        | CatalogResp.entries st note [e] =>
          if u64Eq st 0 then
            pipeResolveNext ctx cfg rest ({ role, arg := sr.arg, arg2 := sr.arg2, entry := e } :: resolvedRev)
          else actSay2 ctx mUnkStageFmt sr.name note
        | CatalogResp.entries _ note _ => actSay2 ctx mUnkStageFmt sr.name note
        | _ => actSayM ctx mErrCatIpc
  | Step2.go _ s => forceStep (handleCatRespGo s ctx k resp)

private def handleCatResp (ctx : ShellCtx) (k : CatCont) (resp : CatalogResp) :
    ShellStep ShellState :=
  handleCatRespGo Step2.stop ctx k resp

private def handleFsRespGo (f : Step2) (ctx : ShellCtx) (k : FsCont) (resp : FsResp)
    (slabPtr : UInt64) : ShellStep ShellState :=
  match f with
  | Step2.stop =>
    match k with
    | FsCont.shutdown => actSayThen ctx (shellMsg mExitedClean) WriteNext.exitZero
    | FsCont.ls =>
      match resp with
      | FsResp.okBytes _ _ data => actSay ctx (formatReaddir data)
      | FsResp.err e => actSayErr ctx mOpLs e
      | _ => actSayErr ctx mOpLs errInval
    | FsCont.enter nextPath =>
      match resp with
      | FsResp.err e => actSayErr ctx mOpEnter e
      | FsResp.okStat kind _ _ =>
        if !u64Eq kind kindDir then actSayErr ctx mOpEnter errNotDir
        else
          let newScope := if eqWord8 nextPath pw!"." then shellMsg mEmpty else nextPath
          actSay1 { ctx with scope := newScope } mScopeFmt (scopeDisplay newScope)
      | _ => actSayErr ctx mOpEnter errInval
    | FsCont.info path =>
      match resp with
      | FsResp.err e => actSayErr ctx mOpInfo e
      | FsResp.okStat kind sz _ =>
        let kindStr := shellMsg (if u64Eq kind kindDir then mDir else mFile)
        actSay3 ctx mInfoFmt path kindStr (u64ToDecStr sz)
      | _ => actSayErr ctx mOpInfo errInval
    | FsCont.mkdir path =>
      match resp with
      | FsResp.err e => actSayErr ctx mOpMkdir e
      | _ => actSay1 ctx mCreatedFmt path
    | FsCont.rm path =>
      match resp with
      | FsResp.err e => actSayErr ctx mOpRemove e
      | _ => actSay1 ctx mRemovedFmt path
    | FsCont.mv p1 p2 =>
      match resp with
      | FsResp.err e => actSayErr ctx mOpMv e
      | _ => actSay2 ctx mMovedFmt p1 p2
    | FsCont.write path =>
      match resp with
      | FsResp.err e => actSayErr ctx mOpWrite e
      | FsResp.okWrite written => actSay2 ctx mWroteFmt (u64ToDecStr written) path
      | _ => actSayErr ctx mOpWrite errInval
    | FsCont.readChunk path off chunks firstSlab totalSz lastByte =>
      match resp with
      | FsResp.err e => actSayErr ctx mOpRead e
      | FsResp.okBytes fsz _ data =>
        let firstSlab' := if u64Eq chunks 0 then slabPtr else firstSlab
        let totalSz' := if u64Eq chunks 0 then fsz else totalSz
        let bytes := data.data.toList
        let got := listLenU64 bytes
        let chunks' := chunks + 1
        let off' := off + got
        let lastByte' := lastByteOf bytes lastByte
        let body := strOfBytes bytes
        if !u64Eq got 0 && u64Lt off' totalSz' && u64Lt chunks' 64 then
          actSayThen ctx body
            (WriteNext.readNextChunk path off' chunks' firstSlab' totalSz' lastByte')
        else
          let nl := shellMsg (if u64Eq off' 0 || !u8Eq lastByte' 10 then mNl else mEmpty)
          let chPart := if u64Lt 1 chunks' then fmtMsg mChunksFmt [u64ToDecStr chunks'] else shellMsg mEmpty
          actSayF ctx mReadFooterFmt [body, nl, u64ToHex16Str firstSlab', u64ToDecStr off', chPart]
      | _ => actSayErr ctx mOpRead errInval
    | FsCont.analyzeRead path =>
      match resp with
      | FsResp.err e => actSayErr ctx mOpAnalyzeRead e
      | FsResp.okBytes _ _ _ =>
        ExtendedActorStep.callPureFrozen
          (hashById hIxAnalyze) (hashById hFsResp) (hashById hNatWord) resp
          (ShellState.util ctx (UtilPhase.analyzePure path slabPtr))
      | _ => actSayErr ctx mOpAnalyzeRead errInval
    | FsCont.runMint target name fullDir wantRw cfgOpt =>
      match resp with
      | FsResp.err e => actSay2 ctx mMintForFmt fullDir (errnoName e)
      | FsResp.okSubdir cReq cResp =>
        let dirDisp := if eqWord8 fullDir pw!"." then shellMsg mEmpty else fullDir
        let grantDesc := fmtMsg mDirCapFmt [dirDisp, shellMsg (if wantRw then mRw else mRo)]
        actOpenChan hNatWord 1
          (ShellState.run ctx (RunPhase.openDone target name grantDesc cReq cResp cfgOpt))
      | _ => actSayM ctx mErrMintIpc
    | FsCont.pipeMint cfg stages caps mintRole =>
      match resp with
      | FsResp.err e =>
        let label := shellMsg (if u64Eq mintRole 0 then mLblSource else mLblSink)
        actSay2 ctx mMintPipeFmt label (errnoName e)
      | FsResp.okSubdir cReq cResp =>
        if u64Eq mintRole 0 then
          pipeMintSinkA ctx cfg stages { caps with srcReq := cReq, srcResp := cResp }
        else if u64Eq mintRole 1 then
          pipeMintSinkB ctx cfg stages { caps with sinkAReq := cReq, sinkAResp := cResp }
        else
          pipeStartOpenChannels ctx cfg stages { caps with sinkBReq := cReq, sinkBResp := cResp }
      | _ => actSayM ctx mErrMintIpc
  | Step2.go _ s => forceStep (handleFsRespGo s ctx k resp slabPtr)

private def handleFsResp (ctx : ShellCtx) (k : FsCont) (resp : FsResp) (slabPtr : UInt64) :
    ShellStep ShellState :=
  handleFsRespGo Step2.stop ctx k resp slabPtr

/-! ### Packed-Table Command Dispatcher (`cmdWordsPack`, split cleanly for tiny live sets) -/

private def cmdWordsPack : PackStr :=
  pk!"quit exit help where lock caps wait ls enter up root info mkdir rm rmdir mv write read analyze apps find inspect load alias kill run pipe"

private def findCmdIdxGo (idx : UInt64) (target curRev : List UInt8) : List UInt8 → UInt64
  | [] => if bytesEq (listRev curRev) target then idx else 99
  | b :: rest =>
    if u8Eq b 32 then
      if bytesEq (listRev curRev) target then idx
      else findCmdIdxGo (idx + 1) target [] rest
    else findCmdIdxGo idx target (b :: curRev) rest

private def lookupCmdGo (f : Step2) (target : List UInt8) : UInt64 :=
  match f with
  | Step2.stop => findCmdIdxGo 0 target [] (unpackBytes cmdWordsPack)
  | Step2.go _ s => lookupCmdGo s target ^^^ 1

private def lookupCmdIdx (cmd : String) : UInt64 :=
  lookupCmdGo Step2.stop (bytesOfStr cmd)

private def dispatchCmdLowGo (f : Step2) (ctx : ShellCtx) (cid : UInt64) (args : List String) :
    ShellStep ShellState :=
  match f with
  | Step2.stop =>
    if u64Eq cid 0 || u64Eq cid 1 then actCatRpc ctx (CatalogReq.quit 0) CatCont.shutdown
    else if u64Eq cid 2 then actSayM ctx mHelp
    else if u64Eq cid 3 then
      actSay2 ctx mWhereFmt (scopeDisplay ctx.scope) (shellMsg (if ctx.sessionRw then mRw else mRo))
    else if u64Eq cid 4 then actSayM { ctx with sessionRw := false } mLocked
    else if u64Eq cid 5 then
      actSayF ctx mCapsFmt
        [ scopeDisplay ctx.scope, shellMsg (if ctx.sessionRw then mRw else mRo),
          u64ToDecStr ctx.fsReqCid, u64ToDecStr ctx.fsRespCid,
          u64ToDecStr ctx.catReqCid, u64ToDecStr ctx.catRespCid,
          u64ToDecStr ctx.account ]
    else if u64Eq cid 6 then
      ExtendedActorStep.yield (ShellState.util ctx (UtilPhase.waitLoop 19))
    else if u64Eq cid 7 then
      let target := match args with | a :: _ => a | [] => shellMsg mDot
      actFsRpc ctx (DirCap.readdirReq (joinScopePath ctx.scope target)) FsCont.ls
    else if u64Eq cid 8 then
      match args with
      | [] => actSayM ctx mUseEnter
      | dir :: _ =>
        let nextPath := joinScopePath ctx.scope dir
        actFsRpc ctx (DirCap.statReq nextPath) (FsCont.enter nextPath)
    else if u64Eq cid 9 then
      let newScope := scopeUp ctx.scope
      actSay1 { ctx with scope := newScope } mScopeFmt (scopeDisplay newScope)
    else if u64Eq cid 10 then
      actSayM { ctx with scope := shellMsg mEmpty } mScopeRoot
    else if u64Eq cid 11 then
      let target := match args with | a :: _ => a | [] => shellMsg mDot
      let path := joinScopePath ctx.scope target
      actFsRpc ctx (DirCap.statReq path) (FsCont.info path)
    else
      if !ctx.sessionRw then actSayM ctx mDenyMkdir
      else match args with
      | [] => actSayM ctx mUseMkdir
      | dir :: _ =>
        let path := joinScopePath ctx.scope dir
        actFsRpc ctx (DirCap.mkdirReq path) (FsCont.mkdir path)
  | Step2.go _ s => forceStep (dispatchCmdLowGo s ctx cid args)

private def dispatchCmdHighGo (f : Step2) (ctx : ShellCtx) (cid : UInt64) (args : List String) :
    ShellStep ShellState :=
  match f with
  | Step2.stop =>
    if u64Eq cid 13 || u64Eq cid 14 then
      if !ctx.sessionRw then actSayM ctx mDenyRm
      else match args with
      | [] => actSayM ctx mUseRm
      | target :: _ =>
        let path := joinScopePath ctx.scope target
        let req := if u64Eq cid 14 then DirCap.rmdirReq path else DirCap.unlinkFileReq path
        actFsRpc ctx req (FsCont.rm path)
    else if u64Eq cid 15 then
      if !ctx.sessionRw then actSayM ctx mDenyMv
      else match args with
      | a :: b :: _ =>
        let p1 := joinScopePath ctx.scope a
        let p2 := joinScopePath ctx.scope b
        actFsRpc ctx (DirCap.renameReq p1 p2) (FsCont.mv p1 p2)
      | _ => actSayM ctx mUseMv
    else if u64Eq cid 17 then
      match args with
      | [] => actSayM ctx mUseRead
      | fname :: _ =>
        let path := joinScopePath ctx.scope fname
        actFsRpc ctx (DirCap.readReq path 0 maxChunkBytes)
          (FsCont.readChunk path 0 0 0 0 10)
    else if u64Eq cid 18 then
      match args with
      | [] => actSayM ctx mUseAnalyze
      | fname :: _ =>
        let path := joinScopePath ctx.scope fname
        actEnsureLoad ctx (hashById hIxAnalyze)
          (shellMsg mIxAnalyzeName) (shellMsg mIxAnalyzeFile) (LoadCont.analyze path)
    else if u64Eq cid 19 then actCatRpc ctx (CatalogReq.list 0) CatCont.listApps
    else if u64Eq cid 20 then
      let kw := match args with | k :: _ => k | [] => shellMsg mEmpty
      actCatRpc ctx (CatalogReq.search kw) CatCont.listApps
    else if u64Eq cid 21 then
      match args with
      | [] => actSayM ctx mUseInspect
      | q :: _ => actCatRpc ctx (CatalogReq.resolve q) (CatCont.inspectApp q)
    else if u64Eq cid 22 then
      match args with
      | [] => actSayM ctx mUseLoad
      | q :: _ => actCatRpc ctx (CatalogReq.resolve q) (CatCont.loadApp q)
    else if u64Eq cid 23 then
      match args with
      | newName :: existing :: _ =>
        actCatRpc ctx (CatalogReq.addAlias newName existing) (CatCont.aliasApp newName)
      | _ => actSayM ctx mUseAlias
    else if u64Eq cid 24 then
      match args with
      | [sidStr] =>
        match parseU64Bytes (bytesOfStr sidStr) with
        | some sid =>
          ExtendedActorStep.killSip sid (ShellState.util ctx (UtilPhase.killWait sid))
        | none => actSayM ctx mUseKill
      | _ => actSayM ctx mUseKill
    else if u64Eq cid 25 then
      match args with
      | [] => actSayM ctx mUseRun
      | app :: restToks =>
        match parseHashHex app with
        | some target =>
          let lbl := shellMsg mHashLabel
          actEnsureLoad ctx target lbl (shellMsg mEmpty)
            (LoadCont.runAfterLoad target lbl capCompute restToks)
        | none =>
          actCatRpc ctx (CatalogReq.resolve app) (CatCont.runResolve app restToks)
    else
      match parsePipeCmd ctx args with
      | Sum.inr errM => actSayM ctx errM
      | Sum.inl (cfg, reqs) => pipeResolveNext ctx cfg reqs []
  | Step2.go _ s => forceStep (dispatchCmdHighGo s ctx cid args)

private def dispatchCmdGo (f : Step2) (ctx : ShellCtx) (rawLine : List UInt8) :
    ShellStep ShellState :=
  match f with
  | Step2.stop =>
    match splitTokens rawLine with
    | [] => actPrompt ctx
    | cmd :: args =>
      let cid := lookupCmdIdx cmd
      if u64Eq cid 99 then actSay3 ctx mUnknownCmdFmt cmd emDash cmd
      else if u64Eq cid 16 then
        if !ctx.sessionRw then actSayM ctx mDenyWrite
        else match splitWriteCmd rawLine with
        | none => actSayM ctx mUseWrite
        | some (fname, text) =>
          let path := joinScopePath ctx.scope fname
          actFsRpc ctx (DirCap.writeAtomicReq path text.toByteArray) (FsCont.write path)
      else if u64Lt cid 13 then dispatchCmdLowGo Step2.stop ctx cid args
      else dispatchCmdHighGo Step2.stop ctx cid args
  | Step2.go _ s => forceStep (dispatchCmdGo s ctx rawLine)

private def dispatchCmd (ctx : ShellCtx) (rawLine : List UInt8) : ShellStep ShellState :=
  dispatchCmdGo Step2.stop ctx rawLine

/-! ### Factored Out-of-Line Phase Steppers (`stepBoot`, `stepLoad`, `stepRun`, `stepPipe`, `stepUtil`) -/

private def stepBootGo (f : Step2) (bp : BootPhase) (ev : ShellEvent) : ShellStep ShellState :=
  match f with
  | Step2.stop =>
    match bp with
    | BootPhase.waitInfo =>
      match ev with
      | ExtendedActorEvent.okWord w =>
        let fsReq  := (w >>> 32) &&& 0xFFFF
        let fsResp := (w >>> 16) &&& 0xFFFF
        let acc    := w &&& 0xFFFF
        actOpenChan hCatReq 8 (ShellState.boot (BootPhase.waitCatReq fsReq fsResp acc))
      | _ => ExtendedActorStep.exit 1
    | BootPhase.waitCatReq fsReq fsResp acc =>
      match ev with
      | ExtendedActorEvent.okWord catReq =>
        actOpenChan hCatResp 8
          (ShellState.boot (BootPhase.waitCatResp fsReq fsResp acc catReq))
      | _ => ExtendedActorStep.exit 2
    | BootPhase.waitCatResp fsReq fsResp acc catReq =>
      match ev with
      | ExtendedActorEvent.okWord catResp =>
        let ctx : ShellCtx :=
          { fsReqCid := fsReq, fsRespCid := fsResp,
            catReqCid := catReq, catRespCid := catResp,
            account := acc, sessionRw := true, scope := shellMsg mEmpty }
        ExtendedActorStep.spawnTypedCaps (hashById hIxCatalog) capBitLookup
          [argRecv catReq hCatReq, argSend catResp hCatResp]
          (ShellState.boot (BootPhase.waitSpawn ctx))
      | _ => ExtendedActorStep.exit 2
    | BootPhase.waitSpawn ctx =>
      match ev with
      | ExtendedActorEvent.okWord _ => actSay1 ctx mBannerFmt emDash
      | _ => ExtendedActorStep.exit 3
  | Step2.go _ s => forceStep (stepBootGo s bp ev)

private def stepLoadGo (f : Step2) (ctx : ShellCtx) (lp : LoadPhase) (ev : ShellEvent) :
    ShellStep ShellState :=
  match f with
  | Step2.stop =>
    match lp with
    | LoadPhase.lookup target name storeFile k =>
      let loadedCid : Option UInt64 :=
        match ev with
        | ExtendedActorEvent.okWord cid => if !u64Eq cid codeNotLoaded then some cid else none
        | _ => none
      match loadedCid with
      | some cid => handleLoaded ctx k true cid
      | none =>
        if strIsEmpty storeFile then handleLoaded ctx k false codeNotLoaded
        else
          ExtendedActorStep.consoleWrite (fmtMsg mFetchFmt [storeFile, name])
            (ShellState.load ctx (LoadPhase.fetchWrite target storeFile k))
    | LoadPhase.fetchWrite target storeFile k =>
      ExtendedActorStep.sendCatChan ctx.catReqCid (hashById hCatReq)
        (CatalogReq.fetchStream storeFile)
        (ShellState.load ctx (LoadPhase.fetchSend target storeFile k))
    | LoadPhase.fetchSend target storeFile k =>
      match ev with
      | ExtendedActorEvent.okWord _ =>
        actRecvChan ctx.catRespCid hCatResp 7
          (ShellState.load ctx (LoadPhase.fetchRecv target storeFile 0 0 true k))
      | _ => handleLoaded ctx k false codeNotLoaded
    | LoadPhase.fetchRecv target storeFile totalBytes nChunks fetchOk k =>
      match ev with
      | ExtendedActorEvent.okCatResp (CatalogResp.storeChunk _ isLast stCode data) _ =>
        let ok' := fetchOk && u64Eq stCode 0
        let got := byteArrayLenU64 data
        let (totalBytes', nChunks') :=
          if ok' && !u64Eq got 0 then (totalBytes + got, nChunks + 1)
          else (totalBytes, nChunks)
        if !u64Eq isLast 0 then
          if ok' && !u64Eq nChunks' 0 then
            ExtendedActorStep.stageCodeChunk data 1
              (ShellState.load ctx (LoadPhase.admit target storeFile totalBytes' nChunks' k))
          else
            ExtendedActorStep.stageCodeChunk ByteArray.empty 2
              (ShellState.load ctx (LoadPhase.fetchAbort k))
        else if ok' then
          ExtendedActorStep.stageCodeChunk data 0
            (ShellState.load ctx (LoadPhase.fetchStaged target storeFile totalBytes' nChunks' k))
        else
          actRecvChan ctx.catRespCid hCatResp 7
            (ShellState.load ctx (LoadPhase.fetchRecv target storeFile totalBytes' nChunks' false k))
      | _ =>
        ExtendedActorStep.stageCodeChunk ByteArray.empty 2
          (ShellState.load ctx (LoadPhase.fetchAbort k))
    | LoadPhase.fetchStaged target storeFile totalBytes nChunks k =>
      match ev with
      | ExtendedActorEvent.okWord _ =>
        actRecvChan ctx.catRespCid hCatResp 7
          (ShellState.load ctx (LoadPhase.fetchRecv target storeFile totalBytes nChunks true k))
      | _ =>
        ExtendedActorStep.stageCodeChunk ByteArray.empty 2
          (ShellState.load ctx (LoadPhase.fetchAbort k))
    | LoadPhase.fetchAbort k =>
      handleLoaded ctx k false codeNotLoaded
    | LoadPhase.admit target storeFile totalBytes nChunks k =>
      match ev with
      | ExtendedActorEvent.okWord loadedCid =>
        let msg :=
          if u64Eq nChunks 1 then
            fmtMsg mAdmit1Fmt [storeFile, u64ToDecStr totalBytes, u64ToDecStr loadedCid]
          else
            fmtMsg mAdmitNFmt [storeFile, u64ToDecStr totalBytes, u64ToDecStr nChunks, u64ToDecStr loadedCid]
        actSayThen ctx msg (WriteNext.loadLookupAfterAdmit target k)
      | _ => handleLoaded ctx k false codeNotLoaded
    | LoadPhase.finalLookup k =>
      match ev with
      | ExtendedActorEvent.okWord cid =>
        if !u64Eq cid codeNotLoaded then handleLoaded ctx k true cid
        else handleLoaded ctx k false codeNotLoaded
      | _ => handleLoaded ctx k false codeNotLoaded
  | Step2.go _ s => forceStep (stepLoadGo s ctx lp ev)

private def stepRunGo (f : Step2) (ctx : ShellCtx) (rp : RunPhase) (ev : ShellEvent) :
    ShellStep ShellState :=
  match f with
  | Step2.stop =>
    match rp with
    | RunPhase.rawSpawn name =>
      match ev with
      | ExtendedActorEvent.okWord child =>
        actSayThen ctx (fmtMsg mRunComputeFmt [name, u64ToDecStr child])
          WriteNext.yieldThenPrompt
      | _ => actSay1 ctx mSpawnFailFmt name
    | RunPhase.mockReq target name cfgOpt =>
      match ev with
      | ExtendedActorEvent.okWord mreq =>
        actOpenChan hFsResp 4 (ShellState.run ctx (RunPhase.mockResp target name mreq cfgOpt))
      | _ => actSayM ctx mErrMockChan
    | RunPhase.mockResp target name mreq cfgOpt =>
      match ev with
      | ExtendedActorEvent.okWord mresp =>
        ExtendedActorStep.spawnTyped (hashById hMockFs)
          [argRecv mreq hFsReq, argSend mresp hFsResp]
          (ShellState.run ctx (RunPhase.mockSpawn target name mreq mresp cfgOpt))
      | _ => actSayM ctx mErrMockChan
    | RunPhase.mockSpawn target name mreq mresp cfgOpt =>
      match ev with
      | ExtendedActorEvent.okWord _ =>
        actOpenChan hNatWord 1
          (ShellState.run ctx (RunPhase.openDone target name (shellMsg mMockDesc) mreq mresp cfgOpt))
      | _ => actSayM ctx mErrMockSpawn
    | RunPhase.openDone target name grantDesc cReq cResp cfgOpt =>
      match ev with
      | ExtendedActorEvent.okWord doneCid =>
        let spawnArgs :=
          match cfgOpt with
          | some cfg =>
            [argSend cReq hFsReq, argRecv cResp hFsResp,
             DynSpawnArg.frozen cfg (hashById hStreamCfg), argSend doneCid hNatWord]
          | none =>
            [argSend cReq hFsReq, argRecv cResp hFsResp, argSend doneCid hNatWord]
        ExtendedActorStep.spawnTyped target spawnArgs
          (ShellState.run ctx (RunPhase.actorSpawn name grantDesc doneCid))
      | _ => actSayM ctx mErrDoneChan
    | RunPhase.actorSpawn name grantDesc doneCid =>
      match ev with
      | ExtendedActorEvent.okWord child =>
        actSayThen ctx (fmtMsg mRunGrantFmt [name, grantDesc, u64ToDecStr child])
          (WriteNext.waitRunDone name doneCid)
      | _ => actSay1 ctx mSpawnRejFmt name
    | RunPhase.actorDone name =>
      match ev with
      | ExtendedActorEvent.okWord code =>
        let errPart := if u64Eq code 0 then shellMsg mEmpty else fmtMsg mSpParenFmt [errnoName code]
        actSay3 ctx mRunDoneFmt name (u64ToDecStr code) errPart
      | _ => actPrompt ctx
  | Step2.go _ s => forceStep (stepRunGo s ctx rp ev)

private def stepPipeGo (f : Step2) (ctx : ShellCtx) (pp : PipePhase) (ev : ShellEvent) :
    ShellStep ShellState :=
  match f with
  | Step2.stop =>
    match pp with
    | PipePhase.openStream cfg stages caps remS sChRev =>
      match ev with
      | ExtendedActorEvent.okWord cid =>
        let rem' := remS - 1
        let sChRev' := cid :: sChRev
        if u64Eq rem' 0 then
          actOpenChan hNatWord 1
            (ShellState.pipe ctx
              (PipePhase.openDone cfg stages caps (listRev sChRev') (listLenU64 stages) []))
        else
          actOpenChan hStreamMsg 2
            (ShellState.pipe ctx (PipePhase.openStream cfg stages caps rem' sChRev'))
      | _ => actSayM ctx mErrStreamChan
    | PipePhase.openDone cfg stages caps sChs remD dChRev =>
      match ev with
      | ExtendedActorEvent.okWord cid =>
        let rem' := remD - 1
        let dChRev' := cid :: dChRev
        if u64Eq rem' 0 then
          let (spawnTodo, waitDones) :=
            buildSpawnTodoRev caps sChs (listRev dChRev') 0 [] [] stages
          pipeStartSpawnNext ctx cfg stages spawnTodo waitDones []
        else
          actOpenChan hNatWord 1
            (ShellState.pipe ctx (PipePhase.openDone cfg stages caps sChs rem' dChRev'))
      | _ => actSayM ctx mErrDoneChan
    | PipePhase.spawn cfg stages spawnTodo waitDones spawnedSips =>
      match ev with
      | ExtendedActorEvent.okWord sid =>
        pipeStartSpawnNext ctx cfg stages spawnTodo waitDones (sid :: spawnedSips)
      | _ =>
        match spawnedSips with
        | [] => actSayM ctx mErrPipeSpawn
        | s :: rest =>
          ExtendedActorStep.killSip s (ShellState.pipe ctx (PipePhase.killCleanup rest))
    | PipePhase.killCleanup sips =>
      match sips with
      | [] => actSayM ctx mErrPipeSpawn
      | s :: rest =>
        ExtendedActorStep.killSip s (ShellState.pipe ctx (PipePhase.killCleanup rest))
    | PipePhase.waitDone waitDones doneCodes curName =>
      let code : UInt64 := match ev with | ExtendedActorEvent.okWord w => w | _ => 32
      pipeStartWaitNext ctx waitDones ((curName, code) :: doneCodes)
  | Step2.go _ s => forceStep (stepPipeGo s ctx pp ev)

private def stepUtilGo (f : Step2) (ctx : ShellCtx) (up : UtilPhase) (ev : ShellEvent) :
    ShellStep ShellState :=
  match f with
  | Step2.stop =>
    match up with
    | UtilPhase.analyzePure path slabPtr =>
      match ev with
      | ExtendedActorEvent.okWord packed =>
        actSayF ctx mAnalyzeFmt
          [ path, u64ToHex16Str slabPtr,
            u64ToDecStr (TextStats.unpackBytes packed),
            u64ToDecStr (TextStats.unpackWords packed),
            u64ToDecStr (TextStats.unpackLines packed),
            u64ToDecStr (TextStats.unpackSum packed) ]
      | _ => actSayM ctx mErrAnalyzeCall
    | UtilPhase.killWait sid =>
      match ev with
      | ExtendedActorEvent.okWord _ => actSay1 ctx mKilledFmt (u64ToDecStr sid)
      | _ => actSay1 ctx mKillFailFmt (u64ToDecStr sid)
    | UtilPhase.waitLoop rem =>
      if u64Eq rem 0 then actPrompt ctx
      else ExtendedActorStep.yield (ShellState.util ctx (UtilPhase.waitLoop (rem - 1)))
  | Step2.go _ s => forceStep (stepUtilGo s ctx up ev)

private def stepWriteNextGo (f : Step2) (ctx : ShellCtx) (next : WriteNext) :
    ShellStep ShellState :=
  match f with
  | Step2.stop =>
    match next with
    | WriteNext.toPrompt => actPrompt ctx
    | WriteNext.yieldThenPrompt => ExtendedActorStep.yield (ShellState.prompt ctx)
    | WriteNext.recvMoreApps =>
      actRecvChan ctx.catRespCid hCatResp 7 (ShellState.catRpc ctx true CatCont.listApps)
    | WriteNext.readNextChunk path off chunks firstSlab totalSz lastByte =>
      actFsRpc ctx (DirCap.readReq path off maxChunkBytes)
        (FsCont.readChunk path off chunks firstSlab totalSz lastByte)
    | WriteNext.loadLookupAfterAdmit target k =>
      ExtendedActorStep.lookupEntry target
        (ShellState.load ctx (LoadPhase.finalLookup k))
    | WriteNext.waitRunDone name doneCid =>
      actRecvChan doneCid hNatWord 1 (ShellState.run ctx (RunPhase.actorDone name))
    | WriteNext.waitPipeDones waitDones => pipeStartWaitNext ctx waitDones []
    | WriteNext.startShutdown => actCatRpc ctx (CatalogReq.quit 0) CatCont.shutdown
    | WriteNext.exitZero => ExtendedActorStep.exit 0
  | Step2.go _ s => forceStep (stepWriteNextGo s ctx next)

/-- 100% Pure-Ix Capability-Native Interactive Shell SIP actor entrypoint. -/
def runShellActor (st : ShellState) (ev : ShellEvent) : ShellStep ShellState :=
  match st with
  | ShellState.init =>
    ExtendedActorStep.getBootInfo (ShellState.boot BootPhase.waitInfo)
  | ShellState.boot bp => stepBootGo Step2.stop bp ev
  | ShellState.prompt ctx => actPrompt ctx
  | ShellState.promptWrite ctx =>
    ExtendedActorStep.consoleReadLine (ShellState.waitLine ctx)
  | ShellState.waitLine ctx =>
    match ev with
    | ExtendedActorEvent.okBytes bs _ => dispatchCmd ctx bs.data.toList
    | _ => actSayThen ctx (shellMsg mNl) WriteNext.startShutdown
  | ShellState.writeThen ctx next => stepWriteNextGo Step2.stop ctx next
  | ShellState.catRpc ctx sent k =>
    if !sent then
      match ev with
      | ExtendedActorEvent.okWord _ =>
        actRecvChan ctx.catRespCid hCatResp 7 (ShellState.catRpc ctx true k)
      | _ =>
        match k with
        | CatCont.shutdown => actFsRpc ctx DirCap.quitReq FsCont.shutdown
        | _ => actSayM ctx mErrCatIpc
    else
      match ev with
      | ExtendedActorEvent.okCatResp resp _ => handleCatResp ctx k resp
      | _ =>
        match k with
        | CatCont.shutdown => actFsRpc ctx DirCap.quitReq FsCont.shutdown
        | _ => actSayM ctx mErrCatIpc
  | ShellState.fsRpc ctx sent k =>
    if !sent then
      match ev with
      | ExtendedActorEvent.okWord _ =>
        actRecvChan ctx.fsRespCid hFsResp 4 (ShellState.fsRpc ctx true k)
      | _ =>
        match k with
        | FsCont.shutdown =>
          actSayThen ctx (shellMsg mExitedClean) WriteNext.exitZero
        | _ => actSayM ctx mErrFsIpc
    else
      match ev with
      | ExtendedActorEvent.okReply resp slabPtr => handleFsResp ctx k resp slabPtr
      | _ =>
        match k with
        | FsCont.shutdown =>
          actSayThen ctx (shellMsg mExitedClean) WriteNext.exitZero
        | _ => actSayM ctx mErrFsIpc
  | ShellState.load ctx lp => stepLoadGo Step2.stop ctx lp ev
  | ShellState.run ctx rp => stepRunGo Step2.stop ctx rp ev
  | ShellState.pipe ctx pp => stepPipeGo Step2.stop ctx pp ev
  | ShellState.util ctx up => stepUtilGo Step2.stop ctx up ev

end IxOS.Shell
