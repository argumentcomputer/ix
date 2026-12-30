/-
  Tests for `Ix.Crypto.Hcbpt512` (512-bit Hash-Addressed Compressed Binary Patricia Trie):
  - Empty and singleton tries.
  - Deep shared-prefix collision splits (0, 1, 7, 8, 128, and 511 shared bits).
  - Order independence across all 6 permutations of 3 inserts, overwrite, and delete.
  - `F8 40` inclusion, `F8 41` non-inclusion, and `F8 42` prefix-listing proofs:
    generation, verification, exact sorted entries, wire codec round-trips.
  - Tamper rejection matrix on proofs and fail-closed wire codec rejections.

  Zero `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `unsafe`,
  `partial`, `@[extern]`, or `Lean.Json`.
-/

module

public import Ix.Crypto.Hcbpt512

set_option autoImplicit false

@[expose] public section

namespace Tests.Ix.Crypto.Hcbpt512

open _root_.Ix
open _root_.Ix.TagRegistry
open _root_.Ix.Crypto.Blake2b512
open _root_.Ix.Crypto.Hcbpt512

def assertTrue (name : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"FAIL Tests.Ix.Crypto.Hcbpt512: {name}"

def digestOfBytes! (bs : ByteArray) : Digest64 :=
  match Digest64.ofBytes? bs with
  | some d => d
  | none => Digest64.zero

def flipByte (bs : ByteArray) (idx : Nat) (mask : UInt8 := 0x01) : ByteArray :=
  if h : idx < bs.size then
    bs.set idx (bs[idx]'h ^^^ mask) h
  else
    bs

def flipDigestByte (d : Digest64) (idx : Nat) (mask : UInt8) : Digest64 :=
  digestOfBytes! (flipByte d.toBytes idx mask)

def valOf (n : Nat) : Digest64 :=
  Ix.Crypto.Blake2b512.hash (ByteArray.mk #[n.toUInt8, (n >>> 8).toUInt8])

-- Compile-time checks for frozen F8 40 / F8 41 / F8 42 headers.
example : peekHeader inclusionHeader = .ok ⟨.hcbptInclusionProof, none, 2, none⟩ := header_f8_40
example : peekHeader nonInclusionHeader = .ok ⟨.hcbptNonInclusionProof, none, 2, none⟩ := header_f8_41
example : peekHeader prefixListingHeader = .ok ⟨.hcbptPrefixListingProof, none, 2, none⟩ := header_f8_42
example : get empty Digest64.zero = none := get_empty Digest64.zero

def isStrictlySortedKeys : List (Digest64 × Digest64) → Bool
  | [] => true
  | [_] => true
  | (k1, _) :: (k2, v2) :: rest =>
    keyLt k1 k2 && isStrictlySortedKeys ((k2, v2) :: rest)

def runAll : IO Unit := do
  -- Base key and controlled shared-prefix collision keys.
  let kBase : Digest64 := ⟨0xAA00000000000000, 0x1122334455667788, 0, 0, 0, 0, 0, 0⟩
  -- Bit 0 is MSB of serialized byte 0 (kBase.w0.toUInt8 = 0x00, so bit 0 = 0).
  let kDiff0   := flipDigestByte kBase 0 0x80   -- 0 shared bits
  let kDiff1   := flipDigestByte kBase 0 0x40   -- 1 shared bit
  let kDiff7   := flipDigestByte kBase 0 0x01   -- 7 shared bits
  let kDiff8   := flipDigestByte kBase 1 0x80   -- 8 shared bits
  let kDiff128 := flipDigestByte kBase 16 0x80  -- 128 shared bits
  let kDiff511 := flipDigestByte kBase 63 0x01  -- 511 shared bits (very last bit!)
  let kAbsentBranch := flipDigestByte kBase 16 0x40  -- diverges inside branch prefix
  let kAbsentLeaf   := flipDigestByte kDiff128 63 0x01  -- reaches leaf kDiff128 and differs at bit 511

  -- 1. Empty trie tests.
  assertTrue "empty_wf" (wfBool empty)
  assertTrue "empty_root" (root empty == emptyHash)
  assertTrue "empty_get" (get empty kBase == none)
  assertTrue "empty_sorted" (toSortedList empty == [])
  assertTrue "empty_prove_inc_none" (proveInclusion empty kBase == none)
  match proveNonInclusion empty kBase with
  | none => throw <| IO.userError "FAIL empty proveNonInclusion returned none"
  | some p =>
    assertTrue "empty_noninc_verify" (verifyNonInclusion (root empty) p)
    let wire := encodeNonInclusionProof p
    assertTrue "empty_noninc_hdr" (wire.extract 0 2 == ByteArray.mk #[0xF8, 0x41])
    assertTrue "empty_noninc_codec" (decodeNonInclusionProof? wire == some p)
  let pe := provePrefixListing empty [false, true]
  assertTrue "empty_prefix_verify" (verifyPrefixListing (root empty) pe)
  assertTrue "empty_prefix_entries" (pe.entries == [])
  assertTrue "empty_prefix_codec" (decodePrefixListingProof? (encodePrefixListingProof pe) == some pe)

  -- 2. Singleton trie tests.
  let t1 := insert empty kBase (valOf 1)
  assertTrue "single_wf" (wfBool t1)
  assertTrue "single_get" (get t1 kBase == some (valOf 1))
  assertTrue "single_get_miss" (get t1 kDiff511 == none)
  assertTrue "single_root_ne_empty" (root t1 != root empty)
  assertTrue "single_delete_empty" (delete t1 kBase == empty && root (delete t1 kBase) == emptyHash)
  let t1ow := insert t1 kBase (valOf 99)
  assertTrue "single_overwrite" (get t1ow kBase == some (valOf 99) && root t1ow != root t1)

  -- 3. Deep shared-prefix collision splits (0, 1, 7, 8, 128, 511 shared bits).
  let allEntries : List (Digest64 × Digest64) := [
    (kBase, valOf 10),
    (kDiff0, valOf 20),
    (kDiff1, valOf 30),
    (kDiff7, valOf 40),
    (kDiff8, valOf 50),
    (kDiff128, valOf 60),
    (kDiff511, valOf 70)
  ]
  let trie := allEntries.foldl (fun t (k, v) => insert t k v) empty
  assertTrue "deep_wf" (wfBool trie)
  for (k, v) in allEntries do
    assertTrue "deep_get" (get trie k == some v)
  assertTrue "deep_get_absent_branch" (get trie kAbsentBranch == none)
  assertTrue "deep_get_absent_leaf" (get trie kAbsentLeaf == none)
  let sorted := toSortedList trie
  assertTrue "deep_sorted_len" (sorted.length == allEntries.length)
  assertTrue "deep_sorted_strict" (isStrictlySortedKeys sorted)

  -- Verify domain separation of empty/leaf/branch hashes.
  assertTrue "hash_domain_sep"
    (emptyHash != leafHash kBase (valOf 10) &&
     emptyHash != branchHash [] emptyHash emptyHash &&
     leafHash kBase (valOf 10) != branchHash [] kBase (valOf 10))

  -- 4. Order independence: all 6 permutations of 3 inserts yield identical node & root.
  let a := (kBase, valOf 1)
  let b := (kDiff511, valOf 2)
  let c := (kDiff128, valOf 3)
  let perms := [
    [a, b, c], [a, c, b], [b, a, c], [b, c, a], [c, a, b], [c, b, a]
  ]
  let ref := [a, b, c].foldl (fun t (k, v) => insert t k v) empty
  for p in perms do
    let tp := p.foldl (fun t (k, v) => insert t k v) empty
    assertTrue "perm_exact_node" (tp == ref)
    assertTrue "perm_exact_root" (root tp == root ref)

  -- Delete ordering independence & re-compression back to canonical root.
  let d12 := delete (delete ref kBase) kDiff511
  let d21 := delete (delete ref kDiff511) kBase
  let singleC := insert empty kDiff128 (valOf 3)
  assertTrue "delete_order_indep" (d12 == d21 && root d12 == root d21)
  assertTrue "delete_recompress_canonical" (d12 == singleC && root d12 == root singleC)
  let dAll := delete d12 kDiff128
  assertTrue "delete_all_empty" (dAll == empty && root dAll == emptyHash)

  -- Overwrite ordering independence.
  let ow1 := insert (insert (insert empty kBase (valOf 1)) kDiff8 (valOf 2)) kBase (valOf 42)
  let ow2 := insert (insert empty kDiff8 (valOf 2)) kBase (valOf 42)
  assertTrue "overwrite_canonical" (ow1 == ow2 && root ow1 == root ow2)

  -- 5. F8 40 Inclusion proof tests + codec round-trip + tamper rejection.
  for (k, v) in allEntries do
    match proveInclusion trie k with
    | none => throw <| IO.userError "FAIL proveInclusion returned none for present key"
    | some p =>
      assertTrue "inc_kv" (p.key == k && p.value == v)
      assertTrue "inc_verify" (verifyInclusion (root trie) p)
      let wire := encodeInclusionProof p
      assertTrue "inc_hdr" (wire.extract 0 2 == ByteArray.mk #[0xF8, 0x40])
      assertTrue "inc_codec" (decodeInclusionProof? wire == some p)
      -- Tamper checks.
      assertTrue "inc_bad_val" (!verifyInclusion (root trie) { p with value := valOf 255 })
      assertTrue "inc_bad_key" (!verifyInclusion (root trie) { p with key := kAbsentLeaf })
      assertTrue "inc_bad_root" (!verifyInclusion (flipDigestByte (root trie) 0 0x01) p)
      match p.steps with
      | [] => pure ()
      | s :: rest =>
        let badSib := { s with sibling := flipDigestByte s.sibling 0 0x01 }
        let badDir := { s with wentRight := !s.wentRight }
        let badPref := { s with prefixBits := (!(s.prefixBits.headD false)) :: s.prefixBits.tail }
        assertTrue "inc_bad_sib" (!verifyInclusion (root trie) { p with steps := badSib :: rest })
        assertTrue "inc_bad_dir" (!verifyInclusion (root trie) { p with steps := badDir :: rest })
        assertTrue "inc_bad_pref" (!verifyInclusion (root trie) { p with steps := badPref :: rest })

  -- 6. F8 41 Non-inclusion proof tests (both `divergedBranch` and `differentLeaf`) + tamper rejection.
  for absKey in [kAbsentBranch, kAbsentLeaf] do
    match proveNonInclusion trie absKey with
    | none => throw <| IO.userError "FAIL proveNonInclusion returned none for absent key"
    | some p =>
      assertTrue "noninc_verify" (verifyNonInclusion (root trie) p)
      let wire := encodeNonInclusionProof p
      assertTrue "noninc_hdr" (wire.extract 0 2 == ByteArray.mk #[0xF8, 0x41])
      assertTrue "noninc_codec" (decodeNonInclusionProof? wire == some p)
      assertTrue "noninc_bad_root" (!verifyNonInclusion (flipDigestByte (root trie) 0 0x01) p)
      assertTrue "noninc_forge_empty" (!verifyNonInclusion (root trie) ⟨absKey, [], .emptyTrie⟩)
      assertTrue "noninc_forge_self_leaf"
        (!verifyNonInclusion (root trie) ⟨absKey, p.steps, .differentLeaf absKey (valOf 1)⟩)
      match p.witness with
      | .divergedBranch rem lh rh =>
        assertTrue "noninc_empty_rem_reject"
          (!verifyNonInclusion (root trie) { p with witness := .divergedBranch [] lh rh })
        assertTrue "noninc_bad_lh_reject"
          (!verifyNonInclusion (root trie) { p with witness := .divergedBranch rem (flipDigestByte lh 0 1) rh })
      | .differentLeaf ek ev =>
        assertTrue "noninc_bad_ev_reject"
          (!verifyNonInclusion (root trie) { p with witness := .differentLeaf ek (flipDigestByte ev 0 1) })
      | .emptyTrie => throw <| IO.userError "FAIL unexpected emptyTrie witness"

  -- Ensure we actually exercised both witness kinds.
  let some pAbsB := proveNonInclusion trie kAbsentBranch
    | throw <| IO.userError "FAIL pAbsB"
  let some pAbsL := proveNonInclusion trie kAbsentLeaf
    | throw <| IO.userError "FAIL pAbsL"
  assertTrue "noninc_hit_divergedBranch"
    (match pAbsB.witness with | .divergedBranch .. => true | _ => false)
  assertTrue "noninc_hit_differentLeaf"
    (match pAbsL.witness with | .differentLeaf .. => true | _ => false)
  assertTrue "noninc_present_none" (proveNonInclusion trie kBase == none)

  -- 7. F8 42 Prefix-listing proof tests (all match, partial match, single leaf, zero match).
  let queries : List (List Bool) := [
    [],                                  -- all 7 entries
    (keyBits kBase).take 8,              -- shared 8-bit prefix (subset)
    (keyBits kBase).take 128,            -- kBase + kDiff128 + kDiff511? check via filter!
    (keyBits kBase).take 511,            -- kBase + kDiff511 (exactly 2 entries)
    keyBits kBase,                       -- single leaf kBase
    (keyBits kAbsentBranch).take 130,    -- zero entries (divergedBranch)
    (keyBits kAbsentLeaf).take 512       -- zero entries (nonMatchingLeaf)
  ]
  for q in queries do
    let pp := provePrefixListing trie q
    assertTrue "prefix_verify" (verifyPrefixListing (root trie) pp)
    let expected := sorted.filter (fun (k, _) => q.isPrefixOf (keyBits k))
    assertTrue "prefix_entries_exact" (pp.entries == expected)
    let wire := encodePrefixListingProof pp
    assertTrue "prefix_hdr" (wire.extract 0 2 == ByteArray.mk #[0xF8, 0x42])
    assertTrue "prefix_codec" (decodePrefixListingProof? wire == some pp)
    assertTrue "prefix_bad_root" (!verifyPrefixListing (flipDigestByte (root trie) 0 0x01) pp)
    assertTrue "prefix_forge_empty" (!verifyPrefixListing (root trie) ⟨q, [], .emptyTrie⟩)
    match pp.witness with
    | .matchingSubtree (.leaf k v) =>
      assertTrue "prefix_tamper_leaf"
        (!verifyPrefixListing (root trie) { pp with witness := .matchingSubtree (.leaf k (flipDigestByte v 0 1)) })
    | .matchingSubtree (.branch bp l r) =>
      assertTrue "prefix_tamper_branch"
        (!verifyPrefixListing (root trie) { pp with witness := .matchingSubtree (.branch bp r l) })
    | _ => pure ()

  -- 8. Fail-closed wire codec rejections (cross-tag, truncation, trailing bytes, non-canonical bits).
  let some incP := proveInclusion trie kBase
    | throw <| IO.userError "FAIL incP"
  let incWire := encodeInclusionProof incP
  let nonIncWire := encodeNonInclusionProof pAbsL
  let prefWire := encodePrefixListingProof (provePrefixListing trie [])
  assertTrue "codec_cross_40_as_41" (decodeNonInclusionProof? incWire == none)
  assertTrue "codec_cross_40_as_42" (decodePrefixListingProof? incWire == none)
  assertTrue "codec_cross_41_as_40" (decodeInclusionProof? nonIncWire == none)
  assertTrue "codec_cross_42_as_40" (decodeInclusionProof? prefWire == none)
  assertTrue "codec_trailing_40" (decodeInclusionProof? (incWire.push 0x00) == none)
  assertTrue "codec_trailing_41" (decodeNonInclusionProof? (nonIncWire.push 0x00) == none)
  assertTrue "codec_trailing_42" (decodePrefixListingProof? (prefWire.push 0x00) == none)
  assertTrue "codec_trunc_40" (decodeInclusionProof? (incWire.extract 0 (incWire.size - 1)) == none)
  assertTrue "codec_trunc_41" (decodeNonInclusionProof? (nonIncWire.extract 0 (nonIncWire.size - 1)) == none)
  assertTrue "codec_trunc_42" (decodePrefixListingProof? (prefWire.extract 0 (prefWire.size - 1)) == none)
  -- Non-zero trailing padding bit in `encodeBits [true]` (len=1, byte must have lower 7 bits = 0).
  let badPadBits := ByteArray.mk #[0x01, 0x00, 0x00, 0x00, 0x81]
  assertTrue "codec_bad_pad_bits" (decodeBitsAt? badPadBits 0 == none)
  let okBits := encodeBits [true]
  assertTrue "codec_ok_bits" (decodeBitsAt? okBits 0 == some ([true], 5))
  -- Bit length > 512 rejected fail-closed.
  let tooManyBits := pushWord32 ByteArray.empty 513 ++ ByteArray.mk (Array.replicate 65 0)
  assertTrue "codec_bitlen_513_reject" (decodeBitsAt? tooManyBits 0 == none)
  -- Invalid ProofStep direction byte (2) rejected fail-closed.
  let badStep := encodeBits [false] |>.push 2 |>.append Digest64.zero.toBytes
  assertTrue "codec_bad_dir_byte" (decodeStepAt? badStep 0 == none)

  IO.println "OK Tests.Ix.Crypto.Hcbpt512"

end Tests.Ix.Crypto.Hcbpt512
