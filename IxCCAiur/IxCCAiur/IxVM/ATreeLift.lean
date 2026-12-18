import IxCCAiur.IxVM.PureVerify
import IxCCAiur.IxVM.WireLift
import Ix.AssumptionTree

/-! # `AssumptionTree` Parser & Store-Loader Refinement (`IxCCAiur.IxVM.ATreeLift`)

Proves Lean-to-Lean refinement connecting the shipped pure first-order
`AssumptionTree` body parser (`IxCCAiur.IxVM.parseATreeBodyPure`) and store
loader (`IxCCAiur.IxVM.loadAssumptionTreeStore`) in `IxCCAiur.IxVM.PureVerify`
to the baseline decoder (`Ix.AssumptionTree.getBody`, `Ix.AssumptionTree.de`)
in `Ix.AssumptionTree`:

1. **Structural specification helpers (`atreeDepth`, `atreeLeaves`, `atreeRootPure`):**
   - `atreeDepth`: structural internal-node depth (`0` for leaves and padding).
   - `atreeLeaves`: total in-order list of leaf addresses (skipping `padding`).
   - `atreeRootPure`: pure BLAKE3 Merkle root structurally lifted to
     `Ix.AssumptionTree` via `hashLeaf33Pure`, `hashNode65Pure`, and
     `zeroDigestWords`, together with `digestWordsOk_atreeRootPure` and exact
     `IxCC.Ixon.Address.blake3Pure` / `Ix.Merkle` domain-separation equations
     (`addressOfDigestWords_hashLeaf33Pure`, `addressOfDigestWords_hashNode65Pure`,
     `addressOfDigestWords_zeroDigestWords`).
2. **Body & full-frame parser refinement (`parseATreeBodyPure_refines_getBody`,
   `parseATree_refines_assumptionTreeDe`):**
   - Any `ByteListOk` stream accepted by `parseATreeBodyPure fuel s` yields an
     `Ix.AssumptionTree` `t` with `atreeDepth t < fuel`, exact byte-consumption
     bound `byteListLen res.rest + (2 * atreeDepth t + 1) ≤ byteListLen s`
     (in particular `atreeDepth t ≤ byteListLen body` at EOF, and even the
     sharp `atreeDepth t ≤ AssumptionTree.maxDepth` whenever
     `byteListLen body ≤ 2 * AssumptionTree.maxDepth + 2 = 8194`), matching
     in-order leaves, `DigestWordsOk` on every parsed leaf, matching
     `atreeRootPure t`, `ByteListOk res.rest`, and `PrefixReadsN` into
     `Ix.AssumptionTree.getBody depth` for every `depth ≥ atreeDepth t`.
   - `parseATree_refines_assumptionTreeDe` imposes **no upper bound on `fuel`**
     (fixing the `fuel ≤ AssumptionTree.maxDepth + 1` side condition that failed
     at `wireParseFuel = 2^62 - 1`), delivering `Ix.AssumptionTree.de` directly
     under the explicit depth bound `atreeDepth t ≤ AssumptionTree.maxDepth`.
   - `parseATree_refines_assumptionTreeDe_of_len` discharges that depth bound
     purely from `byteListLen body ≤ AssumptionTree.maxDepth` (and
     `parseATree_refines_assumptionTreeDe_of_fuel` discharges it from
     `fuel ≤ AssumptionTree.maxDepth + 1`).
3. **Store-loader refinement (`loadAssumptionTreeStore_refines`,
   `loadAssumptionTreeStore_index_refines`):**
   - Any `loadAssumptionTreeStore s rootAddr` acceptance (with valid input bytes)
     yields the `0xE2`-framed buffer stored under `rootAddr` and the decoded
     `Ix.AssumptionTree` `t` with `atreeRootPure t = rootAddr`,
     `DigestWordsOk rootAddr`, matching leaves, `Ix.AssumptionTree.getBody`
     refinement at every `depth ≥ atreeDepth t`, and `Ix.AssumptionTree.de`
     refinement whenever `atreeDepth t ≤ AssumptionTree.maxDepth`, plus
     length-bounded corollaries (`loadAssumptionTreeStore_refines_of_len`,
     `loadAssumptionTreeStore_index_refines_of_len`) requiring no upper bound on
     `wireParseFuel`.

## Depth-`> 4096` Divergence Between `loadAssumptionTreeStore` and `Ix.AssumptionTree.de`

`Ix.AssumptionTree.de` decodes via `AssumptionTree.get`, which calls
`AssumptionTree.getBody AssumptionTree.maxDepth` with `maxDepth = 4096`
(matching Rust's `assumption_tree::MAX_DEPTH`), so it rejects every tree with
`atreeDepth t > 4096`. By contrast, `PureVerify.loadAssumptionTreeStore` calls
`parseATreeBodyPure wireParseFuel rest` with `wireParseFuel = 2^62 - 1`, so it
accepts well-formed, root-authenticated trees of any depth
`4096 < atreeDepth t < 2^62 - 1` (for example, a depth-`4097` spine of `4097`
`0x02` internal nodes and `4098` `0x01` padding leaves, `8195` body bytes,
framed by `0xE2` and keyed by its `atreeRootPure` digest). Such deep trees
still decode to a unique finite `Ix.AssumptionTree` under
`Ix.AssumptionTree.getBody depth` for every `depth ≥ atreeDepth t` with
authenticated `atreeRootPure t = rootAddr` and matching `atreeLeaves t`, and
are rejected by `Ix.AssumptionTree.de` solely due to the `maxDepth = 4096` cap.

Pure total Lean 4 proofs depending only on standard axioms
`[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false

namespace IxCCAiur.IxVM.ATreeLift

open Ix
open IxCCAiur.IxVM
open IxCCAiur.IxVM.Wire
open IxCCAiur.IxVM.IxonWire
open IxCCAiur.IxVM.ClaimVerify
open IxCCAiur.IxVM.WireLift
open Ixon.Verify.Codec

/-! ## Section 1: Structural `AssumptionTree` Helpers & Hash Equations -/

/-- Structural node depth of an `Ix.AssumptionTree` (`0` for leaves and padding). -/
def atreeDepth : AssumptionTree → Nat
  | .leaf _ => 0
  | .padding => 0
  | .node l r => max (atreeDepth l) (atreeDepth r) + 1

/-- Total in-order leaf list of an `Ix.AssumptionTree` (skipping `padding`). -/
def atreeLeaves : AssumptionTree → List Address
  | .leaf a => [a]
  | .padding => []
  | .node l r => atreeLeaves l ++ atreeLeaves r

/-- Pure BLAKE3 root digest computation structurally lifted to `Ix.AssumptionTree`. -/
def atreeRootPure : AssumptionTree → DigestWords
  | .leaf a => hashLeaf33Pure (digestWordsOfAddress a)
  | .padding => zeroDigestWords
  | .node l r => hashNode65Pure (atreeRootPure l) (atreeRootPure r)

private theorem blake3PureWords_ok (bs : ByteList) :
    DigestWordsOk (blake3PureWords bs) := by
  rw [blake3PureWords_eq_ixcc]
  exact digestWordsOk_ofAddress
    (a := ⟨(IxCC.Ixon.Address.blake3Pure (byteArrayOfByteList bs)).hash⟩)
    (Blake3.Pure.hash (byteArrayOfByteList bs)).property

/-- Every `atreeRootPure` digest consists of canonical 32-bit unsigned words (`< 2^32`). -/
theorem digestWordsOk_atreeRootPure : ∀ t : AssumptionTree, DigestWordsOk (atreeRootPure t)
  | .leaf _ => blake3PureWords_ok _
  | .padding => digestWordsOk_zero
  | .node _ _ => blake3PureWords_ok _

/-- `addressOfDigestWords (blake3PureWords bs)` carries the exact pure BLAKE3 digest bytes
of `byteArrayOfByteList bs`. -/
theorem addressOfDigestWords_blake3PureWords (bs : ByteList) :
    (addressOfDigestWords (blake3PureWords bs)).hash =
      (IxCC.Ixon.Address.blake3Pure (byteArrayOfByteList bs)).hash := by
  rw [blake3PureWords_eq_ixcc]
  exact congrArg Address.hash <|
    addressOfDigestWords_ofAddress
      (a := ⟨(IxCC.Ixon.Address.blake3Pure (byteArrayOfByteList bs)).hash⟩)
      (Blake3.Pure.hash (byteArrayOfByteList bs)).property

private theorem byteArrayOfByteList_cons (b : Nat) (bs : ByteList) :
    byteArrayOfByteList (.cons b bs) = ⟨#[UInt8.ofNat b]⟩ ++ byteArrayOfByteList bs := by
  have h : ByteList.cons b bs = byteListAppend (.cons b .nil) bs := rfl
  rw [h, byteArrayOfByteList_append, byteArrayOfByteList_singleton]
  rfl

/-- `hashLeaf33Pure a` matches `Ix.Merkle.leafHash`'s 33-byte `0x00 || addr` preimage
under pure BLAKE3 (`IxCC.Ixon.Address.blake3Pure`). -/
theorem addressOfDigestWords_hashLeaf33Pure (a : DigestWords) :
    (addressOfDigestWords (hashLeaf33Pure a)).hash =
      (IxCC.Ixon.Address.blake3Pure
        (⟨#[Merkle.LEAF_DOMAIN]⟩ ++ (addressOfDigestWords a).hash)).hash := by
  unfold hashLeaf33Pure
  rw [addressOfDigestWords_blake3PureWords, byteArrayOfByteList_cons]
  rfl

/-- `hashNode65Pure l r` matches `Ix.Merkle.nodeHash`'s 65-byte `0x01 || left || right`
preimage under pure BLAKE3 (`IxCC.Ixon.Address.blake3Pure`). -/
theorem addressOfDigestWords_hashNode65Pure (l r : DigestWords) :
    (addressOfDigestWords (hashNode65Pure l r)).hash =
      (IxCC.Ixon.Address.blake3Pure
        (⟨#[Merkle.NODE_DOMAIN]⟩ ++ (addressOfDigestWords l).hash ++
          (addressOfDigestWords r).hash)).hash := by
  unfold hashNode65Pure
  rw [addressOfDigestWords_blake3PureWords, byteArrayOfByteList_cons]
  have hpre : prependDigestWords l (digestWordsToByteList r) =
      byteListAppend (digestWordsToByteList l) (digestWordsToByteList r) := rfl
  rw [hpre, byteArrayOfByteList_append]
  have hassoc :
      ⟨#[Merkle.NODE_DOMAIN]⟩ ++
        (byteArrayOfByteList (digestWordsToByteList l) ++
          byteArrayOfByteList (digestWordsToByteList r)) =
      ⟨#[Merkle.NODE_DOMAIN]⟩ ++ byteArrayOfByteList (digestWordsToByteList l) ++
        byteArrayOfByteList (digestWordsToByteList r) := by
    apply ByteArray.ext
    simp
  rw [show UInt8.ofNat 1 = Merkle.NODE_DOMAIN from rfl, hassoc]
  rfl

/-- `zeroDigestWords` decodes to `Ix.Merkle.zeroAddress` (32 zero bytes). -/
theorem addressOfDigestWords_zeroDigestWords :
    addressOfDigestWords zeroDigestWords = Merkle.zeroAddress := by
  decide

private theorem digestWordsListToList_append : ∀ xs ys : DigestWordsList,
    digestWordsListToList (digestWordsListAppend xs ys) =
      digestWordsListToList xs ++ digestWordsListToList ys
  | .nil, _ => rfl
  | .cons h t, ys => congrArg (h :: ·) (digestWordsListToList_append t ys)

/-! ## Section 2: `parseATreeBodyPure` & `Ix.AssumptionTree.de` Refinement -/

/-- Any byte stream accepted by `PureVerify.parseATreeBodyPure` decodes identically
under `Ix.AssumptionTree.getBody depth` for every `depth ≥ atreeDepth t`, preserving
both the in-order leaf list and the pure BLAKE3 Merkle root hash structure, while
consuming at least `2 * atreeDepth t + 1` bytes. -/
theorem parseATreeBodyPure_refines_getBody : ∀ (fuel : Nat) {s : ByteList}
    {res : ParseATreeWords},
    ByteListOk s → parseATreeBodyPure fuel s = res → res.ok = true →
    ∃ t : AssumptionTree,
      atreeDepth t < fuel ∧
      byteListLen res.rest + (2 * atreeDepth t + 1) ≤ byteListLen s ∧
      (digestWordsListToList res.leaves).map addressOfDigestWords = atreeLeaves t ∧
      (∀ d ∈ digestWordsListToList res.leaves, DigestWordsOk d) ∧
      res.rootHash = atreeRootPure t ∧
      ByteListOk res.rest ∧
      ∀ depth, atreeDepth t ≤ depth →
        PrefixReadsN (AssumptionTree.getBody depth) 1 s res.rest t
  | 0, s, res, _, h, ht => by
    simp only [parseATreeBodyPure] at h; subst h; cases ht
  | fuel + 1, s, res, hok, h, ht => by
    cases s with
    | nil => simp [parseATreeBodyPure] at h; subst h; cases ht
    | cons tag rest =>
      unfold parseATreeBodyPure at h
      dsimp only at h
      cases h0 : Nat.beq tag 0 with
      | true =>
        simp only [h0] at h
        have htag : tag = 0 := Nat.eq_of_beq_eq_true h0; subst htag
        generalize hpADef : parseAddrWords rest = pA at h
        cases hpAOk : pA.ok with
        | false => simp only [hpAOk] at h; subst h; cases ht
        | true =>
          simp only [hpAOk] at h; subst h
          obtain ⟨hdA, hARest, hpre, _, hlen32, hrA⟩ := parseAddrWords_reads hok.2 hpADef hpAOk
          have hpreLen : byteListLen rest = 32 + byteListLen pA.rest := by
            have hdigApp : prependDigestWords pA.addr pA.rest =
                byteListAppend (digestWordsToByteList pA.addr) pA.rest := rfl
            rw [hpre, hdigApp, byteListLen_append, hlen32]
          refine ⟨.leaf (addressOfDigestWords pA.addr), Nat.zero_lt_succ _, ?_, rfl, ?_, ?_,
            hARest, ?_⟩
          · simp only [atreeDepth, byteListLen, hpreLen]; omega
          · intro d hd
            simp only [digestWordsListToList, List.mem_singleton] at hd
            exact hd ▸ hdA
          · simp only [atreeRootPure, digestWordsOfAddress_ofDigestWords hdA]
          · intro depth _
            have htagR : PrefixReadsN Ixon.getU8 1 (.cons 0 rest) rest (0 : UInt8) :=
              getU8_reads_byteList 0 (by decide) rest
            cases depth with
            | zero =>
              unfold AssumptionTree.getBody
              refine PrefixReadsN.bind_ge (Nat.le_refl 1) htagR ?_
              simp only [AssumptionTree.BODY_LEAF, beq_self_eq_true, ↓reduceIte]
              refine PrefixReadsN.bind_ge (Nat.zero_le _) hrA ?_
              exact PrefixReadsN.pure _
            | succ _ =>
              unfold AssumptionTree.getBody
              refine PrefixReadsN.bind_ge (Nat.le_refl 1) htagR ?_
              simp only [AssumptionTree.BODY_LEAF, beq_self_eq_true, ↓reduceIte]
              refine PrefixReadsN.bind_ge (Nat.zero_le _) hrA ?_
              exact PrefixReadsN.pure _
      | false =>
        simp only [h0] at h
        cases h1 : Nat.beq tag 1 with
        | true =>
          simp only [h1] at h; subst h
          have htag : tag = 1 := Nat.eq_of_beq_eq_true h1; subst htag
          refine ⟨.padding, Nat.zero_lt_succ _, by simp only [atreeDepth, byteListLen]; omega,
            rfl, (fun _ hd => nomatch hd), rfl, hok.2, ?_⟩
          intro depth _
          have htagR : PrefixReadsN Ixon.getU8 1 (.cons 1 rest) rest (1 : UInt8) :=
            getU8_reads_byteList 1 (by decide) rest
          cases depth with
          | zero =>
            unfold AssumptionTree.getBody
            refine PrefixReadsN.bind_ge (Nat.le_refl 1) htagR ?_
            simp only [AssumptionTree.BODY_LEAF, AssumptionTree.BODY_PADDING,
              show ((1 : UInt8) == 0) = false by decide, beq_self_eq_true,
              Bool.false_eq_true, ↓reduceIte]
            exact PrefixReadsN.pure AssumptionTree.padding
          | succ _ =>
            unfold AssumptionTree.getBody
            refine PrefixReadsN.bind_ge (Nat.le_refl 1) htagR ?_
            simp only [AssumptionTree.BODY_LEAF, AssumptionTree.BODY_PADDING,
              show ((1 : UInt8) == 0) = false by decide, beq_self_eq_true,
              Bool.false_eq_true, ↓reduceIte]
            exact PrefixReadsN.pure AssumptionTree.padding
        | false =>
          simp only [h1] at h
          cases h2 : Nat.beq tag 2 with
          | false => simp only [h2] at h; subst h; cases ht
          | true =>
            simp only [h2] at h
            have htag : tag = 2 := Nat.eq_of_beq_eq_true h2; subst htag
            generalize hpLDef : parseATreeBodyPure fuel rest = pL at h
            cases hpLOk : pL.ok with
            | false => simp only [hpLOk] at h; subst h; cases ht
            | true =>
              simp only [hpLOk] at h
              generalize hpRDef : parseATreeBodyPure fuel pL.rest = pR at h
              cases hpROk : pR.ok with
              | false => simp only [hpROk] at h; subst h; cases ht
              | true =>
                simp only [hpROk] at h; subst h
                obtain ⟨tL, hdL, hlenL, hlL, hokL, hrtL, hLRest, hrL⟩ :=
                  parseATreeBodyPure_refines_getBody fuel hok.2 hpLDef hpLOk
                obtain ⟨tR, hdR, hlenR, hlR, hokR, hrtR, hRRest, hrR⟩ :=
                  parseATreeBodyPure_refines_getBody fuel hLRest hpRDef hpROk
                refine ⟨.node tL tR, ?_, ?_, ?_, ?_, ?_, hRRest, ?_⟩
                · simp only [atreeDepth]; omega
                · simp only [atreeDepth, byteListLen]; omega
                · simp only [digestWordsListToList_append, List.map_append, hlL, hlR, atreeLeaves]
                · intro d hd
                  rw [digestWordsListToList_append, List.mem_append] at hd
                  rcases hd with hdl | hdr
                  · exact hokL d hdl
                  · exact hokR d hdr
                · simp only [atreeRootPure, hrtL, hrtR]
                · intro depth hdepth
                  cases depth with
                  | zero => simp only [atreeDepth] at hdepth; omega
                  | succ d =>
                    simp only [atreeDepth] at hdepth
                    have htagR : PrefixReadsN Ixon.getU8 1 (.cons 2 rest) rest (2 : UInt8) :=
                      getU8_reads_byteList 2 (by decide) rest
                    unfold AssumptionTree.getBody
                    refine PrefixReadsN.bind_ge (Nat.le_refl 1) htagR ?_
                    simp only [AssumptionTree.BODY_LEAF, AssumptionTree.BODY_PADDING,
                      AssumptionTree.BODY_NODE,
                      show ((2 : UInt8) == 0) = false by decide,
                      show ((2 : UInt8) == 1) = false by decide,
                      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                    refine PrefixReadsN.bind_ge (Nat.zero_le _) (hrL d (by omega)) ?_
                    refine PrefixReadsN.bind_ge (Nat.zero_le _) (hrR d (by omega)) ?_
                    exact PrefixReadsN.pure _

/-- Full `AssumptionTree` refinement for a `0xE2`-framed buffer whose body is accepted by
`parseATreeBodyPure` at EOF, with **no upper bound on `fuel`** (so it applies directly at
`wireParseFuel = 2^62 - 1`).

Always yields the decoded tree `t` with `atreeDepth t < fuel`,
`atreeDepth t ≤ byteListLen body` (in fact `2 * atreeDepth t + 1 ≤ byteListLen body`),
matching in-order leaves and `atreeRootPure t`, exact `AssumptionTree.getBody depth`
decoding for every `depth ≥ atreeDepth t`, and exact `AssumptionTree.de` decoding
whenever the explicit depth bound `atreeDepth t ≤ AssumptionTree.maxDepth` (`4096`) holds. -/
theorem parseATree_refines_assumptionTreeDe {fuel : Nat} {body : ByteList}
    {res : ParseATreeWords}
    (hok : ByteListOk body) (h : parseATreeBodyPure fuel body = res) (ht : res.ok = true)
    (hEnd : res.rest = .nil) :
    ∃ t : AssumptionTree,
      atreeDepth t < fuel ∧
      2 * atreeDepth t + 1 ≤ byteListLen body ∧
      atreeDepth t ≤ byteListLen body ∧
      (digestWordsListToList res.leaves).map addressOfDigestWords = atreeLeaves t ∧
      (∀ d ∈ digestWordsListToList res.leaves, DigestWordsOk d) ∧
      res.rootHash = atreeRootPure t ∧
      (∀ depth, atreeDepth t ≤ depth →
        Ixon.runGetExact (AssumptionTree.getBody depth) (byteArrayOfByteList body) = .ok t) ∧
      (atreeDepth t ≤ AssumptionTree.maxDepth →
        AssumptionTree.de (byteArrayOfByteList (.cons 226 body)) = .ok t) := by
  obtain ⟨t, hdepth, hlen, hleaves, hleavesOk, hroot, _, hrBody⟩ :=
    parseATreeBodyPure_refines_getBody fuel hok h ht
  rw [hEnd] at hlen hrBody
  simp only [byteListLen, Nat.zero_add] at hlen
  refine ⟨t, hdepth, hlen, by omega, hleaves, hleavesOk, hroot, ?_, ?_⟩
  · intro depth hd
    exact (hrBody depth hd).runGetExact_byteList
  · intro hMax
    have hrTag : PrefixReadsN (Ixon.getTagN 4) 1 (.cons 226 body) body ⟨0xE, 2⟩ := by
      unfold Ixon.getTagN
      refine PrefixReadsN.bind_ge (Nat.le_refl 1) (getU8_reads_byteList 226 (by decide) body) ?_
      rw [show (UInt8.ofNat 226).toNat = 226 by decide,
        show 2 ^ (8 - 4) = 16 by decide,
        show 2 ^ (8 - 4 - 1) = 8 by decide,
        ite_eq_left (by decide : 226 % 16 < 8)]
      exact PrefixReadsN.pure (⟨0xE, 2⟩ : Ixon.TagN)
    have hrFull : PrefixReadsN AssumptionTree.get 1 (.cons 226 body) .nil t := by
      unfold AssumptionTree.get
      refine PrefixReadsN.bind_ge (Nat.le_refl 1) hrTag ?_
      simp only [AssumptionTree.FLAG, AssumptionTree.VARIANT, bne_self_eq_false,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      exact (hrBody AssumptionTree.maxDepth hMax).toZero
    exact hrFull.runGetExact_byteList

/-- Length-bounded corollary of `parseATree_refines_assumptionTreeDe`: whenever
`byteListLen body ≤ AssumptionTree.maxDepth`, the tree depth is automatically within
`AssumptionTree.maxDepth`, so `Ix.AssumptionTree.de` succeeds with **no upper bound on
`fuel`**. -/
theorem parseATree_refines_assumptionTreeDe_of_len {fuel : Nat} {body : ByteList}
    {res : ParseATreeWords}
    (hok : ByteListOk body) (h : parseATreeBodyPure fuel body = res) (ht : res.ok = true)
    (hEnd : res.rest = .nil) (hLen : byteListLen body ≤ AssumptionTree.maxDepth) :
    ∃ t : AssumptionTree,
      AssumptionTree.de (byteArrayOfByteList (.cons 226 body)) = .ok t ∧
      atreeDepth t < fuel ∧
      atreeDepth t ≤ AssumptionTree.maxDepth ∧
      (digestWordsListToList res.leaves).map addressOfDigestWords = atreeLeaves t ∧
      (∀ d ∈ digestWordsListToList res.leaves, DigestWordsOk d) ∧
      res.rootHash = atreeRootPure t := by
  obtain ⟨t, hdepth, _, hdle, hleaves, hleavesOk, hroot, _, hDe⟩ :=
    parseATree_refines_assumptionTreeDe hok h ht hEnd
  have hMax : atreeDepth t ≤ AssumptionTree.maxDepth := Nat.le_trans hdle hLen
  exact ⟨t, hDe hMax, hdepth, hMax, hleaves, hleavesOk, hroot⟩

/-- Fuel-bounded corollary of `parseATree_refines_assumptionTreeDe`: when
`fuel ≤ AssumptionTree.maxDepth + 1`, `atreeDepth t ≤ AssumptionTree.maxDepth` holds
directly from `atreeDepth t < fuel`. -/
theorem parseATree_refines_assumptionTreeDe_of_fuel {fuel : Nat} {body : ByteList}
    {res : ParseATreeWords}
    (hok : ByteListOk body) (h : parseATreeBodyPure fuel body = res) (ht : res.ok = true)
    (hEnd : res.rest = .nil) (hFuel : fuel ≤ AssumptionTree.maxDepth + 1) :
    ∃ t : AssumptionTree,
      AssumptionTree.de (byteArrayOfByteList (.cons 226 body)) = .ok t ∧
      (digestWordsListToList res.leaves).map addressOfDigestWords = atreeLeaves t ∧
      res.rootHash = atreeRootPure t := by
  obtain ⟨t, hdepth, _, _, hleaves, _, hroot, _, hDe⟩ :=
    parseATree_refines_assumptionTreeDe hok h ht hEnd
  exact ⟨t, hDe (by omega), hleaves, hroot⟩

/-! ## Section 3: `loadAssumptionTreeStore` Refinement -/

/-- Refinement of `PureVerify.loadAssumptionTreeStore` (which invokes `parseATreeBodyPure`
with `wireParseFuel = 2^62 - 1`).

Whenever `loadAssumptionTreeStore s rootAddr` succeeds and the entry read from `s.trees`
satisfies `ByteListOk`, there exists a `0xE2`-framed body stored under `rootAddr` and a
decoded `t : AssumptionTree` with `atreeRootPure t = rootAddr`, `DigestWordsOk rootAddr`,
matching in-order leaves, `atreeDepth t < wireParseFuel`,
`2 * atreeDepth t + 1 ≤ byteListLen body`, exact `AssumptionTree.getBody depth` decoding
for every `depth ≥ atreeDepth t`, and exact `AssumptionTree.de` decoding whenever
`atreeDepth t ≤ AssumptionTree.maxDepth` (`4096`). -/
theorem loadAssumptionTreeStore_refines {s : Store} {rootAddr : DigestWords}
    {res : ParseATreeLoad}
    (h : loadAssumptionTreeStore s rootAddr = res) (ht : res.ok = true)
    (hRawOk : ∀ raw, s.readTree rootAddr = some raw → ByteListOk raw) :
    ∃ (body : ByteList) (t : AssumptionTree),
      s.readTree rootAddr = some (.cons 226 body) ∧
      atreeDepth t < wireParseFuel ∧
      2 * atreeDepth t + 1 ≤ byteListLen body ∧
      atreeDepth t ≤ byteListLen body ∧
      (digestWordsListToList res.leaves).map addressOfDigestWords = atreeLeaves t ∧
      (∀ d ∈ digestWordsListToList res.leaves, DigestWordsOk d) ∧
      DigestWordsOk rootAddr ∧
      atreeRootPure t = rootAddr ∧
      (∀ depth, atreeDepth t ≤ depth →
        Ixon.runGetExact (AssumptionTree.getBody depth) (byteArrayOfByteList body) = .ok t) ∧
      (atreeDepth t ≤ AssumptionTree.maxDepth →
        AssumptionTree.de (byteArrayOfByteList (.cons 226 body)) = .ok t) := by
  unfold loadAssumptionTreeStore at h
  cases hread : s.readTree rootAddr with
  | none => rw [hread] at h; subst h; cases ht
  | some raw =>
    rw [hread] at h; dsimp only at h
    have hokRaw := hRawOk raw hread
    cases raw with
    | nil => subst h; cases ht
    | cons tag body =>
      dsimp only at h
      cases htag : Nat.beq tag 226 with
      | false => rw [htag] at h; subst h; cases ht
      | true =>
        rw [htag] at h; dsimp only at h
        have htagEq : tag = 226 := Nat.eq_of_beq_eq_true htag
        subst htagEq
        generalize hpDef : parseATreeBodyPure wireParseFuel body = p at h
        cases hpok : p.ok with
        | false => rw [hpok] at h; subst h; cases ht
        | true =>
          rw [hpok] at h; dsimp only at h
          cases hprest : p.rest with
          | cons _ _ => rw [hprest] at h; subst h; cases ht
          | nil =>
            rw [hprest] at h; dsimp only at h
            cases hroot : digestWordsEq p.rootHash rootAddr with
            | false => rw [hroot] at h; subst h; cases ht
            | true =>
              rw [hroot] at h; subst h
              have hrootEq : p.rootHash = rootAddr := digestWordsEq_eq_true hroot
              obtain ⟨t, hdepth, hlen2, hdle, hleaves, hleavesOk, htRoot, hGetBody, hDe⟩ :=
                parseATree_refines_assumptionTreeDe hokRaw.2 hpDef hpok hprest
              have hrt : atreeRootPure t = rootAddr := htRoot.symm.trans hrootEq
              exact ⟨body, t, rfl, hdepth, hlen2, hdle, hleaves, hleavesOk,
                hrt ▸ digestWordsOk_atreeRootPure t, hrt, hGetBody, hDe⟩

/-- Length-bounded corollary of `loadAssumptionTreeStore_refines`: when the raw framed
entry stored under `rootAddr` has length `≤ AssumptionTree.maxDepth + 1` (i.e. body length
`≤ AssumptionTree.maxDepth`), `Ix.AssumptionTree.de` decodes it unconditionally despite
`wireParseFuel = 2^62 - 1`. -/
theorem loadAssumptionTreeStore_refines_of_len {s : Store} {rootAddr : DigestWords}
    {res : ParseATreeLoad}
    (h : loadAssumptionTreeStore s rootAddr = res) (ht : res.ok = true)
    (hRawOk : ∀ raw, s.readTree rootAddr = some raw → ByteListOk raw)
    (hLen : ∀ raw, s.readTree rootAddr = some raw →
      byteListLen raw ≤ AssumptionTree.maxDepth + 1) :
    ∃ (body : ByteList) (t : AssumptionTree),
      s.readTree rootAddr = some (.cons 226 body) ∧
      AssumptionTree.de (byteArrayOfByteList (.cons 226 body)) = .ok t ∧
      atreeDepth t ≤ AssumptionTree.maxDepth ∧
      (digestWordsListToList res.leaves).map addressOfDigestWords = atreeLeaves t ∧
      (∀ d ∈ digestWordsListToList res.leaves, DigestWordsOk d) ∧
      DigestWordsOk rootAddr ∧
      atreeRootPure t = rootAddr := by
  obtain ⟨body, t, hread, _, _, hdle, hleaves, hleavesOk, hRootOk, hrt, _, hDe⟩ :=
    loadAssumptionTreeStore_refines h ht hRawOk
  have hRawLen := hLen _ hread
  simp only [byteListLen] at hRawLen
  have hMax : atreeDepth t ≤ AssumptionTree.maxDepth := by omega
  exact ⟨body, t, hread, hDe hMax, hMax, hleaves, hleavesOk, hRootOk, hrt⟩

/-- Specialization of `loadAssumptionTreeStore_refines` to an indexed `VerifyParams` store
`p.index`, exposing membership `(rootAddr, .cons 226 body) ∈ p.trees`. -/
theorem loadAssumptionTreeStore_index_refines {p : VerifyParams} {rootAddr : DigestWords}
    {res : ParseATreeLoad}
    (h : loadAssumptionTreeStore p.index rootAddr = res) (ht : res.ok = true)
    (hRawOk : ∀ raw, (rootAddr, raw) ∈ p.trees → ByteListOk raw) :
    ∃ (body : ByteList) (t : AssumptionTree),
      (rootAddr, .cons 226 body) ∈ p.trees ∧
      atreeDepth t < wireParseFuel ∧
      2 * atreeDepth t + 1 ≤ byteListLen body ∧
      atreeDepth t ≤ byteListLen body ∧
      (digestWordsListToList res.leaves).map addressOfDigestWords = atreeLeaves t ∧
      (∀ d ∈ digestWordsListToList res.leaves, DigestWordsOk d) ∧
      DigestWordsOk rootAddr ∧
      atreeRootPure t = rootAddr ∧
      (∀ depth, atreeDepth t ≤ depth →
        Ixon.runGetExact (AssumptionTree.getBody depth) (byteArrayOfByteList body) = .ok t) ∧
      (atreeDepth t ≤ AssumptionTree.maxDepth →
        AssumptionTree.de (byteArrayOfByteList (.cons 226 body)) = .ok t) := by
  obtain ⟨body, t, hread, hdepth, hlen2, hdle, hleaves, hleavesOk, hRootOk, hrt, hGetBody, hDe⟩ :=
    loadAssumptionTreeStore_refines h ht (fun raw hr => hRawOk raw (index_trees_mem hr))
  exact ⟨body, t, index_trees_mem hread, hdepth, hlen2, hdle, hleaves, hleavesOk,
    hRootOk, hrt, hGetBody, hDe⟩

/-- Length-bounded specialization of `loadAssumptionTreeStore_index_refines` for
`VerifyParams`. -/
theorem loadAssumptionTreeStore_index_refines_of_len {p : VerifyParams} {rootAddr : DigestWords}
    {res : ParseATreeLoad}
    (h : loadAssumptionTreeStore p.index rootAddr = res) (ht : res.ok = true)
    (hRawOk : ∀ raw, (rootAddr, raw) ∈ p.trees → ByteListOk raw)
    (hLen : ∀ raw, (rootAddr, raw) ∈ p.trees →
      byteListLen raw ≤ AssumptionTree.maxDepth + 1) :
    ∃ (body : ByteList) (t : AssumptionTree),
      (rootAddr, .cons 226 body) ∈ p.trees ∧
      AssumptionTree.de (byteArrayOfByteList (.cons 226 body)) = .ok t ∧
      atreeDepth t ≤ AssumptionTree.maxDepth ∧
      (digestWordsListToList res.leaves).map addressOfDigestWords = atreeLeaves t ∧
      (∀ d ∈ digestWordsListToList res.leaves, DigestWordsOk d) ∧
      DigestWordsOk rootAddr ∧
      atreeRootPure t = rootAddr := by
  obtain ⟨body, t, hread, hDe, hMax, hleaves, hleavesOk, hRootOk, hrt⟩ :=
    loadAssumptionTreeStore_refines_of_len h ht
      (fun raw hr => hRawOk raw (index_trees_mem hr))
      (fun raw hr => hLen raw (index_trees_mem hr))
  exact ⟨body, t, index_trees_mem hread, hDe, hMax, hleaves, hleavesOk, hRootOk, hrt⟩

/-! ## Section 4: Standard-Axiom Verification Fences -/

/-- info: 'IxCCAiur.IxVM.ATreeLift.digestWordsOk_atreeRootPure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digestWordsOk_atreeRootPure

/-- info: 'IxCCAiur.IxVM.ATreeLift.parseATreeBodyPure_refines_getBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseATreeBodyPure_refines_getBody

/-- info: 'IxCCAiur.IxVM.ATreeLift.parseATree_refines_assumptionTreeDe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseATree_refines_assumptionTreeDe

/-- info: 'IxCCAiur.IxVM.ATreeLift.parseATree_refines_assumptionTreeDe_of_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseATree_refines_assumptionTreeDe_of_len

/-- info: 'IxCCAiur.IxVM.ATreeLift.parseATree_refines_assumptionTreeDe_of_fuel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parseATree_refines_assumptionTreeDe_of_fuel

/-- info: 'IxCCAiur.IxVM.ATreeLift.loadAssumptionTreeStore_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loadAssumptionTreeStore_refines

/-- info: 'IxCCAiur.IxVM.ATreeLift.loadAssumptionTreeStore_refines_of_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loadAssumptionTreeStore_refines_of_len

/-- info: 'IxCCAiur.IxVM.ATreeLift.loadAssumptionTreeStore_index_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loadAssumptionTreeStore_index_refines

/-- info: 'IxCCAiur.IxVM.ATreeLift.loadAssumptionTreeStore_index_refines_of_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms loadAssumptionTreeStore_index_refines_of_len

end IxCCAiur.IxVM.ATreeLift
