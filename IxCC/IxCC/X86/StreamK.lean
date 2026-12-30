import IxCC.X86.StreamValidate
import IxCC.X86.EncodeK
import IxCC.X86.DecodeFast

/-!
# E2's stream check in kernel-evaluable style

`Stream.checkK` is the stream specification `Stream.check` evaluated in linear
passes over the program and text:

1. `scanBlocksK` walks all blocks and instructions once in tail-recursive
   form, computing block start offsets, cached per-instruction byte sizes,
   total text size, and expected runtime-call relocations without repeated
   prefix sums or list indexing.
2. `OffsetTree.ofList` packs the block start offsets into a balanced binary
   index tree in `O(blocks)` structural steps, so every jump, branch, call,
   and fall-through target lookup (`OffsetTree.get?`) costs `O(log blocks)`
   both natively and in Lean's kernel (eliminating the former `O(blocks²)`
   list indexing).
3. `blocksK` walks the text list once in order, decoding each instruction
   from a fifteen-byte window via `Decode.oneFast` (balanced BST table lookup)
   and reusing the cached instruction sizes so no instruction is re-encoded.

`checkK_eq` proves `checkK = check`, so `Stream.encodeK`, which runs
`Encode.encodeK` and accepts its output by `checkK`, certifies the same
streams as `Stream.encode` (`encodeK_eq`).
-/

namespace IxCC.X86.Stream

open IxCC.X86

/-! ## Balanced binary index tree for `O(log n)` block-offset lookup -/

/-- A balanced binary index tree over block byte offsets.
Built in `O(n)` structural steps (`OffsetTree.ofList`) with `O(log n)`
structural lookups (`OffsetTree.get?`), avoiding `List` indexing and
well-founded recursion. -/
inductive OffsetTree where
  | leaf
  | single (value : Nat)
  | branch (split : Nat) (left right : OffsetTree)
  deriving BEq, DecidableEq, Repr, Inhabited

namespace OffsetTree

def get? : OffsetTree → Nat → Option Nat
  | .leaf, _ => none
  | .single value, index => if index == 0 then some value else none
  | .branch split left right, index =>
    if index < split then left.get? index else right.get? (index - split)

/-- Consume up to `2 ^ depth` elements from `xs` into a balanced tree,
returning `(tree, rest)`. `size` equals `2 ^ depth`. -/
def buildPow2 : Nat → Nat → List Nat → OffsetTree × List Nat
  | 0, _, x :: xs => (.single x, xs)
  | 0, _, [] => (.leaf, [])
  | depth + 1, size, xs =>
    match xs with
    | [] => (.leaf, [])
    | _ :: _ =>
      let half := size / 2
      let (left, rest1) := buildPow2 depth half xs
      match rest1 with
      | [] => (left, [])
      | _ :: _ =>
        let (right, rest2) := buildPow2 depth half rest1
        (.branch half left right, rest2)

/-- Repeatedly double the prefix tree `acc` (covering `size = 2 ^ depth`
elements) until `rest` is empty. `fuel` bounds the number of doublings
(`rest.length ≤ fuel` suffices since each step consumes at least one element). -/
def grow : Nat → Nat → Nat → OffsetTree → List Nat → OffsetTree
  | _, _, _, acc, [] => acc
  | 0, _, _, acc, _ => acc
  | fuel + 1, depth, size, acc, rest@(_ :: _) =>
    let (right, rest') := buildPow2 depth size rest
    grow fuel (depth + 1) (2 * size) (.branch size acc right) rest'

def ofList : List Nat → OffsetTree
  | [] => .leaf
  | x :: xs => grow xs.length 0 1 (.single x) xs

private theorem pow2_half (depth : Nat) : (2 ^ (depth + 1)) / 2 = 2 ^ depth := by
  rw [Nat.pow_succ]
  omega

private theorem buildPow2_spec (depth : Nat) :
    ∀ xs : List Nat,
      (buildPow2 depth (2 ^ depth) xs).2 = xs.drop (2 ^ depth) ∧
        ∀ i, (buildPow2 depth (2 ^ depth) xs).1.get? i = (xs.take (2 ^ depth))[i]? := by
  induction depth with
  | zero =>
    intro xs
    cases xs with
    | nil =>
      refine ⟨rfl, fun _ => rfl⟩
    | cons x xs =>
      refine ⟨rfl, fun i => ?_⟩
      cases i <;> rfl
  | succ depth ih =>
    intro xs
    cases xs with
    | nil =>
      refine ⟨by simp [buildPow2], fun _ => by simp [buildPow2, get?]⟩
    | cons y ys =>
      simp only [buildPow2, pow2_half]
      have hleft := ih (y :: ys)
      cases h1 : buildPow2 depth (2 ^ depth) (y :: ys) with
      | mk left rest1 =>
        rw [h1] at hleft
        obtain ⟨hrest1, hget1⟩ := hleft
        dsimp only at hrest1 hget1 ⊢
        cases rest1 with
        | nil =>
          have hlen : (y :: ys).length ≤ 2 ^ depth := List.drop_eq_nil_iff.mp hrest1.symm
          have hlen2 : (y :: ys).length ≤ 2 ^ (depth + 1) := by
            rw [Nat.pow_succ]; omega
          refine ⟨(List.drop_eq_nil_iff.mpr hlen2).symm, fun i => ?_⟩
          rw [hget1 i, List.take_of_length_le hlen, List.take_of_length_le hlen2]
        | cons z zs =>
          have hright := ih (z :: zs)
          cases h2 : buildPow2 depth (2 ^ depth) (z :: zs) with
          | mk right rest2 =>
            rw [h2] at hright
            obtain ⟨hrest2, hget2⟩ := hright
            dsimp only at hrest2 hget2 ⊢
            have hpow : 2 ^ depth + 2 ^ depth = 2 ^ (depth + 1) := by
              rw [Nat.pow_succ]; omega
            refine ⟨?_, fun i => ?_⟩
            · rw [hrest2, hrest1, List.drop_drop, hpow]
            · simp only [get?]
              by_cases hlt : i < 2 ^ depth
              · rw [ite_eq_left hlt, hget1 i, List.getElem?_take_of_lt hlt,
                  List.getElem?_take_of_lt (by omega)]
              · rw [ite_eq_right hlt, hget2 (i - 2 ^ depth), hrest1]
                by_cases hlt2 : i < 2 ^ (depth + 1)
                · have hsub : i - 2 ^ depth < 2 ^ depth := by omega
                  rw [List.getElem?_take_of_lt hsub, List.getElem?_drop,
                    show 2 ^ depth + (i - 2 ^ depth) = i by omega,
                    List.getElem?_take_of_lt hlt2]
                · rw [List.getElem?_eq_none (by simp [List.length_take]; omega),
                    List.getElem?_eq_none (by simp [List.length_take]; omega)]

private theorem grow_spec (fuel : Nat) :
    ∀ (depth : Nat) (acc : OffsetTree) (pref rest : List Nat),
      rest.length ≤ fuel →
      pref.length = 2 ^ depth →
      (∀ i, acc.get? i = pref[i]?) →
      ∀ i, (grow fuel depth (2 ^ depth) acc rest).get? i = (pref ++ rest)[i]? := by
  induction fuel with
  | zero =>
    intro depth acc pref rest hle _ hacc i
    cases rest with
    | nil => simpa [grow] using hacc i
    | cons _ _ => simp at hle
  | succ fuel ih =>
    intro depth acc pref rest hle hplen hacc i
    cases rest with
    | nil => simpa [grow] using hacc i
    | cons y ys =>
      simp only [grow]
      have hb := buildPow2_spec depth (y :: ys)
      cases h1 : buildPow2 depth (2 ^ depth) (y :: ys) with
      | mk right rest' =>
        rw [h1] at hb
        obtain ⟨hrest', hgetr⟩ := hb
        dsimp only at hrest' hgetr ⊢
        have hpos : 0 < 2 ^ depth := Nat.two_pow_pos depth
        have hpow : 2 * 2 ^ depth = 2 ^ (depth + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow]
        cases hrest'Eq : rest' with
        | nil =>
          rw [hrest'Eq] at hrest'
          have hshort : (y :: ys).length ≤ 2 ^ depth := List.drop_eq_nil_iff.mp hrest'.symm
          simp only [grow, get?]
          by_cases hlt : i < 2 ^ depth
          · rw [ite_eq_left hlt, hacc i, List.getElem?_append_left (by omega)]
          · rw [ite_eq_right hlt, hgetr (i - 2 ^ depth), List.take_of_length_le hshort,
              List.getElem?_append_right (by omega), hplen]
        | cons z zs =>
          rw [hrest'Eq] at hrest'
          have hlong : 2 ^ depth < (y :: ys).length := by
            have hlen := congrArg List.length hrest'
            simp only [List.length_cons, List.length_drop] at hlen ⊢
            omega
          have hrestLen : (z :: zs).length ≤ fuel := by
            have h1' : (z :: zs).length = (y :: ys).length - 2 ^ depth := by
              rw [hrest', List.length_drop]
            simp only [List.length_cons] at hle h1' ⊢
            omega
          let pref' := pref ++ (y :: ys).take (2 ^ depth)
          have hpref'Len : pref'.length = 2 ^ (depth + 1) := by
            simp only [pref', List.length_append, hplen, List.length_take]
            rw [Nat.min_eq_left (by omega), Nat.pow_succ]
            omega
          have hbranch : ∀ j, (OffsetTree.branch (2 ^ depth) acc right).get? j = pref'[j]? := by
            intro j
            simp only [get?, pref']
            by_cases hlt : j < 2 ^ depth
            · rw [ite_eq_left hlt, hacc j, List.getElem?_append_left (by omega)]
            · rw [ite_eq_right hlt, hgetr (j - 2 ^ depth),
                List.getElem?_append_right (by omega), hplen]
          have hrec := ih (depth + 1) (.branch (2 ^ depth) acc right) pref' (z :: zs)
            hrestLen hpref'Len hbranch i
          have hcat : pref' ++ (z :: zs) = pref ++ (y :: ys) := by
            simp only [pref', List.append_assoc, hrest', List.take_append_drop]
          rw [hcat] at hrec
          exact hrec

/-- Balanced-tree lookup agrees identically with `List.getElem?` for every index. -/
theorem get?_ofList (xs : List Nat) (i : Nat) : (ofList xs).get? i = xs[i]? := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    exact grow_spec xs.length 0 (.single x) [x] xs (Nat.le_refl _) rfl
      (fun j => by cases j <;> rfl) i

end OffsetTree

/-! ## Single-pass size & relocation scan -/

/-- An instruction's encoded length, from the list encoder. -/
def instructionSizeK (instruction : Instr) : Nat := (Encode.encodeInstrK instruction).bytes.length

/-- A block's encoded length. -/
def blockSizeK (block : Block) : Nat :=
  (block.instructions.toList.map instructionSizeK).sum + terminatorSize block.terminator

/-- Cached per-block scan result so instructions are sized once across `checkK`. -/
structure BlockScanK where
  block : Block
  instrSizes : List Nat
  blockSize : Nat

/-- Tail-recursively scan a block's instructions from `base`, computing
`(bodySize, instrSizes, relocsRev)`. -/
def scanBodyK (base : Nat) :
    List Instr → Nat → List Nat → List Encode.Relocation →
    Nat × List Nat × List Encode.Relocation
  | [], size, sizesRev, relocsRev => (size, sizesRev.reverse, relocsRev)
  | instruction :: rest, size, sizesRev, relocsRev =>
    let sz := instructionSizeK instruction
    let relocsRev := match instruction with
      | .callRuntime intrinsic =>
        { offset := base + size + 1, symbol := Encode.intrinsicSymbol intrinsic, addend := -4 } :: relocsRev
      | _ => relocsRev
    scanBodyK base rest (size + sz) (sz :: sizesRev) relocsRev

/-- Tail-recursively scan all blocks once, returning
`(starts, blockScans, totalTextSize, expectedRelocations)`. -/
def scanBlocksKAux (offset : Nat) :
    List Block → List Nat → List BlockScanK → List Encode.Relocation →
    List Nat × List BlockScanK × Nat × List Encode.Relocation
  | [], startsRev, scansRev, relocsRev =>
    (startsRev.reverse, scansRev.reverse, offset, relocsRev.reverse)
  | block :: rest, startsRev, scansRev, relocsRev =>
    let (bodySize, instrSizes, relocsRev) := scanBodyK offset block.instructions.toList 0 [] relocsRev
    let bSize := bodySize + terminatorSize block.terminator
    let scan : BlockScanK := ⟨block, instrSizes, bSize⟩
    scanBlocksKAux (offset + bSize) rest (offset :: startsRev) (scan :: scansRev) relocsRev

/-! ## Fast decoding and walk -/

/-- `decodeAt`'s parse on a window using the balanced-tree table decoder (`Decode.oneFast`). -/
def decodedListK (input : List UInt8) : Option Decode.Decoded := do
  let (operation, rest) ← Decode.oneFast input
  let length := input.length - rest.length
  if 0 < length && length ≤ 15 then some ⟨operation, length⟩ else none

/-- `decodeAt` on the text from an offset on: none past the end, else the
parse of a fifteen-byte window. -/
def decodeRestK : List UInt8 → Option Decode.Decoded
  | [] => none
  | rest@(_ :: _) => decodedListK (rest.take 15)

/-- `decodes` on the text from an offset on. -/
def decodesK (rest : List UInt8) (operation : Decode.Operation) (length : Nat) : Bool :=
  decodeRestK rest == some ⟨operation, length⟩

/-- What the walk knows about the program: its balanced block-offset tree,
block count, and external targets. -/
structure WalkK where
  starts : OffsetTree
  blocks : Nat
  externals : ExternalTargets

/-- `targets`, at `offset`, where `rest` is the text from `offset` on. -/
def targetsK (w : WalkK) (rest : List UInt8) (offset : Nat) (operation : Imm32 → Decode.Operation)
    (length : Nat) (target : BlockId) : Bool :=
  let targetOffset := (w.starts.get? target.toNat).getD 0
  decide (target.toNat < w.blocks) &&
    Encode.fitsSigned32 ((targetOffset : Int) - (offset + length)) &&
    decodesK rest (operation (displacement (offset + length) targetOffset)) length

/-- `falls`. -/
def fallsK (w : WalkK) (offset : Nat) (target : BlockId) : Bool :=
  decide (target.toNat < w.blocks) && (w.starts.get? target.toNat).getD 0 == offset

/-- `rowsMatch decodes`, where `rest` is the text from the first row on. -/
def rowsMatchK : List UInt8 → List (Op × List Arg) → Bool
  | _, [] => true
  | rest, part :: parts =>
      decodesK rest (.op part.1 part.2) (Encode.encodeList part.1 part.2).length &&
        rowsMatchK (rest.drop (Encode.encodeList part.1 part.2).length) parts

/-- `instructionMatches`, where `rest` is the text from `offset` on and `size`
is the precomputed encoded length of `instruction`. -/
def instructionMatchesK (w : WalkK) (rest : List UInt8) (offset size : Nat) (instruction : Instr) : Bool :=
  match instruction with
  | .call target => targetsK w rest offset .call 5 target
  | .callRuntime intrinsic =>
      match w.externals intrinsic with
      | none => decodesK rest (.call 0) 5
      | some target => Encode.fitsSigned32 (target - (offset + 5)) &&
          decodesK rest (.call (externalDisplacement (offset + 5) target)) 5
  | .fused producer pargs consumer cargs =>
      let psize := (Encode.encodeList producer pargs).length
      decodesK rest (.op producer pargs) psize &&
        decodesK (rest.drop psize) (.op consumer cargs) (Encode.encodeList consumer cargs).length
  | .chain first parts => rowsMatchK rest (first :: parts)
  | _ => decodesK rest (Encode.instructionOperation instruction) size

/-- Exact byte-slice match over the remaining text list. -/
def bytesMatchRestK : List UInt8 → List UInt8 → Bool
  | _, [] => true
  | a :: rest, b :: bs => a == b && bytesMatchRestK rest bs
  | [], _ :: _ => false

theorem bytesMatchRestK_eq (text : ByteArray) :
    ∀ (offset : Nat) (bs : List UInt8),
      bytesMatchRestK (text.data.toList.drop offset) bs = bytesMatchList text offset bs
  | offset, [] => by cases text.data.toList.drop offset <;> rfl
  | offset, b :: bs => by
      simp only [bytesMatchList]
      cases h : text.data[offset]? with
      | none =>
          have hge : text.data.size ≤ offset := Array.getElem?_eq_none_iff.mp h
          rw [List.drop_eq_nil_of_le (by simpa using hge)]
          rfl
      | some a =>
          have hlt : offset < text.data.size := (Array.getElem?_eq_some_iff.mp h).1
          have hval : text.data.toList[offset]'(by simpa using hlt) = a := by
            have := (Array.getElem?_eq_some_iff.mp h).2
            simpa using this
          rw [List.drop_eq_getElem_cons (by simpa using hlt), hval]
          simp only [bytesMatchRestK, bytesMatchRestK_eq text (offset + 1) bs]

/-- `terminatorMatches`, where `rest` is the text from `offset` on. -/
def terminatorMatchesK (w : WalkK) (rest : List UInt8) (offset : Nat) : Terminator → Bool
  | .jump target | .tailCall target => targetsK w rest offset .jump 5 target
  | .ret => decodesK rest .ret 1
  | .externBlob k => bytesMatchRestK rest k.bytesList
  | .branch producer args condition yes no .rel32 =>
      let size := (Encode.encodeList producer args).length
      decodesK rest (.op producer args) size &&
        targetsK w (rest.drop size) (offset + size) (.branch condition) 6 yes &&
        targetsK w (rest.drop (size + 6)) (offset + size + 6) .jump 5 no
  | .branch producer args condition yes no .fall =>
      let size := (Encode.encodeList producer args).length
      decodesK rest (.op producer args) size &&
        targetsK w (rest.drop size) (offset + size) (.branch condition) 6 yes &&
        fallsK w (offset + size + 6) no

/-- A block's instructions (with cached sizes), then its terminator, from `offset` on. -/
def bodyK (w : WalkK) (terminator : Terminator) : List Instr → List Nat → List UInt8 → Nat → Bool
  | [], _, rest, offset => terminatorMatchesK w rest offset terminator
  | instruction :: instructions, sz :: sizes, rest, offset =>
    instructionMatchesK w rest offset sz instruction &&
      bodyK w terminator instructions sizes (rest.drop sz) (offset + sz)
  | _ :: _, [], _, _ => false

/-- The scanned blocks, in order, from `offset` on. -/
def blocksK (w : WalkK) : List BlockScanK → List UInt8 → Nat → Bool
  | [], _, _ => true
  | scan :: scans, rest, offset =>
    bodyK w scan.block.terminator scan.block.instructions.toList scan.instrSizes rest offset &&
      blocksK w scans (rest.drop scan.blockSize) (offset + scan.blockSize)

/-- `check` in kernel-evaluable `O(n log n)` style (`checkK_eq`). -/
def checkK (program : Program) (output : Encode.Output) (externals : ExternalTargets := unresolved) : Bool :=
  let blocks := program.blocks.toList
  let (starts, scans, total, relocs) := scanBlocksKAux 0 blocks [] [] []
  decide (total < UInt64.size) && output.text.size == total &&
    output.blockOffsets.toList == starts && output.relocations.toList == relocs &&
    blocksK ⟨OffsetTree.ofList starts, blocks.length, externals⟩ scans output.text.data.toList 0

/-! ## `checkK = check` -/

theorem instructionSizeK_eq (instruction : Instr) : instructionSizeK instruction = instructionSize instruction := by
  simp only [instructionSizeK, instructionSize, ← Encode.encodeInstr_toK, Encode.Chunk.toK, ByteArray.size,
    Array.length_toList]

theorem blockSizeK_eq (block : Block) : blockSizeK block = blockSize block := by
  have sizes : instructionSizeK = instructionSize := funext instructionSizeK_eq
  simp only [blockSizeK, blockSize, instructionSizes, sizes]

/-! ## The window -/

private theorem decodedListK_eq_one (input : List UInt8) :
    decodedListK input = (do
      let (operation, rest) ← Decode.one input
      let length := input.length - rest.length
      if 0 < length && length ≤ 15 then some ⟨operation, length⟩ else none) := by
  simp only [decodedListK, Decode.oneFast_eq]

/-- A successful parse consumed a prefix and succeeds on any suffix (as in
`DecodeWindow`, whose lemmas are private). -/
private theorem decodedListK_prefix {input : List UInt8} {decoded : Decode.Decoded}
    (accepted : decodedListK input = some decoded) :
    ∃ consumed remaining, input = consumed ++ remaining ∧ consumed.length = decoded.length ∧
      0 < decoded.length ∧ decoded.length ≤ 15 ∧
      ∀ suffix, Decode.one (consumed ++ suffix) = some (decoded.operation, suffix) := by
  rw [decodedListK_eq_one] at accepted
  rcases Option.bind_eq_some_iff.mp accepted with ⟨⟨operation, rest⟩, parsed, accepted⟩
  change (if 0 < input.length - rest.length && input.length - rest.length ≤ 15 then
    some ⟨operation, input.length - rest.length⟩ else none) = some decoded at accepted
  split at accepted
  · rename_i bounds
    cases accepted
    obtain ⟨consumed, same, extension⟩ := Decode.one_stable.holds parsed
    have length : input.length - rest.length = consumed.length := by simp [same]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at bounds
    exact ⟨consumed, rest, same, length.symm, bounds.1, bounds.2, extension⟩
  · contradiction

private theorem decodedListK_of_prefix {consumed : List UInt8} {decoded : Decode.Decoded}
    (length : consumed.length = decoded.length) (positive : 0 < decoded.length) (short : decoded.length ≤ 15)
    (parsed : ∀ suffix, Decode.one (consumed ++ suffix) = some (decoded.operation, suffix)) (suffix : List UInt8) :
    decodedListK (consumed ++ suffix) = some decoded := by
  cases decoded
  rw [decodedListK_eq_one]
  simp [parsed suffix, length, positive, short]

theorem decodedListK_take (input : List UInt8) : decodedListK (input.take 15) = decodedListK input := by
  apply Option.ext
  intro decoded
  constructor
  · intro accepted
    obtain ⟨consumed, remaining, same, length, positive, short, parsed⟩ := decodedListK_prefix accepted
    have full : input = consumed ++ (remaining ++ input.drop 15) := by
      rw [← List.append_assoc, ← same, List.take_append_drop]
    rw [full]
    exact decodedListK_of_prefix length positive short parsed _
  · intro accepted
    obtain ⟨consumed, remaining, same, length, positive, short, parsed⟩ := decodedListK_prefix accepted
    have fits : consumed.length ≤ 15 := by omega
    rw [same, List.take_append, List.take_of_length_le fits]
    exact decodedListK_of_prefix length positive short parsed _

theorem decodeRestK_eq (text : ByteArray) (offset : Nat) :
    decodeRestK (text.data.toList.drop offset) = Decode.decodeAt text offset := by
  unfold Decode.decodeAt
  by_cases past : offset ≥ text.size
  · rw [ite_eq_left past, List.drop_eq_nil_of_le (by rw [← Encode.size_eq_length]; exact past)]
    rfl
  · rw [ite_eq_right past]
    cases h : text.data.toList.drop offset with
    | nil =>
      have := List.drop_eq_nil_iff.mp h
      rw [Encode.size_eq_length] at past
      omega
    | cons head tail =>
      simp only [decodeRestK]
      rw [decodedListK_take, decodedListK_eq_one]

theorem decodesK_eq (text : ByteArray) (offset : Nat) (operation : Decode.Operation) (length : Nat) :
    decodesK (text.data.toList.drop offset) operation length = decodes text offset operation length := by
  simp only [decodesK, decodes, decodeRestK_eq]

/-! ## Single-pass scan equivalence -/

private def bodyRelocsSpec (base offset : Nat) : List Instr → List Encode.Relocation
  | [] => []
  | instruction :: rest =>
    let tail := bodyRelocsSpec base (offset + instructionSize instruction) rest
    match instruction with
    | .callRuntime intrinsic =>
      { offset := base + offset + 1, symbol := Encode.intrinsicSymbol intrinsic, addend := -4 } :: tail
    | _ => tail

private theorem scanBodyK_spec (base : Nat) :
    ∀ (instrs : List Instr) (size : Nat) (sizesRev : List Nat) (relocsRev : List Encode.Relocation),
      scanBodyK base instrs size sizesRev relocsRev =
        (size + (instrs.map instructionSize).sum,
          sizesRev.reverse ++ instrs.map instructionSize,
          (bodyRelocsSpec base size instrs).reverse ++ relocsRev)
  | [], size, sizesRev, relocsRev => by simp [scanBodyK, bodyRelocsSpec]
  | instruction :: rest, size, sizesRev, relocsRev => by
    simp only [scanBodyK, instructionSizeK_eq, bodyRelocsSpec]
    rw [scanBodyK_spec base rest]
    cases instruction with
    | callRuntime intrinsic =>
      simp only [List.map_cons, List.sum_cons, List.reverse_cons, List.append_assoc, List.cons_append,
        List.nil_append, Nat.add_assoc]
    | op | fused | chain | call | unwind =>
      simp only [List.map_cons, List.sum_cons, List.reverse_cons, List.append_assoc, List.cons_append,
        List.nil_append, Nat.add_assoc]

private theorem bodyRelocsSpec_eq_filterMap (base : Nat) (block : Block) :
    ∀ (j : Nat), j ≤ block.instructions.size →
      bodyRelocsSpec base (instructionOffset block j) (block.instructions.toList.drop j) =
        (block.instructions.toList.zipIdx.drop j).filterMap fun (instruction, instructionIndex) =>
          match instruction with
          | .callRuntime intrinsic => some {
              offset := base + instructionOffset block instructionIndex + 1
              symbol := Encode.intrinsicSymbol intrinsic, addend := -4 }
          | _ => none := by
  intro j bound
  induction h : block.instructions.size - j generalizing j with
  | zero =>
    have equal : j = block.instructions.size := by omega
    subst equal
    rw [List.drop_eq_nil_of_le (by simp), List.drop_eq_nil_of_le (by simp)]
    rfl
  | succ n ih =>
    have small : j < block.instructions.size := by omega
    have found : block.instructions[j]? = some block.instructions.toList[j] := by
      rw [← Array.getElem?_toList]
      exact List.getElem?_eq_getElem (by simpa using small)
    have hzip : block.instructions.toList.zipIdx.drop j =
        (block.instructions.toList[j], j) :: block.instructions.toList.zipIdx.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]
      simp [List.getElem_zipIdx]
    rw [List.drop_eq_getElem_cons (by simpa using small), hzip]
    simp only [bodyRelocsSpec, ← instructionOffset_next found, ih (j + 1) (by omega) (by omega),
      List.filterMap_cons]
    cases block.instructions.toList[j] <;> rfl

private theorem scanBodyK_block (base : Nat) (block : Block) (relocsRev : List Encode.Relocation) :
    scanBodyK base block.instructions.toList 0 [] relocsRev =
      ((instructionSizes block).sum,
        instructionSizes block,
        (block.instructions.toList.zipIdx.filterMap fun (instruction, instructionIndex) =>
          match instruction with
          | .callRuntime intrinsic => some {
              offset := base + instructionOffset block instructionIndex + 1
              symbol := Encode.intrinsicSymbol intrinsic, addend := -4 }
          | _ => none).reverse ++ relocsRev) := by
  have h := scanBodyK_spec base block.instructions.toList 0 [] relocsRev
  have hrel := bodyRelocsSpec_eq_filterMap base block 0 (Nat.zero_le _)
  simp only [List.drop_zero, instructionOffset_zero] at hrel
  simpa only [Nat.zero_add, List.reverse_nil, List.nil_append, instructionSizes, hrel] using h

private theorem scanBlocksKAux_spec (program : Program) :
    ∀ (k : Nat), k ≤ program.blocks.size →
      ∀ (startsRev : List Nat) (scansRev : List BlockScanK) (relocsRev : List Encode.Relocation),
        scanBlocksKAux (blockOffset program k) (program.blocks.toList.drop k) startsRev scansRev relocsRev =
          (startsRev.reverse ++ (List.range' k (program.blocks.size - k)).map (blockOffset program),
            scansRev.reverse ++ (program.blocks.toList.drop k).map (fun b => ⟨b, instructionSizes b, blockSize b⟩),
            textSize program,
            relocsRev.reverse ++ (program.blocks.toList.zipIdx.drop k).flatMap fun (block, blockIndex) =>
              block.instructions.toList.zipIdx.filterMap fun (instruction, instructionIndex) =>
                match instruction with
                | .callRuntime intrinsic => some {
                    offset := blockOffset program blockIndex + instructionOffset block instructionIndex + 1
                    symbol := Encode.intrinsicSymbol intrinsic, addend := -4 }
                | _ => none) := by
  intro k bound
  induction h : program.blocks.size - k generalizing k with
  | zero =>
    intro startsRev scansRev relocsRev
    have equal : k = program.blocks.size := by omega
    subst equal
    rw [List.drop_eq_nil_of_le (by simp), List.drop_eq_nil_of_le (by simp)]
    simp only [scanBlocksKAux, List.range'_zero, List.map_nil, List.flatMap_nil, List.append_nil,
      blockOffset_end]
  | succ n ih =>
    intro startsRev scansRev relocsRev
    have small : k < program.blocks.size := by omega
    have found : program.blocks[k]? = some program.blocks.toList[k] := by
      rw [← Array.getElem?_toList]
      exact List.getElem?_eq_getElem (by simpa using small)
    have hzip : program.blocks.toList.zipIdx.drop k =
        (program.blocks.toList[k], k) :: program.blocks.toList.zipIdx.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]
      simp [List.getElem_zipIdx]
    rw [List.drop_eq_getElem_cons (by simpa using small)]
    simp only [scanBlocksKAux, scanBodyK_block]
    change scanBlocksKAux (blockOffset program k + blockSize program.blocks.toList[k])
      (program.blocks.toList.drop (k + 1)) _ _ _ = _
    rw [← blockOffset_next found, ih (k + 1) (by omega) (by omega), hzip]
    simp only [List.range'_succ, List.map_cons, List.flatMap_cons, List.reverse_cons,
      List.reverse_append, List.reverse_reverse, List.append_assoc, List.cons_append, List.nil_append]
    rfl

private theorem scanBlocksKAux_start (program : Program) :
    scanBlocksKAux 0 program.blocks.toList [] [] [] =
      ((blockOffsets program).toList,
        program.blocks.toList.map (fun b => ⟨b, instructionSizes b, blockSize b⟩),
        textSize program,
        (expectedRelocations program).toList) := by
  have h := scanBlocksKAux_spec program 0 (Nat.zero_le _) [] [] []
  simp only [blockOffset_zero, List.drop_zero, Nat.sub_zero, List.reverse_nil, List.nil_append,
    ← List.range_eq_range'] at h
  rw [h]
  simp only [blockOffsets, Array.toList_map, List.toList_toArray, expectedRelocations]
  rfl

/-! ## Positions -/

/-- The walk's knowledge is the program's positions. -/
structure WalkK.Fits (w : WalkK) (program : Program) : Prop where
  blocks : w.blocks = program.blocks.size
  starts : ∀ target, target < program.blocks.size → w.starts.get? target = some (blockOffset program target)

theorem starts_fits (program : Program) (externals : ExternalTargets) :
    WalkK.Fits ⟨OffsetTree.ofList (blockOffsets program).toList, program.blocks.toList.length,
      externals⟩ program := by
  refine ⟨rfl, fun target bound => ?_⟩
  rw [OffsetTree.get?_ofList]
  simp [blockOffsets, bound]

theorem targetsK_eq {w : WalkK} {program : Program} (fits : w.Fits program) (text : ByteArray) (offset : Nat)
    (operation : Imm32 → Decode.Operation) (length : Nat) (target : BlockId) :
    targetsK w (text.data.toList.drop offset) offset operation length target =
      targets program text offset operation length target := by
  unfold targetsK targets
  dsimp only
  rw [fits.blocks, decodesK_eq]
  by_cases bound : target.toNat < program.blocks.size
  · rw [fits.starts _ bound]
    rfl
  · simp [bound]

theorem fallsK_eq {w : WalkK} {program : Program} (fits : w.Fits program) (offset : Nat) (target : BlockId) :
    fallsK w offset target = falls program offset target := by
  unfold fallsK falls
  rw [fits.blocks]
  by_cases bound : target.toNat < program.blocks.size
  · rw [fits.starts _ bound]
    rfl
  · simp [bound]

theorem encodeList_length (o : Op) (args : List Arg) : (Encode.encodeList o args).length = (Encode.encodeOp o args).size :=
  rfl

theorem rowsMatchK_eq (text : ByteArray) : ∀ (offset : Nat) (parts : List (Op × List Arg)),
    rowsMatchK (text.data.toList.drop offset) parts = rowsMatch decodes text offset parts
  | _, [] => rfl
  | offset, part :: parts => by
      simp only [rowsMatchK, rowsMatch, List.drop_drop, decodesK_eq, encodeList_length,
        rowsMatchK_eq text (offset + (Encode.encodeOp part.1 part.2).size) parts]

theorem instructionMatchesK_eq {w : WalkK} {program : Program} (fits : w.Fits program) (text : ByteArray)
    (offset : Nat) (instruction : Instr) :
    instructionMatchesK w (text.data.toList.drop offset) offset (instructionSize instruction) instruction =
      instructionMatches program text w.externals offset instruction := by
  cases instruction with
  | call target => exact targetsK_eq fits text offset _ 5 target
  | callRuntime intrinsic =>
    unfold instructionMatchesK instructionMatches
    simp only [decodesK_eq]
    rfl
  | fused producer pargs consumer cargs =>
    unfold instructionMatchesK instructionMatches
    simp only [List.drop_drop, decodesK_eq, encodeList_length]
  | chain first parts =>
    unfold instructionMatchesK instructionMatches
    exact rowsMatchK_eq text offset _
  | op o args =>
    unfold instructionMatchesK instructionMatches
    simp only [decodesK_eq]
  | unwind source =>
    unfold instructionMatchesK instructionMatches
    simp only [decodesK_eq]

theorem terminatorMatchesK_eq {w : WalkK} {program : Program} (fits : w.Fits program) (text : ByteArray)
    (offset : Nat) (terminator : Terminator) :
    terminatorMatchesK w (text.data.toList.drop offset) offset terminator =
      terminatorMatches program text offset terminator := by
  cases terminator with
  | jump target => exact targetsK_eq fits text offset _ 5 target
  | tailCall target => exact targetsK_eq fits text offset _ 5 target
  | ret => exact decodesK_eq text offset _ 1
  | externBlob k => exact bytesMatchRestK_eq text offset k.bytesList
  | branch producer args condition yes no reach =>
    cases reach <;> unfold terminatorMatchesK terminatorMatches <;>
      simp only [List.drop_drop, ← Nat.add_assoc] <;>
      simp only [decodesK_eq, encodeList_length, targetsK_eq fits, fallsK_eq fits]

/-! ## The walk -/

theorem bodyK_eq {w : WalkK} {program : Program} (fits : w.Fits program) (text : ByteArray) (block : Block)
    (start : Nat) : ∀ (j : Nat), j ≤ block.instructions.size →
    bodyK w block.terminator (block.instructions.toList.drop j)
        ((instructionSizes block).drop j)
        (text.data.toList.drop (start + instructionOffset block j)) (start + instructionOffset block j) =
      ((List.range' j (block.instructions.size - j)).all (fun index =>
        match block.instructions[index]? with
        | none => false
        | some instruction => instructionMatches program text w.externals
            (start + instructionOffset block index) instruction) &&
      terminatorMatches program text (start + instructionOffset block block.instructions.size) block.terminator) := by
  intro j bound
  induction h : block.instructions.size - j generalizing j with
  | zero =>
    have equal : j = block.instructions.size := by omega
    subst equal
    rw [List.drop_eq_nil_of_le (by simp)]
    simp only [bodyK, List.range'_zero, List.all_nil, Bool.true_and]
    exact terminatorMatchesK_eq fits text _ block.terminator
  | succ n ih =>
    have small : j < block.instructions.size := by omega
    have found : block.instructions[j]? = some block.instructions.toList[j] := by
      rw [← Array.getElem?_toList]
      exact List.getElem?_eq_getElem (by simpa using small)
    have hsizes : (instructionSizes block).drop j =
        instructionSize block.instructions.toList[j] :: (instructionSizes block).drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [instructionSizes]; omega)]
      simp [instructionSizes]
    rw [List.drop_eq_getElem_cons (by simpa using small), hsizes]
    simp only [bodyK, List.range'_succ, List.all_cons]
    rw [instructionMatchesK_eq fits, List.drop_drop, Nat.add_assoc,
      ← instructionOffset_next found, ih (j + 1) (by omega) (by omega), found]
    simp only [Bool.and_assoc]

theorem bodyK_start {w : WalkK} {program : Program} (fits : w.Fits program) (text : ByteArray) (block : Block)
    (start : Nat) :
    bodyK w block.terminator block.instructions.toList (instructionSizes block) (text.data.toList.drop start) start =
      ((List.range block.instructions.size).all (fun index =>
        match block.instructions[index]? with
        | none => false
        | some instruction => instructionMatches program text w.externals
            (start + instructionOffset block index) instruction) &&
      terminatorMatches program text (start + instructionOffset block block.instructions.size) block.terminator) := by
  have := bodyK_eq fits text block start 0 (Nat.zero_le _)
  simp only [List.drop_zero, instructionOffset_zero, Nat.add_zero, Nat.sub_zero] at this
  rw [this, List.range_eq_range']

theorem blocksK_eq {w : WalkK} {program : Program} (fits : w.Fits program) (output : Encode.Output) :
    ∀ (k : Nat), k ≤ program.blocks.size →
    blocksK w ((program.blocks.toList.drop k).map fun b => ⟨b, instructionSizes b, blockSize b⟩)
        (output.text.data.toList.drop (blockOffset program k)) (blockOffset program k) =
      (List.range' k (program.blocks.size - k)).all (blockMatches program output w.externals) := by
  intro k bound
  induction h : program.blocks.size - k generalizing k with
  | zero =>
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    rfl
  | succ n ih =>
    have small : k < program.blocks.size := by omega
    have found : program.blocks[k]? = some program.blocks.toList[k] := by
      rw [← Array.getElem?_toList]
      exact List.getElem?_eq_getElem (by simpa using small)
    rw [List.drop_eq_getElem_cons (by simpa using small), List.map_cons]
    simp only [blocksK, List.range'_succ, List.all_cons]
    rw [bodyK_start fits, List.drop_drop, ← blockOffset_next found,
      ih (k + 1) (by omega) (by omega)]
    simp only [blockMatches, found]
    rfl

/-- The linearized stream check is identically equal to the stream specification. -/
theorem checkK_eq (program : Program) (output : Encode.Output) (externals : ExternalTargets := unresolved) :
    checkK program output externals = check program output externals := by
  unfold checkK check
  dsimp only
  rw [scanBlocksKAux_start]
  have offsets : (output.blockOffsets.toList == (blockOffsets program).toList) =
      (output.blockOffsets == blockOffsets program) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Array.toList_inj]
  have relocations : (output.relocations.toList == (expectedRelocations program).toList) =
      (output.relocations == expectedRelocations program) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Array.toList_inj]
  have walk := blocksK_eq (starts_fits program externals) output 0 (Nat.zero_le _)
  simp only [List.drop_zero, blockOffset_zero, Nat.sub_zero, ← List.range_eq_range'] at walk
  simp only [offsets, relocations, walk]

/-- `Stream.encode` in kernel-evaluable style: the list encoder, accepted by
`checkK` (`encodeK_eq`). -/
def encodeK (checked : Checked) : Except Error (Certified checked) := do
  let output ← (Encode.encodeK checked).mapError Error.encoder
  if accepted : checkK checked.program output = true then
    return ⟨output, check_sound ((checkK_eq checked.program output).symm.trans accepted)⟩
  else throw .invalidStream

/-- The kernel-style stream is `Stream.encode`'s: the same output, accepted
exactly when `checkIndexed` accepts it (both are `check`). -/
theorem encodeK_eq (checked : Checked) : encodeK checked = encode checked := by
  unfold encodeK encode
  rw [Encode.encodeK_eq]
  cases Encode.encode checked with
  | error e => rfl
  | ok output =>
    have same : checkK checked.program output = checkIndexed checked.program output := by
      rw [checkK_eq, checkIndexed_eq]
    simp only [Except.mapError, bind, Except.bind]
    by_cases accepted : checkIndexed checked.program output = true
    · rw [dite_eq_left (same.trans accepted), dite_eq_left accepted]
    · rw [dite_eq_right (by rw [same]; exact accepted), dite_eq_right accepted]

theorem scanl_getElem? (sizes : List Nat) {index : Nat} (bound : index ≤ sizes.length) :
    (sizes.scanl (· + ·) 0)[index]? = some (prefixSize sizes index) := by
  simp [List.getElem?_scanl, bound, prefixSize, List.sum_eq_foldl_nat]

end IxCC.X86.Stream
