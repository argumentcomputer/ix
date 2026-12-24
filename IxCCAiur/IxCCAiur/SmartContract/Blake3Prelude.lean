import IxCCAiur.SmartContract.Types
import Ix.Frontend

/-! # Certified BLAKE3-256 Smart-Contract Prelude (`IxCCAiur.SmartContract.Blake3Prelude`)

Pure, axiom-free `.ix` prelude source (`certifiedBlake3PreludeSrc`) elaborated once on top
of `certifiedPreludeElabEnv` (`seedPrelude := false`) for `PreludeMode.certifiedBlake3`,
together with the four pinned Ixon content addresses linking its core cryptographic
primitives to Ix's certified `Aiur.Library.Blake3` and `IxCCAiur.BytesPrimSpec` chips:

- `Digest8` (`mk (w0 w1 w2 w3 w4 w5 w6 w7 : Nat) : Digest8`): 8 little-endian 32-bit words
  matching `IxCCAiur.IxVM.Wire.DigestWords` and `BytesPrimLink.DigestWordsDesc`.
- `ByteList` (`nil | cons (b : Nat) (tl : ByteList)`): unboxed byte stream matching
  `CompressionIntrinsics.DataByteListSpec`.
- Pinned intrinsic-linked functions (implemented in pure `Nat`/`Bool` Lean matching
  `Blake3.Pure.digest` bit-for-bit so `IxCK` checks them with zero custom axioms):
  - `digestEq`    → `"ixvm.bytes.digest_words_eq"` (`BytesPrim::digest_words_eq`)
  - `hashLeaf33`  → `"blake3.hash_leaf33"` (`BytesPrim::blake3_hash_leaf33`)
  - `hashNode65`  → `"blake3.hash_node65"` (`BytesPrim::blake3_hash_node65`)
  - `blake3Words` → `"blake3.hash_words"` (`Blake3::hash` + `Blake3::pack_digest`)
- Standard derived pure-`.ix` helpers: `zeroDigest8`, `prependU32LE`, `prependU64LE`,
  `prependDigest8`, `hashCommitE1`, `hashDom2`, `hashDom4`, `hashDomDigest`, `merkleStep`.

Strictly 0/0 TCB-clean (zero `IxVM_A*` imports), zero `sorry`, zero `partial`, zero `unsafe`.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.SmartContract.Blake3Prelude

open IxCC.AiurBackend.SmartContract

/-- Pure `.ix` source text for `PreludeMode.certifiedBlake3`, elaborated once with
`seedPrelude := false` on top of `certifiedPreludeElabEnv`. Every function uses strictly
total structural recursion and core `Nat`/`Bool` operations (zero non-standard axioms). -/
def certifiedBlake3PreludeSrc : String :=
  "structure Digest8 : Type where\n" ++
  "  w0 : Nat\n" ++
  "  w1 : Nat\n" ++
  "  w2 : Nat\n" ++
  "  w3 : Nat\n" ++
  "  w4 : Nat\n" ++
  "  w5 : Nat\n" ++
  "  w6 : Nat\n" ++
  "  w7 : Nat\n" ++
  "\n" ++
  "inductive ByteList : Type\n" ++
  "| nil : ByteList\n" ++
  "| cons (b : Nat) (tl : ByteList) : ByteList\n" ++
  "\n" ++
  "structure B3Block16 : Type where\n" ++
  "  m0 : Nat\n" ++
  "  m1 : Nat\n" ++
  "  m2 : Nat\n" ++
  "  m3 : Nat\n" ++
  "  m4 : Nat\n" ++
  "  m5 : Nat\n" ++
  "  m6 : Nat\n" ++
  "  m7 : Nat\n" ++
  "  m8 : Nat\n" ++
  "  m9 : Nat\n" ++
  "  m10 : Nat\n" ++
  "  m11 : Nat\n" ++
  "  m12 : Nat\n" ++
  "  m13 : Nat\n" ++
  "  m14 : Nat\n" ++
  "  m15 : Nat\n" ++
  "\n" ++
  "structure B3Mix4 : Type where\n" ++
  "  a : Nat\n" ++
  "  b : Nat\n" ++
  "  c : Nat\n" ++
  "  d : Nat\n" ++
  "\n" ++
  "inductive B3CvStack : Type\n" ++
  "| nil : B3CvStack\n" ++
  "| cons (hd : Digest8) (tl : B3CvStack) : B3CvStack\n" ++
  "\n" ++
  "def b3ZeroBlock16 : B3Block16 :=\n" ++
  "  B3Block16.mk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0\n" ++
  "\n" ++
  "def b3Iv : Digest8 :=\n" ++
  "  Digest8.mk 1779033703 3144134277 1013904242 2773480762 1359893119 2600822924 528734635 1541459225\n" ++
  "\n" ++
  "def b3Add32 (a b : Nat) : Nat :=\n" ++
  "  Nat.mod (Nat.add a b) 4294967296\n" ++
  "\n" ++
  "def b3Rotr32 (w r l : Nat) : Nat :=\n" ++
  "  Nat.lor (Nat.shiftRight w r) (Nat.mod (Nat.shiftLeft w l) 4294967296)\n" ++
  "\n" ++
  "def b3MixHalf (a b c d x : Nat) (r1 l1 r2 l2 : Nat) : B3Mix4 :=\n" ++
  "  let a1 := b3Add32 (b3Add32 a b) x\n" ++
  "  let d1 := b3Rotr32 (Nat.xor d a1) r1 l1\n" ++
  "  let c1 := b3Add32 c d1\n" ++
  "  B3Mix4.mk a1 (b3Rotr32 (Nat.xor b c1) r2 l2) c1 d1\n" ++
  "\n" ++
  "def b3Mix4 (a b c d x y : Nat) : B3Mix4 :=\n" ++
  "  let h := b3MixHalf a b c d x 16 16 12 20\n" ++
  "  b3MixHalf h.a h.b h.c h.d y 8 24 7 25\n" ++
  "\n" ++
  "def b3RoundCols (s m : B3Block16) : B3Block16 :=\n" ++
  "  let c0 := b3Mix4 s.m0 s.m4 s.m8 s.m12 m.m0 m.m1\n" ++
  "  let c1 := b3Mix4 s.m1 s.m5 s.m9 s.m13 m.m2 m.m3\n" ++
  "  let c2 := b3Mix4 s.m2 s.m6 s.m10 s.m14 m.m4 m.m5\n" ++
  "  let c3 := b3Mix4 s.m3 s.m7 s.m11 s.m15 m.m6 m.m7\n" ++
  "  B3Block16.mk c0.a c1.a c2.a c3.a c0.b c1.b c2.b c3.b c0.c c1.c c2.c c3.c c0.d c1.d c2.d c3.d\n" ++
  "\n" ++
  "def b3RoundDiags (c m : B3Block16) : B3Block16 :=\n" ++
  "  let d0 := b3Mix4 c.m0 c.m5 c.m10 c.m15 m.m8 m.m9\n" ++
  "  let d1 := b3Mix4 c.m1 c.m6 c.m11 c.m12 m.m10 m.m11\n" ++
  "  let d2 := b3Mix4 c.m2 c.m7 c.m8 c.m13 m.m12 m.m13\n" ++
  "  let d3 := b3Mix4 c.m3 c.m4 c.m9 c.m14 m.m14 m.m15\n" ++
  "  B3Block16.mk d0.a d1.a d2.a d3.a d3.b d0.b d1.b d2.b d2.c d3.c d0.c d1.c d1.d d2.d d3.d d0.d\n" ++
  "\n" ++
  "def b3RoundNat (s m : B3Block16) : B3Block16 :=\n" ++
  "  b3RoundDiags (b3RoundCols s m) m\n" ++
  "\n" ++
  "def b3PermuteBlock (m : B3Block16) : B3Block16 :=\n" ++
  "  B3Block16.mk m.m2 m.m6 m.m3 m.m10 m.m7 m.m0 m.m4 m.m13 m.m1 m.m11 m.m12 m.m5 m.m9 m.m14 m.m15 m.m8\n" ++
  "\n" ++
  "def b3Mask32 (x : Nat) : Nat := Nat.mod x 4294967296\n" ++
  "\n" ++
  "def b3InitState (cv : Digest8) (counter blockLen flags : Nat) : B3Block16 :=\n" ++
  "  B3Block16.mk (b3Mask32 cv.w0) (b3Mask32 cv.w1) (b3Mask32 cv.w2) (b3Mask32 cv.w3) (b3Mask32 cv.w4) (b3Mask32 cv.w5) (b3Mask32 cv.w6) (b3Mask32 cv.w7) 1779033703 3144134277 1013904242 2773480762 (b3Mask32 counter) (b3Mask32 (Nat.div counter 4294967296)) (b3Mask32 blockLen) (b3Mask32 flags)\n" ++
  "\n" ++
  "inductive B3Fuel : Type\n" ++
  "| zero : B3Fuel\n" ++
  "| step (tag : Bool) (n : B3Fuel) : B3Fuel\n" ++
  "\n" ++
  "structure B3RoundState : Type where\n" ++
  "  s : B3Block16\n" ++
  "  m : B3Block16\n" ++
  "\n" ++
  "def b3Fuel7 : B3Fuel :=\n" ++
  "  B3Fuel.step Bool.true (B3Fuel.step Bool.true (B3Fuel.step Bool.true (B3Fuel.step Bool.true (B3Fuel.step Bool.true (B3Fuel.step Bool.true (B3Fuel.step Bool.true B3Fuel.zero))))))\n" ++
  "\n" ++
  "def b3RoundStep (st : B3RoundState) : B3RoundState :=\n" ++
  "  B3RoundState.mk (b3RoundNat st.s st.m) (b3PermuteBlock st.m)\n" ++
  "\n" ++
  "def b3Rounds (n : B3Fuel) (st : B3RoundState) : B3RoundState :=\n" ++
  "  @B3Fuel.rec (fun _ => B3RoundState) st (fun _ _ ih => b3RoundStep ih) n\n" ++
  "\n" ++
  "def b3CompressNat (cv : Digest8) (m : B3Block16) (counter blockLen flags : Nat) : Digest8 :=\n" ++
  "  let s7 := (b3Rounds b3Fuel7 (B3RoundState.mk (b3InitState cv counter blockLen flags) m)).s\n" ++
  "  Digest8.mk (Nat.xor s7.m0 s7.m8) (Nat.xor s7.m1 s7.m9) (Nat.xor s7.m2 s7.m10) (Nat.xor s7.m3 s7.m11) (Nat.xor s7.m4 s7.m12) (Nat.xor s7.m5 s7.m13) (Nat.xor s7.m6 s7.m14) (Nat.xor s7.m7 s7.m15)\n" ++
  "\n" ++
  "def b3ParentBlock (l r : Digest8) : B3Block16 :=\n" ++
  "  B3Block16.mk (b3Mask32 l.w0) (b3Mask32 l.w1) (b3Mask32 l.w2) (b3Mask32 l.w3) (b3Mask32 l.w4) (b3Mask32 l.w5) (b3Mask32 l.w6) (b3Mask32 l.w7) (b3Mask32 r.w0) (b3Mask32 r.w1) (b3Mask32 r.w2) (b3Mask32 r.w3) (b3Mask32 r.w4) (b3Mask32 r.w5) (b3Mask32 r.w6) (b3Mask32 r.w7)\n" ++
  "\n" ++
  "def b3ParentCV (left right : Digest8) : Digest8 :=\n" ++
  "  b3CompressNat b3Iv (b3ParentBlock left right) 0 64 4\n" ++
  "\n" ++
  "def b3ParentRootCV (left right : Digest8) : Digest8 :=\n" ++
  "  b3CompressNat b3Iv (b3ParentBlock left right) 0 64 12\n" ++
  "\n" ++
  "def b3SnocCv (x : Digest8) (s : B3CvStack) : B3CvStack :=\n" ++
  "  @B3CvStack.rec (fun _ => B3CvStack) (B3CvStack.cons x B3CvStack.nil) (fun hd _ ih => B3CvStack.cons hd ih) s\n" ++
  "\n" ++
  "def b3RevStack (s : B3CvStack) : B3CvStack :=\n" ++
  "  @B3CvStack.rec (fun _ => B3CvStack) B3CvStack.nil (fun hd _ ih => b3SnocCv hd ih) s\n" ++
  "\n" ++
  "structure B3MergeState : Type where\n" ++
  "  t : Nat\n" ++
  "  cv : Digest8\n" ++
  "  done : Bool\n" ++
  "  out : B3CvStack\n" ++
  "\n" ++
  "def b3MergeStep (left : Digest8) (st : B3MergeState) : B3MergeState :=\n" ++
  "  match st.done with\n" ++
  "  | Bool.true => B3MergeState.mk st.t st.cv Bool.true (B3CvStack.cons left st.out)\n" ++
  "  | Bool.false =>\n" ++
  "    match Nat.beq (Nat.mod st.t 2) 0 with\n" ++
  "    | Bool.true => B3MergeState.mk (Nat.div st.t 2) (b3ParentCV left st.cv) Bool.false st.out\n" ++
  "    | Bool.false => B3MergeState.mk st.t st.cv Bool.true (B3CvStack.cons left st.out)\n" ++
  "\n" ++
  "def b3MergeLoop (stack : B3CvStack) (t : Nat) (cv : Digest8) : B3CvStack :=\n" ++
  "  let init := B3MergeState.mk t cv Bool.false B3CvStack.nil\n" ++
  "  let fin := @B3CvStack.rec (fun _ => B3MergeState) init (fun left _ ih => b3MergeStep left ih) (b3RevStack stack)\n" ++
  "  B3CvStack.cons fin.cv (b3RevStack fin.out)\n" ++
  "\n" ++
  "def b3FinalizeRest (r : B3CvStack) (rightCV : Digest8) : Digest8 :=\n" ++
  "  @B3CvStack.rec (fun _ => Digest8) rightCV (fun left _ ih => b3ParentCV left ih) r\n" ++
  "\n" ++
  "def b3FinalizeStack (stack : B3CvStack) (lastCV : Digest8) : Digest8 :=\n" ++
  "  match b3RevStack stack with\n" ++
  "  | B3CvStack.nil => lastCV\n" ++
  "  | B3CvStack.cons bottom rest => b3ParentRootCV bottom (b3FinalizeRest rest lastCV)\n" ++
  "\n" ++
  "def b3StartFlag (blockNo : Nat) : Nat :=\n" ++
  "  match Nat.beq blockNo 0 with\n" ++
  "  | Bool.true => 1\n" ++
  "  | Bool.false => 0\n" ++
  "\n" ++
  "def b3FinishFinalBlock (blk : B3Block16) (len blockNo chunkCounter : Nat) (cv : Digest8) (stack : B3CvStack) : Digest8 :=\n" ++
  "  let startFlag := b3StartFlag blockNo\n" ++
  "  let flags := Nat.add startFlag 2\n" ++
  "  match stack with\n" ++
  "  | B3CvStack.nil => b3CompressNat cv blk 0 len (Nat.add flags 8)\n" ++
  "  | B3CvStack.cons _ _ =>\n" ++
  "    let lastCV := b3CompressNat cv blk chunkCounter len flags\n" ++
  "    b3FinalizeStack stack lastCV\n" ++
  "\n" ++
  "def b3AddBlockWord (b : B3Block16) (idx delta : Nat) : B3Block16 :=\n" ++
  "  match Nat.beq idx 0 with\n" ++
  "  | Bool.true => B3Block16.mk (Nat.add b.m0 delta) b.m1 b.m2 b.m3 b.m4 b.m5 b.m6 b.m7 b.m8 b.m9 b.m10 b.m11 b.m12 b.m13 b.m14 b.m15\n" ++
  "  | Bool.false => match Nat.beq idx 1 with\n" ++
  "  | Bool.true => B3Block16.mk b.m0 (Nat.add b.m1 delta) b.m2 b.m3 b.m4 b.m5 b.m6 b.m7 b.m8 b.m9 b.m10 b.m11 b.m12 b.m13 b.m14 b.m15\n" ++
  "  | Bool.false => match Nat.beq idx 2 with\n" ++
  "  | Bool.true => B3Block16.mk b.m0 b.m1 (Nat.add b.m2 delta) b.m3 b.m4 b.m5 b.m6 b.m7 b.m8 b.m9 b.m10 b.m11 b.m12 b.m13 b.m14 b.m15\n" ++
  "  | Bool.false => match Nat.beq idx 3 with\n" ++
  "  | Bool.true => B3Block16.mk b.m0 b.m1 b.m2 (Nat.add b.m3 delta) b.m4 b.m5 b.m6 b.m7 b.m8 b.m9 b.m10 b.m11 b.m12 b.m13 b.m14 b.m15\n" ++
  "  | Bool.false => match Nat.beq idx 4 with\n" ++
  "  | Bool.true => B3Block16.mk b.m0 b.m1 b.m2 b.m3 (Nat.add b.m4 delta) b.m5 b.m6 b.m7 b.m8 b.m9 b.m10 b.m11 b.m12 b.m13 b.m14 b.m15\n" ++
  "  | Bool.false => match Nat.beq idx 5 with\n" ++
  "  | Bool.true => B3Block16.mk b.m0 b.m1 b.m2 b.m3 b.m4 (Nat.add b.m5 delta) b.m6 b.m7 b.m8 b.m9 b.m10 b.m11 b.m12 b.m13 b.m14 b.m15\n" ++
  "  | Bool.false => match Nat.beq idx 6 with\n" ++
  "  | Bool.true => B3Block16.mk b.m0 b.m1 b.m2 b.m3 b.m4 b.m5 (Nat.add b.m6 delta) b.m7 b.m8 b.m9 b.m10 b.m11 b.m12 b.m13 b.m14 b.m15\n" ++
  "  | Bool.false => match Nat.beq idx 7 with\n" ++
  "  | Bool.true => B3Block16.mk b.m0 b.m1 b.m2 b.m3 b.m4 b.m5 b.m6 (Nat.add b.m7 delta) b.m8 b.m9 b.m10 b.m11 b.m12 b.m13 b.m14 b.m15\n" ++
  "  | Bool.false => match Nat.beq idx 8 with\n" ++
  "  | Bool.true => B3Block16.mk b.m0 b.m1 b.m2 b.m3 b.m4 b.m5 b.m6 b.m7 (Nat.add b.m8 delta) b.m9 b.m10 b.m11 b.m12 b.m13 b.m14 b.m15\n" ++
  "  | Bool.false => match Nat.beq idx 9 with\n" ++
  "  | Bool.true => B3Block16.mk b.m0 b.m1 b.m2 b.m3 b.m4 b.m5 b.m6 b.m7 b.m8 (Nat.add b.m9 delta) b.m10 b.m11 b.m12 b.m13 b.m14 b.m15\n" ++
  "  | Bool.false => match Nat.beq idx 10 with\n" ++
  "  | Bool.true => B3Block16.mk b.m0 b.m1 b.m2 b.m3 b.m4 b.m5 b.m6 b.m7 b.m8 b.m9 (Nat.add b.m10 delta) b.m11 b.m12 b.m13 b.m14 b.m15\n" ++
  "  | Bool.false => match Nat.beq idx 11 with\n" ++
  "  | Bool.true => B3Block16.mk b.m0 b.m1 b.m2 b.m3 b.m4 b.m5 b.m6 b.m7 b.m8 b.m9 b.m10 (Nat.add b.m11 delta) b.m12 b.m13 b.m14 b.m15\n" ++
  "  | Bool.false => match Nat.beq idx 12 with\n" ++
  "  | Bool.true => B3Block16.mk b.m0 b.m1 b.m2 b.m3 b.m4 b.m5 b.m6 b.m7 b.m8 b.m9 b.m10 b.m11 (Nat.add b.m12 delta) b.m13 b.m14 b.m15\n" ++
  "  | Bool.false => match Nat.beq idx 13 with\n" ++
  "  | Bool.true => B3Block16.mk b.m0 b.m1 b.m2 b.m3 b.m4 b.m5 b.m6 b.m7 b.m8 b.m9 b.m10 b.m11 b.m12 (Nat.add b.m13 delta) b.m14 b.m15\n" ++
  "  | Bool.false => match Nat.beq idx 14 with\n" ++
  "  | Bool.true => B3Block16.mk b.m0 b.m1 b.m2 b.m3 b.m4 b.m5 b.m6 b.m7 b.m8 b.m9 b.m10 b.m11 b.m12 b.m13 (Nat.add b.m14 delta) b.m15\n" ++
  "  | Bool.false => match Nat.beq idx 15 with\n" ++
  "  | Bool.true => B3Block16.mk b.m0 b.m1 b.m2 b.m3 b.m4 b.m5 b.m6 b.m7 b.m8 b.m9 b.m10 b.m11 b.m12 b.m13 b.m14 (Nat.add b.m15 delta)\n" ++
  "  | Bool.false => b\n" ++
  "\n" ++
  "def b3BytePosMult (bytePos : Nat) : Nat :=\n" ++
  "  match Nat.beq bytePos 0 with\n" ++
  "  | Bool.true => 1\n" ++
  "  | Bool.false => match Nat.beq bytePos 1 with\n" ++
  "  | Bool.true => 256\n" ++
  "  | Bool.false => match Nat.beq bytePos 2 with\n" ++
  "  | Bool.true => 65536\n" ++
  "  | Bool.false => 16777216\n" ++
  "\n" ++
  "def b3SnocByte (x : Nat) (bs : ByteList) : ByteList :=\n" ++
  "  @ByteList.rec (fun _ => ByteList) (ByteList.cons x ByteList.nil) (fun hd _ ih => ByteList.cons hd ih) bs\n" ++
  "\n" ++
  "def b3RevBytes (bs : ByteList) : ByteList :=\n" ++
  "  @ByteList.rec (fun _ => ByteList) ByteList.nil (fun hd _ ih => b3SnocByte hd ih) bs\n" ++
  "\n" ++
  "structure B3HashState : Type where\n" ++
  "  blockLen : Nat\n" ++
  "  blockNo : Nat\n" ++
  "  chunkCounter : Nat\n" ++
  "  cv : Digest8\n" ++
  "  blk : B3Block16\n" ++
  "  stack : B3CvStack\n" ++
  "\n" ++
  "def b3FlushIfFull (st : B3HashState) : B3HashState :=\n" ++
  "  match Nat.beq st.blockLen 64 with\n" ++
  "  | Bool.false => st\n" ++
  "  | Bool.true =>\n" ++
  "    match Nat.beq st.blockNo 15 with\n" ++
  "    | Bool.false =>\n" ++
  "      let flags := b3StartFlag st.blockNo\n" ++
  "      let nextCV := b3CompressNat st.cv st.blk st.chunkCounter 64 flags\n" ++
  "      B3HashState.mk 0 (Nat.add st.blockNo 1) st.chunkCounter nextCV b3ZeroBlock16 st.stack\n" ++
  "    | Bool.true =>\n" ++
  "      let chunkCV := b3CompressNat st.cv st.blk st.chunkCounter 64 2\n" ++
  "      let nextCounter := Nat.add st.chunkCounter 1\n" ++
  "      let nextStack := b3MergeLoop st.stack nextCounter chunkCV\n" ++
  "      B3HashState.mk 0 0 nextCounter b3Iv b3ZeroBlock16 nextStack\n" ++
  "\n" ++
  "def b3PushByte (b : Nat) (st0 : B3HashState) : B3HashState :=\n" ++
  "  let st := b3FlushIfFull st0\n" ++
  "  let wIdx := Nat.div st.blockLen 4\n" ++
  "  let bPos := Nat.mod st.blockLen 4\n" ++
  "  let delta := Nat.mul (b3BytePosMult bPos) (Nat.mod b 256)\n" ++
  "  let blk1 := b3AddBlockWord st.blk wIdx delta\n" ++
  "  B3HashState.mk (Nat.add st.blockLen 1) st.blockNo st.chunkCounter st.cv blk1 st.stack\n" ++
  "\n" ++
  "def b3HashRev (rbs : ByteList) : B3HashState :=\n" ++
  "  let init := B3HashState.mk 0 0 0 b3Iv b3ZeroBlock16 B3CvStack.nil\n" ++
  "  @ByteList.rec (fun _ => B3HashState) init (fun b _ ih => b3PushByte b ih) rbs\n" ++
  "\n" ++
  "def b3ShiftWord (prev next : Nat) : Nat :=\n" ++
  "  Nat.add (Nat.mod (Nat.div prev 16777216) 256) (Nat.mul 256 (Nat.mod next 16777216))\n" ++
  "\n" ++
  "def digestEq (a b : Digest8) : Bool :=\n" ++
  "  Bool.and (Nat.beq a.w0 b.w0) (Bool.and (Nat.beq a.w1 b.w1) (Bool.and (Nat.beq a.w2 b.w2) (Bool.and (Nat.beq a.w3 b.w3) (Bool.and (Nat.beq a.w4 b.w4) (Bool.and (Nat.beq a.w5 b.w5) (Bool.and (Nat.beq a.w6 b.w6) (Nat.beq a.w7 b.w7)))))))\n" ++
  "\n" ++
  "def b3Leaf33Block (d : Digest8) : B3Block16 :=\n" ++
  "  B3Block16.mk (Nat.mul 256 (Nat.mod d.w0 16777216)) (b3ShiftWord d.w0 d.w1) (b3ShiftWord d.w1 d.w2) (b3ShiftWord d.w2 d.w3) (b3ShiftWord d.w3 d.w4) (b3ShiftWord d.w4 d.w5) (b3ShiftWord d.w5 d.w6) (b3ShiftWord d.w6 d.w7) (Nat.mod (Nat.div d.w7 16777216) 256) 0 0 0 0 0 0 0\n" ++
  "\n" ++
  "def hashLeaf33 (d : Digest8) : Digest8 :=\n" ++
  "  b3CompressNat b3Iv (b3Leaf33Block d) 0 33 11\n" ++
  "\n" ++
  "def b3Node65Block0 (l r : Digest8) : B3Block16 :=\n" ++
  "  B3Block16.mk (Nat.add 1 (Nat.mul 256 (Nat.mod l.w0 16777216))) (b3ShiftWord l.w0 l.w1) (b3ShiftWord l.w1 l.w2) (b3ShiftWord l.w2 l.w3) (b3ShiftWord l.w3 l.w4) (b3ShiftWord l.w4 l.w5) (b3ShiftWord l.w5 l.w6) (b3ShiftWord l.w6 l.w7) (b3ShiftWord l.w7 r.w0) (b3ShiftWord r.w0 r.w1) (b3ShiftWord r.w1 r.w2) (b3ShiftWord r.w2 r.w3) (b3ShiftWord r.w3 r.w4) (b3ShiftWord r.w4 r.w5) (b3ShiftWord r.w5 r.w6) (b3ShiftWord r.w6 r.w7)\n" ++
  "\n" ++
  "def b3Node65Block1 (r : Digest8) : B3Block16 :=\n" ++
  "  B3Block16.mk (Nat.mod (Nat.div r.w7 16777216) 256) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0\n" ++
  "\n" ++
  "def hashNode65 (l r : Digest8) : Digest8 :=\n" ++
  "  b3CompressNat (b3CompressNat b3Iv (b3Node65Block0 l r) 0 64 1) (b3Node65Block1 r) 0 1 10\n" ++
  "\n" ++
  "def blake3Words (bs : ByteList) : Digest8 :=\n" ++
  "  let fin := b3HashRev (b3RevBytes bs)\n" ++
  "  b3FinishFinalBlock fin.blk fin.blockLen fin.blockNo fin.chunkCounter fin.cv fin.stack\n" ++
  "\n" ++
  "def zeroDigest8 : Digest8 :=\n" ++
  "  Digest8.mk 0 0 0 0 0 0 0 0\n" ++
  "\n" ++
  "def prependU32LE (x : Nat) (tl : ByteList) : ByteList :=\n" ++
  "  ByteList.cons (Nat.mod x 256) (ByteList.cons (Nat.mod (Nat.div x 256) 256) (ByteList.cons (Nat.mod (Nat.div x 65536) 256) (ByteList.cons (Nat.mod (Nat.div x 16777216) 256) tl)))\n" ++
  "\n" ++
  "def prependU64LE (x : Nat) (tl : ByteList) : ByteList :=\n" ++
  "  prependU32LE (Nat.mod x 4294967296) (prependU32LE (Nat.div x 4294967296) tl)\n" ++
  "\n" ++
  "def prependDigest8 (d : Digest8) (tl : ByteList) : ByteList :=\n" ++
  "  prependU32LE d.w0 (prependU32LE d.w1 (prependU32LE d.w2 (prependU32LE d.w3 (prependU32LE d.w4 (prependU32LE d.w5 (prependU32LE d.w6 (prependU32LE d.w7 tl)))))))\n" ++
  "\n" ++
  "def hashCommitE1 (salt val : Digest8) : Digest8 :=\n" ++
  "  blake3Words (ByteList.cons 225 (prependDigest8 salt (prependDigest8 val ByteList.nil)))\n" ++
  "\n" ++
  "def hashDom2 (dom w0 w1 : Nat) : Digest8 :=\n" ++
  "  blake3Words (ByteList.cons dom (prependU64LE w0 (prependU64LE w1 ByteList.nil)))\n" ++
  "\n" ++
  "def hashDom4 (dom w0 w1 w2 w3 : Nat) : Digest8 :=\n" ++
  "  blake3Words (ByteList.cons dom (prependU64LE w0 (prependU64LE w1 (prependU64LE w2 (prependU64LE w3 ByteList.nil)))))\n" ++
  "\n" ++
  "def hashDomDigest (dom : Nat) (d : Digest8) : Digest8 :=\n" ++
  "  blake3Words (ByteList.cons dom (prependDigest8 d ByteList.nil))\n" ++
  "\n" ++
  "def merkleStep (bit : Nat) (cur sib : Digest8) : Digest8 :=\n" ++
  "  match Nat.beq (Nat.mod bit 2) 0 with\n" ++
  "  | Bool.true => hashNode65 cur sib\n" ++
  "  | Bool.false => hashNode65 sib cur\n"

/-- Elaborate `certifiedBlake3PreludeSrc` once on top of `baseElabEnv` with `seedPrelude := false`
(strictly axiom-free). -/
def elaborateBlake3Prelude (baseElabEnv : Ix.Frontend.Elab.IxElabEnv) :
    Except String Ix.Frontend.Elab.IxElabEnv := do
  let (stx, _) ← Ix.Frontend.parseSource certifiedBlake3PreludeSrc "<blake3-prelude.ix>"
    Ix.Frontend.Parser.defaultParserEnv
  Ix.Frontend.Elab.elabModuleSyntax stx baseElabEnv false

/-- Names and target intrinsic directives of the 4 pinned BLAKE3 prelude primitives. -/
def blake3PreludeIntrinsicNames : List (String × String) :=
  [ ("digestEq", "ixvm.bytes.digest_words_eq")
  , ("hashLeaf33", "blake3.hash_leaf33")
  , ("hashNode65", "blake3.hash_node65")
  , ("blake3Words", "blake3.hash_words")
  ]

private def parsePinnedAddr (hex : String) : IxCC.Ixon.Address :=
  match hexAddr? hex with
  | some a => a
  | none => IxCC.Ixon.Address.ofFn (fun _ => 0)

/-- Pinned Ixon content address of `digestEq` (`"ixvm.bytes.digest_words_eq"`). -/
def digestEqAddr : IxCC.Ixon.Address :=
  parsePinnedAddr "f3f0a389d7d3adc6927643e0b6133e4af8d58611c01058ed6317fb1b65a1f482"

/-- Pinned Ixon content address of `hashLeaf33` (`"blake3.hash_leaf33"`). -/
def hashLeaf33Addr : IxCC.Ixon.Address :=
  parsePinnedAddr "46489c5225baf98e70aed34da85cd7468f234f5ea89d15bd231dba0f0b7993d4"

/-- Pinned Ixon content address of `hashNode65` (`"blake3.hash_node65"`). -/
def hashNode65Addr : IxCC.Ixon.Address :=
  parsePinnedAddr "b577055f9b1d39df961b279c7ba0fc88d713886683bc9f8bac0c3bf28144c1fc"

/-- Pinned Ixon content address of `blake3Words` (`"blake3.hash_words"`). -/
def blake3WordsAddr : IxCC.Ixon.Address :=
  parsePinnedAddr "467b6c60bb6711fcc44879976696a6c908b681e6d3444d37a14422064aaeb85b"

/-- Pinned `(address, intrinsicName)` pairs for `PreludeMode.certifiedBlake3`. -/
def blake3PreludeIntrinsicBindings : List (IxCC.Ixon.Address × String) :=
  [ (digestEqAddr, "ixvm.bytes.digest_words_eq")
  , (hashLeaf33Addr, "blake3.hash_leaf33")
  , (hashNode65Addr, "blake3.hash_node65")
  , (blake3WordsAddr, "blake3.hash_words")
  ]

/-- Base `CircuitSchedule` entries pinning the 4 BLAKE3 prelude primitives as non-inlined
intrinsics (`inline := .never`, `intrinsic := some ...`) so `IxCC`'s ANF inliner preserves
their call boundaries for `CompressionIntrinsics` and `BytesPrimLink`. -/
def blake3PreludeByAddress : List (IxCC.Ixon.Address × Schedule.FnSchedule) :=
  blake3PreludeIntrinsicBindings.map fun (addr, intr) =>
    (addr, { «inline» := .never, intrinsic := some intr })

/-- Resolve the effective `CircuitSchedule` for `opts`: appends `blake3PreludeByAddress`
whenever `opts.prelude` is `.certifiedBlake3`, while leaving caller overrides first so
explicit `opts.schedule.byAddress` entries take precedence. -/
def effectiveSchedule (opts : CompileOptions) : Schedule.CircuitSchedule :=
  match opts.prelude with
  | .certifiedBlake3 =>
    { opts.schedule with byAddress := opts.schedule.byAddress ++ blake3PreludeByAddress }
  | _ => opts.schedule

end IxCC.AiurBackend.SmartContract.Blake3Prelude
