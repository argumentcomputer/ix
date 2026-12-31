import IxVM_A.Obs.B2M16
import IxVM_A_Refinement.Ingress.B2M16Model
import IxVM_A_Refinement.Ingress.Blake2b512
import IxVM_A_Refinement.Ingress.AddressHash
import IxVM_A_Refinement.Lib.Bytes64
import Ix.IxVM_A.Refinement.Statement
import Ix.Cert.IxVMBridge.Digest
import Ix.Address.Pure

/-! # Full source-level refinement of `B2M16::*` on `IxVM.Refinement.Obs.W` (`IxVM_A.source.world`)

Proves end-to-end source-level refinement of every `B2M16::*` function reached from
`IxVM::verify_claim` on `IxVM_A.source.world` against `Cryptix.B2M16.root` and
`Address.b2m16Pure`, with zero `IxCC*` / `IxMP*` / `MultiStark*` / `Blake3World` imports,
zero hint-honesty assumptions, and zero `sorry` / `admit` / `axiom` / `native_decide`:

* Byte-stream & digest/address helpers: `Stream64`, `address_to_fields64_spec`,
  `digest64_bytes_spec`, `digest64_to_addr_spec`, `b2m16_pack_digest_spec`.
* Domain-separated initializers: `node_init_nonroot_refines`, `node_init_root_refines`,
  `leaf_init_refines`.
* Streaming block readers & chunk leaf compression: `take_word8_refines`,
  `take_words4_refines`, `take_block128_refines`, `take_chunk_blocks_refines`,
  `compress_chunk_blocks_refines`, `compressBlocksModel_eq_hashLeaf`.
* Merkle CV stack & streaming tree: `merge_stack_refines`, `fold_stack_refines`,
  `hash_chunks_refines_aux`.
* Headline specs: `b2m16_hash_spec`, `b2m16_bytes_to_addr_spec`, `b2m16_verify_spec`,
  `b2m16_verify_bytes_against_spec`.
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace IxVM.Refinement.Ingress

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM_A (F)
open IxVM.Refinement.Obs (W)
open IxVM.Refinement (byteStreamEnum Address64 addrTy64 RepAddress64 RepAddress64Ref
  addrCell64 addrCell64_type projectValue_addrCell64 packDigest digestValue)
open Cryptix.CertiBlake2b (Digest64 Block byteOrZero word64 bytesBlock pair64Block
  compress addCounter chainBlocks hashBlocksFrom hashWithInit hashWithSaltPersonal
  hashPair64WithInit hashPair64WithSaltPersonal DomainTag)
open Cryptix.B2M16 (chunkSize chunkCount chunkLen leafSalt nodeSalt hashLeaf hashNode)

local macro "find_loc64" : tactic =>
  `(tactic| repeat (first | exact obs_find_head_ix | apply obs_find_tail_ix (by decide)))

local macro "find_tail_ix" h:term : tactic =>
  `(tactic| repeat (first | exact $h | apply obs_find_tail_ix (by decide)))

/-! ## Heap loading, byte streams, and tuple/pattern helpers -/

theorem load_cell_ix {h : Heap F} {addr : Nat} {name ctor : String} {args : List (SourceValue F)}
    (cell : h[addr]? = some (.construct name ctor args)) :
    loadValue h (.ptr (.enum name) addr) = .ok (.construct name ctor args) := by
  simp [loadValue, cell]

theorem loadValue_snoc_ix (h : Heap F) (v : SourceValue F) :
    loadValue (h ++ [v]) (.ptr v.type h.length) = .ok v := by
  simp [loadValue]

theorem loadValue_extend_ix {h h' : Heap F} (ext : Heap.Extends h h') {p v : SourceValue F}
    (hl : loadValue h p = .ok v) : loadValue h' p = .ok v := by
  cases p with
  | ptr t a =>
    cases hc : h[a]? with
    | none => simp [loadValue, hc] at hl
    | some w =>
      have hw' := ext.getElem?_eq hc
      simp only [loadValue, hc] at hl
      simp only [loadValue, hw']
      exact hl
  | field _ | tuple _ | construct _ _ _ => simp [loadValue] at hl

/-- A byte stream (`Bytes::Stream = &Lists::Node<UInt8::U8>`) holding `bytes` in `h`. -/
abbrev Stream64 (h : Heap F) (bytes : List UInt8) (ptr : SourceValue F) : Prop :=
  Aiur.Library.Bytes.RepByteStream byteStreamEnum h bytes ptr

theorem Stream64.mono {h h' : Heap F} (ext : Heap.Extends h h') {bytes : List UInt8}
    {ptr : SourceValue F} (hs : Stream64 h bytes ptr) : Stream64 h' bytes ptr :=
  Aiur.Library.Bytes.repByteStream_heapMono₂ byteStreamEnum ext hs

theorem stream64_inv {h : Heap F} {bytes : List UInt8} {ptr v : SourceValue F}
    (hs : Stream64 h bytes ptr) (hl : loadValue h ptr = .ok v) :
    (bytes = [] ∧ v = .construct byteStreamEnum "Nil" []) ∨
    (∃ x xs tail, bytes = x :: xs ∧ v = .construct byteStreamEnum "Cons" [bv64 x, tail] ∧
      Stream64 h xs tail) := by
  cases hs with
  | nil cell =>
    rw [load_cell_ix cell] at hl
    cases hl
    exact .inl ⟨rfl, rfl⟩
  | cons cell headRep tailRep =>
    rw [load_cell_ix cell] at hl
    cases hl
    refine .inr ⟨_, _, _, rfl, ?_, tailRep⟩
    rw [headRep]

theorem stream64_nil_snoc (h : Heap F) :
    Stream64 (h ++ [.construct byteStreamEnum "Nil" []]) []
      (.ptr (.enum byteStreamEnum) h.length) :=
  .nil List.getElem?_concat_length

theorem stream64_cons_snoc {h : Heap F} {x : UInt8} {xs : List UInt8} {tail : SourceValue F}
    (hs : Stream64 h xs tail) :
    Stream64 (h ++ [.construct byteStreamEnum "Cons" [bv64 x, tail]]) (x :: xs)
      (.ptr (.enum byteStreamEnum) h.length) :=
  .cons List.getElem?_concat_length rfl (hs.mono (Heap.Extends.snoc h _))

theorem byteStream_ctor_ix :
    constructorName [] (.named "Lists::Node" [.field]) = byteStreamEnum := by
  decide +kernel

theorem byteStream_inst_ix :
    instanceName [] "Lists::Node" (some [.field]) = byteStreamEnum := by
  decide +kernel

private theorem obsLetTuple3_ix {locals : Environment F Nat}
    {x0 x1 x2 : String} {e body : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals (.letValue (.tuple [.bind x0, .bind x1, .bind x2]) e body)
      h r h' cs) :
    ∃ v0 v1 v2 hm c1 c2, ObsExpr W [] locals e h (.tuple [v0, v1, v2]) hm c1 ∧
      ObsExpr W [] ((x0, v0) :: (x1, v1) :: (x2, v2) :: locals) body hm r h' c2 := by
  obtain ⟨_, hm, _, c1, c2, de, hmt, db, -⟩ := d.letValue_inv
  obtain ⟨_, rfl, -, ml0⟩ := matchPattern_tuple_inv hmt
  obtain ⟨v0, _, _, _, rfl, mt0, ml1, rfl⟩ := matchListWith_cons_inv ml0
  obtain rfl := matchPattern_bind_inv mt0
  obtain ⟨v1, _, _, _, rfl, mt1, ml2, rfl⟩ := matchListWith_cons_inv ml1
  obtain rfl := matchPattern_bind_inv mt1
  obtain ⟨v2, _, _, _, rfl, mt2, ml3, rfl⟩ := matchListWith_cons_inv ml2
  obtain rfl := matchPattern_bind_inv mt2
  obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml3
  exact ⟨v0, v1, v2, hm, c1, c2, de, db⟩

private theorem matchConstruct2_bind_inv {ty : Aiur.Generic.Ty} {cn c c' n1 n2 : String}
    {heap : Heap F} {v1 v2 : SourceValue F} {w : Environment F Nat}
    (mt : W.matchPattern [] heap (.construct ty c' [.bind n1, .bind n2])
      (.construct cn c [v1, v2]) = .ok (some w)) :
    w = [(n1, v1), (n2, v2)] := by
  obtain ⟨_, hv, -, ml0⟩ := matchPattern_construct_inv mt
  obtain ⟨a, _, _, _, rfl, mta, ml1, rfl⟩ := matchListWith_cons_inv ml0
  obtain rfl := matchPattern_bind_inv mta
  obtain ⟨b, _, _, _, rfl, mtb, ml2, rfl⟩ := matchListWith_cons_inv ml1
  obtain rfl := matchPattern_bind_inv mtb
  obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml2
  simp only [Value.construct.injEq, List.cons.injEq, and_true] at hv
  rcases hv with ⟨-, -, rfl, rfl⟩
  rfl

private theorem matchConstruct3_bind_inv {ty : Aiur.Generic.Ty} {cn c c' n1 n2 n3 : String}
    {heap : Heap F} {v1 v2 v3 : SourceValue F} {w : Environment F Nat}
    (mt : W.matchPattern [] heap (.construct ty c' [.bind n1, .bind n2, .bind n3])
      (.construct cn c [v1, v2, v3]) = .ok (some w)) :
    w = [(n1, v1), (n2, v2), (n3, v3)] := by
  obtain ⟨_, hv, -, ml0⟩ := matchPattern_construct_inv mt
  obtain ⟨a, _, _, _, rfl, mta, ml1, rfl⟩ := matchListWith_cons_inv ml0
  obtain rfl := matchPattern_bind_inv mta
  obtain ⟨b, _, _, _, rfl, mtb, ml2, rfl⟩ := matchListWith_cons_inv ml1
  obtain rfl := matchPattern_bind_inv mtb
  obtain ⟨d, _, _, _, rfl, mtd, ml3, rfl⟩ := matchListWith_cons_inv ml2
  obtain rfl := matchPattern_bind_inv mtd
  obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml3
  simp only [Value.construct.injEq, List.cons.injEq, and_true] at hv
  rcases hv with ⟨-, -, rfl, rfl, rfl⟩
  rfl

private theorem obsMatchStream_ix {locals : Environment F Nat}
    {scr b l : String} {ptr : SourceValue F} {bytes : List UInt8}
    {eNil eCons : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (hscr : locals.find? (·.1 == scr) = some (scr, ptr))
    (hs : Stream64 h bytes ptr)
    (d : ObsExpr W [] locals
      (.matchValue (.load (.var scr))
        [(.construct (.named "Lists::Node" [.field]) "Nil" [], eNil),
         (.construct (.named "Lists::Node" [.field]) "Cons" [.bind b, .bind l], eCons)])
      h r h' cs) :
    (bytes = [] ∧ ∃ c', ObsExpr W [] locals eNil h r h' c') ∨
    (∃ x xs tail c', bytes = x :: xs ∧ Stream64 h xs tail ∧
      ObsExpr W [] ((b, bv64 x) :: (l, tail) :: locals) eCons h r h' c') := by
  obtain ⟨_, _, _, _, _, c2, dx, sel, db, -⟩ := d.matchValue_inv
  obtain ⟨_, dv, hl⟩ := dx.load_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix hscr dv
  rcases stream64_inv hs hl with ⟨rfl, rfl⟩ | ⟨x, xs, tail, rfl, rfl, htail⟩
  · rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨nm, -⟩
    · obtain ⟨_, _, -, ml0⟩ := matchPattern_construct_inv mt
      obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml0
      exact .inl ⟨rfl, c2, db⟩
    · rw [matchPattern_construct, byteStream_ctor_ix] at nm
      simp [matchListWith] at nm
  · rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨-, sel2⟩
    · rw [matchPattern_construct, byteStream_ctor_ix] at mt
      simp at mt
    · rcases selectArm_cons_inv sel2 with ⟨mt2, rfl⟩ | ⟨-, sel3⟩
      · obtain rfl := matchConstruct2_bind_inv mt2
        exact .inr ⟨x, xs, tail, c2, rfl, htail, db⟩
      · exact (selectArm_nil_inv sel3).elim

private theorem obsMatchStreamNilWild_ix {locals : Environment F Nat}
    {scr : String} {ptr : SourceValue F} {bytes : List UInt8}
    {eNil eOther : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (hscr : locals.find? (·.1 == scr) = some (scr, ptr))
    (hs : Stream64 h bytes ptr)
    (d : ObsExpr W [] locals
      (.matchValue (.load (.var scr))
        [(.construct (.named "Lists::Node" [.field]) "Nil" [], eNil),
         (.wildcard, eOther)])
      h r h' cs) :
    (bytes = [] ∧ ∃ c', ObsExpr W [] locals eNil h r h' c') ∨
    (bytes ≠ [] ∧ ∃ c', ObsExpr W [] locals eOther h r h' c') := by
  obtain ⟨_, _, _, _, _, c2, dx, sel, db, -⟩ := d.matchValue_inv
  obtain ⟨_, dv, hl⟩ := dx.load_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix hscr dv
  rcases stream64_inv hs hl with ⟨rfl, rfl⟩ | ⟨x, xs, _, rfl, rfl, -⟩
  · rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨nm, -⟩
    · obtain ⟨_, _, -, ml0⟩ := matchPattern_construct_inv mt
      obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml0
      exact .inl ⟨rfl, c2, db⟩
    · rw [matchPattern_construct, byteStream_ctor_ix] at nm
      simp [matchListWith] at nm
  · rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨-, sel2⟩
    · rw [matchPattern_construct, byteStream_ctor_ix] at mt
      simp at mt
    · obtain ⟨rfl, rfl⟩ := selectArm_wildcard_inv sel2
      exact .inr ⟨List.cons_ne_nil x xs, c2, db⟩

private theorem obsMatchEnum2_ix {locals : Environment F Nat}
    {enumName c1 c2 n1a n1b n2a n2b : String} {scr : Aiur.Generic.Expr F}
    {e1 e2 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals
      (.matchValue scr
        [(.construct (.named enumName []) c1 [.bind n1a, .bind n1b], e1),
         (.construct (.named enumName []) c2 [.bind n2a, .bind n2b], e2)])
      h r h' cs) :
    ∃ v hm cscr cb,
      ObsExpr W [] locals scr h v hm cscr ∧
      ((∃ a b, v = .construct enumName c1 [a, b] ∧
          ObsExpr W [] ((n1a, a) :: (n1b, b) :: locals) e1 hm r h' cb) ∨
       (∃ a b, v = .construct enumName c2 [a, b] ∧
          ObsExpr W [] ((n2a, a) :: (n2b, b) :: locals) e2 hm r h' cb)) := by
  obtain ⟨v, hm, _, _, cscr, cb, dscr, sel, db, -⟩ := d.matchValue_inv
  have hcn : constructorName [] (.named enumName []) = enumName := by
    rw [constructorName_named, instanceName_plain_some]
  rcases selectArm_cons_inv sel with ⟨mt1, rfl⟩ | ⟨-, sel2⟩
  · obtain ⟨_, hv, -, ml0⟩ := matchPattern_construct_inv mt1
    rw [hcn] at hv
    obtain ⟨a, _, _, _, rfl, mta, ml1, rfl⟩ := matchListWith_cons_inv ml0
    obtain rfl := matchPattern_bind_inv mta
    obtain ⟨b, _, _, _, rfl, mtb, ml2, rfl⟩ := matchListWith_cons_inv ml1
    obtain rfl := matchPattern_bind_inv mtb
    obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml2
    exact ⟨v, hm, cscr, cb, dscr, .inl ⟨a, b, hv, db⟩⟩
  · rcases selectArm_cons_inv sel2 with ⟨mt2, rfl⟩ | ⟨-, sel3⟩
    · obtain ⟨_, hv, -, ml0⟩ := matchPattern_construct_inv mt2
      rw [hcn] at hv
      obtain ⟨a, _, _, _, rfl, mta, ml1, rfl⟩ := matchListWith_cons_inv ml0
      obtain rfl := matchPattern_bind_inv mta
      obtain ⟨b, _, _, _, rfl, mtb, ml2, rfl⟩ := matchListWith_cons_inv ml1
      obtain rfl := matchPattern_bind_inv mtb
      obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml2
      exact ⟨v, hm, cscr, cb, dscr, .inr ⟨a, b, hv, db⟩⟩
    · exact (selectArm_nil_inv sel3).elim

/-! ## Digest bytes, `address_to_fields`, `digest64_bytes`, `digest64_to_addr`, and `pack_digest` -/

private theorem pushWord64_data_toList_ix (bytes : ByteArray) (w : UInt64) :
    (Cryptix.CertiBlake2b.pushWord64 bytes w).data.toList =
      bytes.data.toList ++
        [u64Byte w 0, u64Byte w 1, u64Byte w 2, u64Byte w 3,
         u64Byte w 4, u64Byte w 5, u64Byte w 6, u64Byte w 7] := by
  have hb0 : w.toUInt8 = u64Byte w 0 :=
    UInt8.toNat_inj.mp (by rw [UInt64.toNat_toUInt8, u64Byte_0])
  simp only [Cryptix.CertiBlake2b.pushWord64, ByteArray.push, Array.toList_push,
    List.append_assoc, List.cons_append, List.nil_append, hb0]
  rfl

theorem digest64_toBytes_toList (d : Digest64) :
    d.toBytes.data.toList =
      [u64Byte d.w0 0, u64Byte d.w0 1, u64Byte d.w0 2, u64Byte d.w0 3,
       u64Byte d.w0 4, u64Byte d.w0 5, u64Byte d.w0 6, u64Byte d.w0 7,
       u64Byte d.w1 0, u64Byte d.w1 1, u64Byte d.w1 2, u64Byte d.w1 3,
       u64Byte d.w1 4, u64Byte d.w1 5, u64Byte d.w1 6, u64Byte d.w1 7,
       u64Byte d.w2 0, u64Byte d.w2 1, u64Byte d.w2 2, u64Byte d.w2 3,
       u64Byte d.w2 4, u64Byte d.w2 5, u64Byte d.w2 6, u64Byte d.w2 7,
       u64Byte d.w3 0, u64Byte d.w3 1, u64Byte d.w3 2, u64Byte d.w3 3,
       u64Byte d.w3 4, u64Byte d.w3 5, u64Byte d.w3 6, u64Byte d.w3 7,
       u64Byte d.w4 0, u64Byte d.w4 1, u64Byte d.w4 2, u64Byte d.w4 3,
       u64Byte d.w4 4, u64Byte d.w4 5, u64Byte d.w4 6, u64Byte d.w4 7,
       u64Byte d.w5 0, u64Byte d.w5 1, u64Byte d.w5 2, u64Byte d.w5 3,
       u64Byte d.w5 4, u64Byte d.w5 5, u64Byte d.w5 6, u64Byte d.w5 7,
       u64Byte d.w6 0, u64Byte d.w6 1, u64Byte d.w6 2, u64Byte d.w6 3,
       u64Byte d.w6 4, u64Byte d.w6 5, u64Byte d.w6 6, u64Byte d.w6 7,
       u64Byte d.w7 0, u64Byte d.w7 1, u64Byte d.w7 2, u64Byte d.w7 3,
       u64Byte d.w7 4, u64Byte d.w7 5, u64Byte d.w7 6, u64Byte d.w7 7] := by
  have hempty : (ByteArray.emptyWithCapacity 64).data.toList = [] := rfl
  unfold Digest64.toBytes
  simp only [List.foldl_cons, List.foldl_nil, pushWord64_data_toList_ix, hempty,
    List.nil_append, List.cons_append]

theorem digest64ToVec_toList (d : Digest64) :
    (digest64ToVec d).toList = d.toBytes.data.toList := rfl

private theorem array_getD_eq_toList_getElem? {α : Type} (a : Array α) (k : Nat) (d : α) :
    a.getD k d = (a.toList[k]?).getD d := by
  cases a with
  | mk l =>
    unfold Array.getD
    by_cases hk : k < l.length
    · simp only [Array.size, hk, ↓reduceDIte, List.getElem?_eq_getElem hk, Option.getD_some]
      rfl
    · simp only [Array.size, hk, ↓reduceDIte, List.getElem?_eq_none (Nat.le_of_not_lt hk),
        Option.getD_none]

private def addrToFieldExprs (ks : List Nat) : List (Aiur.Generic.Expr F) :=
  ks.map fun k => .call "UInt8::to_field" (some []) [.index (.var "a") k]

private theorem obsAddrToFieldArgs_ix {x : SourceValue F} :
    ∀ (ks : List Nat) {h h' : Heap F} {vs : List (SourceValue F)} {cs : List (Call F)},
      ObsArgs W [] [("a", x)] (addrToFieldExprs ks) h vs h' cs →
      h' = h ∧ vs.length = ks.length ∧
        ∀ (j : Nat) (hj : j < ks.length), projectValue x (ks[j]'hj) = .ok (vs.getD j (.tuple []))
  | [], _, _, _, _, args => by
    obtain ⟨rfl, rfl, rfl⟩ := args.nil_inv
    exact ⟨rfl, rfl, fun j hj => by simp at hj⟩
  | k :: ks, _, _, _, _, args => by
    obtain ⟨v, vs', _, _, _, rfl, dv, arest, -⟩ := args.cons_inv
    obtain ⟨_, _, _, _, di, evc⟩ := obsCall1_ix dv
    obtain ⟨pr, rfl⟩ := obsIdx_ix obs_find_head_ix di
    obtain ⟨rfl, rfl⟩ := u8_toField_ix evc
    obtain ⟨rfl, hlen, hrest⟩ := obsAddrToFieldArgs_ix ks arest
    refine ⟨rfl, by simp [hlen], fun j hj => ?_⟩
    cases j with
    | zero => simpa using pr
    | succ j' => exact hrest j' (by simpa using hj)

/-- **`B2M16::address_to_fields`** reads the first 64 entries of its argument without
allocating. -/
theorem address_to_fields64_spec {x r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "B2M16::address_to_fields" [x] h r h' cs) :
    h' = h ∧ ∃ l : List (SourceValue F), r = .tuple l ∧
      ∀ i, i < 64 → projectValue x i = .ok (l.getD i (.tuple [])) := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.B2M16.address_to_fields.lookup
    (by simp [IxVM_A.B2M16.address_to_fields, ControlLower.hasControl]) ev
  simp only [IxVM_A.B2M16.address_to_fields, List.map, List.zip, List.zipWith] at d0
  obtain ⟨vs, args, rfl⟩ := d0.array_inv
  change ObsArgs W [] [("a", x)] (addrToFieldExprs (List.range 64)) h vs h' cs at args
  obtain ⟨rfl, _, hp⟩ := obsAddrToFieldArgs_ix (List.range 64) args
  refine ⟨rfl, vs, rfl, fun i hi => ?_⟩
  have hpi := hp i (by rw [List.length_range]; exact hi)
  rw [List.getElem_range] at hpi
  exact hpi

private theorem obsIdx8_ix {locals : Environment F Nat} {name : String} {w : UInt64}
    (hlook : locals.find? (·.1 == name) = some (name, u64W w))
    {rest : List (Aiur.Generic.Expr F)} {h h' : Heap F} {vs : List (SourceValue F)}
    {cs : List (Call F)}
    (args : ObsArgs W [] locals
      (.index (.var name) 0 :: .index (.var name) 1 :: .index (.var name) 2 ::
       .index (.var name) 3 :: .index (.var name) 4 :: .index (.var name) 5 ::
       .index (.var name) 6 :: .index (.var name) 7 :: rest) h vs h' cs) :
    ∃ vs' cs',
      vs = bv64 (u64Byte w 0) :: bv64 (u64Byte w 1) :: bv64 (u64Byte w 2) :: bv64 (u64Byte w 3) ::
           bv64 (u64Byte w 4) :: bv64 (u64Byte w 5) :: bv64 (u64Byte w 6) :: bv64 (u64Byte w 7) :: vs' ∧
      ObsArgs W [] locals rest h vs' h' cs' := by
  obtain ⟨_, _, _, _, _, rfl, d0, a1, -⟩ := args.cons_inv
  obtain ⟨p0, rfl⟩ := obsIdx_ix hlook d0; obtain rfl := ok_inj_ix ((proj_u64W_ix (w := w) (by decide)).symm.trans p0)
  obtain ⟨_, _, _, _, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨p1, rfl⟩ := obsIdx_ix hlook d1; obtain rfl := ok_inj_ix ((proj_u64W_ix (w := w) (by decide)).symm.trans p1)
  obtain ⟨_, _, _, _, _, rfl, d2, a3, -⟩ := a2.cons_inv
  obtain ⟨p2, rfl⟩ := obsIdx_ix hlook d2; obtain rfl := ok_inj_ix ((proj_u64W_ix (w := w) (by decide)).symm.trans p2)
  obtain ⟨_, _, _, _, _, rfl, d3, a4, -⟩ := a3.cons_inv
  obtain ⟨p3, rfl⟩ := obsIdx_ix hlook d3; obtain rfl := ok_inj_ix ((proj_u64W_ix (w := w) (by decide)).symm.trans p3)
  obtain ⟨_, _, _, _, _, rfl, d4, a5, -⟩ := a4.cons_inv
  obtain ⟨p4, rfl⟩ := obsIdx_ix hlook d4; obtain rfl := ok_inj_ix ((proj_u64W_ix (w := w) (by decide)).symm.trans p4)
  obtain ⟨_, _, _, _, _, rfl, d5, a6, -⟩ := a5.cons_inv
  obtain ⟨p5, rfl⟩ := obsIdx_ix hlook d5; obtain rfl := ok_inj_ix ((proj_u64W_ix (w := w) (by decide)).symm.trans p5)
  obtain ⟨_, _, _, _, _, rfl, d6, a7, -⟩ := a6.cons_inv
  obtain ⟨p6, rfl⟩ := obsIdx_ix hlook d6; obtain rfl := ok_inj_ix ((proj_u64W_ix (w := w) (by decide)).symm.trans p6)
  obtain ⟨_, vs', _, _, cs', rfl, d7, a8, -⟩ := a7.cons_inv
  obtain ⟨p7, rfl⟩ := obsIdx_ix hlook d7; obtain rfl := ok_inj_ix ((proj_u64W_ix (w := w) (by decide)).symm.trans p7)
  exact ⟨vs', cs', rfl, a8⟩

/-- **`B2M16::digest64_bytes`** lays out the 64 little-endian bytes of a `Digest64` as
`addrCell64 (digest64ToVec d)`. -/
theorem digest64_bytes_spec {d : Digest64} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "B2M16::digest64_bytes" [digest64V d] h r h' cs) :
    r = .tuple (addrCell64 (digest64ToVec d)) ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.B2M16.digest64_bytes.lookup
    (by simp [IxVM_A.B2M16.digest64_bytes, ControlLower.hasControl]) ev
  simp only [IxVM_A.B2M16.digest64_bytes, List.map, List.zip, List.zipWith] at d0
  obtain ⟨_, _, _, _, dw0, d1⟩ := obsLetBind_ix d0
  obtain ⟨p0, rfl⟩ := obsIdx_ix (by find_loc64) dw0; obtain rfl := ok_inj_ix ((proj_digest64V_ix d 0 (by decide)).symm.trans p0)
  obtain ⟨_, _, _, _, dw1, d2⟩ := obsLetBind_ix d1
  obtain ⟨p1, rfl⟩ := obsIdx_ix (by find_loc64) dw1; obtain rfl := ok_inj_ix ((proj_digest64V_ix d 1 (by decide)).symm.trans p1)
  obtain ⟨_, _, _, _, dw2, d3⟩ := obsLetBind_ix d2
  obtain ⟨p2, rfl⟩ := obsIdx_ix (by find_loc64) dw2; obtain rfl := ok_inj_ix ((proj_digest64V_ix d 2 (by decide)).symm.trans p2)
  obtain ⟨_, _, _, _, dw3, d4⟩ := obsLetBind_ix d3
  obtain ⟨p3, rfl⟩ := obsIdx_ix (by find_loc64) dw3; obtain rfl := ok_inj_ix ((proj_digest64V_ix d 3 (by decide)).symm.trans p3)
  obtain ⟨_, _, _, _, dw4, d5⟩ := obsLetBind_ix d4
  obtain ⟨p4, rfl⟩ := obsIdx_ix (by find_loc64) dw4; obtain rfl := ok_inj_ix ((proj_digest64V_ix d 4 (by decide)).symm.trans p4)
  obtain ⟨_, _, _, _, dw5, d6⟩ := obsLetBind_ix d5
  obtain ⟨p5, rfl⟩ := obsIdx_ix (by find_loc64) dw5; obtain rfl := ok_inj_ix ((proj_digest64V_ix d 5 (by decide)).symm.trans p5)
  obtain ⟨_, _, _, _, dw6, d7⟩ := obsLetBind_ix d6
  obtain ⟨p6, rfl⟩ := obsIdx_ix (by find_loc64) dw6; obtain rfl := ok_inj_ix ((proj_digest64V_ix d 6 (by decide)).symm.trans p6)
  obtain ⟨_, _, _, _, dw7, d8⟩ := obsLetBind_ix d7
  obtain ⟨p7, rfl⟩ := obsIdx_ix (by find_loc64) dw7; obtain rfl := ok_inj_ix ((proj_digest64V_ix d 7 (by decide)).symm.trans p7)
  obtain ⟨_, args, rfl⟩ := d8.array_inv
  obtain ⟨_, _, rfl, a1⟩ := obsIdx8_ix (by find_loc64) args
  obtain ⟨_, _, rfl, a2⟩ := obsIdx8_ix (by find_loc64) a1
  obtain ⟨_, _, rfl, a3⟩ := obsIdx8_ix (by find_loc64) a2
  obtain ⟨_, _, rfl, a4⟩ := obsIdx8_ix (by find_loc64) a3
  obtain ⟨_, _, rfl, a5⟩ := obsIdx8_ix (by find_loc64) a4
  obtain ⟨_, _, rfl, a6⟩ := obsIdx8_ix (by find_loc64) a5
  obtain ⟨_, _, rfl, a7⟩ := obsIdx8_ix (by find_loc64) a6
  obtain ⟨_, _, rfl, a8⟩ := obsIdx8_ix (by find_loc64) a7
  obtain ⟨rfl, rfl, rfl⟩ := a8.nil_inv
  refine ⟨?_, rfl⟩
  simp only [addrCell64, digest64ToVec_toList, digest64_toBytes_toList, List.map_cons,
    List.map_nil, bv64]
  rfl

/-- **`B2M16::digest64_to_addr`** allocates the 64-byte `Bytes::Address` cell for `d`. -/
theorem digest64_to_addr_spec {d : Digest64} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "B2M16::digest64_to_addr" [digest64V d] h r h' cs) :
    Heap.Extends h h' ∧ RepAddress64Ref addrTy64 h' (digest64ToVec d) r := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.B2M16.digest64_to_addr.lookup
    (by simp [IxVM_A.B2M16.digest64_to_addr, ControlLower.hasControl]) ev
  simp only [IxVM_A.B2M16.digest64_to_addr, List.map, List.zip, List.zipWith] at d0
  obtain ⟨_, h1, dc, rfl, rfl⟩ := d0.store_inv
  obtain ⟨_, hm, _, _, dv, evb⟩ := obsCall1_ix dc
  obtain ⟨rfl, heq1, rfl⟩ := obsVar_ix obs_find_head_ix dv
  obtain ⟨rfl, heq2⟩ := digest64_bytes_spec evb
  rw [heq2, heq1]
  refine ⟨Heap.Extends.snoc h _, h.length, .tuple (addrCell64 (digest64ToVec d)), ?_,
    List.getElem?_concat_length, rfl⟩
  rw [addrCell64_type]

/-- **`B2M16::pack_digest`** packs all 64 bytes (`0..63`) of a 64-byte `B2M16` digest into
sixteen little-endian `u32` Goldilocks fields matching `IxVM.Refinement.packDigest`. -/
theorem b2m16_pack_digest_spec {d : Digest64} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "B2M16::pack_digest" [digest64V d] h r h' cs) :
    r = digestValue (packDigest ⟨d.toBytes⟩) ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.B2M16.pack_digest.lookup
    (by simp [IxVM_A.B2M16.pack_digest, ControlLower.hasControl]) ev
  simp only [IxVM_A.B2M16.pack_digest, List.map, List.zip, List.zipWith] at d0
  obtain ⟨_, args, rfl⟩ := d0.array_inv
  obtain ⟨_, _, _, _, _, rfl, c0, a1, -⟩ := args.cons_inv
  obtain ⟨_, _, _, _, _, rfl, c1, a2, -⟩ := a1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, c2, a3, -⟩ := a2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, c3, a4, -⟩ := a3.cons_inv
  obtain ⟨_, _, _, _, _, rfl, c4, a5, -⟩ := a4.cons_inv
  obtain ⟨_, _, _, _, _, rfl, c5, a6, -⟩ := a5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, c6, a7, -⟩ := a6.cons_inv
  obtain ⟨_, _, _, _, _, rfl, c7, a8, -⟩ := a7.cons_inv
  obtain ⟨_, _, _, _, _, rfl, c8, a9, -⟩ := a8.cons_inv
  obtain ⟨_, _, _, _, _, rfl, c9, a10, -⟩ := a9.cons_inv
  obtain ⟨_, _, _, _, _, rfl, c10, a11, -⟩ := a10.cons_inv
  obtain ⟨_, _, _, _, _, rfl, c11, a12, -⟩ := a11.cons_inv
  obtain ⟨_, _, _, _, _, rfl, c12, a13, -⟩ := a12.cons_inv
  obtain ⟨_, _, _, _, _, rfl, c13, a14, -⟩ := a13.cons_inv
  obtain ⟨_, _, _, _, _, rfl, c14, a15, -⟩ := a14.cons_inv
  obtain ⟨_, _, _, _, _, rfl, c15, a16, -⟩ := a15.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a16.nil_inv
  obtain ⟨_, _, _, _, i0, ev0⟩ := obsCall1_ix c0
  obtain ⟨p0, rfl⟩ := obsIdx_ix obs_find_head_ix i0; obtain rfl := ok_inj_ix ((proj_digest64V_ix d 0 (by decide)).symm.trans p0)
  obtain ⟨rfl, rfl⟩ := lo32_refines ev0
  obtain ⟨_, _, _, _, i1, ev1⟩ := obsCall1_ix c1
  obtain ⟨p1, rfl⟩ := obsIdx_ix obs_find_head_ix i1; obtain rfl := ok_inj_ix ((proj_digest64V_ix d 0 (by decide)).symm.trans p1)
  obtain ⟨rfl, rfl⟩ := hi32_refines ev1
  obtain ⟨_, _, _, _, i2, ev2⟩ := obsCall1_ix c2
  obtain ⟨p2, rfl⟩ := obsIdx_ix obs_find_head_ix i2; obtain rfl := ok_inj_ix ((proj_digest64V_ix d 1 (by decide)).symm.trans p2)
  obtain ⟨rfl, rfl⟩ := lo32_refines ev2
  obtain ⟨_, _, _, _, i3, ev3⟩ := obsCall1_ix c3
  obtain ⟨p3, rfl⟩ := obsIdx_ix obs_find_head_ix i3; obtain rfl := ok_inj_ix ((proj_digest64V_ix d 1 (by decide)).symm.trans p3)
  obtain ⟨rfl, rfl⟩ := hi32_refines ev3
  obtain ⟨_, _, _, _, i4, ev4⟩ := obsCall1_ix c4
  obtain ⟨p4, rfl⟩ := obsIdx_ix obs_find_head_ix i4; obtain rfl := ok_inj_ix ((proj_digest64V_ix d 2 (by decide)).symm.trans p4)
  obtain ⟨rfl, rfl⟩ := lo32_refines ev4
  obtain ⟨_, _, _, _, i5, ev5⟩ := obsCall1_ix c5
  obtain ⟨p5, rfl⟩ := obsIdx_ix obs_find_head_ix i5; obtain rfl := ok_inj_ix ((proj_digest64V_ix d 2 (by decide)).symm.trans p5)
  obtain ⟨rfl, rfl⟩ := hi32_refines ev5
  obtain ⟨_, _, _, _, i6, ev6⟩ := obsCall1_ix c6
  obtain ⟨p6, rfl⟩ := obsIdx_ix obs_find_head_ix i6; obtain rfl := ok_inj_ix ((proj_digest64V_ix d 3 (by decide)).symm.trans p6)
  obtain ⟨rfl, rfl⟩ := lo32_refines ev6
  obtain ⟨_, _, _, _, i7, ev7⟩ := obsCall1_ix c7
  obtain ⟨p7, rfl⟩ := obsIdx_ix obs_find_head_ix i7; obtain rfl := ok_inj_ix ((proj_digest64V_ix d 3 (by decide)).symm.trans p7)
  obtain ⟨rfl, rfl⟩ := hi32_refines ev7
  obtain ⟨_, _, _, _, i8, ev8⟩ := obsCall1_ix c8
  obtain ⟨p8, rfl⟩ := obsIdx_ix obs_find_head_ix i8; obtain rfl := ok_inj_ix ((proj_digest64V_ix d 4 (by decide)).symm.trans p8)
  obtain ⟨rfl, rfl⟩ := lo32_refines ev8
  obtain ⟨_, _, _, _, i9, ev9⟩ := obsCall1_ix c9
  obtain ⟨p9, rfl⟩ := obsIdx_ix obs_find_head_ix i9; obtain rfl := ok_inj_ix ((proj_digest64V_ix d 4 (by decide)).symm.trans p9)
  obtain ⟨rfl, rfl⟩ := hi32_refines ev9
  obtain ⟨_, _, _, _, i10, ev10⟩ := obsCall1_ix c10
  obtain ⟨p10, rfl⟩ := obsIdx_ix obs_find_head_ix i10; obtain rfl := ok_inj_ix ((proj_digest64V_ix d 5 (by decide)).symm.trans p10)
  obtain ⟨rfl, rfl⟩ := lo32_refines ev10
  obtain ⟨_, _, _, _, i11, ev11⟩ := obsCall1_ix c11
  obtain ⟨p11, rfl⟩ := obsIdx_ix obs_find_head_ix i11; obtain rfl := ok_inj_ix ((proj_digest64V_ix d 5 (by decide)).symm.trans p11)
  obtain ⟨rfl, rfl⟩ := hi32_refines ev11
  obtain ⟨_, _, _, _, i12, ev12⟩ := obsCall1_ix c12
  obtain ⟨p12, rfl⟩ := obsIdx_ix obs_find_head_ix i12; obtain rfl := ok_inj_ix ((proj_digest64V_ix d 6 (by decide)).symm.trans p12)
  obtain ⟨rfl, rfl⟩ := lo32_refines ev12
  obtain ⟨_, _, _, _, i13, ev13⟩ := obsCall1_ix c13
  obtain ⟨p13, rfl⟩ := obsIdx_ix obs_find_head_ix i13; obtain rfl := ok_inj_ix ((proj_digest64V_ix d 6 (by decide)).symm.trans p13)
  obtain ⟨rfl, rfl⟩ := hi32_refines ev13
  obtain ⟨_, _, _, _, i14, ev14⟩ := obsCall1_ix c14
  obtain ⟨p14, rfl⟩ := obsIdx_ix obs_find_head_ix i14; obtain rfl := ok_inj_ix ((proj_digest64V_ix d 7 (by decide)).symm.trans p14)
  obtain ⟨rfl, rfl⟩ := lo32_refines ev14
  obtain ⟨_, _, _, _, i15, ev15⟩ := obsCall1_ix c15
  obtain ⟨p15, rfl⟩ := obsIdx_ix obs_find_head_ix i15; obtain rfl := ok_inj_ix ((proj_digest64V_ix d 7 (by decide)).symm.trans p15)
  obtain ⟨rfl, rfl⟩ := hi32_refines ev15
  refine ⟨?_, rfl⟩
  simp only [digestValue, packDigest, List.ofFn_succ, List.ofFn_zero, Fin.val_zero,
    Fin.val_succ, array_getD_eq_toList_getElem?, digest64_toBytes_toList,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    u64_lo32_toNat]
  rfl

/-! ## `B2M16::{node_init_nonroot, node_init_root, leaf_init}` -/

theorem node_init_nonroot_refines {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "B2M16::node_init_nonroot" [] h r h' cs) :
    r = digest64V (nodeInit64 false) ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.B2M16.node_init_nonroot.lookup
    (by simp [IxVM_A.B2M16.node_init_nonroot, ControlLower.hasControl]) ev
  simp only [IxVM_A.B2M16.node_init_nonroot, List.map, List.zip, List.zipWith] at d0
  obtain ⟨_, args, rfl⟩ := d0.array_inv
  obtain ⟨_, _, _, _, _, rfl, dw0, a1, -⟩ := args.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dw1, a2, -⟩ := a1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dw2, a3, -⟩ := a2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dw3, a4, -⟩ := a3.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dw4, a5, -⟩ := a4.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dw5, a6, -⟩ := a5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dw6, a7, -⟩ := a6.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dw7, a8, -⟩ := a7.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a8.nil_inv
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 72) (b1 := 201) (b2 := 189) (b3 := 242)
    (b4 := 103) (b5 := 230) (b6 := 9) (b7 := 106) (w := (nodeInit64 false).w0)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by decide) dw0
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 59) (b1 := 167) (b2 := 202) (b3 := 132)
    (b4 := 133) (b5 := 174) (b6 := 103) (b7 := 187) (w := (nodeInit64 false).w1)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by decide) dw1
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 43) (b1 := 248) (b2 := 148) (b3 := 254)
    (b4 := 114) (b5 := 243) (b6 := 110) (b7 := 60) (w := (nodeInit64 false).w2)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by decide) dw2
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 241) (b1 := 54) (b2 := 29) (b3 := 95)
    (b4 := 58) (b5 := 245) (b6 := 79) (b7 := 165) (w := (nodeInit64 false).w3)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by decide) dw3
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 209) (b1 := 130) (b2 := 230) (b3 := 173)
    (b4 := 127) (b5 := 82) (b6 := 14) (b7 := 81) (w := (nodeInit64 false).w4)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by decide) dw4
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 31) (b1 := 108) (b2 := 62) (b3 := 43)
    (b4 := 140) (b5 := 104) (b6 := 5) (b7 := 155) (w := (nodeInit64 false).w5)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by decide) dw5
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 2) (b1 := 197) (b2 := 110) (b3 := 153)
    (b4 := 153) (b5 := 180) (b6 := 172) (b7 := 113) (w := (nodeInit64 false).w6)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by decide) dw6
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 22) (b1 := 69) (b2 := 27) (b3 := 60)
    (b4 := 111) (b5 := 252) (b6 := 224) (b7 := 91) (w := (nodeInit64 false).w7)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by decide) dw7
  exact ⟨rfl, rfl⟩

theorem node_init_root_refines {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "B2M16::node_init_root" [] h r h' cs) :
    r = digest64V (nodeInit64 true) ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.B2M16.node_init_root.lookup
    (by simp [IxVM_A.B2M16.node_init_root, ControlLower.hasControl]) ev
  simp only [IxVM_A.B2M16.node_init_root, List.map, List.zip, List.zipWith] at d0
  obtain ⟨_, args, rfl⟩ := d0.array_inv
  obtain ⟨_, _, _, _, _, rfl, dw0, a1, -⟩ := args.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dw1, a2, -⟩ := a1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dw2, a3, -⟩ := a2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dw3, a4, -⟩ := a3.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dw4, a5, -⟩ := a4.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dw5, a6, -⟩ := a5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dw6, a7, -⟩ := a6.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dw7, a8, -⟩ := a7.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a8.nil_inv
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 72) (b1 := 201) (b2 := 189) (b3 := 242)
    (b4 := 103) (b5 := 230) (b6 := 9) (b7 := 106) (w := (nodeInit64 true).w0)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by decide) dw0
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 59) (b1 := 167) (b2 := 202) (b3 := 132)
    (b4 := 133) (b5 := 174) (b6 := 103) (b7 := 187) (w := (nodeInit64 true).w1)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by decide) dw1
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 43) (b1 := 248) (b2 := 148) (b3 := 254)
    (b4 := 114) (b5 := 243) (b6 := 110) (b7 := 60) (w := (nodeInit64 true).w2)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by decide) dw2
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 241) (b1 := 54) (b2 := 29) (b3 := 95)
    (b4 := 58) (b5 := 245) (b6 := 79) (b7 := 165) (w := (nodeInit64 true).w3)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by decide) dw3
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 208) (b1 := 130) (b2 := 230) (b3 := 173)
    (b4 := 127) (b5 := 82) (b6 := 14) (b7 := 81) (w := (nodeInit64 true).w4)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by decide) dw4
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 31) (b1 := 108) (b2 := 62) (b3 := 43)
    (b4 := 140) (b5 := 104) (b6 := 5) (b7 := 155) (w := (nodeInit64 true).w5)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by decide) dw5
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 2) (b1 := 197) (b2 := 110) (b3 := 153)
    (b4 := 153) (b5 := 180) (b6 := 172) (b7 := 113) (w := (nodeInit64 true).w6)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by decide) dw6
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 22) (b1 := 69) (b2 := 27) (b3 := 60)
    (b4 := 111) (b5 := 252) (b6 := 224) (b7 := 91) (w := (nodeInit64 true).w7)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by decide) dw7
  exact ⟨rfl, rfl⟩

private theorem leaf_init_h5_eq (len : Nat) (hlen : len ≤ 16384) (isRoot : Bool) :
    u64OfBytes
      ((31 : UInt8) ^^^ u64Byte len.toUInt64 0)
      ((108 : UInt8) ^^^ u64Byte len.toUInt64 1)
      62 43 (if isRoot then 141 else 140) 104 5 155 =
      0x9b05688c2b3e6c1f ^^^ (len.toUInt32.toNat.toUInt64 + if isRoot then 4294967296 else 0) := by
  set saltW : UInt64 := len.toUInt32.toNat.toUInt64 + if isRoot then 4294967296 else 0
  have hlen32 : len.toUInt32.toNat = len := by
    simp only [Nat.toUInt32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hlen64 : len.toUInt64.toNat = len := by
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hsalt_nat : saltW.toNat = len + if isRoot then 4294967296 else 0 := by
    change (len.toUInt32.toNat.toUInt64 + if isRoot then 4294967296 else 0).toNat = _
    rw [hlen32, UInt64.toNat_add, hlen64]
    cases isRoot
    · simp only [Bool.false_eq_true, ↓reduceIte, show (0 : UInt64).toNat = 0 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    · simp only [↓reduceIte, show (4294967296 : UInt64).toNat = 4294967296 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
  have hs0 : u64Byte saltW 0 = u64Byte len.toUInt64 0 := by
    apply UInt8.toNat_inj.mp
    rw [u64Byte_0, u64Byte_0, hsalt_nat, hlen64]
    cases isRoot
    · simp
    · simp; omega
  have hs1 : u64Byte saltW 1 = u64Byte len.toUInt64 1 := by
    apply UInt8.toNat_inj.mp
    rw [u64Byte_1, u64Byte_1, hsalt_nat, hlen64]
    cases isRoot
    · simp
    · simp; omega
  have hs2 : u64Byte saltW 2 = 0 :=
    UInt8.toNat_inj.mp (by rw [u64Byte_2, hsalt_nat]; cases isRoot <;> simp <;> omega)
  have hs3 : u64Byte saltW 3 = 0 :=
    UInt8.toNat_inj.mp (by rw [u64Byte_3, hsalt_nat]; cases isRoot <;> simp <;> omega)
  have hs4 : u64Byte saltW 4 = if isRoot then 1 else 0 :=
    UInt8.toNat_inj.mp (by rw [u64Byte_4, hsalt_nat]; cases isRoot <;> simp <;> omega)
  have hs5 : u64Byte saltW 5 = 0 :=
    UInt8.toNat_inj.mp (by rw [u64Byte_5, hsalt_nat]; cases isRoot <;> simp <;> omega)
  have hs6 : u64Byte saltW 6 = 0 :=
    UInt8.toNat_inj.mp (by rw [u64Byte_6, hsalt_nat]; cases isRoot <;> simp <;> omega)
  have hs7 : u64Byte saltW 7 = 0 :=
    UInt8.toNat_inj.mp (by rw [u64Byte_7, hsalt_nat]; cases isRoot <;> simp <;> omega)
  have hb0 : u64Byte (0x9b05688c2b3e6c1f : UInt64) 0 = 31 := by decide
  have hb1 : u64Byte (0x9b05688c2b3e6c1f : UInt64) 1 = 108 := by decide
  have hb2 : u64Byte (0x9b05688c2b3e6c1f : UInt64) 2 = 62 := by decide
  have hb3 : u64Byte (0x9b05688c2b3e6c1f : UInt64) 3 = 43 := by decide
  have hb4 : u64Byte (0x9b05688c2b3e6c1f : UInt64) 4 = 140 := by decide
  have hb5 : u64Byte (0x9b05688c2b3e6c1f : UInt64) 5 = 104 := by decide
  have hb6 : u64Byte (0x9b05688c2b3e6c1f : UInt64) 6 = 5 := by decide
  have hb7 : u64Byte (0x9b05688c2b3e6c1f : UInt64) 7 = 155 := by decide
  rw [← u64_xor_bytes 0x9b05688c2b3e6c1f saltW, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7,
    hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
  cases isRoot <;> rfl

theorem leaf_init_refines {chunkIdx : UInt64} {len : Nat} (hlen : len ≤ 16384)
    {isRoot : Bool} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "B2M16::leaf_init"
      [u64W chunkIdx, u64W len.toUInt64, .field (if isRoot then 1 else 0)] h r h' cs) :
    r = digest64V (leafInit64 chunkIdx len.toUInt32 isRoot) ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.B2M16.leaf_init.lookup
    (by simp [IxVM_A.B2M16.leaf_init, ControlLower.hasControl]) ev
  simp only [IxVM_A.B2M16.leaf_init, List.map, List.zip, List.zipWith] at d0
  -- h4
  obtain ⟨_, _, _, _, dh4, d1⟩ := obsLetBind_ix d0
  obtain ⟨_, _, _, _, _, _, _, dc4, dvidx, evx4⟩ := obsCall2_ix dh4
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 209) (b1 := 130) (b2 := 230) (b3 := 173)
    (b4 := 127) (b5 := 82) (b6 := 14) (b7 := 81) (w := 0x510e527fade682d1)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by decide) dc4
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dvidx
  obtain ⟨rfl, rfl⟩ := u64_xor_refines evx4
  -- h5_b4
  obtain ⟨b4v, hb4h, _, _, db4, d2⟩ := obsLetBind_ix d1
  obtain ⟨_, h_b4, _, _, _, _, dsc, sel, dbr, -⟩ := db4.matchValue_inv
  obtain ⟨rfl, heq_hb4, rfl⟩ := obsVar_ix (by find_loc64) dsc
  have hb4_eq : b4v = bv64 (if isRoot then 141 else 140) ∧ hb4h = h_b4 := by
    cases isRoot
    · simp only [Bool.false_eq_true, ↓reduceIte] at sel ⊢
      rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨nm, -⟩
      · simp only [matchPattern_literal, ↓reduceIte, Except.ok.injEq, Option.some.injEq] at mt
        subst mt
        exact obsGlobal_u8_ix (b := 140) (eq_of_isLiteral (by decide +kernel)) dbr
      · simp only [matchPattern_literal, ↓reduceIte, Except.ok.injEq, reduceCtorEq] at nm
    · simp only [↓reduceIte] at sel ⊢
      rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨-, sel2⟩
      · simp only [matchPattern_literal, zero_ne_one, ↓reduceIte, Except.ok.injEq,
          reduceCtorEq] at mt
      · obtain ⟨rfl, rfl⟩ := selectArm_wildcard_inv sel2
        exact obsGlobal_u8_ix (b := 141) (eq_of_isLiteral (by decide +kernel)) dbr
  rcases hb4_eq with ⟨rfl, rfl⟩
  obtain rfl := heq_hb4
  -- h5
  obtain ⟨_, _, _, _, dh5, d3⟩ := obsLetBind_ix d2
  obtain ⟨_, args5, rfl⟩ := dh5.array_inv
  obtain ⟨_, _, _, _, _, rfl, e0, a1, -⟩ := args5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, e1, a2, -⟩ := a1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, e2, a3, -⟩ := a2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, e3, a4, -⟩ := a3.cons_inv
  obtain ⟨_, _, _, _, _, rfl, e4, a5, -⟩ := a4.cons_inv
  obtain ⟨_, _, _, _, _, rfl, e5, a6, -⟩ := a5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, e6, a7, -⟩ := a6.cons_inv
  obtain ⟨_, _, _, _, _, rfl, e7, a8, -⟩ := a7.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a8.nil_inv
  obtain ⟨_, _, _, _, _, _, _, g0, i0, ev0⟩ := obsCall2_ix e0
  obtain ⟨rfl, rfl⟩ := obsGlobal_u8_ix (b := 31) (eq_of_isLiteral (by decide +kernel)) g0
  obtain ⟨p0, rfl⟩ := obsIdx_ix (by find_loc64) i0
  obtain rfl := ok_inj_ix ((proj_u64W_ix (w := len.toUInt64) (by decide)).symm.trans p0)
  obtain ⟨rfl, rfl⟩ := u8_xor_ix ev0
  obtain ⟨_, _, _, _, _, _, _, g1, i1, ev1⟩ := obsCall2_ix e1
  obtain ⟨rfl, rfl⟩ := obsGlobal_u8_ix (b := 108) (eq_of_isLiteral (by decide +kernel)) g1
  obtain ⟨p1, rfl⟩ := obsIdx_ix (by find_loc64) i1
  obtain rfl := ok_inj_ix ((proj_u64W_ix (w := len.toUInt64) (by decide)).symm.trans p1)
  obtain ⟨rfl, rfl⟩ := u8_xor_ix ev1
  obtain ⟨rfl, rfl⟩ := obsGlobal_u8_ix (b := 62) (eq_of_isLiteral (by decide +kernel)) e2
  obtain ⟨rfl, rfl⟩ := obsGlobal_u8_ix (b := 43) (eq_of_isLiteral (by decide +kernel)) e3
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix e4
  obtain ⟨rfl, rfl⟩ := obsGlobal_u8_ix (b := 104) (eq_of_isLiteral (by decide +kernel)) e5
  obtain ⟨rfl, rfl⟩ := obsGlobal_u8_ix (b := 5) (eq_of_isLiteral (by decide +kernel)) e6
  obtain ⟨rfl, rfl⟩ := obsGlobal_u8_ix (b := 155) (eq_of_isLiteral (by decide +kernel)) e7
  have hh5 : (.tuple [bv64 ((31 : UInt8) ^^^ u64Byte len.toUInt64 0),
      bv64 ((108 : UInt8) ^^^ u64Byte len.toUInt64 1),
      bv64 62, bv64 43, bv64 (if isRoot then 141 else 140),
      bv64 104, bv64 5, bv64 155] : SourceValue F) =
      u64W (leafInit64 chunkIdx len.toUInt32 isRoot).w5 := by
    rw [← u64W_ofBytes, leaf_init_h5_eq len hlen isRoot]
    rfl
  rw [hh5] at d3
  -- final 8-word array
  obtain ⟨_, fargs, rfl⟩ := d3.array_inv
  obtain ⟨_, _, _, _, _, rfl, dw0, fa1, -⟩ := fargs.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dw1, fa2, -⟩ := fa1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dw2, fa3, -⟩ := fa2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dw3, fa4, -⟩ := fa3.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dw4, fa5, -⟩ := fa4.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dw5, fa6, -⟩ := fa5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dw6, fa7, -⟩ := fa6.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dw7, fa8, -⟩ := fa7.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := fa8.nil_inv
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 72) (b1 := 201) (b2 := 189) (b3 := 242)
    (b4 := 103) (b5 := 230) (b6 := 9) (b7 := 106) (w := (leafInit64 chunkIdx len.toUInt32 isRoot).w0)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by simp only [leafInit64]; decide) dw0
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 59) (b1 := 167) (b2 := 202) (b3 := 132)
    (b4 := 133) (b5 := 174) (b6 := 103) (b7 := 187) (w := (leafInit64 chunkIdx len.toUInt32 isRoot).w1)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by simp only [leafInit64]; decide) dw1
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 43) (b1 := 248) (b2 := 148) (b3 := 254)
    (b4 := 114) (b5 := 243) (b6 := 110) (b7 := 60) (w := (leafInit64 chunkIdx len.toUInt32 isRoot).w2)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by simp only [leafInit64]; decide) dw2
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 241) (b1 := 54) (b2 := 29) (b3 := 95)
    (b4 := 58) (b5 := 245) (b6 := 79) (b7 := 165) (w := (leafInit64 chunkIdx len.toUInt32 isRoot).w3)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by simp only [leafInit64]; decide) dw3
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dw4
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dw5
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 2) (b1 := 197) (b2 := 110) (b3 := 153)
    (b4 := 153) (b5 := 180) (b6 := 172) (b7 := 115) (w := (leafInit64 chunkIdx len.toUInt32 isRoot).w6)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by simp only [leafInit64]; decide) dw6
  obtain ⟨rfl, rfl⟩ := obsConstU64_ix (b0 := 28) (b1 := 64) (b2 := 24) (b3 := 60)
    (b4 := 111) (b5 := 252) (b6 := 224) (b7 := 91) (w := (leafInit64 chunkIdx len.toUInt32 isRoot).w7)
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel))
    (eq_of_isLiteral (by decide +kernel)) (eq_of_isLiteral (by decide +kernel)) (by simp only [leafInit64]; decide) dw7
  exact ⟨rfl, rfl⟩

/-! ## Streaming readers: `take_word8`, `take_words4`, `take_block128` -/

/-- Little-endian 64-bit word from the prefix of a byte list, zero-padded past the end. -/
def word64_of_list (bs : List UInt8) : UInt64 :=
  word64 ⟨bs.toArray⟩ 0

theorem word64_of_list_eq (bs : List UInt8) :
    word64_of_list bs =
      u64OfBytes (bs[0]?.getD 0) (bs[1]?.getD 0) (bs[2]?.getD 0) (bs[3]?.getD 0)
                 (bs[4]?.getD 0) (bs[5]?.getD 0) (bs[6]?.getD 0) (bs[7]?.getD 0) := by
  apply UInt64.toNat_inj.mp
  unfold word64_of_list
  rw [word64_toNat_eq_b2m, u64OfBytes_toNat]
  simp only [byteOrZero_mk_b2m, Nat.zero_add]
  omega

theorem word64_of_list_nil : word64_of_list [] = 0 := by
  rw [word64_of_list_eq]; decide

theorem word64_drop_eq (bs : List UInt8) (k : Nat) :
    word64 ⟨bs.toArray⟩ k = word64_of_list (bs.drop k) := by
  apply UInt64.toNat_inj.mp
  unfold word64_of_list
  rw [word64_toNat_eq_b2m, word64_toNat_eq_b2m]
  simp only [byteOrZero_mk_b2m, Nat.zero_add, List.getElem?_drop, Nat.add_zero]

theorem word64_of_list_drop_of_le {bs : List UInt8} {k : Nat} (hk : bs.length ≤ k) :
    word64_of_list (bs.drop k) = 0 := by
  rw [List.drop_eq_nil_of_le hk, word64_of_list_nil]

/-- Helper: evaluates an 8-element array of byte variables `[n0, ..., n7]` into a `U64`. -/
private theorem obsWord8Vars_ix {locals : Environment F Nat}
    {n0 n1 n2 n3 n4 n5 n6 n7 : String} {b0 b1 b2 b3 b4 b5 b6 b7 : UInt8}
    (h0 : locals.find? (·.1 == n0) = some (n0, bv64 b0))
    (h1 : locals.find? (·.1 == n1) = some (n1, bv64 b1))
    (h2 : locals.find? (·.1 == n2) = some (n2, bv64 b2))
    (h3 : locals.find? (·.1 == n3) = some (n3, bv64 b3))
    (h4 : locals.find? (·.1 == n4) = some (n4, bv64 b4))
    (h5 : locals.find? (·.1 == n5) = some (n5, bv64 b5))
    (h6 : locals.find? (·.1 == n6) = some (n6, bv64 b6))
    (h7 : locals.find? (·.1 == n7) = some (n7, bv64 b7))
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals
      (.array [.var n0, .var n1, .var n2, .var n3, .var n4, .var n5, .var n6, .var n7])
      h r h' cs) :
    r = u64W (u64OfBytes b0 b1 b2 b3 b4 b5 b6 b7) ∧ h' = h := by
  obtain ⟨rfl, rfl⟩ := obsArray8_vars_ix h0 h1 h2 h3 h4 h5 h6 h7 d
  exact ⟨by rw [← u64W_ofBytes], rfl⟩

private theorem obsWord16Short_ix {locals : Environment F Nat}
    {e0 e1 : Aiur.Generic.Expr F} {k : Nat} {w0 w1 : UInt64}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals
      (.construct "B2M16::Word16Read" (some []) "Short" [e0, e1, .literal (k : F)]) h r h' cs)
    (he0 : ∀ r0 h0 c0, ObsExpr W [] locals e0 h r0 h0 c0 → r0 = u64W w0 ∧ h0 = h)
    (he1 : ∀ r1 h1 c1, ObsExpr W [] locals e1 h r1 h1 c1 → r1 = u64W w1 ∧ h1 = h) :
    h' = h ∧ r = .construct "B2M16::Word16Read" "Short" [u64W w0, u64W w1, .field (k : F)] := by
  obtain ⟨_, args, rfl⟩ := d.construct_inv
  rw [instanceName_plain_some]
  obtain ⟨_, _, _, _, _, rfl, d0, a1, -⟩ := args.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d2, a3, -⟩ := a2.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a3.nil_inv
  obtain ⟨rfl, rfl⟩ := he0 _ _ _ d0
  obtain ⟨rfl, rfl⟩ := he1 _ _ _ d1
  obtain ⟨rfl, rfl, rfl⟩ := d2.literal_inv
  exact ⟨rfl, rfl⟩

/-- **`B2M16::take_word16`** reads up to 16 bytes into two little-endian `U64` words,
zero-padding any short tail without allocating. -/
theorem take_word16_refines {bytes : List UInt8} {inp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream64 h bytes inp)
    (ev : ObsFn W "B2M16::take_word16" [inp] h r h' cs) :
    h' = h ∧
    ((bytes.length < 16 ∧
        r = .construct "B2M16::Word16Read" "Short"
          [u64W (word64_of_list bytes), u64W (word64_of_list (bytes.drop 8)),
           .field (bytes.length : F)]) ∨
     (16 ≤ bytes.length ∧ ∃ tail,
        r = .construct "B2M16::Word16Read" "Full"
          [u64W (word64_of_list bytes), u64W (word64_of_list (bytes.drop 8)), tail] ∧
        Stream64 h (bytes.drop 16) tail)) := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.B2M16.take_word16.lookup
    (by simp [IxVM_A.B2M16.take_word16, ControlLower.hasControl]) ev
  simp only [IxVM_A.B2M16.take_word16, List.map, List.zip, List.zipWith] at d0
  obtain ⟨_, _, _, _, dz, d0a⟩ := obsLetBind_ix d0
  obtain ⟨rfl, rfl⟩ := obsGlobal_u64Zero_ix dz
  obtain ⟨_, _, _, _, dz0, d0b⟩ := obsLetBind_ix d0a
  obtain ⟨rfl, rfl⟩ := obsGlobal_byte0_ix dz0
  rcases obsMatchStream_ix (by find_loc64) hs d0b with ⟨rfl, _, dnil⟩ | ⟨b0, xs1, l1, _, rfl, hs1, d1⟩
  · obtain ⟨rfl, hr⟩ := obsWord16Short_ix (k := 0) (w0 := 0) (w1 := 0) dnil
      (fun _ _ _ d => (obsVar_ix (by find_loc64) d).imp id (·.1))
      (fun _ _ _ d => (obsVar_ix (by find_loc64) d).imp id (·.1))
    exact ⟨rfl, .inl ⟨by decide, by simp [hr, word64_of_list_nil]⟩⟩
  rcases obsMatchStream_ix (by find_loc64) hs1 d1 with ⟨rfl, _, dnil⟩ | ⟨b1, xs2, l2, _, rfl, hs2, d2⟩
  · obtain ⟨rfl, hr⟩ := obsWord16Short_ix (k := 1) (w0 := u64OfBytes b0 0 0 0 0 0 0 0) (w1 := 0) dnil
      (fun _ _ _ d => obsWord8Vars_ix (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) d)
      (fun _ _ _ d => (obsVar_ix (by find_loc64) d).imp id (·.1))
    exact ⟨rfl, .inl ⟨by simp, by rw [hr, word64_of_list_eq, word64_of_list_drop_of_le (by simp)]; simp⟩⟩
  rcases obsMatchStream_ix (by find_loc64) hs2 d2 with ⟨rfl, _, dnil⟩ | ⟨b2, xs3, l3, _, rfl, hs3, d3⟩
  · obtain ⟨rfl, hr⟩ := obsWord16Short_ix (k := 2) (w0 := u64OfBytes b0 b1 0 0 0 0 0 0) (w1 := 0) dnil
      (fun _ _ _ d => obsWord8Vars_ix (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) d)
      (fun _ _ _ d => (obsVar_ix (by find_loc64) d).imp id (·.1))
    exact ⟨rfl, .inl ⟨by simp, by rw [hr, word64_of_list_eq, word64_of_list_drop_of_le (by simp)]; simp⟩⟩
  rcases obsMatchStream_ix (by find_loc64) hs3 d3 with ⟨rfl, _, dnil⟩ | ⟨b3, xs4, l4, _, rfl, hs4, d4⟩
  · obtain ⟨rfl, hr⟩ := obsWord16Short_ix (k := 3) (w0 := u64OfBytes b0 b1 b2 0 0 0 0 0) (w1 := 0) dnil
      (fun _ _ _ d => obsWord8Vars_ix (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) d)
      (fun _ _ _ d => (obsVar_ix (by find_loc64) d).imp id (·.1))
    exact ⟨rfl, .inl ⟨by simp, by rw [hr, word64_of_list_eq, word64_of_list_drop_of_le (by simp)]; simp⟩⟩
  rcases obsMatchStream_ix (by find_loc64) hs4 d4 with ⟨rfl, _, dnil⟩ | ⟨b4, xs5, l5, _, rfl, hs5, d5⟩
  · obtain ⟨rfl, hr⟩ := obsWord16Short_ix (k := 4) (w0 := u64OfBytes b0 b1 b2 b3 0 0 0 0) (w1 := 0) dnil
      (fun _ _ _ d => obsWord8Vars_ix (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) d)
      (fun _ _ _ d => (obsVar_ix (by find_loc64) d).imp id (·.1))
    exact ⟨rfl, .inl ⟨by simp, by rw [hr, word64_of_list_eq, word64_of_list_drop_of_le (by simp)]; simp⟩⟩
  rcases obsMatchStream_ix (by find_loc64) hs5 d5 with ⟨rfl, _, dnil⟩ | ⟨b5, xs6, l6, _, rfl, hs6, d6⟩
  · obtain ⟨rfl, hr⟩ := obsWord16Short_ix (k := 5) (w0 := u64OfBytes b0 b1 b2 b3 b4 0 0 0) (w1 := 0) dnil
      (fun _ _ _ d => obsWord8Vars_ix (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) d)
      (fun _ _ _ d => (obsVar_ix (by find_loc64) d).imp id (·.1))
    exact ⟨rfl, .inl ⟨by simp, by rw [hr, word64_of_list_eq, word64_of_list_drop_of_le (by simp)]; simp⟩⟩
  rcases obsMatchStream_ix (by find_loc64) hs6 d6 with ⟨rfl, _, dnil⟩ | ⟨b6, xs7, l7, _, rfl, hs7, d7⟩
  · obtain ⟨rfl, hr⟩ := obsWord16Short_ix (k := 6) (w0 := u64OfBytes b0 b1 b2 b3 b4 b5 0 0) (w1 := 0) dnil
      (fun _ _ _ d => obsWord8Vars_ix (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) d)
      (fun _ _ _ d => (obsVar_ix (by find_loc64) d).imp id (·.1))
    exact ⟨rfl, .inl ⟨by simp, by rw [hr, word64_of_list_eq, word64_of_list_drop_of_le (by simp)]; simp⟩⟩
  rcases obsMatchStream_ix (by find_loc64) hs7 d7 with ⟨rfl, _, dnil⟩ | ⟨b7, xs8, l8, _, rfl, hs8, d8⟩
  · obtain ⟨rfl, hr⟩ := obsWord16Short_ix (k := 7) (w0 := u64OfBytes b0 b1 b2 b3 b4 b5 b6 0) (w1 := 0) dnil
      (fun _ _ _ d => obsWord8Vars_ix (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) d)
      (fun _ _ _ d => (obsVar_ix (by find_loc64) d).imp id (·.1))
    exact ⟨rfl, .inl ⟨by simp, by rw [hr, word64_of_list_eq, word64_of_list_drop_of_le (by simp)]; simp⟩⟩
  -- Bind w0 = [b0..b7]
  obtain ⟨_, _, _, _, dw0, d8a⟩ := obsLetBind_ix d8
  obtain ⟨rfl, rfl⟩ := obsWord8Vars_ix (by find_loc64) (by find_loc64) (by find_loc64)
    (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) dw0
  set w0v : UInt64 := u64OfBytes b0 b1 b2 b3 b4 b5 b6 b7
  rcases obsMatchStream_ix (by find_loc64) hs8 d8a with ⟨rfl, _, dnil⟩ | ⟨b8, xs9, l9, _, rfl, hs9, d9⟩
  · obtain ⟨rfl, hr⟩ := obsWord16Short_ix (k := 8) (w0 := w0v) (w1 := 0) dnil
      (fun _ _ _ d => (obsVar_ix (by find_loc64) d).imp id (·.1))
      (fun _ _ _ d => (obsVar_ix (by find_loc64) d).imp id (·.1))
    exact ⟨rfl, .inl ⟨by simp, by rw [hr, word64_of_list_eq, word64_of_list_drop_of_le (by simp)]; simp [w0v]⟩⟩
  rcases obsMatchStream_ix (by find_loc64) hs9 d9 with ⟨rfl, _, dnil⟩ | ⟨b9, xs10, l10, _, rfl, hs10, d10⟩
  · obtain ⟨rfl, hr⟩ := obsWord16Short_ix (k := 9) (w0 := w0v) (w1 := u64OfBytes b8 0 0 0 0 0 0 0) dnil
      (fun _ _ _ d => (obsVar_ix (by find_loc64) d).imp id (·.1))
      (fun _ _ _ d => obsWord8Vars_ix (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) d)
    exact ⟨rfl, .inl ⟨by simp, by rw [hr, word64_of_list_eq, word64_of_list_eq]; simp [w0v]⟩⟩
  rcases obsMatchStream_ix (by find_loc64) hs10 d10 with ⟨rfl, _, dnil⟩ | ⟨b10, xs11, l11, _, rfl, hs11, d11⟩
  · obtain ⟨rfl, hr⟩ := obsWord16Short_ix (k := 10) (w0 := w0v) (w1 := u64OfBytes b8 b9 0 0 0 0 0 0) dnil
      (fun _ _ _ d => (obsVar_ix (by find_loc64) d).imp id (·.1))
      (fun _ _ _ d => obsWord8Vars_ix (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) d)
    exact ⟨rfl, .inl ⟨by simp, by rw [hr, word64_of_list_eq, word64_of_list_eq]; simp [w0v]⟩⟩
  rcases obsMatchStream_ix (by find_loc64) hs11 d11 with ⟨rfl, _, dnil⟩ | ⟨b11, xs12, l12, _, rfl, hs12, d12⟩
  · obtain ⟨rfl, hr⟩ := obsWord16Short_ix (k := 11) (w0 := w0v) (w1 := u64OfBytes b8 b9 b10 0 0 0 0 0) dnil
      (fun _ _ _ d => (obsVar_ix (by find_loc64) d).imp id (·.1))
      (fun _ _ _ d => obsWord8Vars_ix (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) d)
    exact ⟨rfl, .inl ⟨by simp, by rw [hr, word64_of_list_eq, word64_of_list_eq]; simp [w0v]⟩⟩
  rcases obsMatchStream_ix (by find_loc64) hs12 d12 with ⟨rfl, _, dnil⟩ | ⟨b12, xs13, l13, _, rfl, hs13, d13⟩
  · obtain ⟨rfl, hr⟩ := obsWord16Short_ix (k := 12) (w0 := w0v) (w1 := u64OfBytes b8 b9 b10 b11 0 0 0 0) dnil
      (fun _ _ _ d => (obsVar_ix (by find_loc64) d).imp id (·.1))
      (fun _ _ _ d => obsWord8Vars_ix (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) d)
    exact ⟨rfl, .inl ⟨by simp, by rw [hr, word64_of_list_eq, word64_of_list_eq]; simp [w0v]⟩⟩
  rcases obsMatchStream_ix (by find_loc64) hs13 d13 with ⟨rfl, _, dnil⟩ | ⟨b13, xs14, l14, _, rfl, hs14, d14⟩
  · obtain ⟨rfl, hr⟩ := obsWord16Short_ix (k := 13) (w0 := w0v) (w1 := u64OfBytes b8 b9 b10 b11 b12 0 0 0) dnil
      (fun _ _ _ d => (obsVar_ix (by find_loc64) d).imp id (·.1))
      (fun _ _ _ d => obsWord8Vars_ix (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) d)
    exact ⟨rfl, .inl ⟨by simp, by rw [hr, word64_of_list_eq, word64_of_list_eq]; simp [w0v]⟩⟩
  rcases obsMatchStream_ix (by find_loc64) hs14 d14 with ⟨rfl, _, dnil⟩ | ⟨b14, xs15, l15, _, rfl, hs15, d15⟩
  · obtain ⟨rfl, hr⟩ := obsWord16Short_ix (k := 14) (w0 := w0v) (w1 := u64OfBytes b8 b9 b10 b11 b12 b13 0 0) dnil
      (fun _ _ _ d => (obsVar_ix (by find_loc64) d).imp id (·.1))
      (fun _ _ _ d => obsWord8Vars_ix (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) d)
    exact ⟨rfl, .inl ⟨by simp, by rw [hr, word64_of_list_eq, word64_of_list_eq]; simp [w0v]⟩⟩
  rcases obsMatchStream_ix (by find_loc64) hs15 d15 with ⟨rfl, _, dnil⟩ | ⟨b15, xs16, l16, _, rfl, hs16, d16⟩
  · obtain ⟨rfl, hr⟩ := obsWord16Short_ix (k := 15) (w0 := w0v) (w1 := u64OfBytes b8 b9 b10 b11 b12 b13 b14 0) dnil
      (fun _ _ _ d => (obsVar_ix (by find_loc64) d).imp id (·.1))
      (fun _ _ _ d => obsWord8Vars_ix (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) d)
    exact ⟨rfl, .inl ⟨by simp, by rw [hr, word64_of_list_eq, word64_of_list_eq]; simp [w0v]⟩⟩
  · -- ≥ 16 bytes
    obtain ⟨_, args, rfl⟩ := d16.construct_inv
    rw [instanceName_plain_some]
    obtain ⟨_, _, _, _, _, rfl, dw0v, a1, -⟩ := args.cons_inv
    obtain ⟨_, _, _, _, _, rfl, dw1v, a2, -⟩ := a1.cons_inv
    obtain ⟨_, _, _, _, _, rfl, dl16, a3, -⟩ := a2.cons_inv
    obtain ⟨rfl, rfl, rfl⟩ := a3.nil_inv
    obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dw0v
    obtain ⟨rfl, rfl⟩ := obsWord8Vars_ix (by find_loc64) (by find_loc64) (by find_loc64)
      (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) dw1v
    obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dl16
    refine ⟨rfl, .inr ⟨by simp, _, ?_, hs16⟩⟩
    rw [word64_of_list_eq, word64_of_list_eq]
    simp [w0v]

/-- Core type of a heap-stored `Blake2b512::Block128` cell (`[[Field; 8]; 16]`). -/
abbrev block128Ty : Aiur.Ty := .tuple (List.replicate 16 (.tuple (List.replicate 8 .field)))

theorem block128V_type (b : Block) : Value.type (block128V b) = block128Ty := by
  simp [block128V, block128Ty, Value.type, u64W_type, List.replicate]

/-- Heap representation of `B2M16::BlockRef = &Blake2b512::Block128`. -/
def RepBlock128 (h : Heap F) (b : Block) (v : SourceValue F) : Prop :=
  ∃ addr, v = .ptr block128Ty addr ∧ h[addr]? = some (block128V b)

theorem RepBlock128.mono {h h' : Heap F} (ext : Heap.Extends h h') {b : Block}
    {v : SourceValue F} (hr : RepBlock128 h b v) : RepBlock128 h' b v := by
  obtain ⟨addr, rfl, cell⟩ := hr
  exact ⟨addr, rfl, ext.getElem?_eq cell⟩

theorem load_block128 {h : Heap F} {b : Block} {v : SourceValue F}
    (hr : RepBlock128 h b v) : loadValue h v = .ok (block128V b) := by
  obtain ⟨addr, rfl, cell⟩ := hr
  simp [loadValue, cell, block128V_type]

/-- Core type of a heap-stored `Blake2b512::Digest64` cell (`[[Field; 8]; 8]`). -/
abbrev digest64Ty : Aiur.Ty := .tuple (List.replicate 8 (.tuple (List.replicate 8 .field)))

theorem digest64V_type (d : Digest64) : Value.type (digest64V d) = digest64Ty := by
  simp [digest64V, digest64Ty, Value.type, u64W_type, List.replicate]

/-- Heap representation of `B2M16::DigestRef = &Blake2b512::Digest64`. -/
def RepDigest64 (h : Heap F) (d : Digest64) (v : SourceValue F) : Prop :=
  ∃ addr, v = .ptr digest64Ty addr ∧ h[addr]? = some (digest64V d)

theorem RepDigest64.mono {h h' : Heap F} (ext : Heap.Extends h h') {d : Digest64}
    {v : SourceValue F} (hr : RepDigest64 h d v) : RepDigest64 h' d v := by
  obtain ⟨addr, rfl, cell⟩ := hr
  exact ⟨addr, rfl, ext.getElem?_eq cell⟩

theorem load_digest64 {h : Heap F} {d : Digest64} {v : SourceValue F}
    (hr : RepDigest64 h d v) : loadValue h v = .ok (digest64V d) := by
  obtain ⟨addr, rfl, cell⟩ := hr
  simp [loadValue, cell, digest64V_type]

private theorem obsMatchWord16_ix {locals : Environment F Nat}
    {inpVar nw0 nw1 nn ns : String} {inpPtr : SourceValue F} {bytes : List UInt8}
    {eShort eFull : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (hinp : locals.find? (·.1 == inpVar) = some (inpVar, inpPtr))
    (hs : Stream64 h bytes inpPtr)
    (d : ObsExpr W [] locals
      (.matchValue (.call "B2M16::take_word16" (some []) [.var inpVar])
        [(.construct (.named "B2M16::Word16Read" []) "Short" [.bind nw0, .bind nw1, .bind nn], eShort),
         (.construct (.named "B2M16::Word16Read" []) "Full" [.bind nw0, .bind nw1, .bind ns], eFull)])
      h r h' cs) :
    (bytes.length < 16 ∧ ∃ cb,
      ObsExpr W []
        ((nw0, u64W (word64_of_list bytes)) ::
         (nw1, u64W (word64_of_list (bytes.drop 8))) ::
         (nn, .field (bytes.length : F)) :: locals) eShort h r h' cb) ∨
    (16 ≤ bytes.length ∧ ∃ tail cb, Stream64 h (bytes.drop 16) tail ∧
      ObsExpr W []
        ((nw0, u64W (word64_of_list bytes)) ::
         (nw1, u64W (word64_of_list (bytes.drop 8))) ::
         (ns, tail) :: locals) eFull h r h' cb) := by
  obtain ⟨v, hm, bs, body, _, cb, dscr, sel, db, -⟩ := d.matchValue_inv
  obtain ⟨_, _, _, _, di, evw⟩ := obsCall1_ix dscr
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix hinp di
  obtain ⟨rfl, hres⟩ := take_word16_refines hs evw
  have hcn : constructorName [] (.named "B2M16::Word16Read" []) = "B2M16::Word16Read" := by
    rw [constructorName_named, instanceName_plain_some]
  rcases hres with ⟨hlt, rfl⟩ | ⟨hle, tail, rfl, htail⟩
  · rcases selectArm_cons_inv sel with ⟨mt1, rfl⟩ | ⟨nm1, _⟩
    · obtain rfl := matchConstruct3_bind_inv mt1
      exact .inl ⟨hlt, cb, db⟩
    · rw [matchPattern_construct, hcn] at nm1
      simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at nm1
  · rcases selectArm_cons_inv sel with ⟨mt1, rfl⟩ | ⟨-, sel2⟩
    · rw [matchPattern_construct, hcn] at mt1
      simp at mt1
    · rcases selectArm_cons_inv sel2 with ⟨mt2, rfl⟩ | ⟨-, sel3⟩
      · obtain rfl := matchConstruct3_bind_inv mt2
        exact .inr ⟨hle, tail, cb, htail, db⟩
      · exact (selectArm_nil_inv sel3).elim

private theorem obsStoreBlock16_ix {locals : Environment F Nat}
    {n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 : String}
    {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64}
    (h0 : locals.find? (·.1 == n0) = some (n0, u64W w0))
    (h1 : locals.find? (·.1 == n1) = some (n1, u64W w1))
    (h2 : locals.find? (·.1 == n2) = some (n2, u64W w2))
    (h3 : locals.find? (·.1 == n3) = some (n3, u64W w3))
    (h4 : locals.find? (·.1 == n4) = some (n4, u64W w4))
    (h5 : locals.find? (·.1 == n5) = some (n5, u64W w5))
    (h6 : locals.find? (·.1 == n6) = some (n6, u64W w6))
    (h7 : locals.find? (·.1 == n7) = some (n7, u64W w7))
    (h8 : locals.find? (·.1 == n8) = some (n8, u64W w8))
    (h9 : locals.find? (·.1 == n9) = some (n9, u64W w9))
    (h10 : locals.find? (·.1 == n10) = some (n10, u64W w10))
    (h11 : locals.find? (·.1 == n11) = some (n11, u64W w11))
    (h12 : locals.find? (·.1 == n12) = some (n12, u64W w12))
    (h13 : locals.find? (·.1 == n13) = some (n13, u64W w13))
    (h14 : locals.find? (·.1 == n14) = some (n14, u64W w14))
    (h15 : locals.find? (·.1 == n15) = some (n15, u64W w15))
    {blk : Block}
    (hblk : (.tuple [u64W w0, u64W w1, u64W w2, u64W w3, u64W w4, u64W w5, u64W w6, u64W w7,
        u64W w8, u64W w9, u64W w10, u64W w11, u64W w12, u64W w13, u64W w14, u64W w15] :
        SourceValue F) = block128V blk)
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals
      (.store (.array [.var n0, .var n1, .var n2, .var n3, .var n4, .var n5, .var n6, .var n7,
        .var n8, .var n9, .var n10, .var n11, .var n12, .var n13, .var n14, .var n15])) h r h' cs) :
    h' = h ++ [block128V blk] ∧ r = .ptr block128Ty h.length ∧ RepBlock128 h' blk r := by
  obtain ⟨_, _, darr, rfl, rfl⟩ := d.store_inv
  obtain ⟨_, ea, rfl⟩ := darr.array_inv
  obtain ⟨_, _, _, _, _, rfl, e0, ea1, -⟩ := ea.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h0 e0
  obtain ⟨_, _, _, _, _, rfl, e1, ea2, -⟩ := ea1.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h1 e1
  obtain ⟨_, _, _, _, _, rfl, e2, ea3, -⟩ := ea2.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h2 e2
  obtain ⟨_, _, _, _, _, rfl, e3, ea4, -⟩ := ea3.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h3 e3
  obtain ⟨_, _, _, _, _, rfl, e4, ea5, -⟩ := ea4.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h4 e4
  obtain ⟨_, _, _, _, _, rfl, e5, ea6, -⟩ := ea5.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h5 e5
  obtain ⟨_, _, _, _, _, rfl, e6, ea7, -⟩ := ea6.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h6 e6
  obtain ⟨_, _, _, _, _, rfl, e7, ea8, -⟩ := ea7.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h7 e7
  obtain ⟨_, _, _, _, _, rfl, e8, ea9, -⟩ := ea8.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h8 e8
  obtain ⟨_, _, _, _, _, rfl, e9, ea10, -⟩ := ea9.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h9 e9
  obtain ⟨_, _, _, _, _, rfl, e10, ea11, -⟩ := ea10.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h10 e10
  obtain ⟨_, _, _, _, _, rfl, e11, ea12, -⟩ := ea11.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h11 e11
  obtain ⟨_, _, _, _, _, rfl, e12, ea13, -⟩ := ea12.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h12 e12
  obtain ⟨_, _, _, _, _, rfl, e13, ea14, -⟩ := ea13.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h13 e13
  obtain ⟨_, _, _, _, _, rfl, e14, ea15, -⟩ := ea14.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h14 e14
  obtain ⟨_, _, _, _, _, rfl, e15, ea16, -⟩ := ea15.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h15 e15
  obtain ⟨rfl, rfl, rfl⟩ := ea16.nil_inv
  rw [hblk, block128V_type]
  exact ⟨rfl, rfl, _, rfl, List.getElem?_concat_length⟩

private theorem obsAddLitVar_ix {locals : Environment F Nat} {k : Nat} {nVar : String}
    {m : Nat} (hn : locals.find? (·.1 == nVar) = some (nVar, .field (m : F)))
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals (.binary .add (.literal (k : F)) (.var nVar)) h r h' cs) :
    r = .field ((k + m : Nat) : F) ∧ h' = h := by
  obtain ⟨_, _, _, _, _, dl, dv, op, -⟩ := d.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := dl.literal_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix hn dv
  obtain rfl := binop_add_ix op
  exact ⟨by push_cast; rfl, rfl⟩

/-- **`B2M16::take_block128`** reads up to 128 bytes via 8 calls to `take_word16` into a
heap-allocated `Block128` matching `Cryptix.CertiBlake2b.bytesBlock ⟨bytes.toArray⟩ 0`. -/
theorem take_block128_refines {bytes : List UInt8} {inp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)} (hs : Stream64 h bytes inp)
    (ev : ObsFn W "B2M16::take_block128" [inp] h r h' cs) :
    Heap.Extends h h' ∧
    ((bytes.length < 128 ∧ ∃ blkPtr,
        r = .construct "B2M16::Block128Read" "Short" [blkPtr, .field (bytes.length : F)] ∧
        RepBlock128 h' (bytesBlock ⟨bytes.toArray⟩ 0) blkPtr) ∨
     (128 ≤ bytes.length ∧ ∃ blkPtr tail,
        r = .construct "B2M16::Block128Read" "Full" [blkPtr, tail] ∧
        RepBlock128 h' (bytesBlock ⟨bytes.toArray⟩ 0) blkPtr ∧
        Stream64 h' (bytes.drop 128) tail)) := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.B2M16.take_block128.lookup
    (by simp [IxVM_A.B2M16.take_block128, ControlLower.hasControl]) ev
  simp only [IxVM_A.B2M16.take_block128, List.map, List.zip, List.zipWith] at d0
  obtain ⟨_, _, _, _, dz, d1⟩ := obsLetBind_ix d0
  obtain ⟨rfl, rfl⟩ := obsGlobal_u64Zero_ix dz
  -- pair 0 (bytes 0..15)
  rcases obsMatchWord16_ix (by find_loc64) hs d1 with ⟨hlt0, _, ds0⟩ | ⟨hle16, s1, _, hs1, df1⟩
  · obtain ⟨_, args, rfl⟩ := ds0.construct_inv; rw [instanceName_plain_some]
    obtain ⟨_, _, _, _, _, rfl, dst, a1, -⟩ := args.cons_inv
    obtain ⟨_, _, _, _, _, rfl, dn0, a2, -⟩ := a1.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := a2.nil_inv
    have hblk : (.tuple [u64W (word64_of_list bytes), u64W (word64_of_list (bytes.drop 8)),
        u64W 0, u64W 0, u64W 0, u64W 0, u64W 0, u64W 0, u64W 0, u64W 0, u64W 0, u64W 0,
        u64W 0, u64W 0, u64W 0, u64W 0] : SourceValue F) = block128V (bytesBlock ⟨bytes.toArray⟩ 0) := by
      simp only [block128V, bytesBlock, Nat.zero_add, word64_drop_eq, List.drop_zero,
        word64_of_list_drop_of_le (show bytes.length ≤ 16 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 24 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 32 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 40 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 48 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 56 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 64 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 72 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 80 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 88 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 96 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 104 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 112 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 120 by omega)]
    obtain ⟨rfl, rfl, hrep⟩ := obsStoreBlock16_ix (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64)
      (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64)
      (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) hblk dst
    obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dn0
    exact ⟨Heap.Extends.snoc _ _, .inl ⟨by omega, _, rfl, hrep⟩⟩
  -- pair 1 (bytes 16..31)
  rcases obsMatchWord16_ix (by find_loc64) hs1 df1 with ⟨hlt1, _, ds1⟩ | ⟨hle32, s2, _, hs2, df2⟩
  · simp only [List.length_drop] at hlt1
    obtain ⟨_, args, rfl⟩ := ds1.construct_inv; rw [instanceName_plain_some]
    obtain ⟨_, _, _, _, _, rfl, dst, a1, -⟩ := args.cons_inv
    obtain ⟨_, _, _, _, _, rfl, dsum, a2, -⟩ := a1.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := a2.nil_inv
    have hblk : (.tuple [u64W (word64_of_list bytes), u64W (word64_of_list (bytes.drop 8)),
        u64W (word64_of_list (bytes.drop 16)), u64W (word64_of_list ((bytes.drop 16).drop 8)),
        u64W 0, u64W 0, u64W 0, u64W 0, u64W 0, u64W 0, u64W 0, u64W 0,
        u64W 0, u64W 0, u64W 0, u64W 0] : SourceValue F) = block128V (bytesBlock ⟨bytes.toArray⟩ 0) := by
      simp only [block128V, bytesBlock, Nat.zero_add, word64_drop_eq, List.drop_zero, List.drop_drop,
        word64_of_list_drop_of_le (show bytes.length ≤ 32 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 40 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 48 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 56 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 64 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 72 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 80 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 88 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 96 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 104 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 112 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 120 by omega)]
    obtain ⟨rfl, rfl, hrep⟩ := obsStoreBlock16_ix (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64)
      (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64)
      (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) hblk dst
    obtain ⟨rfl, rfl⟩ := obsAddLitVar_ix (k := 16) (m := (bytes.drop 16).length) (by find_loc64) dsum
    rw [List.length_drop, show 16 + (bytes.length - 16) = bytes.length by omega]
    exact ⟨Heap.Extends.snoc _ _, .inl ⟨by omega, _, rfl, hrep⟩⟩
  rw [List.drop_drop, show (16 : Nat) + 16 = 32 from rfl] at hs2
  simp only [List.length_drop] at hle32
  -- pair 2 (bytes 32..47)
  rcases obsMatchWord16_ix (by find_loc64) hs2 df2 with ⟨hlt2, _, ds2⟩ | ⟨hle48, s3, _, hs3, df3⟩
  · simp only [List.length_drop] at hlt2
    obtain ⟨_, args, rfl⟩ := ds2.construct_inv; rw [instanceName_plain_some]
    obtain ⟨_, _, _, _, _, rfl, dst, a1, -⟩ := args.cons_inv
    obtain ⟨_, _, _, _, _, rfl, dsum, a2, -⟩ := a1.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := a2.nil_inv
    have hblk : (.tuple [u64W (word64_of_list bytes), u64W (word64_of_list (bytes.drop 8)),
        u64W (word64_of_list (bytes.drop 16)), u64W (word64_of_list ((bytes.drop 16).drop 8)),
        u64W (word64_of_list (bytes.drop 32)), u64W (word64_of_list ((bytes.drop 32).drop 8)),
        u64W 0, u64W 0, u64W 0, u64W 0, u64W 0, u64W 0,
        u64W 0, u64W 0, u64W 0, u64W 0] : SourceValue F) = block128V (bytesBlock ⟨bytes.toArray⟩ 0) := by
      simp only [block128V, bytesBlock, Nat.zero_add, word64_drop_eq, List.drop_zero, List.drop_drop,
        word64_of_list_drop_of_le (show bytes.length ≤ 48 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 56 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 64 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 72 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 80 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 88 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 96 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 104 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 112 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 120 by omega)]
    obtain ⟨rfl, rfl, hrep⟩ := obsStoreBlock16_ix (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64)
      (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64)
      (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) hblk dst
    obtain ⟨rfl, rfl⟩ := obsAddLitVar_ix (k := 32) (m := (bytes.drop 32).length) (by find_loc64) dsum
    rw [List.length_drop, show 32 + (bytes.length - 32) = bytes.length by omega]
    exact ⟨Heap.Extends.snoc _ _, .inl ⟨by omega, _, rfl, hrep⟩⟩
  rw [List.drop_drop, show (32 : Nat) + 16 = 48 from rfl] at hs3
  simp only [List.length_drop] at hle48
  -- pair 3 (bytes 48..63)
  rcases obsMatchWord16_ix (by find_loc64) hs3 df3 with ⟨hlt3, _, ds3⟩ | ⟨hle64, s4, _, hs4, df4⟩
  · simp only [List.length_drop] at hlt3
    obtain ⟨_, args, rfl⟩ := ds3.construct_inv; rw [instanceName_plain_some]
    obtain ⟨_, _, _, _, _, rfl, dst, a1, -⟩ := args.cons_inv
    obtain ⟨_, _, _, _, _, rfl, dsum, a2, -⟩ := a1.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := a2.nil_inv
    have hblk : (.tuple [u64W (word64_of_list bytes), u64W (word64_of_list (bytes.drop 8)),
        u64W (word64_of_list (bytes.drop 16)), u64W (word64_of_list ((bytes.drop 16).drop 8)),
        u64W (word64_of_list (bytes.drop 32)), u64W (word64_of_list ((bytes.drop 32).drop 8)),
        u64W (word64_of_list (bytes.drop 48)), u64W (word64_of_list ((bytes.drop 48).drop 8)),
        u64W 0, u64W 0, u64W 0, u64W 0,
        u64W 0, u64W 0, u64W 0, u64W 0] : SourceValue F) = block128V (bytesBlock ⟨bytes.toArray⟩ 0) := by
      simp only [block128V, bytesBlock, Nat.zero_add, word64_drop_eq, List.drop_zero, List.drop_drop,
        word64_of_list_drop_of_le (show bytes.length ≤ 64 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 72 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 80 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 88 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 96 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 104 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 112 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 120 by omega)]
    obtain ⟨rfl, rfl, hrep⟩ := obsStoreBlock16_ix (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64)
      (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64)
      (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) hblk dst
    obtain ⟨rfl, rfl⟩ := obsAddLitVar_ix (k := 48) (m := (bytes.drop 48).length) (by find_loc64) dsum
    rw [List.length_drop, show 48 + (bytes.length - 48) = bytes.length by omega]
    exact ⟨Heap.Extends.snoc _ _, .inl ⟨by omega, _, rfl, hrep⟩⟩
  rw [List.drop_drop, show (48 : Nat) + 16 = 64 from rfl] at hs4
  simp only [List.length_drop] at hle64
  -- pair 4 (bytes 64..79)
  rcases obsMatchWord16_ix (by find_loc64) hs4 df4 with ⟨hlt4, _, ds4⟩ | ⟨hle80, s5, _, hs5, df5⟩
  · simp only [List.length_drop] at hlt4
    obtain ⟨_, args, rfl⟩ := ds4.construct_inv; rw [instanceName_plain_some]
    obtain ⟨_, _, _, _, _, rfl, dst, a1, -⟩ := args.cons_inv
    obtain ⟨_, _, _, _, _, rfl, dsum, a2, -⟩ := a1.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := a2.nil_inv
    have hblk : (.tuple [u64W (word64_of_list bytes), u64W (word64_of_list (bytes.drop 8)),
        u64W (word64_of_list (bytes.drop 16)), u64W (word64_of_list ((bytes.drop 16).drop 8)),
        u64W (word64_of_list (bytes.drop 32)), u64W (word64_of_list ((bytes.drop 32).drop 8)),
        u64W (word64_of_list (bytes.drop 48)), u64W (word64_of_list ((bytes.drop 48).drop 8)),
        u64W (word64_of_list (bytes.drop 64)), u64W (word64_of_list ((bytes.drop 64).drop 8)),
        u64W 0, u64W 0, u64W 0, u64W 0, u64W 0, u64W 0] : SourceValue F) =
        block128V (bytesBlock ⟨bytes.toArray⟩ 0) := by
      simp only [block128V, bytesBlock, Nat.zero_add, word64_drop_eq, List.drop_zero, List.drop_drop,
        word64_of_list_drop_of_le (show bytes.length ≤ 80 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 88 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 96 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 104 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 112 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 120 by omega)]
    obtain ⟨rfl, rfl, hrep⟩ := obsStoreBlock16_ix (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64)
      (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64)
      (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) hblk dst
    obtain ⟨rfl, rfl⟩ := obsAddLitVar_ix (k := 64) (m := (bytes.drop 64).length) (by find_loc64) dsum
    rw [List.length_drop, show 64 + (bytes.length - 64) = bytes.length by omega]
    exact ⟨Heap.Extends.snoc _ _, .inl ⟨by omega, _, rfl, hrep⟩⟩
  rw [List.drop_drop, show (64 : Nat) + 16 = 80 from rfl] at hs5
  simp only [List.length_drop] at hle80
  -- pair 5 (bytes 80..95)
  rcases obsMatchWord16_ix (by find_loc64) hs5 df5 with ⟨hlt5, _, ds5⟩ | ⟨hle96, s6, _, hs6, df6⟩
  · simp only [List.length_drop] at hlt5
    obtain ⟨_, args, rfl⟩ := ds5.construct_inv; rw [instanceName_plain_some]
    obtain ⟨_, _, _, _, _, rfl, dst, a1, -⟩ := args.cons_inv
    obtain ⟨_, _, _, _, _, rfl, dsum, a2, -⟩ := a1.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := a2.nil_inv
    have hblk : (.tuple [u64W (word64_of_list bytes), u64W (word64_of_list (bytes.drop 8)),
        u64W (word64_of_list (bytes.drop 16)), u64W (word64_of_list ((bytes.drop 16).drop 8)),
        u64W (word64_of_list (bytes.drop 32)), u64W (word64_of_list ((bytes.drop 32).drop 8)),
        u64W (word64_of_list (bytes.drop 48)), u64W (word64_of_list ((bytes.drop 48).drop 8)),
        u64W (word64_of_list (bytes.drop 64)), u64W (word64_of_list ((bytes.drop 64).drop 8)),
        u64W (word64_of_list (bytes.drop 80)), u64W (word64_of_list ((bytes.drop 80).drop 8)),
        u64W 0, u64W 0, u64W 0, u64W 0] : SourceValue F) =
        block128V (bytesBlock ⟨bytes.toArray⟩ 0) := by
      simp only [block128V, bytesBlock, Nat.zero_add, word64_drop_eq, List.drop_zero, List.drop_drop,
        word64_of_list_drop_of_le (show bytes.length ≤ 96 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 104 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 112 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 120 by omega)]
    obtain ⟨rfl, rfl, hrep⟩ := obsStoreBlock16_ix (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64)
      (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64)
      (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) hblk dst
    obtain ⟨rfl, rfl⟩ := obsAddLitVar_ix (k := 80) (m := (bytes.drop 80).length) (by find_loc64) dsum
    rw [List.length_drop, show 80 + (bytes.length - 80) = bytes.length by omega]
    exact ⟨Heap.Extends.snoc _ _, .inl ⟨by omega, _, rfl, hrep⟩⟩
  rw [List.drop_drop, show (80 : Nat) + 16 = 96 from rfl] at hs6
  simp only [List.length_drop] at hle96
  -- pair 6 (bytes 96..111)
  rcases obsMatchWord16_ix (by find_loc64) hs6 df6 with ⟨hlt6, _, ds6⟩ | ⟨hle112, s7, _, hs7, df7⟩
  · simp only [List.length_drop] at hlt6
    obtain ⟨_, args, rfl⟩ := ds6.construct_inv; rw [instanceName_plain_some]
    obtain ⟨_, _, _, _, _, rfl, dst, a1, -⟩ := args.cons_inv
    obtain ⟨_, _, _, _, _, rfl, dsum, a2, -⟩ := a1.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := a2.nil_inv
    have hblk : (.tuple [u64W (word64_of_list bytes), u64W (word64_of_list (bytes.drop 8)),
        u64W (word64_of_list (bytes.drop 16)), u64W (word64_of_list ((bytes.drop 16).drop 8)),
        u64W (word64_of_list (bytes.drop 32)), u64W (word64_of_list ((bytes.drop 32).drop 8)),
        u64W (word64_of_list (bytes.drop 48)), u64W (word64_of_list ((bytes.drop 48).drop 8)),
        u64W (word64_of_list (bytes.drop 64)), u64W (word64_of_list ((bytes.drop 64).drop 8)),
        u64W (word64_of_list (bytes.drop 80)), u64W (word64_of_list ((bytes.drop 80).drop 8)),
        u64W (word64_of_list (bytes.drop 96)), u64W (word64_of_list ((bytes.drop 96).drop 8)),
        u64W 0, u64W 0] : SourceValue F) =
        block128V (bytesBlock ⟨bytes.toArray⟩ 0) := by
      simp only [block128V, bytesBlock, Nat.zero_add, word64_drop_eq, List.drop_zero, List.drop_drop,
        word64_of_list_drop_of_le (show bytes.length ≤ 112 by omega),
        word64_of_list_drop_of_le (show bytes.length ≤ 120 by omega)]
    obtain ⟨rfl, rfl, hrep⟩ := obsStoreBlock16_ix (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64)
      (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64)
      (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) hblk dst
    obtain ⟨rfl, rfl⟩ := obsAddLitVar_ix (k := 96) (m := (bytes.drop 96).length) (by find_loc64) dsum
    rw [List.length_drop, show 96 + (bytes.length - 96) = bytes.length by omega]
    exact ⟨Heap.Extends.snoc _ _, .inl ⟨by omega, _, rfl, hrep⟩⟩
  rw [List.drop_drop, show (96 : Nat) + 16 = 112 from rfl] at hs7
  simp only [List.length_drop] at hle112
  -- pair 7 (bytes 112..127)
  rcases obsMatchWord16_ix (by find_loc64) hs7 df7 with ⟨hlt7, _, ds7⟩ | ⟨hle128, s8, _, hs8, df8⟩
  · simp only [List.length_drop] at hlt7
    obtain ⟨_, args, rfl⟩ := ds7.construct_inv; rw [instanceName_plain_some]
    obtain ⟨_, _, _, _, _, rfl, dst, a1, -⟩ := args.cons_inv
    obtain ⟨_, _, _, _, _, rfl, dsum, a2, -⟩ := a1.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := a2.nil_inv
    have hblk : (.tuple [u64W (word64_of_list bytes), u64W (word64_of_list (bytes.drop 8)),
        u64W (word64_of_list (bytes.drop 16)), u64W (word64_of_list ((bytes.drop 16).drop 8)),
        u64W (word64_of_list (bytes.drop 32)), u64W (word64_of_list ((bytes.drop 32).drop 8)),
        u64W (word64_of_list (bytes.drop 48)), u64W (word64_of_list ((bytes.drop 48).drop 8)),
        u64W (word64_of_list (bytes.drop 64)), u64W (word64_of_list ((bytes.drop 64).drop 8)),
        u64W (word64_of_list (bytes.drop 80)), u64W (word64_of_list ((bytes.drop 80).drop 8)),
        u64W (word64_of_list (bytes.drop 96)), u64W (word64_of_list ((bytes.drop 96).drop 8)),
        u64W (word64_of_list (bytes.drop 112)), u64W (word64_of_list ((bytes.drop 112).drop 8))] :
        SourceValue F) = block128V (bytesBlock ⟨bytes.toArray⟩ 0) := by
      simp only [block128V, bytesBlock, Nat.zero_add, word64_drop_eq, List.drop_zero, List.drop_drop]
    obtain ⟨rfl, rfl, hrep⟩ := obsStoreBlock16_ix (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64)
      (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64)
      (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) hblk dst
    obtain ⟨rfl, rfl⟩ := obsAddLitVar_ix (k := 112) (m := (bytes.drop 112).length) (by find_loc64) dsum
    rw [List.length_drop, show 112 + (bytes.length - 112) = bytes.length by omega]
    exact ⟨Heap.Extends.snoc _ _, .inl ⟨by omega, _, rfl, hrep⟩⟩
  · rw [List.drop_drop, show (112 : Nat) + 16 = 128 from rfl] at hs8
    simp only [List.length_drop] at hle128
    obtain ⟨_, args, rfl⟩ := df8.construct_inv; rw [instanceName_plain_some]
    obtain ⟨_, _, _, _, _, rfl, dst, a1, -⟩ := args.cons_inv
    obtain ⟨_, _, _, _, _, rfl, ds8, a2, -⟩ := a1.cons_inv; obtain ⟨rfl, rfl, rfl⟩ := a2.nil_inv
    have hblk : (.tuple [u64W (word64_of_list bytes), u64W (word64_of_list (bytes.drop 8)),
        u64W (word64_of_list (bytes.drop 16)), u64W (word64_of_list ((bytes.drop 16).drop 8)),
        u64W (word64_of_list (bytes.drop 32)), u64W (word64_of_list ((bytes.drop 32).drop 8)),
        u64W (word64_of_list (bytes.drop 48)), u64W (word64_of_list ((bytes.drop 48).drop 8)),
        u64W (word64_of_list (bytes.drop 64)), u64W (word64_of_list ((bytes.drop 64).drop 8)),
        u64W (word64_of_list (bytes.drop 80)), u64W (word64_of_list ((bytes.drop 80).drop 8)),
        u64W (word64_of_list (bytes.drop 96)), u64W (word64_of_list ((bytes.drop 96).drop 8)),
        u64W (word64_of_list (bytes.drop 112)), u64W (word64_of_list ((bytes.drop 112).drop 8))] :
        SourceValue F) = block128V (bytesBlock ⟨bytes.toArray⟩ 0) := by
      simp only [block128V, bytesBlock, Nat.zero_add, word64_drop_eq, List.drop_zero, List.drop_drop]
    obtain ⟨rfl, rfl, hrep⟩ := obsStoreBlock16_ix (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64)
      (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64)
      (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) hblk dst
    obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) ds8
    exact ⟨Heap.Extends.snoc _ _, .inr ⟨by omega, _, _, rfl, hrep, hs8.mono (Heap.Extends.snoc _ _)⟩⟩

/-! ## `B2M16::take_chunk_blocks` -/

abbrev blockRefTy : Aiur.Generic.Ty := .ptr (.array (.array .field 8) 16)

/-- Instance symbol of `Lists::Node<&Blake2b512::Block128>`. -/
def blockListEnum : String := (Instance.mk "Lists::Node" [blockRefTy]).symbol

theorem blockList_ctor_ix :
    constructorName [] (.named "Lists::Node" [blockRefTy]) = blockListEnum := by
  decide +kernel

theorem blockList_inst_ix :
    instanceName [] "Lists::Node" (some [blockRefTy]) = blockListEnum := by
  decide +kernel

/-- Heap representation of `Lists::List<B2M16::BlockRef>`. -/
inductive RepBlockList (h : Heap F) : List Block → SourceValue F → Prop where
  | nil {addr : Nat} (cell : h[addr]? = some (.construct blockListEnum "Nil" [])) :
      RepBlockList h [] (.ptr (.enum blockListEnum) addr)
  | cons {addr : Nat} {b : Block} {bs : List Block} {bPtr restPtr : SourceValue F}
      (cell : h[addr]? = some (.construct blockListEnum "Cons" [bPtr, restPtr]))
      (hb : RepBlock128 h b bPtr)
      (hrest : RepBlockList h bs restPtr) :
      RepBlockList h (b :: bs) (.ptr (.enum blockListEnum) addr)

theorem RepBlockList.mono {h h' : Heap F} (ext : Heap.Extends h h') :
    ∀ {bs : List Block} {ptr : SourceValue F}, RepBlockList h bs ptr → RepBlockList h' bs ptr
  | _, _, .nil cell => .nil (ext.getElem?_eq cell)
  | _, _, .cons cell hb hrest => .cons (ext.getElem?_eq cell) (hb.mono ext) (hrest.mono ext)

theorem repBlockList_inv {h : Heap F} {bs : List Block} {ptr v : SourceValue F}
    (hb : RepBlockList h bs ptr) (hl : loadValue h ptr = .ok v) :
    (bs = [] ∧ v = .construct blockListEnum "Nil" []) ∨
    (∃ b rest bPtr tailPtr, bs = b :: rest ∧
      v = .construct blockListEnum "Cons" [bPtr, tailPtr] ∧
      RepBlock128 h b bPtr ∧ RepBlockList h rest tailPtr) := by
  cases hb with
  | nil cell =>
    rw [load_cell_ix cell] at hl
    cases hl
    exact .inl ⟨rfl, rfl⟩
  | cons cell hhead htail =>
    rw [load_cell_ix cell] at hl
    cases hl
    exact .inr ⟨_, _, _, _, rfl, rfl, hhead, htail⟩

theorem repBlockList_nil_snoc (h : Heap F) :
    RepBlockList (h ++ [.construct blockListEnum "Nil" []]) []
      (.ptr (.enum blockListEnum) h.length) :=
  .nil List.getElem?_concat_length

theorem repBlockList_cons_snoc {h : Heap F} {b : Block} {bs : List Block}
    {bPtr tailPtr : SourceValue F} (hb : RepBlock128 h b bPtr) (ht : RepBlockList h bs tailPtr) :
    RepBlockList (h ++ [.construct blockListEnum "Cons" [bPtr, tailPtr]]) (b :: bs)
      (.ptr (.enum blockListEnum) h.length) :=
  .cons List.getElem?_concat_length (hb.mono (Heap.Extends.snoc h _)) (ht.mono (Heap.Extends.snoc h _))

/-- Pure model of the block list collected by `B2M16::take_chunk_blocks(bytes, blockNo)`. -/
def chunkBlocksModel (blockNo : Nat) (bytes : List UInt8) : List Block :=
  if blockNo ≥ 128 then []
  else match bytes with
    | [] => if blockNo = 0 then [Block.zero] else []
    | _ :: _ =>
      if bytes.length < 128 then [bytesBlock ⟨bytes.toArray⟩ 0]
      else bytesBlock ⟨bytes.toArray⟩ 0 :: chunkBlocksModel (blockNo + 1) (bytes.drop 128)
termination_by 128 - blockNo

theorem chunkBlocksModel_nonempty (bytes : List UInt8) : chunkBlocksModel 0 bytes ≠ [] := by
  unfold chunkBlocksModel
  cases bytes with
  | nil => simp
  | cons b bs =>
    simp only [Nat.not_le.mpr (by decide : 0 < 128), ↓reduceIte]
    split <;> simp

theorem chunkBlocksModel_length_le :
    ∀ (k blockNo : Nat) (bytes : List UInt8), blockNo + k = 128 →
      (chunkBlocksModel blockNo bytes).length ≤ max 1 k
  | 0, blockNo, bytes, hk => by
    have : blockNo ≥ 128 := by omega
    unfold chunkBlocksModel; simp [this]
  | k + 1, blockNo, bytes, hk => by
    rw [Nat.max_eq_right (by omega : 1 ≤ k + 1)]
    have hlt : ¬ blockNo ≥ 128 := by omega
    cases bytes with
    | nil =>
      unfold chunkBlocksModel
      simp only [hlt, ↓reduceIte]
      by_cases h0 : blockNo = 0
      · simp only [h0, ↓reduceIte, List.length_cons, List.length_nil]; omega
      · simp only [h0, ↓reduceIte, List.length_nil]; omega
    | cons b bs =>
      unfold chunkBlocksModel
      simp only [hlt, ↓reduceIte]
      by_cases hlt128 : (b :: bs).length < 128
      · simp only [hlt128, ↓reduceIte]
        simp only [List.length_cons, List.length_nil]; omega
      · simp only [hlt128, ↓reduceIte]
        simp only [List.length_cons]
        cases k with
        | zero =>
          have hge : blockNo + 1 ≥ 128 := by omega
          unfold chunkBlocksModel
          simp only [hge, ↓reduceIte, List.length_nil]
          omega
        | succ k' =>
          have ih := chunkBlocksModel_length_le (k' + 1) (blockNo + 1) ((b :: bs).drop 128) (by omega)
          rw [Nat.max_eq_right (by omega : 1 ≤ k' + 1)] at ih
          omega

/-- **`B2M16::take_chunk_blocks`** collects up to `k = 128 - blockNo` 128-byte blocks for
one leaf chunk, returning `(blocks, min bytes.length (128 * k), bytes.drop (128 * k))`. -/
theorem take_chunk_blocks_refines :
    ∀ (k blockNo : Nat) {bytes : List UInt8} {inp r : SourceValue F} {h h' : Heap F}
      {cs : List (Call F)},
      blockNo + k = 128 → Stream64 h bytes inp →
      ObsFn W "B2M16::take_chunk_blocks" [inp, .field (blockNo : F)] h r h' cs →
      ∃ blksPtr remPtr,
        Heap.Extends h h' ∧
        r = .tuple [blksPtr, .field ((min bytes.length (128 * k) : Nat) : F), remPtr] ∧
        RepBlockList h' (chunkBlocksModel blockNo bytes) blksPtr ∧
        Stream64 h' (bytes.drop (128 * k)) remPtr
  | 0, blockNo, bytes, inp, r, h, h', cs, hk, hs, ev => by
    have hb128 : blockNo = 128 := by omega
    subst hb128
    have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.B2M16.take_chunk_blocks.lookup
      (by simp [IxVM_A.B2M16.take_chunk_blocks, ControlLower.hasControl]) ev
    simp only [IxVM_A.B2M16.take_chunk_blocks, List.map, List.zip, List.zipWith] at d0
    obtain ⟨_, _, _, _, _, _, dsc, sel, dbr, -⟩ := d0.matchValue_inv
    obtain ⟨_, _, _, _, dsub, evz⟩ := obsCall1_ix dsc
    obtain ⟨_, _, _, _, _, dvb, dl128, opsub, -⟩ := dsub.binary_inv
    obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dvb
    obtain ⟨rfl, rfl, rfl⟩ := dl128.literal_inv
    obtain rfl := binop_sub_ix opsub
    obtain ⟨rfl, rfl⟩ := fields_isZero_ix evz
    have hsub0 : ((128 : Nat) : F) - 128 = 0 := by simp
    simp only [hsub0, ↓reduceIte] at sel
    rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨nm, -⟩
    · simp only [matchPattern_literal, ↓reduceIte, Except.ok.injEq, Option.some.injEq] at mt
      subst mt
      obtain ⟨_, targs, rfl⟩ := dbr.tuple_inv
      obtain ⟨_, _, _, _, _, rfl, dnil, a1, -⟩ := targs.cons_inv
      obtain ⟨_, _, _, _, _, rfl, dl0, a2, -⟩ := a1.cons_inv
      obtain ⟨_, _, _, _, _, rfl, dinp, a3, -⟩ := a2.cons_inv
      obtain ⟨rfl, rfl, rfl⟩ := a3.nil_inv
      obtain ⟨_, _, dc, rfl, rfl⟩ := dnil.store_inv
      obtain ⟨_, ca, rfl⟩ := dc.construct_inv
      obtain ⟨rfl, rfl, rfl⟩ := ca.nil_inv
      obtain ⟨rfl, rfl, rfl⟩ := dl0.literal_inv
      obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dinp
      simp only [blockList_inst_ix, Value.type]
      refine ⟨_, _, Heap.Extends.snoc _ _,
        by rw [show min bytes.length (128 * 0) = 0 by omega, Nat.cast_zero],
        ?_, hs.mono (Heap.Extends.snoc _ _)⟩
      unfold chunkBlocksModel
      simp only [ge_iff_le, Nat.le_refl, ↓reduceIte]
      exact repBlockList_nil_snoc _
    · simp only [matchPattern_literal, ↓reduceIte, Except.ok.injEq, reduceCtorEq] at nm
  | k + 1, blockNo, bytes, inp, r, h, h', cs, hk, hs, ev => by
    have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.B2M16.take_chunk_blocks.lookup
      (by simp [IxVM_A.B2M16.take_chunk_blocks, ControlLower.hasControl]) ev
    simp only [IxVM_A.B2M16.take_chunk_blocks, List.map, List.zip, List.zipWith] at d0
    obtain ⟨_, _, _, _, _, _, dsc, sel, dbr, -⟩ := d0.matchValue_inv
    obtain ⟨_, _, _, _, dsub, evz⟩ := obsCall1_ix dsc
    obtain ⟨_, _, _, _, _, dvb, dl128, opsub, -⟩ := dsub.binary_inv
    obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dvb
    obtain ⟨rfl, rfl, rfl⟩ := dl128.literal_inv
    obtain rfl := binop_sub_ix opsub
    obtain ⟨rfl, rfl⟩ := fields_isZero_ix evz
    have hne128 : (blockNo : F) - 128 ≠ 0 := by
      intro h0
      have heq : (blockNo : F) = ((128 : Nat) : F) := by simpa using sub_eq_zero.mp h0
      have := natCast_inj_goldilocks (by omega) (by omega) heq
      omega
    simp only [hne128, ↓reduceIte] at sel
    rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨-, sel2⟩
    · simp only [matchPattern_literal, one_ne_zero, ↓reduceIte, Except.ok.injEq, reduceCtorEq] at mt
    obtain ⟨rfl, rfl⟩ := selectArm_wildcard_inv sel2
    -- match *(input) { Nil => ..., _ => ... }
    rcases obsMatchStreamNilWild_ix obs_find_head_ix hs dbr with ⟨rfl, _, dnil⟩ | ⟨hne, _, dcons⟩
    · -- input = Nil
      obtain ⟨_, _, _, _, _, _, dbn, selb, dbrb, -⟩ := dnil.matchValue_inv
      obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dbn
      cases blockNo with
      | zero =>
        rcases selectArm_cons_inv selb with ⟨mt0, rfl⟩ | ⟨nm0, -⟩
        · simp only [Nat.cast_zero, matchPattern_literal, ↓reduceIte, Except.ok.injEq,
            Option.some.injEq] at mt0
          subst mt0
          obtain ⟨_, _, _, _, dz, dret⟩ := obsLetBind_ix dbrb
          obtain ⟨_, h_z, drep, rfl, rfl⟩ := dz.store_inv
          obtain ⟨_, dglob, rfl⟩ := drep.repeat_inv
          obtain ⟨rfl, heq_z⟩ := obsGlobal_u64Zero_ix dglob
          rw [← heq_z] at hs ⊢
          have hzblk : (.tuple (List.replicate 16 (u64W 0)) : SourceValue F) =
              block128V Block.zero := rfl
          rw [hzblk, block128V_type] at dret
          obtain ⟨_, targs, rfl⟩ := dret.tuple_inv
          obtain ⟨_, _, _, _, _, rfl, dconsB, a1, -⟩ := targs.cons_inv
          obtain ⟨_, _, _, _, _, rfl, dl0, a2, -⟩ := a1.cons_inv
          obtain ⟨_, _, _, _, _, rfl, dinp, a3, -⟩ := a2.cons_inv
          obtain ⟨rfl, rfl, rfl⟩ := a3.nil_inv
          obtain ⟨_, _, dcc, rfl, rfl⟩ := dconsB.store_inv
          obtain ⟨_, ca, rfl⟩ := dcc.construct_inv
          obtain ⟨_, _, _, _, _, rfl, dvz, ca1, -⟩ := ca.cons_inv
          obtain ⟨_, _, _, _, _, rfl, dnilB, ca2, -⟩ := ca1.cons_inv
          obtain ⟨rfl, rfl, rfl⟩ := ca2.nil_inv
          obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dvz
          obtain ⟨_, _, dn0, rfl, rfl⟩ := dnilB.store_inv
          obtain ⟨_, cna, rfl⟩ := dn0.construct_inv
          obtain ⟨rfl, rfl, rfl⟩ := cna.nil_inv
          obtain ⟨rfl, rfl, rfl⟩ := dl0.literal_inv
          obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dinp
          simp only [blockList_inst_ix, Value.type]
          have ext1 := Heap.Extends.snoc h_z (block128V Block.zero)
          have ext2 := Heap.Extends.snoc (h_z ++ [block128V Block.zero]) (.construct blockListEnum "Nil" [])
          have ext3 := Heap.Extends.snoc ((h_z ++ [block128V Block.zero]) ++ [.construct blockListEnum "Nil" []])
            (.construct blockListEnum "Cons" [.ptr block128Ty h_z.length, .ptr (.enum blockListEnum) (h_z ++ [block128V Block.zero]).length])
          have ext := (ext1.trans ext2).trans ext3
          have hrz : RepBlock128 (h_z ++ [block128V Block.zero]) Block.zero (.ptr block128Ty h_z.length) :=
            ⟨h_z.length, rfl, List.getElem?_concat_length⟩
          have hrnil := repBlockList_nil_snoc (h_z ++ [block128V Block.zero])
          refine ⟨_, _, ext,
            by rw [show min ([] : List UInt8).length (128 * (k + 1)) = 0 by simp, Nat.cast_zero],
            ?_, hs.mono ext⟩
          unfold chunkBlocksModel
          simp only [Nat.not_le.mpr (by decide : 0 < 128), ↓reduceIte]
          exact repBlockList_cons_snoc (hrz.mono ext2) hrnil
        · simp only [Nat.cast_zero, matchPattern_literal, ↓reduceIte, Except.ok.injEq,
            reduceCtorEq] at nm0
      | succ bn' =>
        have hne0 : ((bn' + 1 : Nat) : F) ≠ 0 := by
          intro h0
          have heq : ((bn' + 1 : Nat) : F) = ((0 : Nat) : F) := by
            simpa only [Nat.cast_zero] using h0
          have := natCast_inj_goldilocks (by omega) (by omega) heq
          omega
        rcases selectArm_cons_inv selb with ⟨mt0, rfl⟩ | ⟨-, selb2⟩
        · simp only [matchPattern_literal, eq_comm (a := (0 : F)), hne0, ↓reduceIte,
            Except.ok.injEq, reduceCtorEq] at mt0
        obtain ⟨rfl, rfl⟩ := selectArm_wildcard_inv selb2
        obtain ⟨_, targs, rfl⟩ := dbrb.tuple_inv
        obtain ⟨_, _, _, _, _, rfl, dnilB, a1, -⟩ := targs.cons_inv
        obtain ⟨_, _, _, _, _, rfl, dl0, a2, -⟩ := a1.cons_inv
        obtain ⟨_, _, _, _, _, rfl, dinp, a3, -⟩ := a2.cons_inv
        obtain ⟨rfl, rfl, rfl⟩ := a3.nil_inv
        obtain ⟨_, _, dc, rfl, rfl⟩ := dnilB.store_inv
        obtain ⟨_, ca, rfl⟩ := dc.construct_inv
        obtain ⟨rfl, rfl, rfl⟩ := ca.nil_inv
        obtain ⟨rfl, rfl, rfl⟩ := dl0.literal_inv
        obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dinp
        simp only [blockList_inst_ix, Value.type]
        refine ⟨_, _, Heap.Extends.snoc _ _,
          by rw [show min ([] : List UInt8).length (128 * (k + 1)) = 0 by simp, Nat.cast_zero],
          ?_, hs.mono (Heap.Extends.snoc _ _)⟩
        unfold chunkBlocksModel
        simp only [show ¬ bn' + 1 ≥ 128 by omega, Nat.add_one_ne_zero, ↓reduceIte]
        exact repBlockList_nil_snoc _
    · -- input ≠ Nil: match take_block128(input) { Full(blk, rest) => ..., Short(blk, count) => ... }
      obtain ⟨_, hm1, _, _, dcblk, hbrb⟩ := obsMatchEnum2_ix dcons
      obtain ⟨_, _, _, _, dinp, evblk⟩ := obsCall1_ix dcblk
      obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dinp
      obtain ⟨ext1, hblk⟩ := take_block128_refines hs evblk
      rcases hbrb with ⟨blkv, restv, heqb, dfull⟩ | ⟨blkv, cntv, heqb, dshort⟩
      · -- Full(blk, rest)
        rcases hblk with ⟨_, _, hsh, _⟩ | ⟨hle128, blkPtr, restPtr, hfu, hrblk, hsrest⟩
        · rw [heqb] at hsh; simp at hsh
        rw [heqb] at hfu
        simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hfu
        rcases hfu with ⟨rfl, rfl⟩
        obtain ⟨tailPtr, tlenV, remPtr, hm2, _, _, drec, dret⟩ := obsLetTuple3_ix dfull
        obtain ⟨_, _, _, _, _, _, _, drest, dadd1, evrec⟩ := obsCall2_ix drec
        obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) drest
        obtain ⟨_, _, _, _, _, dvbn, dl1, opadd1, -⟩ := dadd1.binary_inv
        obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dvbn
        obtain ⟨rfl, rfl, rfl⟩ := dl1.literal_inv
        obtain rfl := binop_add_ix opadd1
        rw [show ((blockNo : Nat) : F) + 1 = ((blockNo + 1 : Nat) : F) by push_cast; ring] at evrec
        obtain ⟨blksRec, remRec, ext2, hrec, hrblks, hsrem⟩ :=
          take_chunk_blocks_refines k (blockNo + 1) (by omega) hsrest evrec
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrec
        rcases hrec with ⟨rfl, rfl, rfl⟩
        obtain ⟨_, targs, rfl⟩ := dret.tuple_inv
        obtain ⟨_, _, _, _, _, rfl, dconsB, a1, -⟩ := targs.cons_inv
        obtain ⟨_, _, _, _, _, rfl, dsum, a2, -⟩ := a1.cons_inv
        obtain ⟨_, _, _, _, _, rfl, drem, a3, -⟩ := a2.cons_inv
        obtain ⟨rfl, rfl, rfl⟩ := a3.nil_inv
        obtain ⟨_, _, dcc, rfl, rfl⟩ := dconsB.store_inv
        obtain ⟨_, ca, rfl⟩ := dcc.construct_inv
        obtain ⟨_, _, _, _, _, rfl, dvblk, ca1, -⟩ := ca.cons_inv
        obtain ⟨_, _, _, _, _, rfl, dvtail, ca2, -⟩ := ca1.cons_inv
        obtain ⟨rfl, rfl, rfl⟩ := ca2.nil_inv
        obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dvblk
        obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dvtail
        obtain ⟨_, _, _, _, _, dl128, dvtlen, opsum, -⟩ := dsum.binary_inv
        obtain ⟨rfl, rfl, rfl⟩ := dl128.literal_inv
        obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dvtlen
        obtain rfl := binop_add_ix opsum
        obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) drem
        simp only [blockList_inst_ix, Value.type]
        have hsum_eq : (128 : F) + ((min (bytes.drop 128).length (128 * k) : Nat) : F) =
            ((min bytes.length (128 * (k + 1)) : Nat) : F) := by
          simp only [List.length_drop]
          simpa only [Nat.cast_add, Nat.cast_ofNat] using
            congrArg (Nat.cast : Nat → F)
              (show 128 + min (bytes.length - 128) (128 * k) = min bytes.length (128 * (k + 1)) by omega)
        have hdrop_eq : (bytes.drop 128).drop (128 * k) = bytes.drop (128 * (k + 1)) := by
          rw [List.drop_drop, show 128 + 128 * k = 128 * (k + 1) by omega]
        refine ⟨_, _, (ext1.trans ext2).trans (Heap.Extends.snoc _ _), by rw [hsum_eq], ?_, ?_⟩
        · have hmod : chunkBlocksModel blockNo bytes =
              bytesBlock ⟨bytes.toArray⟩ 0 :: chunkBlocksModel (blockNo + 1) (bytes.drop 128) := by
            cases bytes with
            | nil => exact absurd rfl hne
            | cons b bs =>
              conv_lhs => unfold chunkBlocksModel
              simp only [show ¬ blockNo ≥ 128 by omega, show ¬ (b :: bs).length < 128 by omega,
                ↓reduceIte]
          rw [hmod]
          exact repBlockList_cons_snoc (hrblk.mono ext2) hrblks
        · rw [← hdrop_eq]
          exact hsrem.mono (Heap.Extends.snoc _ _)
      · -- Short(blk, count)
        rcases hblk with ⟨hlt128, blkPtr, hsh, hrblk⟩ | ⟨_, _, _, hfu, _, _⟩
        · rw [heqb] at hsh
          simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hsh
          rcases hsh with ⟨rfl, rfl⟩
          obtain ⟨_, targs, rfl⟩ := dshort.tuple_inv
          obtain ⟨_, _, _, _, _, rfl, dconsB, a1, -⟩ := targs.cons_inv
          obtain ⟨_, _, _, _, _, rfl, dcnt, a2, -⟩ := a1.cons_inv
          obtain ⟨_, _, _, _, _, rfl, dnilS, a3, -⟩ := a2.cons_inv
          obtain ⟨rfl, rfl, rfl⟩ := a3.nil_inv
          obtain ⟨_, _, dcc, rfl, rfl⟩ := dconsB.store_inv
          obtain ⟨_, ca, rfl⟩ := dcc.construct_inv
          obtain ⟨_, _, _, _, _, rfl, dvblk, ca1, -⟩ := ca.cons_inv
          obtain ⟨_, _, _, _, _, rfl, dnilB, ca2, -⟩ := ca1.cons_inv
          obtain ⟨rfl, rfl, rfl⟩ := ca2.nil_inv
          obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dvblk
          obtain ⟨_, _, dnb, rfl, rfl⟩ := dnilB.store_inv
          obtain ⟨_, cnb, rfl⟩ := dnb.construct_inv
          obtain ⟨rfl, rfl, rfl⟩ := cnb.nil_inv
          obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dcnt
          obtain ⟨_, _, dns, rfl, rfl⟩ := dnilS.store_inv
          obtain ⟨_, cns, rfl⟩ := dns.construct_inv
          obtain ⟨rfl, rfl, rfl⟩ := cns.nil_inv
          simp only [blockList_inst_ix, byteStream_inst_ix, Value.type]
          have hmin : min bytes.length (128 * (k + 1)) = bytes.length := by omega
          have hdrop : bytes.drop (128 * (k + 1)) = [] := List.drop_eq_nil_of_le (by omega)
          refine ⟨_, _, ((ext1.trans (Heap.Extends.snoc _ _)).trans (Heap.Extends.snoc _ _)).trans (Heap.Extends.snoc _ _), by rw [hmin], ?_, ?_⟩
          · have hmod : chunkBlocksModel blockNo bytes = [bytesBlock ⟨bytes.toArray⟩ 0] := by
              cases bytes with
              | nil => exact absurd rfl hne
              | cons b bs =>
                unfold chunkBlocksModel
                simp only [show ¬ blockNo ≥ 128 by omega, hlt128, ↓reduceIte]
            rw [hmod]
            exact (repBlockList_cons_snoc (hrblk.mono (Heap.Extends.snoc _ _)) (repBlockList_nil_snoc _)).mono (Heap.Extends.snoc _ _)
          · rw [hdrop]
            exact stream64_nil_snoc _
        · rw [heqb] at hfu; simp at hfu

/-! ## `B2M16::compress_ref`, `B2M16::compress_pair`, and `B2M16::compress_chunk_blocks` -/

private theorem obsLetArray4_b2m {locals : Environment F Nat}
    {n0 n1 n2 n3 : String} {e body : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals
      (.letValue (.array [.bind n0, .bind n1, .bind n2, .bind n3]) e body) h r h' cs) :
    ∃ v0 v1 v2 v3 hm c1 c2, ObsExpr W [] locals e h (.tuple [v0, v1, v2, v3]) hm c1 ∧
      ObsExpr W [] ((n0, v0) :: (n1, v1) :: (n2, v2) :: (n3, v3) :: locals) body hm r h' c2 := by
  obtain ⟨_, hm, _, c1, c2, de, hmt, db, -⟩ := d.letValue_inv
  obtain ⟨_, rfl, -, ml0⟩ := matchPattern_array_inv hmt
  obtain ⟨v0, _, _, _, rfl, mt0, ml1, rfl⟩ := matchListWith_cons_inv ml0
  obtain rfl := matchPattern_bind_inv mt0
  obtain ⟨v1, _, _, _, rfl, mt1, ml2, rfl⟩ := matchListWith_cons_inv ml1
  obtain rfl := matchPattern_bind_inv mt1
  obtain ⟨v2, _, _, _, rfl, mt2, ml3, rfl⟩ := matchListWith_cons_inv ml2
  obtain rfl := matchPattern_bind_inv mt2
  obtain ⟨v3, _, _, _, rfl, mt3, ml4, rfl⟩ := matchListWith_cons_inv ml3
  obtain rfl := matchPattern_bind_inv mt3
  obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml4
  exact ⟨v0, v1, v2, v3, hm, c1, c2, de, db⟩

private structure HasState16 (locals : Environment F Nat) (s : Cryptix.CertiBlake2b.State) : Prop where
  v0 : locals.find? (·.1 == "v0") = some ("v0", u64W s.v0)
  v1 : locals.find? (·.1 == "v1") = some ("v1", u64W s.v1)
  v2 : locals.find? (·.1 == "v2") = some ("v2", u64W s.v2)
  v3 : locals.find? (·.1 == "v3") = some ("v3", u64W s.v3)
  v4 : locals.find? (·.1 == "v4") = some ("v4", u64W s.v4)
  v5 : locals.find? (·.1 == "v5") = some ("v5", u64W s.v5)
  v6 : locals.find? (·.1 == "v6") = some ("v6", u64W s.v6)
  v7 : locals.find? (·.1 == "v7") = some ("v7", u64W s.v7)
  v8 : locals.find? (·.1 == "v8") = some ("v8", u64W s.v8)
  v9 : locals.find? (·.1 == "v9") = some ("v9", u64W s.v9)
  v10 : locals.find? (·.1 == "v10") = some ("v10", u64W s.v10)
  v11 : locals.find? (·.1 == "v11") = some ("v11", u64W s.v11)
  v12 : locals.find? (·.1 == "v12") = some ("v12", u64W s.v12)
  v13 : locals.find? (·.1 == "v13") = some ("v13", u64W s.v13)
  v14 : locals.find? (·.1 == "v14") = some ("v14", u64W s.v14)
  v15 : locals.find? (·.1 == "v15") = some ("v15", u64W s.v15)

private theorem obsGVar_b2m {locals : Environment F Nat} {n0 n1 n2 n3 : String}
    {w0 w1 w2 w3 : UInt64} {m : Block} {j0 j1 : Nat} (hj0 : j0 < 16) (hj1 : j1 < 16)
    {body : Aiur.Generic.Expr F} {hb he : Heap F} {res : SourceValue F} {c : List (Call F)}
    (h0 : locals.find? (·.1 == n0) = some (n0, u64W w0))
    (h1 : locals.find? (·.1 == n1) = some (n1, u64W w1))
    (h2 : locals.find? (·.1 == n2) = some (n2, u64W w2))
    (h3 : locals.find? (·.1 == n3) = some (n3, u64W w3))
    (hm : locals.find? (·.1 == "m") = some ("m", block128V m))
    (de : ObsExpr W [] locals
      (.letValue (.array [.bind n0, .bind n1, .bind n2, .bind n3])
        (.call "Blake2b512::g_fn" (some [])
          [.var n0, .var n1, .var n2, .var n3, .index (.var "m") j0, .index (.var "m") j1])
        body) hb res he c) :
    let mv := #[m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7,
                m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15]
    let g := Cryptix.CertiBlake2b.mix w0 w1 w2 w3 mv[j0] mv[j1]
    ∃ c', ObsExpr W [] ((n0, u64W g.1) :: (n1, u64W g.2.1) ::
      (n2, u64W g.2.2.1) :: (n3, u64W g.2.2.2) :: locals) body hb res he c' := by
  obtain ⟨_, _, _, _, _, _, c2, dc, db⟩ := obsLetArray4_b2m de
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    da0, da1, da2, da3, da4, da5, evg⟩ := obsCall6_ix dc
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h0 da0
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h1 da1
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h2 da2
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix h3 da3
  obtain ⟨p4, rfl⟩ := obsIdx_ix hm da4; obtain rfl := ok_inj_ix ((proj_block128V_ix m j0 hj0).symm.trans p4)
  obtain ⟨p5, rfl⟩ := obsIdx_ix hm da5; obtain rfl := ok_inj_ix ((proj_block128V_ix m j1 hj1).symm.trans p5)
  obtain ⟨hg, rfl⟩ := g_fn_refines evg
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hg
  rcases hg with ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨c2, db⟩

private theorem obsInlinedRound_b2m {locals : Environment F Nat}
    {s : Cryptix.CertiBlake2b.State} {m : Block} {hd : Digest64}
    {i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 : Nat}
    (h0 : i0 < 16) (h1 : i1 < 16) (h2 : i2 < 16) (h3 : i3 < 16)
    (h4 : i4 < 16) (h5 : i5 < 16) (h6 : i6 < 16) (h7 : i7 < 16)
    (h8 : i8 < 16) (h9 : i9 < 16) (h10 : i10 < 16) (h11 : i11 < 16)
    (h12 : i12 < 16) (h13 : i13 < 16) (h14 : i14 < 16) (h15 : i15 < 16)
    {body : Aiur.Generic.Expr F} {hb he : Heap F} {res : SourceValue F} {c : List (Call F)}
    (hs : HasState16 locals s)
    (hm : locals.find? (·.1 == "m") = some ("m", block128V m))
    (hh : locals.find? (·.1 == "h") = some ("h", digest64V hd))
    (d : ObsExpr W [] locals
      (.letValue (.array [.bind "v0", .bind "v4", .bind "v8", .bind "v12"])
        (.call "Blake2b512::g_fn" (some []) [.var "v0", .var "v4", .var "v8", .var "v12", .index (.var "m") i0, .index (.var "m") i1])
      (.letValue (.array [.bind "v1", .bind "v5", .bind "v9", .bind "v13"])
        (.call "Blake2b512::g_fn" (some []) [.var "v1", .var "v5", .var "v9", .var "v13", .index (.var "m") i2, .index (.var "m") i3])
      (.letValue (.array [.bind "v2", .bind "v6", .bind "v10", .bind "v14"])
        (.call "Blake2b512::g_fn" (some []) [.var "v2", .var "v6", .var "v10", .var "v14", .index (.var "m") i4, .index (.var "m") i5])
      (.letValue (.array [.bind "v3", .bind "v7", .bind "v11", .bind "v15"])
        (.call "Blake2b512::g_fn" (some []) [.var "v3", .var "v7", .var "v11", .var "v15", .index (.var "m") i6, .index (.var "m") i7])
      (.letValue (.array [.bind "v0", .bind "v5", .bind "v10", .bind "v15"])
        (.call "Blake2b512::g_fn" (some []) [.var "v0", .var "v5", .var "v10", .var "v15", .index (.var "m") i8, .index (.var "m") i9])
      (.letValue (.array [.bind "v1", .bind "v6", .bind "v11", .bind "v12"])
        (.call "Blake2b512::g_fn" (some []) [.var "v1", .var "v6", .var "v11", .var "v12", .index (.var "m") i10, .index (.var "m") i11])
      (.letValue (.array [.bind "v2", .bind "v7", .bind "v8", .bind "v13"])
        (.call "Blake2b512::g_fn" (some []) [.var "v2", .var "v7", .var "v8", .var "v13", .index (.var "m") i12, .index (.var "m") i13])
      (.letValue (.array [.bind "v3", .bind "v4", .bind "v9", .bind "v14"])
        (.call "Blake2b512::g_fn" (some []) [.var "v3", .var "v4", .var "v9", .var "v14", .index (.var "m") i14, .index (.var "m") i15])
      body)))))))) hb res he c) :
    let mv := #[m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7,
                m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15]
    let pm : Block := ⟨mv[i0], mv[i1], mv[i2], mv[i3], mv[i4], mv[i5], mv[i6], mv[i7],
                       mv[i8], mv[i9], mv[i10], mv[i11], mv[i12], mv[i13], mv[i14], mv[i15]⟩
    ∃ locals' c',
      HasState16 locals' (Cryptix.CertiBlake2b.roundDiag (Cryptix.CertiBlake2b.roundCol s pm) pm) ∧
      locals'.find? (·.1 == "m") = some ("m", block128V m) ∧
      locals'.find? (·.1 == "h") = some ("h", digest64V hd) ∧
      ObsExpr W [] locals' body hb res he c' := by
  obtain ⟨_, d1⟩ := obsGVar_b2m h0 h1 hs.v0 hs.v4 hs.v8 hs.v12 hm d
  obtain ⟨_, d2⟩ := obsGVar_b2m h2 h3 (by find_tail_ix hs.v1) (by find_tail_ix hs.v5) (by find_tail_ix hs.v9) (by find_tail_ix hs.v13) (by find_tail_ix hm) d1
  obtain ⟨_, d3⟩ := obsGVar_b2m h4 h5 (by find_tail_ix hs.v2) (by find_tail_ix hs.v6) (by find_tail_ix hs.v10) (by find_tail_ix hs.v14) (by find_tail_ix hm) d2
  obtain ⟨_, d4⟩ := obsGVar_b2m h6 h7 (by find_tail_ix hs.v3) (by find_tail_ix hs.v7) (by find_tail_ix hs.v11) (by find_tail_ix hs.v15) (by find_tail_ix hm) d3
  obtain ⟨_, d5⟩ := obsGVar_b2m h8 h9 (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_tail_ix hm) d4
  obtain ⟨_, d6⟩ := obsGVar_b2m h10 h11 (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_tail_ix hm) d5
  obtain ⟨_, d7⟩ := obsGVar_b2m h12 h13 (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_tail_ix hm) d6
  obtain ⟨c8, d8⟩ := obsGVar_b2m h14 h15 (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_tail_ix hm) d7
  refine ⟨_, c8, ⟨by find_loc64, by find_loc64, by find_loc64, by find_loc64,
    by find_loc64, by find_loc64, by find_loc64, by find_loc64,
    by find_loc64, by find_loc64, by find_loc64, by find_loc64,
    by find_loc64, by find_loc64, by find_loc64, by find_loc64⟩,
    by find_tail_ix hm, by find_tail_ix hh, d8⟩

private theorem obsFinXorVar_b2m {locals : Environment F Nat} {hd : Digest64}
    {hw va vb : UInt64} {na nb : String} {i : Nat}
    (hproj : projectValue (digest64V hd) i = .ok (u64W hw))
    {hb he : Heap F} {res : SourceValue F} {cs : List (Call F)}
    (hh : locals.find? (·.1 == "h") = some ("h", digest64V hd))
    (ha : locals.find? (·.1 == na) = some (na, u64W va))
    (hbv : locals.find? (·.1 == nb) = some (nb, u64W vb))
    (d : ObsExpr W [] locals
      (.call "Blake2b512::u64_xor" (some [])
        [.index (.var "h") i,
         .call "Blake2b512::u64_xor" (some []) [.var na, .var nb]])
      hb res he cs) :
    res = u64W (hw ^^^ (va ^^^ vb)) ∧ he = hb := by
  obtain ⟨_, _, _, _, _, _, _, dhi, dinner, evouter⟩ := obsCall2_ix d
  obtain ⟨phi, rfl⟩ := obsIdx_ix hh dhi
  obtain rfl := ok_inj_ix (hproj.symm.trans phi)
  obtain ⟨_, _, _, _, _, _, _, dva, dvb, evin⟩ := obsCall2_ix dinner
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix ha dva
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix hbv dvb
  obtain ⟨rfl, rfl⟩ := u64_xor_refines evin
  exact u64_xor_refines evouter

private theorem hasState16_round_eq {loc : Environment F Nat} {s : Cryptix.CertiBlake2b.State}
    {m pm : Block} {r : Nat} (hpm : pm = Cryptix.CertiBlake2b.sigmaBlock r m)
    (hs : HasState16 loc (Cryptix.CertiBlake2b.roundDiag (Cryptix.CertiBlake2b.roundCol s pm) pm)) :
    HasState16 loc (Cryptix.CertiBlake2b.round r s m) := by
  subst hpm; exact hs

private theorem obsInlinedRound0_b2m {locals : Environment F Nat}
    {hd : Digest64} {m : Block} {w12 w13 w14 : UInt64}
    {body : Aiur.Generic.Expr F} {hb he : Heap F} {res : SourceValue F} {c : List (Call F)}
    (d : ObsExpr W [] locals
      (.letValue (.array [.bind "v0", .bind "v4", .bind "v8", .bind "v12"])
        (.call "Blake2b512::g_fn" (some []) [.index (.var "h") 0, .index (.var "h") 4, .index (.var "iv_w") 0, .var "v12", .index (.var "m") 0, .index (.var "m") 1])
      (.letValue (.array [.bind "v1", .bind "v5", .bind "v9", .bind "v13"])
        (.call "Blake2b512::g_fn" (some []) [.index (.var "h") 1, .index (.var "h") 5, .index (.var "iv_w") 1, .var "v13", .index (.var "m") 2, .index (.var "m") 3])
      (.letValue (.array [.bind "v2", .bind "v6", .bind "v10", .bind "v14"])
        (.call "Blake2b512::g_fn" (some []) [.index (.var "h") 2, .index (.var "h") 6, .index (.var "iv_w") 2, .var "v14", .index (.var "m") 4, .index (.var "m") 5])
      (.letValue (.array [.bind "v3", .bind "v7", .bind "v11", .bind "v15"])
        (.call "Blake2b512::g_fn" (some []) [.index (.var "h") 3, .index (.var "h") 7, .index (.var "iv_w") 3, .index (.var "iv_w") 7, .index (.var "m") 6, .index (.var "m") 7])
      (.letValue (.array [.bind "v0", .bind "v5", .bind "v10", .bind "v15"])
        (.call "Blake2b512::g_fn" (some []) [.var "v0", .var "v5", .var "v10", .var "v15", .index (.var "m") 8, .index (.var "m") 9])
      (.letValue (.array [.bind "v1", .bind "v6", .bind "v11", .bind "v12"])
        (.call "Blake2b512::g_fn" (some []) [.var "v1", .var "v6", .var "v11", .var "v12", .index (.var "m") 10, .index (.var "m") 11])
      (.letValue (.array [.bind "v2", .bind "v7", .bind "v8", .bind "v13"])
        (.call "Blake2b512::g_fn" (some []) [.var "v2", .var "v7", .var "v8", .var "v13", .index (.var "m") 12, .index (.var "m") 13])
      (.letValue (.array [.bind "v3", .bind "v4", .bind "v9", .bind "v14"])
        (.call "Blake2b512::g_fn" (some []) [.var "v3", .var "v4", .var "v9", .var "v14", .index (.var "m") 14, .index (.var "m") 15])
      body)))))))) hb res he c)
    (hh : locals.find? (·.1 == "h") = some ("h", digest64V hd))
    (hm : locals.find? (·.1 == "m") = some ("m", block128V m))
    (hiv : locals.find? (·.1 == "iv_w") = some ("iv_w", digest64V Cryptix.CertiBlake2b.iv))
    (hv12 : locals.find? (·.1 == "v12") = some ("v12", u64W w12))
    (hv13 : locals.find? (·.1 == "v13") = some ("v13", u64W w13))
    (hv14 : locals.find? (·.1 == "v14") = some ("v14", u64W w14)) :
    let s0 : Cryptix.CertiBlake2b.State :=
      ⟨hd.w0, hd.w1, hd.w2, hd.w3, hd.w4, hd.w5, hd.w6, hd.w7,
       Cryptix.CertiBlake2b.iv.w0, Cryptix.CertiBlake2b.iv.w1,
       Cryptix.CertiBlake2b.iv.w2, Cryptix.CertiBlake2b.iv.w3,
       w12, w13, w14, Cryptix.CertiBlake2b.iv.w7⟩
    ∃ locals' c',
      HasState16 locals' (Cryptix.CertiBlake2b.round 0 s0 m) ∧
      locals'.find? (·.1 == "m") = some ("m", block128V m) ∧
      locals'.find? (·.1 == "h") = some ("h", digest64V hd) ∧
      ObsExpr W [] locals' body hb res he c' := by
  -- Col 0
  obtain ⟨_, _, _, _, _, _, _, dc0, dr0a⟩ := obsLetArray4_b2m d
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    g0a, g0b, g0c, g0d, g0x, g0y, evg0⟩ := obsCall6_ix dc0
  obtain ⟨p0a, rfl⟩ := obsIdx_ix hh g0a; obtain rfl := ok_inj_ix ((proj_digest64V_ix hd 0 (by decide)).symm.trans p0a)
  obtain ⟨p0b, rfl⟩ := obsIdx_ix hh g0b; obtain rfl := ok_inj_ix ((proj_digest64V_ix hd 4 (by decide)).symm.trans p0b)
  obtain ⟨p0c, rfl⟩ := obsIdx_ix hiv g0c; obtain rfl := ok_inj_ix ((proj_digest64V_ix Cryptix.CertiBlake2b.iv 0 (by decide)).symm.trans p0c)
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix hv12 g0d
  obtain ⟨p0x, rfl⟩ := obsIdx_ix hm g0x; obtain rfl := ok_inj_ix ((proj_block128V_ix m 0 (by decide)).symm.trans p0x)
  obtain ⟨p0y, rfl⟩ := obsIdx_ix hm g0y; obtain rfl := ok_inj_ix ((proj_block128V_ix m 1 (by decide)).symm.trans p0y)
  obtain ⟨hg0, rfl⟩ := g_fn_refines evg0
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hg0; rcases hg0 with ⟨rfl, rfl, rfl, rfl⟩
  -- Col 1
  obtain ⟨_, _, _, _, _, _, _, dc1, dr0b⟩ := obsLetArray4_b2m dr0a
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    g1a, g1b, g1c, g1d, g1x, g1y, evg1⟩ := obsCall6_ix dc1
  obtain ⟨p1a, rfl⟩ := obsIdx_ix (by find_tail_ix hh) g1a; obtain rfl := ok_inj_ix ((proj_digest64V_ix hd 1 (by decide)).symm.trans p1a)
  obtain ⟨p1b, rfl⟩ := obsIdx_ix (by find_tail_ix hh) g1b; obtain rfl := ok_inj_ix ((proj_digest64V_ix hd 5 (by decide)).symm.trans p1b)
  obtain ⟨p1c, rfl⟩ := obsIdx_ix (by find_tail_ix hiv) g1c; obtain rfl := ok_inj_ix ((proj_digest64V_ix Cryptix.CertiBlake2b.iv 1 (by decide)).symm.trans p1c)
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_tail_ix hv13) g1d
  obtain ⟨p1x, rfl⟩ := obsIdx_ix (by find_tail_ix hm) g1x; obtain rfl := ok_inj_ix ((proj_block128V_ix m 2 (by decide)).symm.trans p1x)
  obtain ⟨p1y, rfl⟩ := obsIdx_ix (by find_tail_ix hm) g1y; obtain rfl := ok_inj_ix ((proj_block128V_ix m 3 (by decide)).symm.trans p1y)
  obtain ⟨hg1, rfl⟩ := g_fn_refines evg1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hg1; rcases hg1 with ⟨rfl, rfl, rfl, rfl⟩
  -- Col 2
  obtain ⟨_, _, _, _, _, _, _, dc2, dr0c⟩ := obsLetArray4_b2m dr0b
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    g2a, g2b, g2c, g2d, g2x, g2y, evg2⟩ := obsCall6_ix dc2
  obtain ⟨p2a, rfl⟩ := obsIdx_ix (by find_tail_ix hh) g2a; obtain rfl := ok_inj_ix ((proj_digest64V_ix hd 2 (by decide)).symm.trans p2a)
  obtain ⟨p2b, rfl⟩ := obsIdx_ix (by find_tail_ix hh) g2b; obtain rfl := ok_inj_ix ((proj_digest64V_ix hd 6 (by decide)).symm.trans p2b)
  obtain ⟨p2c, rfl⟩ := obsIdx_ix (by find_tail_ix hiv) g2c; obtain rfl := ok_inj_ix ((proj_digest64V_ix Cryptix.CertiBlake2b.iv 2 (by decide)).symm.trans p2c)
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_tail_ix hv14) g2d
  obtain ⟨p2x, rfl⟩ := obsIdx_ix (by find_tail_ix hm) g2x; obtain rfl := ok_inj_ix ((proj_block128V_ix m 4 (by decide)).symm.trans p2x)
  obtain ⟨p2y, rfl⟩ := obsIdx_ix (by find_tail_ix hm) g2y; obtain rfl := ok_inj_ix ((proj_block128V_ix m 5 (by decide)).symm.trans p2y)
  obtain ⟨hg2, rfl⟩ := g_fn_refines evg2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hg2; rcases hg2 with ⟨rfl, rfl, rfl, rfl⟩
  -- Col 3
  obtain ⟨_, _, _, _, _, _, _, dc3, dr0d⟩ := obsLetArray4_b2m dr0c
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    g3a, g3b, g3c, g3d, g3x, g3y, evg3⟩ := obsCall6_ix dc3
  obtain ⟨p3a, rfl⟩ := obsIdx_ix (by find_tail_ix hh) g3a; obtain rfl := ok_inj_ix ((proj_digest64V_ix hd 3 (by decide)).symm.trans p3a)
  obtain ⟨p3b, rfl⟩ := obsIdx_ix (by find_tail_ix hh) g3b; obtain rfl := ok_inj_ix ((proj_digest64V_ix hd 7 (by decide)).symm.trans p3b)
  obtain ⟨p3c, rfl⟩ := obsIdx_ix (by find_tail_ix hiv) g3c; obtain rfl := ok_inj_ix ((proj_digest64V_ix Cryptix.CertiBlake2b.iv 3 (by decide)).symm.trans p3c)
  obtain ⟨p3d, rfl⟩ := obsIdx_ix (by find_tail_ix hiv) g3d; obtain rfl := ok_inj_ix ((proj_digest64V_ix Cryptix.CertiBlake2b.iv 7 (by decide)).symm.trans p3d)
  obtain ⟨p3x, rfl⟩ := obsIdx_ix (by find_tail_ix hm) g3x; obtain rfl := ok_inj_ix ((proj_block128V_ix m 6 (by decide)).symm.trans p3x)
  obtain ⟨p3y, rfl⟩ := obsIdx_ix (by find_tail_ix hm) g3y; obtain rfl := ok_inj_ix ((proj_block128V_ix m 7 (by decide)).symm.trans p3y)
  obtain ⟨hg3, rfl⟩ := g_fn_refines evg3
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hg3; rcases hg3 with ⟨rfl, rfl, rfl, rfl⟩
  -- Diag 0..3
  obtain ⟨_, dr0e⟩ := obsGVar_b2m (by decide) (by decide) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_tail_ix hm) dr0d
  obtain ⟨_, dr0f⟩ := obsGVar_b2m (by decide) (by decide) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_tail_ix hm) dr0e
  obtain ⟨_, dr0g⟩ := obsGVar_b2m (by decide) (by decide) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_tail_ix hm) dr0f
  obtain ⟨c1, dr1⟩ := obsGVar_b2m (by decide) (by decide) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_tail_ix hm) dr0g
  refine ⟨_, c1, ⟨by find_loc64, by find_loc64, by find_loc64, by find_loc64,
    by find_loc64, by find_loc64, by find_loc64, by find_loc64,
    by find_loc64, by find_loc64, by find_loc64, by find_loc64,
    by find_loc64, by find_loc64, by find_loc64, by find_loc64⟩,
    by find_tail_ix hm, by find_tail_ix hh, dr1⟩

private theorem obsFinalize_b2m {locals : Environment F Nat} {hd : Digest64}
    {s : Cryptix.CertiBlake2b.State} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (hh : locals.find? (·.1 == "h") = some ("h", digest64V hd))
    (hs : HasState16 locals s)
    (d : ObsExpr W [] locals
      (.store (.array [
        .call "Blake2b512::u64_xor" (some []) [.index (.var "h") 0, .call "Blake2b512::u64_xor" (some []) [.var "v0", .var "v8"]],
        .call "Blake2b512::u64_xor" (some []) [.index (.var "h") 1, .call "Blake2b512::u64_xor" (some []) [.var "v1", .var "v9"]],
        .call "Blake2b512::u64_xor" (some []) [.index (.var "h") 2, .call "Blake2b512::u64_xor" (some []) [.var "v2", .var "v10"]],
        .call "Blake2b512::u64_xor" (some []) [.index (.var "h") 3, .call "Blake2b512::u64_xor" (some []) [.var "v3", .var "v11"]],
        .call "Blake2b512::u64_xor" (some []) [.index (.var "h") 4, .call "Blake2b512::u64_xor" (some []) [.var "v4", .var "v12"]],
        .call "Blake2b512::u64_xor" (some []) [.index (.var "h") 5, .call "Blake2b512::u64_xor" (some []) [.var "v5", .var "v13"]],
        .call "Blake2b512::u64_xor" (some []) [.index (.var "h") 6, .call "Blake2b512::u64_xor" (some []) [.var "v6", .var "v14"]],
        .call "Blake2b512::u64_xor" (some []) [.index (.var "h") 7, .call "Blake2b512::u64_xor" (some []) [.var "v7", .var "v15"]]]))
      h r h' cs) :
    Heap.Extends h h' ∧ RepDigest64 h' (Cryptix.CertiBlake2b.finalizeCompress hd s) r := by
  obtain ⟨_, _, darr, rfl, rfl⟩ := d.store_inv
  obtain ⟨_, fargs, rfl⟩ := darr.array_inv
  obtain ⟨_, _, _, _, _, rfl, dfx0, fa1, -⟩ := fargs.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dfx1, fa2, -⟩ := fa1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dfx2, fa3, -⟩ := fa2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dfx3, fa4, -⟩ := fa3.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dfx4, fa5, -⟩ := fa4.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dfx5, fa6, -⟩ := fa5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dfx6, fa7, -⟩ := fa6.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dfx7, fa8, -⟩ := fa7.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := fa8.nil_inv
  obtain ⟨rfl, rfl⟩ := obsFinXorVar_b2m (i := 0) (hw := hd.w0) rfl hh hs.v0 hs.v8 dfx0
  obtain ⟨rfl, rfl⟩ := obsFinXorVar_b2m (i := 1) (hw := hd.w1) rfl hh hs.v1 hs.v9 dfx1
  obtain ⟨rfl, rfl⟩ := obsFinXorVar_b2m (i := 2) (hw := hd.w2) rfl hh hs.v2 hs.v10 dfx2
  obtain ⟨rfl, rfl⟩ := obsFinXorVar_b2m (i := 3) (hw := hd.w3) rfl hh hs.v3 hs.v11 dfx3
  obtain ⟨rfl, rfl⟩ := obsFinXorVar_b2m (i := 4) (hw := hd.w4) rfl hh hs.v4 hs.v12 dfx4
  obtain ⟨rfl, rfl⟩ := obsFinXorVar_b2m (i := 5) (hw := hd.w5) rfl hh hs.v5 hs.v13 dfx5
  obtain ⟨rfl, rfl⟩ := obsFinXorVar_b2m (i := 6) (hw := hd.w6) rfl hh hs.v6 hs.v14 dfx6
  obtain ⟨rfl, rfl⟩ := obsFinXorVar_b2m (i := 7) (hw := hd.w7) rfl hh hs.v7 hs.v15 dfx7
  have hxor_assoc : ∀ a b c : UInt64, a ^^^ (b ^^^ c) = a ^^^ b ^^^ c := fun a b c => by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_xor]
    exact (Nat.xor_assoc a.toNat b.toNat c.toNat).symm
  have hval : Value.tuple [
      u64W (hd.w0 ^^^ (s.v0 ^^^ s.v8)), u64W (hd.w1 ^^^ (s.v1 ^^^ s.v9)),
      u64W (hd.w2 ^^^ (s.v2 ^^^ s.v10)), u64W (hd.w3 ^^^ (s.v3 ^^^ s.v11)),
      u64W (hd.w4 ^^^ (s.v4 ^^^ s.v12)), u64W (hd.w5 ^^^ (s.v5 ^^^ s.v13)),
      u64W (hd.w6 ^^^ (s.v6 ^^^ s.v14)), u64W (hd.w7 ^^^ (s.v7 ^^^ s.v15))] =
      digest64V (Cryptix.CertiBlake2b.finalizeCompress hd s) := by
    simp only [Cryptix.CertiBlake2b.finalizeCompress, digest64V, hxor_assoc]
  rw [hval, digest64V_type]
  exact ⟨Heap.Extends.snoc _ _, ⟨_, rfl, List.getElem?_concat_length⟩⟩

private theorem compress_eq_chain (hd : Digest64) (m : Block) (tLo tHi : UInt64) (isLast : Bool)
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 : Cryptix.CertiBlake2b.State)
    (h0 : s0 = Cryptix.CertiBlake2b.initCompressState hd tLo tHi isLast)
    (h1 : s1 = Cryptix.CertiBlake2b.round 0 s0 m)
    (h2 : s2 = Cryptix.CertiBlake2b.round 1 s1 m)
    (h3 : s3 = Cryptix.CertiBlake2b.round 2 s2 m)
    (h4 : s4 = Cryptix.CertiBlake2b.round 3 s3 m)
    (h5 : s5 = Cryptix.CertiBlake2b.round 4 s4 m)
    (h6 : s6 = Cryptix.CertiBlake2b.round 5 s5 m)
    (h7 : s7 = Cryptix.CertiBlake2b.round 6 s6 m)
    (h8 : s8 = Cryptix.CertiBlake2b.round 7 s7 m)
    (h9 : s9 = Cryptix.CertiBlake2b.round 8 s8 m)
    (h10 : s10 = Cryptix.CertiBlake2b.round 9 s9 m)
    (h11 : s11 = Cryptix.CertiBlake2b.round 10 s10 m)
    (h12 : s12 = Cryptix.CertiBlake2b.round 11 s11 m) :
    compress hd m tLo tHi isLast = Cryptix.CertiBlake2b.finalizeCompress hd s12 := by
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12; rfl

/-- **`B2M16::compress_ref`** computes RFC 7693 §3.2 `Cryptix.CertiBlake2b.compress` with all
12 rounds inlined and allocates the resulting `DigestRef`. -/
theorem compress_ref_refines {hd : Digest64} {m : Block} {tLo tHi : UInt64} {isLast : Bool}
    {hdPtr blkPtr r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hrh : RepDigest64 h hd hdPtr) (hrb : RepBlock128 h m blkPtr)
    (ev : ObsFn W "B2M16::compress_ref"
      [hdPtr, blkPtr, u64W tLo, u64W tHi, .field (if isLast then 1 else 0)]
      h r h' cs) :
    Heap.Extends h h' ∧ RepDigest64 h' (compress hd m tLo tHi isLast) r := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.B2M16.compress_ref.lookup
    (by simp [IxVM_A.B2M16.compress_ref, ControlLower.hasControl]) ev
  simp only [IxVM_A.B2M16.compress_ref, List.map, List.zip, List.zipWith] at d0
  -- let h = *(h_ref)
  obtain ⟨_, _, _, _, dldh, d1⟩ := obsLetBind_ix d0; clear d0
  obtain ⟨_, dvhref, hlh⟩ := dldh.load_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dvhref
  obtain rfl := ok_inj_ix ((load_digest64 hrh).symm.trans hlh)
  -- let m = *(blk_ref)
  obtain ⟨_, _, _, _, dldm, d2⟩ := obsLetBind_ix d1; clear d1
  obtain ⟨_, dvbref, hlm⟩ := dldm.load_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dvbref
  obtain rfl := ok_inj_ix ((load_block128 hrb).symm.trans hlm)
  -- let iv_w = Blake2b512::iv()
  obtain ⟨_, _, _, _, div, d3⟩ := obsLetBind_ix d2; clear d2
  obtain ⟨_, eviv⟩ := obsCall0_ix div
  obtain ⟨rfl, rfl⟩ := iv_refines eviv
  -- let v12 = u64_xor(iv_w[4], t_lo)
  obtain ⟨_, _, _, _, dv12, d4⟩ := obsLetBind_ix d3; clear d3
  obtain ⟨_, _, _, _, _, _, _, da12, db12, ev12⟩ := obsCall2_ix dv12
  obtain ⟨p12, rfl⟩ := obsIdx_ix obs_find_head_ix da12
  obtain rfl := ok_inj_ix ((proj_digest64V_ix Cryptix.CertiBlake2b.iv 4 (by decide)).symm.trans p12)
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) db12
  obtain ⟨rfl, rfl⟩ := u64_xor_refines ev12
  -- let v13 = u64_xor(iv_w[5], t_hi)
  obtain ⟨_, _, _, _, dv13, d5⟩ := obsLetBind_ix d4; clear d4
  obtain ⟨_, _, _, _, _, _, _, da13, db13, ev13⟩ := obsCall2_ix dv13
  obtain ⟨p13, rfl⟩ := obsIdx_ix (by find_loc64) da13
  obtain rfl := ok_inj_ix ((proj_digest64V_ix Cryptix.CertiBlake2b.iv 5 (by decide)).symm.trans p13)
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) db13
  obtain ⟨rfl, rfl⟩ := u64_xor_refines ev13
  -- let f0 = match is_last { 0 => ZERO, _ => MAX }
  obtain ⟨f0V, hf0, _, _, df0, d6⟩ := obsLetBind_ix d5; clear d5
  obtain ⟨_, h_f0, _, _, _, _, dsc, sel, dbr, -⟩ := df0.matchValue_inv
  obtain ⟨rfl, heq_hf0, rfl⟩ := obsVar_ix (by find_loc64) dsc
  have hf0_eq : f0V = u64W (if isLast then 0xffffffffffffffff else 0) ∧ hf0 = h_f0 := by
    cases isLast
    · simp only [Bool.false_eq_true, ↓reduceIte] at sel ⊢
      rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨nm, -⟩
      · simp only [matchPattern_literal, ↓reduceIte, Except.ok.injEq, Option.some.injEq] at mt
        subst mt
        exact obsGlobal_u64Zero_ix dbr
      · simp only [matchPattern_literal, ↓reduceIte, Except.ok.injEq, reduceCtorEq] at nm
    · simp only [↓reduceIte] at sel ⊢
      rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨-, sel2⟩
      · simp only [matchPattern_literal, zero_ne_one, ↓reduceIte, Except.ok.injEq,
          reduceCtorEq] at mt
      · obtain ⟨rfl, rfl⟩ := selectArm_wildcard_inv sel2
        exact obsGlobal_u64Max_ix dbr
  rcases hf0_eq with ⟨rfl, rfl⟩
  obtain rfl := heq_hf0
  -- let v14 = u64_xor(iv_w[6], f0)
  obtain ⟨_, _, _, _, dv14, d7⟩ := obsLetBind_ix d6; clear d6
  obtain ⟨_, _, _, _, _, _, _, da14, db14, ev14⟩ := obsCall2_ix dv14
  obtain ⟨p14, rfl⟩ := obsIdx_ix (by find_loc64) da14
  obtain rfl := ok_inj_ix ((proj_digest64V_ix Cryptix.CertiBlake2b.iv 6 (by decide)).symm.trans p14)
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix db14
  obtain ⟨rfl, rfl⟩ := u64_xor_refines ev14
  -- Introduce truly opaque round states `s0..s12` so `whnf` never unfolds `mix` across rounds
  obtain ⟨s0, hs0_eq⟩ : ∃ s, s = Cryptix.CertiBlake2b.initCompressState hd tLo tHi isLast := ⟨_, rfl⟩
  obtain ⟨s1, hs1_eq⟩ : ∃ s, s = Cryptix.CertiBlake2b.round 0 s0 m := ⟨_, rfl⟩
  obtain ⟨s2, hs2_eq⟩ : ∃ s, s = Cryptix.CertiBlake2b.round 1 s1 m := ⟨_, rfl⟩
  obtain ⟨s3, hs3_eq⟩ : ∃ s, s = Cryptix.CertiBlake2b.round 2 s2 m := ⟨_, rfl⟩
  obtain ⟨s4, hs4_eq⟩ : ∃ s, s = Cryptix.CertiBlake2b.round 3 s3 m := ⟨_, rfl⟩
  obtain ⟨s5, hs5_eq⟩ : ∃ s, s = Cryptix.CertiBlake2b.round 4 s4 m := ⟨_, rfl⟩
  obtain ⟨s6, hs6_eq⟩ : ∃ s, s = Cryptix.CertiBlake2b.round 5 s5 m := ⟨_, rfl⟩
  obtain ⟨s7, hs7_eq⟩ : ∃ s, s = Cryptix.CertiBlake2b.round 6 s6 m := ⟨_, rfl⟩
  obtain ⟨s8, hs8_eq⟩ : ∃ s, s = Cryptix.CertiBlake2b.round 7 s7 m := ⟨_, rfl⟩
  obtain ⟨s9, hs9_eq⟩ : ∃ s, s = Cryptix.CertiBlake2b.round 8 s8 m := ⟨_, rfl⟩
  obtain ⟨s10, hs10_eq⟩ : ∃ s, s = Cryptix.CertiBlake2b.round 9 s9 m := ⟨_, rfl⟩
  obtain ⟨s11, hs11_eq⟩ : ∃ s, s = Cryptix.CertiBlake2b.round 10 s10 m := ⟨_, rfl⟩
  obtain ⟨s12, hs12_eq⟩ : ∃ s, s = Cryptix.CertiBlake2b.round 11 s11 m := ⟨_, rfl⟩
  -- Round 0
  obtain ⟨loc1, _, hs1, hm1, hh1, dr1⟩ := obsInlinedRound0_b2m d7
    (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) (by find_loc64) obs_find_head_ix
  have hs1' : HasState16 loc1 s1 := by
    have h0' : (⟨hd.w0, hd.w1, hd.w2, hd.w3, hd.w4, hd.w5, hd.w6, hd.w7,
        Cryptix.CertiBlake2b.iv.w0, Cryptix.CertiBlake2b.iv.w1,
        Cryptix.CertiBlake2b.iv.w2, Cryptix.CertiBlake2b.iv.w3,
        Cryptix.CertiBlake2b.iv.w4 ^^^ tLo, Cryptix.CertiBlake2b.iv.w5 ^^^ tHi,
        Cryptix.CertiBlake2b.iv.w6 ^^^ (if isLast then 0xffffffffffffffff else 0),
        Cryptix.CertiBlake2b.iv.w7⟩ : Cryptix.CertiBlake2b.State) = s0 := hs0_eq.symm
    rw [hs1_eq, ← h0']; exact hs1
  clear d7 hs1
  -- Rounds 1..11
  obtain ⟨loc2, _, hs2, hm2, hh2, dr2⟩ := obsInlinedRound_b2m
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hs1' hm1 hh1 dr1
  have hs2' : HasState16 loc2 s2 := hs2_eq.symm ▸ hasState16_round_eq (r := 1) rfl hs2
  clear loc1 hs1' hm1 hh1 dr1 hs2
  obtain ⟨loc3, _, hs3, hm3, hh3, dr3⟩ := obsInlinedRound_b2m
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hs2' hm2 hh2 dr2
  have hs3' : HasState16 loc3 s3 := hs3_eq.symm ▸ hasState16_round_eq (r := 2) rfl hs3
  clear loc2 hs2' hm2 hh2 dr2 hs3
  obtain ⟨loc4, _, hs4, hm4, hh4, dr4⟩ := obsInlinedRound_b2m
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hs3' hm3 hh3 dr3
  have hs4' : HasState16 loc4 s4 := hs4_eq.symm ▸ hasState16_round_eq (r := 3) rfl hs4
  clear loc3 hs3' hm3 hh3 dr3 hs4
  obtain ⟨loc5, _, hs5, hm5, hh5, dr5⟩ := obsInlinedRound_b2m
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hs4' hm4 hh4 dr4
  have hs5' : HasState16 loc5 s5 := hs5_eq.symm ▸ hasState16_round_eq (r := 4) rfl hs5
  clear loc4 hs4' hm4 hh4 dr4 hs5
  obtain ⟨loc6, _, hs6, hm6, hh6, dr6⟩ := obsInlinedRound_b2m
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hs5' hm5 hh5 dr5
  have hs6' : HasState16 loc6 s6 := hs6_eq.symm ▸ hasState16_round_eq (r := 5) rfl hs6
  clear loc5 hs5' hm5 hh5 dr5 hs6
  obtain ⟨loc7, _, hs7, hm7, hh7, dr7⟩ := obsInlinedRound_b2m
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hs6' hm6 hh6 dr6
  have hs7' : HasState16 loc7 s7 := hs7_eq.symm ▸ hasState16_round_eq (r := 6) rfl hs7
  clear loc6 hs6' hm6 hh6 dr6 hs7
  obtain ⟨loc8, _, hs8, hm8, hh8, dr8⟩ := obsInlinedRound_b2m
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hs7' hm7 hh7 dr7
  have hs8' : HasState16 loc8 s8 := hs8_eq.symm ▸ hasState16_round_eq (r := 7) rfl hs8
  clear loc7 hs7' hm7 hh7 dr7 hs8
  obtain ⟨loc9, _, hs9, hm9, hh9, dr9⟩ := obsInlinedRound_b2m
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hs8' hm8 hh8 dr8
  have hs9' : HasState16 loc9 s9 := hs9_eq.symm ▸ hasState16_round_eq (r := 8) rfl hs9
  clear loc8 hs8' hm8 hh8 dr8 hs9
  obtain ⟨loc10, _, hs10, hm10, hh10, dr10⟩ := obsInlinedRound_b2m
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hs9' hm9 hh9 dr9
  have hs10' : HasState16 loc10 s10 := hs10_eq.symm ▸ hasState16_round_eq (r := 9) rfl hs10
  clear loc9 hs9' hm9 hh9 dr9 hs10
  obtain ⟨loc11, _, hs11, hm11, hh11, dr11⟩ := obsInlinedRound_b2m
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hs10' hm10 hh10 dr10
  have hs11' : HasState16 loc11 s11 := hs11_eq.symm ▸ hasState16_round_eq (r := 10) rfl hs11
  clear loc10 hs10' hm10 hh10 dr10 hs11
  obtain ⟨loc12, _, hs12, -, hh12, dr12⟩ := obsInlinedRound_b2m
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hs11' hm11 hh11 dr11
  have hs12' : HasState16 loc12 s12 := hs12_eq.symm ▸ hasState16_round_eq (r := 11) rfl hs12
  clear loc11 hs11' hm11 hh11 dr11 hs12
  rw [compress_eq_chain hd m tLo tHi isLast s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12
    hs0_eq hs1_eq hs2_eq hs3_eq hs4_eq hs5_eq hs6_eq hs7_eq hs8_eq hs9_eq hs10_eq hs11_eq hs12_eq]
  exact obsFinalize_b2m hh12 hs12' dr12

/-- **`B2M16::compress_pair`** computes single-block 128-byte parent node compression via
`B2M16::compress_ref`, extending the heap. -/
theorem b2m16_compress_pair_refines {initH left right : Digest64} {r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "B2M16::compress_pair"
      [digest64V initH, digest64V left, digest64V right] h r h' cs) :
    Heap.Extends h h' ∧ r = digest64V (compress initH (pair64Block left right) 128 0 true) := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.B2M16.compress_pair.lookup
    (by simp [IxVM_A.B2M16.compress_pair, ControlLower.hasControl]) ev
  simp only [IxVM_A.B2M16.compress_pair, List.map, List.zip, List.zipWith] at d0
  -- let block: Block128 = [left[0..7], right[0..7]]
  obtain ⟨_, _, _, _, dblk, d1⟩ := obsLetBind_ix d0
  obtain ⟨_, dbi1, hap1⟩ := dblk.builtin_inv
  obtain ⟨_, _, _, _, _, rfl, darr1, dae1, -⟩ := dbi1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dae1.nil_inv
  have rfl_b := Builtin.ascribe_inv hap1; subst rfl_b
  obtain ⟨_, args1, rfl⟩ := darr1.array_inv
  obtain ⟨_, _, _, _, _, rfl, dl0, a1, -⟩ := args1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dl1, a2, -⟩ := a1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dl2, a3, -⟩ := a2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dl3, a4, -⟩ := a3.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dl4, a5, -⟩ := a4.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dl5, a6, -⟩ := a5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dl6, a7, -⟩ := a6.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dl7, a8, -⟩ := a7.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dr0, a9, -⟩ := a8.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dr1, a10, -⟩ := a9.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dr2, a11, -⟩ := a10.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dr3, a12, -⟩ := a11.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dr4, a13, -⟩ := a12.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dr5, a14, -⟩ := a13.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dr6, a15, -⟩ := a14.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dr7, a16, -⟩ := a15.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a16.nil_inv
  obtain ⟨pl0, rfl⟩ := obsIdx_ix (by find_loc64) dl0; obtain rfl := ok_inj_ix ((proj_digest64V_ix left 0 (by decide)).symm.trans pl0)
  obtain ⟨pl1, rfl⟩ := obsIdx_ix (by find_loc64) dl1; obtain rfl := ok_inj_ix ((proj_digest64V_ix left 1 (by decide)).symm.trans pl1)
  obtain ⟨pl2, rfl⟩ := obsIdx_ix (by find_loc64) dl2; obtain rfl := ok_inj_ix ((proj_digest64V_ix left 2 (by decide)).symm.trans pl2)
  obtain ⟨pl3, rfl⟩ := obsIdx_ix (by find_loc64) dl3; obtain rfl := ok_inj_ix ((proj_digest64V_ix left 3 (by decide)).symm.trans pl3)
  obtain ⟨pl4, rfl⟩ := obsIdx_ix (by find_loc64) dl4; obtain rfl := ok_inj_ix ((proj_digest64V_ix left 4 (by decide)).symm.trans pl4)
  obtain ⟨pl5, rfl⟩ := obsIdx_ix (by find_loc64) dl5; obtain rfl := ok_inj_ix ((proj_digest64V_ix left 5 (by decide)).symm.trans pl5)
  obtain ⟨pl6, rfl⟩ := obsIdx_ix (by find_loc64) dl6; obtain rfl := ok_inj_ix ((proj_digest64V_ix left 6 (by decide)).symm.trans pl6)
  obtain ⟨pl7, rfl⟩ := obsIdx_ix (by find_loc64) dl7; obtain rfl := ok_inj_ix ((proj_digest64V_ix left 7 (by decide)).symm.trans pl7)
  obtain ⟨pr0, rfl⟩ := obsIdx_ix (by find_loc64) dr0; obtain rfl := ok_inj_ix ((proj_digest64V_ix right 0 (by decide)).symm.trans pr0)
  obtain ⟨pr1, rfl⟩ := obsIdx_ix (by find_loc64) dr1; obtain rfl := ok_inj_ix ((proj_digest64V_ix right 1 (by decide)).symm.trans pr1)
  obtain ⟨pr2, rfl⟩ := obsIdx_ix (by find_loc64) dr2; obtain rfl := ok_inj_ix ((proj_digest64V_ix right 2 (by decide)).symm.trans pr2)
  obtain ⟨pr3, rfl⟩ := obsIdx_ix (by find_loc64) dr3; obtain rfl := ok_inj_ix ((proj_digest64V_ix right 3 (by decide)).symm.trans pr3)
  obtain ⟨pr4, rfl⟩ := obsIdx_ix (by find_loc64) dr4; obtain rfl := ok_inj_ix ((proj_digest64V_ix right 4 (by decide)).symm.trans pr4)
  obtain ⟨pr5, rfl⟩ := obsIdx_ix (by find_loc64) dr5; obtain rfl := ok_inj_ix ((proj_digest64V_ix right 5 (by decide)).symm.trans pr5)
  obtain ⟨pr6, rfl⟩ := obsIdx_ix (by find_loc64) dr6; obtain rfl := ok_inj_ix ((proj_digest64V_ix right 6 (by decide)).symm.trans pr6)
  obtain ⟨pr7, rfl⟩ := obsIdx_ix (by find_loc64) dr7; obtain rfl := ok_inj_ix ((proj_digest64V_ix right 7 (by decide)).symm.trans pr7)
  -- let t128: U64 = [BYTE_128, BYTE_0, ...]
  obtain ⟨_, _, _, _, dt128, d2⟩ := obsLetBind_ix d1
  obtain ⟨_, dbi2, hap2⟩ := dt128.builtin_inv
  obtain ⟨_, _, _, _, _, rfl, darr2, dae2, -⟩ := dbi2.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dae2.nil_inv
  have rfl_t := Builtin.ascribe_inv hap2; subst rfl_t
  obtain ⟨_, args2, rfl⟩ := darr2.array_inv
  obtain ⟨_, _, _, _, _, rfl, dt0, b1, -⟩ := args2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dt1, b2, -⟩ := b1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dt2, b3, -⟩ := b2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dt3, b4, -⟩ := b3.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dt4, b5, -⟩ := b4.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dt5, b6, -⟩ := b5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dt6, b7, -⟩ := b6.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dt7, b8, -⟩ := b7.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := b8.nil_inv
  obtain ⟨rfl, rfl⟩ := obsGlobal_u8_ix (b := 128) (eq_of_isLiteral (by decide +kernel)) dt0
  obtain ⟨rfl, rfl⟩ := obsGlobal_byte0_ix dt1
  obtain ⟨rfl, rfl⟩ := obsGlobal_byte0_ix dt2
  obtain ⟨rfl, rfl⟩ := obsGlobal_byte0_ix dt3
  obtain ⟨rfl, rfl⟩ := obsGlobal_byte0_ix dt4
  obtain ⟨rfl, rfl⟩ := obsGlobal_byte0_ix dt5
  obtain ⟨rfl, rfl⟩ := obsGlobal_byte0_ix dt6
  obtain ⟨rfl, rfl⟩ := obsGlobal_byte0_ix dt7
  -- *(compress_ref(&(init_h), &(block), t128, UInt64::ZERO, 1))
  obtain ⟨_, dcall, hld_out⟩ := d2.load_inv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    da0, da1, da2, da3, da4, evc⟩ := obsCall5_ix dcall
  obtain ⟨_, h0, dvh, rfl, rfl⟩ := da0.store_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dvh
  obtain ⟨_, _, dvb, rfl, rfl⟩ := da1.store_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dvb
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix da2
  obtain ⟨rfl, rfl⟩ := obsGlobal_u64Zero_ix da3
  obtain ⟨rfl, rfl, rfl⟩ := da4.literal_inv
  have ht128_eq : Value.tuple [bv64 128, bv64 0, bv64 0, bv64 0,
      bv64 0, bv64 0, bv64 0, bv64 0] = u64W 128 := by
    simp [u64W, bv64, u64Byte]
  change ObsFn W "B2M16::compress_ref"
      [.ptr (Value.type (digest64V initH)) h0.length,
       .ptr (Value.type (block128V (pair64Block left right))) (h0 ++ [digest64V initH]).length,
       Value.tuple [bv64 128, bv64 0, bv64 0, bv64 0, bv64 0, bv64 0, bv64 0, bv64 0],
       u64W 0, .field 1]
      ((h0 ++ [digest64V initH]) ++ [block128V (pair64Block left right)]) _ _ _ at evc
  rw [ht128_eq, digest64V_type, block128V_type] at evc
  have ext1 := Heap.Extends.snoc h0 (digest64V initH)
  have ext2 := Heap.Extends.snoc (h0 ++ [digest64V initH]) (block128V (pair64Block left right))
  have hrh : RepDigest64 ((h0 ++ [digest64V initH]) ++ [block128V (pair64Block left right)])
      initH (.ptr digest64Ty h0.length) :=
    (RepDigest64.mono ext2 ⟨h0.length, rfl, List.getElem?_concat_length⟩)
  have hrb : RepBlock128 ((h0 ++ [digest64V initH]) ++ [block128V (pair64Block left right)])
      (pair64Block left right) (.ptr block128Ty (h0 ++ [digest64V initH]).length) :=
    ⟨(h0 ++ [digest64V initH]).length, rfl, List.getElem?_concat_length⟩
  obtain ⟨ext3, hrout⟩ := compress_ref_refines (isLast := true) hrh hrb evc
  obtain rfl := ok_inj_ix ((load_digest64 hrout).symm.trans hld_out)
  exact ⟨(ext1.trans ext2).trans ext3, rfl⟩

/-- Pure model of `B2M16::compress_chunk_blocks`. -/
def compressBlocksModel (hd : Digest64) (tPrev : Nat) (lenU64 : UInt64) : List Block → Digest64
  | [] => hd
  | [b] => compress hd b lenU64 0 true
  | b :: b2 :: rest =>
    let tNext := tPrev + 128
    let h1 := compress hd b tNext.toUInt64 0 false
    compressBlocksModel h1 tNext lenU64 (b2 :: rest)

/-- **`B2M16::compress_chunk_blocks`** compresses a non-empty chunk block list via
`B2M16::compress_ref`, extending the heap and returning `RepDigest64`. -/
theorem compress_chunk_blocks_refines :
    ∀ (bs : List Block) {hd : Digest64} {tPrev : Nat} {lenU64 : UInt64}
      {hdPtr blksPtr r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      bs ≠ [] → tPrev + 128 * bs.length < 2 ^ 56 →
      RepDigest64 h hd hdPtr →
      RepBlockList h bs blksPtr →
      ObsFn W "B2M16::compress_chunk_blocks"
        [hdPtr, blksPtr, .field (tPrev : F), u64W lenU64] h r h' cs →
      Heap.Extends h h' ∧ RepDigest64 h' (compressBlocksModel hd tPrev lenU64 bs) r
  | [], _, _, _, _, _, _, _, _, _, hne, _, _, _, _ => absurd rfl hne
  | b :: rest, hd, tPrev, lenU64, hdPtr, blksPtr, r, h, h', cs, _, hbound, hrhd, hblks, ev => by
    have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.B2M16.compress_chunk_blocks.lookup
      (by simp [IxVM_A.B2M16.compress_chunk_blocks, ControlLower.hasControl]) ev
    simp only [IxVM_A.B2M16.compress_chunk_blocks, List.map, List.zip, List.zipWith] at d0
    obtain ⟨_, _, _, _, _, dload, hmt, d1, -⟩ := d0.letValue_inv
    obtain ⟨_, dvblks, hl⟩ := dload.load_inv
    obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dvblks
    rcases repBlockList_inv hblks hl with ⟨habs, _⟩ | ⟨b', rest', blkPtr, tailPtr, hcons, rfl, hrb, hrtail⟩
    · cases habs
    simp only [List.cons.injEq] at hcons
    rcases hcons with ⟨rfl, rfl⟩
    obtain rfl := matchConstruct2_bind_inv hmt
    -- match *(tail) { Nil => ..., _ => ... }
    obtain ⟨_, _, _, _, _, _, dtl, sel, dbr, -⟩ := d1.matchValue_inv
    obtain ⟨_, dvtail, hltl⟩ := dtl.load_inv
    obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dvtail
    cases rest with
    | nil =>
      rcases repBlockList_inv hrtail hltl with ⟨-, rfl⟩ | ⟨_, _, _, _, habs, _, _, _⟩
      · rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨nm, -⟩
        · obtain ⟨_, _, -, ml0⟩ := matchPattern_construct_inv mt
          obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml0
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            da0, da1, da2, da3, da4, evc⟩ := obsCall5_ix dbr
          obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) da0
          obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) da1
          obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) da2
          obtain ⟨rfl, rfl⟩ := obsGlobal_u64Zero_ix da3
          obtain ⟨rfl, rfl, rfl⟩ := da4.literal_inv
          exact compress_ref_refines (isLast := true) hrhd hrb evc
        · rw [matchPattern_construct, blockList_ctor_ix] at nm
          simp [matchListWith] at nm
      · cases habs
    | cons b2 rest2 =>
      rcases repBlockList_inv hrtail hltl with ⟨habs, _⟩ | ⟨_, _, _, _, _, rfl, _, _⟩
      · cases habs
      rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨-, sel2⟩
      · rw [matchPattern_construct, blockList_ctor_ix] at mt
        simp at mt
      obtain ⟨rfl, rfl⟩ := selectArm_wildcard_inv sel2
      -- let t_next = t_prev + 128
      obtain ⟨_, _, _, _, dtn, d2⟩ := obsLetBind_ix dbr
      obtain ⟨_, _, _, _, _, dvtp, dl128, opadd, -⟩ := dtn.binary_inv
      obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dvtp
      obtain ⟨rfl, rfl, rfl⟩ := dl128.literal_inv
      obtain rfl := binop_add_ix opadd
      have htn_eq : ((tPrev : Nat) : F) + 128 = ((tPrev + 128 : Nat) : F) := by push_cast; ring
      rw [htn_eq] at d2
      -- let h1 = compress_ref(h_ref, blk_ref, UInt64::from_field(t_next), UInt64::ZERO, 0)
      obtain ⟨h1Ptr, mh1, _, _, dh1, d3⟩ := obsLetBind_ix d2
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        da0, da1, da2, da3, da4, evc⟩ := obsCall5_ix dh1
      obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) da0
      obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) da1
      obtain ⟨_, _, _, _, dvtn, evff⟩ := obsCall1_ix da2
      obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dvtn
      simp only [List.length_cons] at hbound
      obtain ⟨rfl, rfl⟩ := u64_fromField_ix (n := tPrev + 128) (by omega) evff
      obtain ⟨rfl, rfl⟩ := obsGlobal_u64Zero_ix da3
      obtain ⟨rfl, rfl, rfl⟩ := da4.literal_inv
      obtain ⟨ext1, hrh1⟩ := compress_ref_refines (isLast := false) hrhd hrb evc
      -- recursive call compress_chunk_blocks(h1, tail, t_next, len_u64)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, dc0, dc1, dc2, dc3, evrec⟩ := obsCall4_ix d3
      obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dc0
      obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dc1
      obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dc2
      obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dc3
      obtain ⟨ext2, hres⟩ := compress_chunk_blocks_refines (b2 :: rest2) (List.cons_ne_nil _ _)
        (by simp only [List.length_cons]; omega) hrh1 (hrtail.mono ext1) evrec
      exact ⟨ext1.trans ext2, hres⟩

private theorem word64_take_eq {bytes : List UInt8} {off n : Nat} (hn : off + 8 ≤ n) :
    word64 ⟨(bytes.take n).toArray⟩ off = word64 ⟨bytes.toArray⟩ off := by
  apply UInt64.toNat_inj.mp
  rw [word64_toNat_eq_b2m, word64_toNat_eq_b2m]
  simp only [byteOrZero_mk_b2m, List.getElem?_take_of_lt (show off < n by omega),
    List.getElem?_take_of_lt (show off + 1 < n by omega),
    List.getElem?_take_of_lt (show off + 2 < n by omega),
    List.getElem?_take_of_lt (show off + 3 < n by omega),
    List.getElem?_take_of_lt (show off + 4 < n by omega),
    List.getElem?_take_of_lt (show off + 5 < n by omega),
    List.getElem?_take_of_lt (show off + 6 < n by omega),
    List.getElem?_take_of_lt (show off + 7 < n by omega)]

private theorem bytesBlock_take_eq {bytes : List UInt8} {n : Nat} (hn : 128 ≤ n) :
    bytesBlock ⟨(bytes.take n).toArray⟩ 0 = bytesBlock ⟨bytes.toArray⟩ 0 := by
  unfold bytesBlock
  simp only [Nat.zero_add,
    word64_take_eq (show 0 + 8 ≤ n by omega), word64_take_eq (show 8 + 8 ≤ n by omega),
    word64_take_eq (show 16 + 8 ≤ n by omega), word64_take_eq (show 24 + 8 ≤ n by omega),
    word64_take_eq (show 32 + 8 ≤ n by omega), word64_take_eq (show 40 + 8 ≤ n by omega),
    word64_take_eq (show 48 + 8 ≤ n by omega), word64_take_eq (show 56 + 8 ≤ n by omega),
    word64_take_eq (show 64 + 8 ≤ n by omega), word64_take_eq (show 72 + 8 ≤ n by omega),
    word64_take_eq (show 80 + 8 ≤ n by omega), word64_take_eq (show 88 + 8 ≤ n by omega),
    word64_take_eq (show 96 + 8 ≤ n by omega), word64_take_eq (show 104 + 8 ≤ n by omega),
    word64_take_eq (show 112 + 8 ≤ n by omega), word64_take_eq (show 120 + 8 ≤ n by omega)]

private theorem bytesBlock_drop_eq (bytes : List UInt8) (k off : Nat) :
    bytesBlock ⟨(bytes.drop k).toArray⟩ off = bytesBlock ⟨bytes.toArray⟩ (k + off) := by
  unfold bytesBlock
  simp only [word64_drop_eq, List.drop_drop, Nat.add_assoc]

private theorem list_ofFn_congr {α : Type} {m n : Nat} (h : m = n) (f : Nat → α) :
    (List.ofFn fun i : Fin m => f i.val) = List.ofFn fun i : Fin n => f i.val := by
  subst h; rfl

private theorem chunkBlocksModel_eq_ofFn :
    ∀ (k blockNo : Nat) (bytes : List UInt8),
      blockNo + k = 128 → 1 ≤ k → bytes ≠ [] →
      let chunk := bytes.take (128 * k)
      chunkBlocksModel blockNo bytes =
        List.ofFn fun i : Fin ((chunk.length - 1) / 128 + 1) =>
          bytesBlock ⟨chunk.toArray⟩ (128 * i.val)
  | 0, _, _, _, hk1, _ => by omega
  | 1, blockNo, bytes, hk, _, hne => by
    have hbn : blockNo = 127 := by omega
    subst hbn
    cases bytes with
    | nil => exact absurd rfl hne
    | cons b bs =>
      unfold chunkBlocksModel
      simp only [show ¬ (127 : Nat) ≥ 128 by omega, ↓reduceIte]
      have hlen : ((b :: bs).take (128 * 1)).length = min (b :: bs).length 128 := by
        rw [Nat.mul_one, List.length_take, Nat.min_comm]
      have hdiv : (((b :: bs).take (128 * 1)).length - 1) / 128 + 1 = 1 := by
        rw [hlen]; simp only [List.length_cons]; omega
      rw [list_ofFn_congr hdiv (fun i => bytesBlock ⟨((b :: bs).take (128 * 1)).toArray⟩ (128 * i))]
      simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Nat.mul_zero]
      split
      · next hlt =>
        have ht : (b :: bs).take (128 * 1) = b :: bs := List.take_of_length_le (by omega)
        rw [ht]
      · have hnext : chunkBlocksModel (127 + 1) ((b :: bs).drop 128) = [] := by
          unfold chunkBlocksModel; simp
        rw [hnext, bytesBlock_take_eq (by omega)]
  | k + 2, blockNo, bytes, hk, _, hne => by
    cases bytes with
    | nil => exact absurd rfl hne
    | cons b bs =>
      unfold chunkBlocksModel
      simp only [show ¬ blockNo ≥ 128 by omega, ↓reduceIte]
      by_cases hlt : (b :: bs).length < 128
      · simp only [hlt, ↓reduceIte]
        have ht : (b :: bs).take (128 * (k + 2)) = b :: bs := List.take_of_length_le (by omega)
        have hdiv : (((b :: bs).take (128 * (k + 2))).length - 1) / 128 + 1 = 1 := by
          rw [ht]; simp only [List.length_cons] at hlt ⊢; omega
        rw [list_ofFn_congr hdiv (fun i => bytesBlock ⟨((b :: bs).take (128 * (k + 2))).toArray⟩ (128 * i))]
        simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Nat.mul_zero, ht]
      · simp only [hlt, ↓reduceIte]
        by_cases h128 : (b :: bs).length = 128
        · have hdrop : (b :: bs).drop 128 = [] := List.drop_eq_nil_of_le (by omega)
          have hnext : chunkBlocksModel (blockNo + 1) [] = [] := by
            unfold chunkBlocksModel
            simp only [show ¬ blockNo + 1 ≥ 128 by omega, Nat.add_one_ne_zero, ↓reduceIte]
          have ht : (b :: bs).take (128 * (k + 2)) = b :: bs := List.take_of_length_le (by omega)
          have hdiv : (((b :: bs).take (128 * (k + 2))).length - 1) / 128 + 1 = 1 := by
            rw [ht, h128]
          rw [hdrop, hnext,
            list_ofFn_congr hdiv (fun i => bytesBlock ⟨((b :: bs).take (128 * (k + 2))).toArray⟩ (128 * i))]
          simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Nat.mul_zero, ht]
        · have hgt : 128 < (b :: bs).length := by omega
          have hne' : (b :: bs).drop 128 ≠ [] := by
            intro h0; have := congrArg List.length h0; simp only [List.length_drop, List.length_nil] at this; omega
          have ih := chunkBlocksModel_eq_ofFn (k + 1) (blockNo + 1) ((b :: bs).drop 128)
            (by omega) (by omega) hne'
          dsimp only at ih ⊢
          have hchunk' : ((b :: bs).drop 128).take (128 * (k + 1)) =
              ((b :: bs).take (128 * (k + 2))).drop 128 := by
            apply List.ext_getElem
            · simp only [List.length_take, List.length_drop]; omega
            · intro i _ _
              simp only [List.getElem_take, List.getElem_drop]
          have hlen_c : ((b :: bs).take (128 * (k + 2))).length =
              min (b :: bs).length (128 * (k + 2)) := List.length_take.trans (Nat.min_comm _ _)
          have hlen_c' : (((b :: bs).drop 128).take (128 * (k + 1))).length =
              ((b :: bs).take (128 * (k + 2))).length - 128 := by
            rw [hchunk', List.length_drop]
          have hdiv_eq : (((b :: bs).take (128 * (k + 2))).length - 1) / 128 + 1 =
              ((((b :: bs).drop 128).take (128 * (k + 1))).length - 1) / 128 + 1 + 1 := by
            rw [hlen_c', hlen_c]; omega
          rw [ih]
          conv_rhs =>
            rw [list_ofFn_congr hdiv_eq
              (fun i => bytesBlock ⟨((b :: bs).take (128 * (k + 2))).toArray⟩ (128 * i)),
              List.ofFn_succ]
          simp only [Fin.val_zero, Nat.mul_zero]
          rw [bytesBlock_take_eq (show 128 ≤ 128 * (k + 2) by omega)]
          apply congrArg (List.cons _)
          apply List.ext_getElem
          · simp only [List.length_ofFn]
          · intro i _ _
            simp only [List.getElem_ofFn, Fin.val_succ]
            rw [hchunk', bytesBlock_drop_eq]
            apply congrArg (bytesBlock _)
            omega

private theorem addCounter_small {a b : Nat} (hab : a + b < 2 ^ 64) :
    addCounter a.toUInt64 0 b.toUInt64 = ((a + b).toUInt64, 0) := by
  have ha : a.toUInt64.toNat = a := by
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hb : b.toUInt64.toNat = b := by
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hsum : a.toUInt64 + b.toUInt64 = (a + b).toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, ha, hb, Nat.toUInt64, UInt64.toNat_ofNat']
  have hnotlt : ¬ ((a + b).toUInt64 < a.toUInt64) := by
    rw [UInt64.lt_iff_toNat_lt, ha]
    simp only [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hab]
    omega
  unfold addCounter
  dsimp only
  simp only [hsum, hnotlt, ↓reduceIte]

private theorem compressBlocksModel_ofFn (blockAt : Nat → Block) :
    ∀ (n startIdx tPrev finalLen : Nat) (hd : Digest64),
      tPrev + 128 * n + finalLen < 2 ^ 64 →
      compressBlocksModel hd tPrev (tPrev + 128 * n + finalLen).toUInt64
        (List.ofFn fun i : Fin (n + 1) => blockAt (startIdx + i.val)) =
        let (hPre, tLoPre, tHiPre) := chainBlocks hd blockAt tPrev.toUInt64 0 startIdx n
        let (tLoF, tHiF) := addCounter tLoPre tHiPre finalLen.toUInt64
        compress hPre (blockAt (startIdx + n)) tLoF tHiF true
  | 0, startIdx, tPrev, finalLen, hd, hlt => by
    simp only [Nat.mul_zero, Nat.add_zero, List.ofFn_succ, List.ofFn_zero, Fin.val_zero]
    unfold compressBlocksModel chainBlocks
    dsimp only
    rw [addCounter_small (by omega : tPrev + finalLen < 2 ^ 64)]
  | n + 1, startIdx, tPrev, finalLen, hd, hlt => by
    have hlist :
        (List.ofFn fun i : Fin (n + 1 + 1) => blockAt (startIdx + i.val)) =
          blockAt startIdx ::
            blockAt (startIdx + 1) ::
              (List.ofFn fun i : Fin n => blockAt (startIdx + (i.val + 2))) := by
      rw [List.ofFn_succ, List.ofFn_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.add_zero, Nat.add_assoc]
    have htail :
        blockAt (startIdx + 1) ::
          (List.ofFn fun i : Fin n => blockAt (startIdx + (i.val + 2))) =
        List.ofFn fun i : Fin (n + 1) => blockAt (startIdx + 1 + i.val) := by
      rw [List.ofFn_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.add_zero, Nat.add_assoc]
      congr 1; congr 1; funext i; congr 1; omega
    rw [hlist, compressBlocksModel, htail]
    have hcnt : tPrev + 128 * (n + 1) + finalLen = (tPrev + 128) + 128 * n + finalLen := by omega
    rw [hcnt, compressBlocksModel_ofFn blockAt n (startIdx + 1) (tPrev + 128) finalLen _ (by omega)]
    conv_rhs => unfold chainBlocks
    dsimp only
    rw [show addCounter tPrev.toUInt64 0 128 = ((tPrev + 128).toUInt64, 0) from
      addCounter_small (b := 128) (by omega)]
    simp only [show startIdx + 1 + n = startIdx + (n + 1) by omega]

/-- Exact equivalence of `compressBlocksModel` on `chunkBlocksModel 0 bytes` to
`Cryptix.B2M16.hashLeaf` of `bytes.take 16384`. -/
theorem compressBlocksModel_eq_hashLeaf (bytes : List UInt8) (chunkIdx : UInt64) (isRoot : Bool) :
    let chunk := bytes.take 16384
    compressBlocksModel (leafInit64 chunkIdx chunk.length.toUInt32 isRoot) 0
      chunk.length.toUInt64 (chunkBlocksModel 0 bytes) =
      hashLeaf ⟨chunk.toArray⟩ chunkIdx isRoot := by
  dsimp only
  unfold hashLeaf hashWithSaltPersonal hashWithInit
  dsimp only
  have hsz : (⟨(bytes.take 16384).toArray⟩ : ByteArray).size = (bytes.take 16384).length := by
    simp [ByteArray.size]
  rw [hsz, ← leafInit64_eq chunkIdx (bytes.take 16384).length.toUInt32 isRoot]
  cases bytes with
  | nil =>
    unfold chunkBlocksModel hashBlocksFrom
    simp [compressBlocksModel]
  | cons b bs =>
    have hne : b :: bs ≠ [] := List.cons_ne_nil b bs
    have hch := chunkBlocksModel_eq_ofFn 128 0 (b :: bs) rfl (by omega) hne
    dsimp only at hch
    rw [show (128 : Nat) * 128 = 16384 by rfl] at hch
    rw [hch]
    set chunk := (b :: bs).take 16384
    have hpos : 0 < chunk.length := by simp [chunk]
    have hle : chunk.length ≤ 16384 := by simp [chunk]
    set numFull := (chunk.length - 1) / 128
    set finalLen := chunk.length - 128 * numFull
    have hfn := compressBlocksModel_ofFn (fun i => bytesBlock ⟨chunk.toArray⟩ (128 * i))
      numFull 0 0 finalLen (leafInit64 chunkIdx chunk.length.toUInt32 isRoot) (by omega)
    simp only [Nat.zero_add] at hfn
    rw [show 128 * numFull + finalLen = chunk.length by omega] at hfn
    rw [hfn]
    unfold hashBlocksFrom
    simp only [show chunk.length ≠ 0 by omega, ↓reduceIte]
    rfl

/-! ## `B2M16::merge_stack` and `B2M16::fold_stack` -/

/-- Heap representation of `B2M16::CvStack = &B2M16::CvStackNode`. -/
inductive RepCvStack (h : Heap F) : List (Nat × Digest64) → SourceValue F → Prop where
  | nil {addr : Nat} (cell : h[addr]? = some (.construct "B2M16::CvStackNode" "Nil" [])) :
      RepCvStack h [] (.ptr (.enum "B2M16::CvStackNode") addr)
  | push {addr : Nat} {ht : Nat} {cv : Digest64} {cvPtr restPtr : SourceValue F}
      {rest : List (Nat × Digest64)}
      (hht : ht < 64)
      (cell : h[addr]? = some (.construct "B2M16::CvStackNode" "Push"
        [.field (ht : F), cvPtr, restPtr]))
      (hcv : RepDigest64 h cv cvPtr)
      (hrest : RepCvStack h rest restPtr) :
      RepCvStack h ((ht, cv) :: rest) (.ptr (.enum "B2M16::CvStackNode") addr)

theorem RepCvStack.mono {h h' : Heap F} (ext : Heap.Extends h h') :
    ∀ {st : List (Nat × Digest64)} {ptr : SourceValue F},
      RepCvStack h st ptr → RepCvStack h' st ptr
  | _, _, .nil cell => .nil (ext.getElem?_eq cell)
  | _, _, .push hht cell hcv hrest =>
      .push hht (ext.getElem?_eq cell) (hcv.mono ext) (hrest.mono ext)

theorem repCvStack_inv {h : Heap F} {st : List (Nat × Digest64)} {ptr v : SourceValue F}
    (hs : RepCvStack h st ptr) (hl : loadValue h ptr = .ok v) :
    (st = [] ∧ v = .construct "B2M16::CvStackNode" "Nil" []) ∨
    (∃ ht cv rest cvPtr restPtr, st = (ht, cv) :: rest ∧ ht < 64 ∧
      v = .construct "B2M16::CvStackNode" "Push" [.field (ht : F), cvPtr, restPtr] ∧
      RepDigest64 h cv cvPtr ∧ RepCvStack h rest restPtr) := by
  cases hs with
  | nil cell =>
    rw [load_cell_ix cell] at hl
    cases hl
    exact .inl ⟨rfl, rfl⟩
  | push hht cell hcv hrest =>
    rw [load_cell_ix cell] at hl
    cases hl
    exact .inr ⟨_, _, _, _, _, rfl, hht, rfl, hcv, hrest⟩

/-- Height-tagged binary CV stack invariant for `r` completed `2^k`-chunk subtrees covering
`[0 .. r * 2^k)`. -/
def CvStackModel (bytes : ByteArray) : Nat → Nat → List (Nat × Digest64) → Prop
  | k, r, st =>
    if _h0 : r = 0 then
      st = []
    else if r % 2 = 0 then
      CvStackModel bytes (k + 1) (r / 2) st
    else
      ∃ rest,
        st = (k, b2m16NodeTree bytes ((r - 1) * 2 ^ k) (2 ^ k) false) :: rest ∧
        CvStackModel bytes (k + 1) (r / 2) rest
termination_by _ r _ => r
decreasing_by all_goals omega

theorem CvStackModel_zero (bytes : ByteArray) (k : Nat) : CvStackModel bytes k 0 [] := by
  rw [CvStackModel.eq_def]; simp

theorem CvStackModel_head_ge (bytes : ByteArray) :
    ∀ (k r : Nat) (ht : Nat) (cv : Digest64) (rest : List (Nat × Digest64)),
      CvStackModel bytes k r ((ht, cv) :: rest) → k ≤ ht
  | k, r, ht, cv, rest, hm => by
    rw [CvStackModel.eq_def] at hm
    by_cases h0 : r = 0
    · simp only [h0, ↓reduceDIte] at hm; cases hm
    · simp only [h0, ↓reduceDIte] at hm
      by_cases he : r % 2 = 0
      · simp only [he, ↓reduceIte] at hm
        have := CvStackModel_head_ge bytes (k + 1) (r / 2) ht cv rest hm
        omega
      · simp only [he, ↓reduceIte] at hm
        obtain ⟨_, hcons, _⟩ := hm
        simp only [List.cons.injEq, Prod.mk.injEq] at hcons
        omega
termination_by _ r _ _ _ => r
decreasing_by omega

theorem CvStackModel_to_BinStackRep (bytes : ByteArray) :
    ∀ (k r : Nat) (st : List (Nat × Digest64)),
      CvStackModel bytes k r st → BinStackRep bytes 0 k r (st.map Prod.snd)
  | k, r, st, hm => by
    rw [CvStackModel.eq_def] at hm
    rw [BinStackRep.eq_def]
    by_cases h0 : r = 0
    · simp only [h0, ↓reduceDIte] at hm ⊢
      subst hm; rfl
    · simp only [h0, ↓reduceDIte] at hm ⊢
      by_cases he : r % 2 = 0
      · simp only [he, ↓reduceIte] at hm ⊢
        exact CvStackModel_to_BinStackRep bytes (k + 1) (r / 2) st hm
      · simp only [he, ↓reduceIte] at hm ⊢
        obtain ⟨rest, rfl, hrest⟩ := hm
        refine ⟨b2m16NodeTree bytes ((r - 1) * 2 ^ k) (2 ^ k) false, rest.map Prod.snd,
          rfl, by simp, CvStackModel_to_BinStackRep bytes (k + 1) (r / 2) rest hrest⟩
termination_by _ r _ => r
decreasing_by all_goals omega

theorem CvStackModel_to_StackRep64 (bytes : ByteArray) {t : Nat} (ht : t < 2 ^ 64)
    {st : List (Nat × Digest64)} (hm : CvStackModel bytes 0 t st) :
    StackRep64 bytes t (st.map Prod.snd) := by
  refine ⟨st.map Prod.snd, [], (List.append_nil _).symm, ?_, ?_⟩
  · rw [Nat.div_eq_of_lt ht, Nat.zero_mul, Nat.mod_eq_of_lt ht]
    exact CvStackModel_to_BinStackRep bytes 0 t st hm
  · rw [Nat.div_eq_of_lt ht]; rfl

private theorem hashNode_eq_compress_nodeInit (left right : Digest64) (isRoot : Bool) :
    compress (nodeInit64 isRoot) (pair64Block left right) 128 0 true =
      hashNode left right isRoot := by
  unfold hashNode hashPair64WithSaltPersonal hashPair64WithInit
  dsimp only
  rw [← nodeInit64_eq isRoot]

/-- **`B2M16::merge_stack`** merges equal-height completed subtrees with `isRoot = false` and
advances `CvStackModel bytes k r` to `CvStackModel bytes k (r + 1)`. -/
theorem merge_stack_refines (bytes : ByteArray) :
    ∀ (r k : Nat) {st : List (Nat × Digest64)} {stPtr cvPtr outPtr : SourceValue F}
      {h h' : Heap F} {cs : List (Call F)},
      (r + 1) * 2 ^ k < 2 ^ 64 →
      CvStackModel bytes k r st →
      RepCvStack h st stPtr →
      RepDigest64 h (b2m16NodeTree bytes (r * 2 ^ k) (2 ^ k) false) cvPtr →
      ObsFn W "B2M16::merge_stack" [stPtr, .field (k : F), cvPtr] h outPtr h' cs →
      ∃ st', Heap.Extends h h' ∧
        CvStackModel bytes k (r + 1) st' ∧
        RepCvStack h' st' outPtr := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro k st stPtr cvPtr outPtr h h' cs hbound hmod hst hcv ev
    have hk64 : k < 64 := by
      by_contra hge
      have hpow : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      have hle : 2 ^ k ≤ (r + 1) * 2 ^ k := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.B2M16.merge_stack.lookup
      (by simp [IxVM_A.B2M16.merge_stack, ControlLower.hasControl]) ev
    simp only [IxVM_A.B2M16.merge_stack, List.map, List.zip, List.zipWith] at d0
    obtain ⟨_, _, _, _, _, _, dload, sel, dbr, -⟩ := d0.matchValue_inv
    obtain ⟨_, dvst, hlst⟩ := dload.load_inv
    obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dvst
    have hcn : constructorName [] (.named "B2M16::CvStackNode" []) = "B2M16::CvStackNode" := by
      rw [constructorName_named, instanceName_plain_some]
    rcases repCvStack_inv hst hlst with ⟨rfl, rfl⟩ | ⟨topH, topCv, rest, topCvPtr, restPtr, rfl, htopH, rfl, hrtop, hrrest⟩
    · -- stack = Nil
      rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨nm, -⟩
      · obtain ⟨_, _, -, ml0⟩ := matchPattern_construct_inv mt
        obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml0
        obtain ⟨_, _, dc, rfl, rfl⟩ := dbr.store_inv
        obtain ⟨_, ca, rfl⟩ := dc.construct_inv
        rw [instanceName_plain_some]
        obtain ⟨_, _, _, _, _, rfl, d1, a1, -⟩ := ca.cons_inv
        obtain ⟨_, _, _, _, _, rfl, d2, a2, -⟩ := a1.cons_inv
        obtain ⟨_, _, _, _, _, rfl, d3, a3, -⟩ := a2.cons_inv
        obtain ⟨rfl, rfl, rfl⟩ := a3.nil_inv
        obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) d1
        obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) d2
        obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) d3
        -- stack = [] implies r = 0 or r % 2 = 0
        have heven : r = 0 ∨ (r ≠ 0 ∧ r % 2 = 0) := by
          by_cases h0 : r = 0
          · exact .inl h0
          · rw [CvStackModel.eq_def] at hmod
            simp only [h0, ↓reduceDIte] at hmod
            by_cases he : r % 2 = 0
            · exact .inr ⟨h0, he⟩
            · simp only [he, ↓reduceIte] at hmod
              obtain ⟨_, habs, _⟩ := hmod
              cases habs
        have hmod' : CvStackModel bytes k (r + 1)
            [(k, b2m16NodeTree bytes (r * 2 ^ k) (2 ^ k) false)] := by
          rw [CvStackModel.eq_def]
          rcases heven with rfl | ⟨h0, he⟩
          · exact ⟨[], rfl, CvStackModel_zero bytes (k + 1)⟩
          · rw [CvStackModel.eq_def] at hmod
            simp only [h0, ↓reduceDIte, he, ↓reduceIte] at hmod
            simp only [Nat.add_one_ne_zero, ↓reduceDIte, show ¬ (r + 1) % 2 = 0 by omega,
              ↓reduceIte, Nat.add_sub_cancel, show (r + 1) / 2 = r / 2 by omega]
            exact ⟨[], rfl, hmod⟩
        simp only [Value.type]
        exact ⟨_, Heap.Extends.snoc _ _, hmod',
          .push hk64 List.getElem?_concat_length (hcv.mono (Heap.Extends.snoc _ _))
            (hst.mono (Heap.Extends.snoc _ _))⟩
      · rw [matchPattern_construct, hcn] at nm
        simp [matchListWith] at nm
    · -- stack = Push(topH, topCv, rest)
      rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨-, sel2⟩
      · rw [matchPattern_construct, hcn] at mt; simp at mt
      rcases selectArm_cons_inv sel2 with ⟨mt2, rfl⟩ | ⟨-, sel3⟩
      · obtain rfl := matchConstruct3_bind_inv mt2
        obtain ⟨_, _, _, _, _, _, dz, selz, dbrz, -⟩ := dbr.matchValue_inv
        obtain ⟨_, _, _, _, dsub, evz⟩ := obsCall1_ix dz
        obtain ⟨_, _, _, _, _, dth, dkh, opsub, -⟩ := dsub.binary_inv
        obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dth
        obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dkh
        obtain rfl := binop_sub_ix opsub
        obtain ⟨rfl, rfl⟩ := fields_isZero_ix evz
        have hdiff_iff : ((topH : F) - (k : F) = 0) ↔ topH = k := by
          rw [sub_eq_zero]
          exact ⟨fun he => natCast_inj_goldilocks (by omega) (by omega) he, fun he => by subst he; rfl⟩
        by_cases heqk : topH = k
        · -- Equal heights -> merge and recurse!
          subst heqk
          have hsub0 : (topH : F) - (topH : F) = 0 := sub_self _
          simp only [hsub0, ↓reduceIte] at selz
          rcases selectArm_cons_inv selz with ⟨mtz, rfl⟩ | ⟨nmz, -⟩
          · simp only [matchPattern_literal, ↓reduceIte, Except.ok.injEq, Option.some.injEq] at mtz
            subst mtz
            -- Since topH = k, r MUST be odd (if r = 0 or r even, topH ≥ k + 1)
            have hodd : r ≠ 0 ∧ r % 2 = 1 := by
              rw [CvStackModel.eq_def] at hmod
              by_cases h0 : r = 0
              · simp only [h0, ↓reduceDIte] at hmod; cases hmod
              · simp only [h0, ↓reduceDIte] at hmod
                by_cases he : r % 2 = 0
                · simp only [he, ↓reduceIte] at hmod
                  have := CvStackModel_head_ge bytes (topH + 1) (r / 2) topH topCv rest hmod
                  omega
                · exact ⟨h0, by omega⟩
            rw [CvStackModel.eq_def] at hmod
            simp only [hodd.1, ↓reduceDIte, show ¬ r % 2 = 0 by omega, ↓reduceIte] at hmod
            obtain ⟨rest', hcons, hrestMod⟩ := hmod
            simp only [List.cons.injEq, Prod.mk.injEq] at hcons
            rcases hcons with ⟨⟨-, rfl⟩, rfl⟩
            -- let merged = compress_pair(node_init_nonroot(), *(top_cv), *(cv))
            obtain ⟨_, _, _, _, dmerged, drec⟩ := obsLetBind_ix dbrz
            obtain ⟨_, _, _, _, _, _, _, _, _, _, dinit, dtop, dcv', evcp⟩ := obsCall3_ix dmerged
            obtain ⟨_, evinit⟩ := obsCall0_ix dinit
            obtain ⟨rfl, rfl⟩ := node_init_nonroot_refines evinit
            obtain ⟨_, dvtop, hltop⟩ := dtop.load_inv
            obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dvtop
            obtain rfl := ok_inj_ix ((load_digest64 hrtop).symm.trans hltop)
            obtain ⟨_, dvcv, hlcv⟩ := dcv'.load_inv
            obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dvcv
            obtain rfl := ok_inj_ix ((load_digest64 hcv).symm.trans hlcv)
            obtain ⟨ext_cp, rfl⟩ := b2m16_compress_pair_refines evcp
            -- merge_stack(rest, height + 1, &(merged))
            obtain ⟨_, _, _, _, _, _, _, _, _, _, dr0, dr1, dr2, evrec⟩ := obsCall3_ix drec
            obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dr0
            obtain ⟨_, _, _, _, _, dvh, dl1, opadd1, -⟩ := dr1.binary_inv
            obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dvh
            obtain ⟨rfl, rfl, rfl⟩ := dl1.literal_inv
            obtain rfl := binop_add_ix opadd1
            obtain ⟨_, _, dvm, rfl, rfl⟩ := dr2.store_inv
            obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dvm
            have hmerge_eq :
                compress (nodeInit64 false)
                  (pair64Block (b2m16NodeTree bytes ((r - 1) * 2 ^ topH) (2 ^ topH) false)
                               (b2m16NodeTree bytes (r * 2 ^ topH) (2 ^ topH) false)) 128 0 true =
                b2m16NodeTree bytes ((r / 2) * 2 ^ (topH + 1)) (2 ^ (topH + 1)) false := by
              rw [hashNode_eq_compress_nodeInit]
              have hstart1 : (r - 1) * 2 ^ topH = (r / 2) * 2 ^ (topH + 1) := by
                rw [Nat.pow_succ, Nat.mul_comm (2 ^ topH) 2, ← Nat.mul_assoc]; congr 1; omega
              have hstart2 : r * 2 ^ topH = (r / 2) * 2 ^ (topH + 1) + 2 ^ topH := by
                rw [← hstart1]; cases r with | zero => omega | succ r' => simp [Nat.succ_mul]
              have hpow2 : 2 ^ (topH + 1) = 2 ^ topH + 2 ^ topH := by rw [Nat.pow_succ]; omega
              have hsplit := b2m16NodeTree_split_lt64 bytes ((r / 2) * 2 ^ (topH + 1)) topH (2 ^ topH)
                false hk64 (Nat.two_pow_pos topH) (Nat.le_refl _)
              rw [← hpow2] at hsplit
              rw [hstart1, hstart2]
              exact hsplit.symm
            rw [hmerge_eq, digest64V_type,
              show ((topH : Nat) : F) + 1 = ((topH + 1 : Nat) : F) by push_cast; ring] at evrec
            have hbound' : (r / 2 + 1) * 2 ^ (topH + 1) < 2 ^ 64 := by
              rw [Nat.pow_succ, Nat.mul_comm (2 ^ topH) 2, ← Nat.mul_assoc]
              have : (r / 2 + 1) * 2 = r + 1 := by omega
              rwa [this]
            obtain ⟨st', ext2, hmod', hrst'⟩ := ih (r / 2) (by omega) (topH + 1) hbound' hrestMod
              (hrrest.mono (ext_cp.trans (Heap.Extends.snoc _ _))) ⟨_, rfl, List.getElem?_concat_length⟩ evrec
            refine ⟨st', (ext_cp.trans (Heap.Extends.snoc _ _)).trans ext2, ?_, hrst'⟩
            rw [CvStackModel.eq_def]
            simp only [Nat.add_one_ne_zero, ↓reduceDIte, show (r + 1) % 2 = 0 by omega,
              ↓reduceIte, show (r + 1) / 2 = r / 2 + 1 by omega]
            exact hmod'
          · simp only [matchPattern_literal, ↓reduceIte, Except.ok.injEq, reduceCtorEq] at nmz
        · -- Distinct heights -> push directly!
          have hsub_ne : (topH : F) - (k : F) ≠ 0 := fun h0 => heqk (hdiff_iff.mp h0)
          simp only [hsub_ne, ↓reduceIte] at selz
          rcases selectArm_cons_inv selz with ⟨mtz, rfl⟩ | ⟨-, selz2⟩
          · simp only [matchPattern_literal, one_ne_zero, ↓reduceIte, Except.ok.injEq,
              reduceCtorEq] at mtz
          obtain ⟨rfl, rfl⟩ := selectArm_wildcard_inv selz2
          obtain ⟨_, _, dc, rfl, rfl⟩ := dbrz.store_inv
          obtain ⟨_, ca, rfl⟩ := dc.construct_inv
          rw [instanceName_plain_some]
          obtain ⟨_, _, _, _, _, rfl, d1, a1, -⟩ := ca.cons_inv
          obtain ⟨_, _, _, _, _, rfl, d2, a2, -⟩ := a1.cons_inv
          obtain ⟨_, _, _, _, _, rfl, d3, a3, -⟩ := a2.cons_inv
          obtain ⟨rfl, rfl, rfl⟩ := a3.nil_inv
          obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) d1
          obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) d2
          obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) d3
          -- Since stack is non-empty and topH ≠ k, r ≠ 0 and r % 2 = 0
          have heven : r ≠ 0 ∧ r % 2 = 0 := by
            rw [CvStackModel.eq_def] at hmod
            by_cases h0 : r = 0
            · simp only [h0, ↓reduceDIte] at hmod; cases hmod
            · simp only [h0, ↓reduceDIte] at hmod
              by_cases he : r % 2 = 0
              · exact ⟨h0, he⟩
              · simp only [he, ↓reduceIte] at hmod
                obtain ⟨_, hcons, _⟩ := hmod
                simp only [List.cons.injEq, Prod.mk.injEq] at hcons
                exact absurd hcons.1.1 heqk
          have hmod' : CvStackModel bytes k (r + 1)
              ((k, b2m16NodeTree bytes (r * 2 ^ k) (2 ^ k) false) :: (topH, topCv) :: rest) := by
            rw [CvStackModel.eq_def] at hmod
            simp only [heven.1, ↓reduceDIte, heven.2, ↓reduceIte] at hmod
            rw [CvStackModel.eq_def]
            simp only [Nat.add_one_ne_zero, ↓reduceDIte, show ¬ (r + 1) % 2 = 0 by omega,
              ↓reduceIte, Nat.add_sub_cancel, show (r + 1) / 2 = r / 2 by omega]
            exact ⟨(topH, topCv) :: rest, rfl, hmod⟩
          simp only [Value.type]
          exact ⟨_, Heap.Extends.snoc _ _, hmod',
            .push hk64 List.getElem?_concat_length (hcv.mono (Heap.Extends.snoc _ _))
              (hst.mono (Heap.Extends.snoc _ _))⟩
      · exact (selectArm_nil_inv sel3).elim

/-- **`B2M16::fold_stack`** folds a CV stack right-to-left with `acc`, applying `isRoot = true`
strictly on the final (bottom-most) merge (`finalizeStack64D`). -/
theorem fold_stack_refines :
    ∀ (st : List (Nat × Digest64)) {acc : Digest64} {stPtr accPtr r : SourceValue F}
      {h h' : Heap F} {cs : List (Call F)},
      RepCvStack h st stPtr → RepDigest64 h acc accPtr →
      ObsFn W "B2M16::fold_stack" [stPtr, accPtr] h r h' cs →
      Heap.Extends h h' ∧
      r = digest64V (match st.map Prod.snd with
        | [] => acc
        | left :: rest => finalizeStack64D acc left rest)
  | [], acc, stPtr, accPtr, r, h, h', cs, hst, hacc, ev => by
    have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.B2M16.fold_stack.lookup
      (by simp [IxVM_A.B2M16.fold_stack, ControlLower.hasControl]) ev
    simp only [IxVM_A.B2M16.fold_stack, List.map, List.zip, List.zipWith] at d0
    obtain ⟨_, _, _, _, _, _, dload, sel, dbr, -⟩ := d0.matchValue_inv
    obtain ⟨_, dvst, hlst⟩ := dload.load_inv
    obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dvst
    have hcn : constructorName [] (.named "B2M16::CvStackNode" []) = "B2M16::CvStackNode" := by
      rw [constructorName_named, instanceName_plain_some]
    rcases repCvStack_inv hst hlst with ⟨-, rfl⟩ | ⟨_, _, _, _, _, habs, _, _, _, _⟩
    · rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨nm, -⟩
      · obtain ⟨_, _, -, ml0⟩ := matchPattern_construct_inv mt
        obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml0
        obtain ⟨_, dvacc, hlacc⟩ := dbr.load_inv
        obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dvacc
        obtain rfl := ok_inj_ix ((load_digest64 hacc).symm.trans hlacc)
        exact ⟨Heap.Extends.refl _, rfl⟩
      · rw [matchPattern_construct, hcn] at nm
        simp [matchListWith] at nm
    · cases habs
  | (_, left) :: rest, acc, stPtr, accPtr, r, h, h', cs, hst, hacc, ev => by
    have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.B2M16.fold_stack.lookup
      (by simp [IxVM_A.B2M16.fold_stack, ControlLower.hasControl]) ev
    simp only [IxVM_A.B2M16.fold_stack, List.map, List.zip, List.zipWith] at d0
    obtain ⟨_, _, _, _, _, _, dload, sel, dbr, -⟩ := d0.matchValue_inv
    obtain ⟨_, dvst, hlst⟩ := dload.load_inv
    obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dvst
    have hcn : constructorName [] (.named "B2M16::CvStackNode" []) = "B2M16::CvStackNode" := by
      rw [constructorName_named, instanceName_plain_some]
    rcases repCvStack_inv hst hlst with ⟨habs, _⟩ | ⟨_, left', rest', leftPtr, restPtr, hcons, _, rfl, hrleft, hrrest⟩
    · cases habs
    simp only [List.cons.injEq, Prod.mk.injEq] at hcons
    rcases hcons with ⟨⟨-, rfl⟩, rfl⟩
    rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨-, sel2⟩
    · rw [matchPattern_construct, hcn] at mt; simp at mt
    rcases selectArm_cons_inv sel2 with ⟨mt2, rfl⟩ | ⟨-, sel3⟩
    · obtain rfl := matchConstruct3_bind_inv mt2
      obtain ⟨_, _, _, _, _, _, drload, selr, dbrr, -⟩ := dbr.matchValue_inv
      obtain ⟨_, dvrest, hlrest⟩ := drload.load_inv
      obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dvrest
      cases rest with
      | nil =>
        rcases repCvStack_inv hrrest hlrest with ⟨-, rfl⟩ | ⟨_, _, _, _, _, habs, _, _, _, _⟩
        · rcases selectArm_cons_inv selr with ⟨mtr, rfl⟩ | ⟨nmr, -⟩
          · obtain ⟨_, _, -, ml0⟩ := matchPattern_construct_inv mtr
            obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml0
            obtain ⟨_, _, _, _, _, _, _, _, _, _, dinit, dleft, dacc, evcp⟩ := obsCall3_ix dbrr
            obtain ⟨_, evinit⟩ := obsCall0_ix dinit
            obtain ⟨rfl, rfl⟩ := node_init_root_refines evinit
            obtain ⟨_, dvl, hll⟩ := dleft.load_inv
            obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dvl
            obtain rfl := ok_inj_ix ((load_digest64 hrleft).symm.trans hll)
            obtain ⟨_, dva, hla⟩ := dacc.load_inv
            obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dva
            obtain rfl := ok_inj_ix ((load_digest64 hacc).symm.trans hla)
            obtain ⟨ext_cp, rfl⟩ := b2m16_compress_pair_refines evcp
            rw [hashNode_eq_compress_nodeInit]
            exact ⟨ext_cp, rfl⟩
          · rw [matchPattern_construct, hcn] at nmr
            simp [matchListWith] at nmr
        · cases habs
      | cons hd2 tl2 =>
        rcases repCvStack_inv hrrest hlrest with ⟨habs, _⟩ | ⟨_, _, _, _, _, _, _, rfl, _, _⟩
        · cases habs
        rcases selectArm_cons_inv selr with ⟨mtr, rfl⟩ | ⟨-, selr2⟩
        · rw [matchPattern_construct, hcn] at mtr; simp at mtr
        obtain ⟨rfl, rfl⟩ := selectArm_wildcard_inv selr2
        obtain ⟨_, _, _, _, dmerged, drec⟩ := obsLetBind_ix dbrr
        obtain ⟨_, _, _, _, _, _, _, _, _, _, dinit, dleft, dacc, evcp⟩ := obsCall3_ix dmerged
        obtain ⟨_, evinit⟩ := obsCall0_ix dinit
        obtain ⟨rfl, rfl⟩ := node_init_nonroot_refines evinit
        obtain ⟨_, dvl, hll⟩ := dleft.load_inv
        obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dvl
        obtain rfl := ok_inj_ix ((load_digest64 hrleft).symm.trans hll)
        obtain ⟨_, dva, hla⟩ := dacc.load_inv
        obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dva
        obtain rfl := ok_inj_ix ((load_digest64 hacc).symm.trans hla)
        obtain ⟨ext_cp, rfl⟩ := b2m16_compress_pair_refines evcp
        obtain ⟨_, _, _, _, _, _, _, dvrest2, dstm, evrec⟩ := obsCall2_ix drec
        obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dvrest2
        obtain ⟨_, _, dvm, rfl, rfl⟩ := dstm.store_inv
        obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dvm
        rw [hashNode_eq_compress_nodeInit, digest64V_type] at evrec
        obtain ⟨ext2, hr⟩ := fold_stack_refines (hd2 :: tl2)
          (hrrest.mono (ext_cp.trans (Heap.Extends.snoc _ _)))
          ⟨_, rfl, List.getElem?_concat_length⟩ evrec
        exact ⟨(ext_cp.trans (Heap.Extends.snoc _ _)).trans ext2, hr⟩
    · exact (selectArm_nil_inv sel3).elim

/-! ## `B2M16::hash_chunks`, `B2M16::hash`, `B2M16::bytes_to_addr`, `B2M16::verify_bytes_against` -/

private theorem byteArray_extract_drop_take (full : List UInt8) (start len : Nat)
    (hlen : start + len ≤ full.length) :
    (⟨full.toArray⟩ : ByteArray).extract start (start + len) =
      ⟨((full.drop start).take len).toArray⟩ := by
  have hd : ((⟨full.toArray⟩ : ByteArray).extract start (start + len)).data =
      ((full.drop start).take len).toArray := by
    rw [ByteArray.data_extract]
    apply Array.ext
    · simp only [Array.size_extract, List.size_toArray, List.length_take, List.length_drop]
      omega
    · intro i _ _
      simp only [Array.getElem_extract, List.getElem_toArray, List.getElem_take, List.getElem_drop]
  cases h : (⟨full.toArray⟩ : ByteArray).extract start (start + len) with
  | mk arr =>
    rw [h] at hd
    exact congrArg ByteArray.mk hd

private theorem chunk_extract_eq_take (full : List UInt8) (chunkIdx : Nat)
    (hvalid : chunkIdx = 0 ∨ full.drop (chunkIdx * 16384) ≠ []) :
    (⟨full.toArray⟩ : ByteArray).extract (chunkIdx * chunkSize)
      (chunkIdx * chunkSize + chunkLen (⟨full.toArray⟩ : ByteArray).size chunkIdx) =
      ⟨((full.drop (chunkIdx * 16384)).take 16384).toArray⟩ := by
  have hsz : (⟨full.toArray⟩ : ByteArray).size = full.length := by simp [ByteArray.size]
  rw [hsz, show chunkSize = 16384 from rfl]
  have hlen_le : chunkIdx * 16384 + chunkLen full.length chunkIdx ≤ full.length := by
    unfold chunkLen
    rw [show chunkSize = 16384 from rfl]
    split
    · next h0 =>
      rcases hvalid with rfl | hne
      · omega
      · have hnil : full = [] := List.eq_nil_of_length_eq_zero h0
        subst hnil; simp at hne
    · dsimp only
      split
      · omega
      · split
        · omega
        · next hge =>
          exfalso
          rcases hvalid with rfl | hne
          · omega
          · exact hne (List.drop_eq_nil_of_le (by omega))
  rw [byteArray_extract_drop_take full (chunkIdx * 16384) (chunkLen full.length chunkIdx) hlen_le]
  congr 2
  unfold chunkLen
  rw [show chunkSize = 16384 from rfl]
  by_cases h0 : full.length = 0
  · have hnil : full = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil; simp
  · simp only [h0, ↓reduceIte]
    by_cases hfull : chunkIdx * 16384 + 16384 ≤ full.length
    · simp only [hfull, ↓reduceIte]
    · simp only [hfull, ↓reduceIte]
      have hlt : chunkIdx * 16384 < full.length := by
        rcases hvalid with rfl | hne
        · omega
        · by_contra hge
          exact hne (List.drop_eq_nil_of_le (by omega))
      simp only [hlt, ↓reduceIte]
      rw [List.take_of_length_le (Nat.le_of_eq List.length_drop),
        List.take_of_length_le (by simp only [List.length_drop]; omega)]

/-- Streaming invariant proof for `B2M16::hash_chunks` on any input `< 2^64` bytes. -/
theorem hash_chunks_refines_aux (full : List UInt8) (hfull : full.length < 18446744073709551616) :
    ∀ (remLen : Nat) (chunkIdx : Nat) (st : List (Nat × Digest64))
      {inp stPtr r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
      (full.drop (chunkIdx * 16384)).length = remLen →
      (chunkIdx = 0 ∨ full.drop (chunkIdx * 16384) ≠ []) →
      CvStackModel ⟨full.toArray⟩ 0 chunkIdx st →
      Stream64 h (full.drop (chunkIdx * 16384)) inp →
      RepCvStack h st stPtr →
      ObsFn W "B2M16::hash_chunks" [inp, u64W chunkIdx.toUInt64, stPtr] h r h' cs →
      Heap.Extends h h' ∧ r = digest64V (Cryptix.B2M16.root ⟨full.toArray⟩) := by
  intro remLen
  induction remLen using Nat.strongRecOn with
  | ind remLen ih =>
    intro chunkIdx st inp stPtr r h h' cs hremLen hvalid hmod hs hst ev
    set rem := full.drop (chunkIdx * 16384)
    have hidx_lt64 : chunkIdx < 2 ^ 64 := by
      rcases hvalid with h0 | hne
      · omega
      · have hlt : chunkIdx * 16384 < full.length := by
          by_contra hge; exact hne (List.drop_eq_nil_of_le (by omega))
        omega
    have hidx_succ_lt64 : chunkIdx + 1 < 2 ^ 64 := by
      rcases hvalid with h0 | hne
      · omega
      · have hlt : chunkIdx * 16384 < full.length := by
          by_contra hge; exact hne (List.drop_eq_nil_of_le (by omega))
        omega
    have hidx_toNat : chunkIdx.toUInt64.toNat = chunkIdx := by
      simp only [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hidx_lt64
    have hd0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.B2M16.hash_chunks.lookup
      (by simp [IxVM_A.B2M16.hash_chunks, ControlLower.hasControl]) ev
    simp only [IxVM_A.B2M16.hash_chunks, List.map, List.zip, List.zipWith] at hd0
    -- let (blocks, chunk_len, rest) = take_chunk_blocks(input, 0)
    obtain ⟨blksPtr, clenV, restPtr, m1, _, _, dtcb, d1⟩ := obsLetTuple3_ix hd0
    obtain ⟨_, _, _, _, _, _, _, dinp, dl0, evtcb⟩ := obsCall2_ix dtcb
    obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dinp
    obtain ⟨rfl, rfl, rfl⟩ := dl0.literal_inv
    obtain ⟨blksPtr', restPtr', ext1, htcb, hrblks, hsrest⟩ :=
      take_chunk_blocks_refines 128 0 rfl hs (by simpa only [Nat.cast_zero] using evtcb)
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htcb
    rcases htcb with ⟨rfl, rfl, rfl⟩
    rw [show (128 : Nat) * 128 = 16384 by rfl] at d1 hsrest
    -- let has_more = match *(rest) { Nil => 0, _ => 1 }
    obtain ⟨hmV, m2, _, _, dhm, d2⟩ := obsLetBind_ix d1
    have hhm_eq : hmV = .field (if rem.drop 16384 = [] then 0 else 1) ∧ m2 = m1 := by
      rcases obsMatchStreamNilWild_ix (by find_loc64) hsrest dhm with ⟨hnil, _, d0arm⟩ | ⟨hne, _, d1arm⟩
      · obtain ⟨rfl, rfl, rfl⟩ := d0arm.literal_inv
        exact ⟨by simp only [hnil, ↓reduceIte], rfl⟩
      · obtain ⟨rfl, rfl, rfl⟩ := d1arm.literal_inv
        exact ⟨by simp only [hne, ↓reduceIte], rfl⟩
    rcases hhm_eq with ⟨rfl, rfl⟩
    set hasMore : Bool := decide (rem.drop 16384 ≠ [])
    have hhm_bool : (if rem.drop 16384 = [] then (0 : F) else 1) = if hasMore then 1 else 0 := by
      by_cases hnil : rem.drop 16384 = [] <;> simp [hasMore, hnil]
    rw [hhm_bool] at d2
    -- let is_first = UInt64::is_zero(chunk_idx)
    obtain ⟨_, _, _, _, disf, d3⟩ := obsLetBind_ix d2
    obtain ⟨_, _, _, _, dvci, eviz⟩ := obsCall1_ix disf
    obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dvci
    obtain ⟨rfl, rfl⟩ := u64_isZero_ix eviz
    have hisf_iff : (chunkIdx.toUInt64 = 0) ↔ (chunkIdx = 0) :=
      ⟨fun h0 => by rw [← hidx_toNat, h0]; rfl, fun h0 => by subst h0; rfl⟩
    simp only [hisf_iff] at d3
    -- let is_root = is_first * (1 - has_more)
    obtain ⟨_, _, _, _, disr, d4⟩ := obsLetBind_ix d3
    obtain ⟨_, _, _, _, _, dvif, dsub, opmul, -⟩ := disr.binary_inv
    obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dvif
    obtain ⟨_, _, _, _, _, dl1, dvhm, opsub, -⟩ := dsub.binary_inv
    obtain ⟨rfl, rfl, rfl⟩ := dl1.literal_inv
    obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dvhm
    obtain rfl := binop_sub_ix opsub
    obtain rfl := binop_mul_ix opmul
    set isRoot : Bool := decide (chunkIdx = 0) && !hasMore
    have hisr_eq : ((if chunkIdx = 0 then (1 : F) else 0) * (1 - if hasMore then (1 : F) else 0)) =
        if isRoot then 1 else 0 := by
      dsimp only [isRoot]
      by_cases hc0 : chunkIdx = 0 <;> rcases Bool.eq_false_or_eq_true hasMore with hm | hm <;>
        simp [hc0, hm]
    rw [hisr_eq] at d4
    -- let len_u64 = UInt64::from_field(chunk_len)
    obtain ⟨_, _, _, _, dlen, d5⟩ := obsLetBind_ix d4
    obtain ⟨_, _, _, _, dvcl, evff⟩ := obsCall1_ix dlen
    obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dvcl
    obtain ⟨rfl, rfl⟩ := u64_fromField_ix (n := min rem.length 16384) (by omega) evff
    -- let h0 = leaf_init(chunk_idx, len_u64, is_root)
    obtain ⟨_, _, _, _, dh0, d6⟩ := obsLetBind_ix d5
    obtain ⟨_, _, _, _, _, _, _, _, _, _, dci, dlu, dir, evli⟩ := obsCall3_ix dh0
    obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dci
    obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dlu
    obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dir
    obtain ⟨rfl, rfl⟩ := leaf_init_refines (len := min rem.length 16384) (by omega) evli
    -- let cv_ref = compress_chunk_blocks(&(h0), blocks, 0, len_u64)
    obtain ⟨cvPtr, m_cv, _, _, dcv, d7⟩ := obsLetBind_ix d6
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, dc0, dc1, dc2, dc3, evccb⟩ := obsCall4_ix dcv
    obtain ⟨_, h_h0, dvh0, rfl, rfl⟩ := dc0.store_inv
    obtain ⟨rfl, heq_h0, rfl⟩ := obsVar_ix obs_find_head_ix dvh0
    rw [← heq_h0] at ext1 hrblks hsrest
    obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dc1
    obtain ⟨rfl, rfl, rfl⟩ := dc2.literal_inv
    obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dc3
    have hblks_len : (chunkBlocksModel 0 rem).length ≤ 128 :=
      chunkBlocksModel_length_le 128 0 rem rfl
    rw [digest64V_type] at evccb
    have ext_h0 := Heap.Extends.snoc h_h0 (digest64V (leafInit64 chunkIdx.toUInt64 (min rem.length 16384).toUInt32 isRoot))
    obtain ⟨ext_ccb, hcv_rep⟩ := compress_chunk_blocks_refines (chunkBlocksModel 0 rem) (tPrev := 0)
      (chunkBlocksModel_nonempty rem) (by omega)
      ⟨h_h0.length, rfl, List.getElem?_concat_length⟩ (hrblks.mono ext_h0)
      (by simpa only [Nat.cast_zero] using evccb)
    have ext12 := (ext1.trans ext_h0).trans ext_ccb
    -- Relate `cv` to `b2m16NodeTree ⟨full.toArray⟩ chunkIdx 1 isRoot`
    have htake_len : (rem.take 16384).length = min rem.length 16384 :=
      List.length_take.trans (Nat.min_comm _ _)
    have hcv_eq :
        compressBlocksModel (leafInit64 chunkIdx.toUInt64 (min rem.length 16384).toUInt32 isRoot)
          0 (min rem.length 16384).toUInt64 (chunkBlocksModel 0 rem) =
        b2m16NodeTree ⟨full.toArray⟩ chunkIdx 1 isRoot := by
      rw [← htake_len, compressBlocksModel_eq_hashLeaf rem chunkIdx.toUInt64 isRoot,
        b2m16NodeTree_one, chunk_extract_eq_take full chunkIdx hvalid]
    rw [hcv_eq] at hcv_rep
    -- match has_more { 0 => ..., _ => ... }
    obtain ⟨_, _, _, _, _, _, dhm2, selhm, dbrhm, -⟩ := d7.matchValue_inv
    obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dhm2
    cases hhmCase : hasMore
    · -- hasMore = false -> final chunk!
      have hrem_drop_nil : rem.drop 16384 = [] := by
        simp only [hasMore, decide_eq_false_iff_not, not_not] at hhmCase
        exact hhmCase
      have hrem_le : rem.length ≤ 16384 := by
        have := congrArg List.length hrem_drop_nil
        simp at this; omega
      have hcnt_eq : chunkCount (⟨full.toArray⟩ : ByteArray).size = chunkIdx + 1 := by
        have hsz : (⟨full.toArray⟩ : ByteArray).size = full.length := by simp [ByteArray.size]
        rw [hsz]; unfold chunkCount
        rw [show chunkSize = 16384 from rfl]
        by_cases h0 : full.length = 0
        · simp only [h0, ↓reduceIte]
          rcases hvalid with hc0 | hne
          · omega
          · have hnil : full = [] := List.eq_nil_of_length_eq_zero h0
            subst hnil; simp [rem] at hne
        · simp only [h0, ↓reduceIte]
          have hlow : chunkIdx * 16384 < full.length := by
            rcases hvalid with hc0 | hne
            · omega
            · by_contra hge; exact hne (List.drop_eq_nil_of_le (by omega))
          have hhi : full.length ≤ (chunkIdx + 1) * 16384 := by
            simp only [rem, List.length_drop] at hrem_le; omega
          omega
      rw [hhmCase] at selhm
      simp only [Bool.false_eq_true, ↓reduceIte] at selhm
      rcases selectArm_cons_inv selhm with ⟨mt0, rfl⟩ | ⟨nm0, -⟩
      · simp only [matchPattern_literal, ↓reduceIte, Except.ok.injEq, Option.some.injEq] at mt0
        subst mt0
        obtain ⟨_, _, _, _, _, _, dif2, self2, dbrf2, -⟩ := dbrhm.matchValue_inv
        obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dif2
        by_cases hc0 : chunkIdx = 0
        · -- Single-chunk input (chunkIdx = 0, hasMore = false -> isRoot = true)
          simp only [hc0, ↓reduceIte] at self2
          rcases selectArm_cons_inv self2 with ⟨mt1, rfl⟩ | ⟨nm1, -⟩
          · simp only [matchPattern_literal, ↓reduceIte, Except.ok.injEq, Option.some.injEq] at mt1
            subst mt1
            obtain ⟨_, dvcv, hlcv⟩ := dbrf2.load_inv
            obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dvcv
            obtain rfl := ok_inj_ix ((load_digest64 hcv_rep).symm.trans hlcv)
            have hisr_true : isRoot = true := by simp [isRoot, hc0, hhmCase]
            rw [hisr_true, root_eq_b2m16NodeTree, hcnt_eq, hc0]
            exact ⟨ext12, rfl⟩
          · simp only [matchPattern_literal, ↓reduceIte, Except.ok.injEq, reduceCtorEq] at nm1
        · -- Multi-chunk final chunk (chunkIdx > 0, hasMore = false -> isRoot = false, fold_stack)
          simp only [hc0, ↓reduceIte] at self2
          rcases selectArm_cons_inv self2 with ⟨mt1, rfl⟩ | ⟨-, self2'⟩
          · simp only [matchPattern_literal, one_ne_zero, ↓reduceIte, Except.ok.injEq,
              reduceCtorEq] at mt1
          obtain ⟨rfl, rfl⟩ := selectArm_wildcard_inv self2'
          obtain ⟨_, _, _, _, _, _, _, dvst, dvcv, evfold⟩ := obsCall2_ix dbrf2
          obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dvst
          obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dvcv
          have hisr_false : isRoot = false := by simp [isRoot, hc0]
          rw [hisr_false] at hcv_rep
          obtain ⟨ext3, hr⟩ := fold_stack_refines st (hst.mono ext12) hcv_rep evfold
          have hfin := StackRep64_finalize ⟨full.toArray⟩ chunkIdx (st.map Prod.snd)
            (CvStackModel_to_StackRep64 ⟨full.toArray⟩ hidx_lt64 hmod)
          cases hmap : st.map Prod.snd with
          | nil =>
            rw [hmap] at hfin
            exact absurd hfin hc0
          | cons left restD =>
            rw [hmap] at hfin hr
            dsimp only at hfin hr
            rw [hr, hfin, root_eq_b2m16NodeTree, hcnt_eq]
            exact ⟨ext12.trans ext3, rfl⟩
      · simp only [matchPattern_literal, ↓reduceIte, Except.ok.injEq, reduceCtorEq] at nm0
    · -- hasMore = true -> merge_stack & recurse on rest!
      have hrem_drop_ne : rem.drop 16384 ≠ [] := by
        simp only [hasMore, decide_eq_true_eq] at hhmCase
        exact hhmCase
      have hrem_gt : 16384 < rem.length := by
        by_contra hle; exact hrem_drop_ne (List.drop_eq_nil_of_le (by omega))
      have hisr_false : isRoot = false := by simp [isRoot, hhmCase]
      rw [hhmCase] at selhm
      simp only [↓reduceIte] at selhm
      rcases selectArm_cons_inv selhm with ⟨mt0, rfl⟩ | ⟨-, selhm2⟩
      · simp only [matchPattern_literal, zero_ne_one, ↓reduceIte, Except.ok.injEq,
          reduceCtorEq] at mt0
      obtain ⟨rfl, rfl⟩ := selectArm_wildcard_inv selhm2
      -- let stack2 = merge_stack(stack, 0, cv_ref)
      obtain ⟨st2Ptr, m2, _, _, dms, drec⟩ := obsLetBind_ix dbrhm
      obtain ⟨_, _, _, _, _, _, _, _, _, _, dvst, dl0', dvcv, evms⟩ := obsCall3_ix dms
      obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dvst
      obtain ⟨rfl, rfl, rfl⟩ := dl0'.literal_inv
      obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dvcv
      rw [hisr_false] at hcv_rep
      obtain ⟨st2, ext3, hmod2, hrst2⟩ := merge_stack_refines ⟨full.toArray⟩ chunkIdx 0
        (by simpa only [Nat.pow_zero, Nat.mul_one] using hidx_succ_lt64) hmod (hst.mono ext12)
        (by simpa only [Nat.pow_zero, Nat.mul_one] using hcv_rep)
        (by simpa only [Nat.cast_zero] using evms)
      -- hash_chunks(rest, UInt64::wrapping_succ(chunk_idx), stack2)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, dr0, dr1, dr2, evrec⟩ := obsCall3_ix drec
      obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dr0
      obtain ⟨_, _, _, _, dci', evsucc⟩ := obsCall1_ix dr1
      obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dci'
      obtain ⟨rfl, rfl⟩ := u64_wrappingSucc_ix evsucc
      obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dr2
      have hsucc_eq : chunkIdx.toUInt64 + 1 = (chunkIdx + 1).toUInt64 := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, hidx_toNat, show (1 : UInt64).toNat = 1 from rfl,
          Nat.toUInt64, UInt64.toNat_ofNat']
      rw [hsucc_eq] at evrec
      have hdrop_next : rem.drop 16384 = full.drop ((chunkIdx + 1) * 16384) := by
        simp only [rem, List.drop_drop, Nat.succ_mul]
      rw [hdrop_next] at hsrest hrem_drop_ne
      have hlen_lt : (full.drop ((chunkIdx + 1) * 16384)).length < remLen := by
        rw [← hdrop_next, List.length_drop]; omega
      obtain ⟨ext4, hr⟩ := ih (full.drop ((chunkIdx + 1) * 16384)).length hlen_lt (chunkIdx + 1) st2
        rfl (.inr hrem_drop_ne) hmod2 ((hsrest.mono (ext_h0.trans ext_ccb)).mono ext3) hrst2 evrec
      exact ⟨(ext12.trans ext3).trans ext4, hr⟩

/-- **`B2M16::hash`** computes `Cryptix.B2M16.root` on any byte stream of fewer than `2^64`
bytes, extending the heap. -/
theorem b2m16_hash_spec {bytes : List UInt8} {inp r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (hs : Stream64 h bytes inp) (hlen : bytes.length < 18446744073709551616)
    (ev : ObsFn W "B2M16::hash" [inp] h r h' cs) :
    Heap.Extends h h' ∧ r = digest64V (Cryptix.B2M16.root ⟨bytes.toArray⟩) := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.B2M16.hash.lookup
    (by simp [IxVM_A.B2M16.hash, ControlLower.hasControl]) ev
  simp only [IxVM_A.B2M16.hash, List.map, List.zip, List.zipWith] at d0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, d1, d2, d3, evhc⟩ := obsCall3_ix d0
  obtain ⟨rfl, heq1, rfl⟩ := obsVar_ix obs_find_head_ix d1
  obtain ⟨rfl, heq2⟩ := obsGlobal_u64Zero_ix d2
  obtain ⟨_, h_st, dc, rfl, rfl⟩ := d3.store_inv
  obtain ⟨_, ca, rfl⟩ := dc.construct_inv
  obtain ⟨rfl, heq3, rfl⟩ := ca.nil_inv
  rw [heq3, heq2, heq1] at evhc
  rw [instanceName_plain_some] at evhc
  simp only [Value.type] at evhc
  have ext1 := Heap.Extends.snoc h (.construct "B2M16::CvStackNode" "Nil" [])
  have hst0 : RepCvStack (h ++ [.construct "B2M16::CvStackNode" "Nil" []]) []
      (.ptr (.enum "B2M16::CvStackNode") h.length) :=
    .nil List.getElem?_concat_length
  obtain ⟨ext2, hr⟩ := hash_chunks_refines_aux bytes hlen bytes.length 0 []
    (by simp) (.inl rfl) (CvStackModel_zero _ 0)
    (by simpa only [Nat.zero_mul, List.drop_zero] using hs.mono ext1) hst0 evhc
  exact ⟨ext1.trans ext2, hr⟩

/-- **`B2M16::bytes_to_addr`** hashes `input` via `B2M16::hash`, allocates the 64-byte
`Bytes::Address` cell for `Cryptix.B2M16.root`, and records the `B2M16::hash` call at the
initial heap `h`. -/
theorem b2m16_bytes_to_addr_spec {bytes : List UInt8} {inp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hs : Stream64 h bytes inp) (hlen : bytes.length < 18446744073709551616)
    (ev : ObsFn W "B2M16::bytes_to_addr" [inp] h r h' cs) :
    Heap.Extends h h' ∧
    RepAddress64Ref addrTy64 h' (digest64ToVec (Cryptix.B2M16.root ⟨bytes.toArray⟩)) r ∧
    (⟨"B2M16::hash", [inp], h⟩ : Call F) ∈ cs := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.B2M16.bytes_to_addr.lookup
    (by simp [IxVM_A.B2M16.bytes_to_addr, ControlLower.hasControl]) ev
  simp only [IxVM_A.B2M16.bytes_to_addr, List.map, List.zip, List.zipWith] at d0
  obtain ⟨_, _, _, _, args1, evtoa, rfl⟩ := d0.call_inv
  rw [instanceName_plain_some] at evtoa
  obtain ⟨_, _, _, _, _, rfl, dhash, a1, rfl⟩ := args1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a1.nil_inv
  obtain ⟨_, _, _, _, args2, evhash, rfl⟩ := dhash.call_inv
  rw [instanceName_plain_some] at evhash
  obtain ⟨_, _, _, _, _, rfl, dinp, a2, rfl⟩ := args2.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a2.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dinp
  obtain ⟨ext1, rfl⟩ := b2m16_hash_spec hs hlen evhash
  obtain ⟨ext2, hrep⟩ := digest64_to_addr_spec evtoa
  exact ⟨ext1.trans ext2, hrep, by simp⟩

/-- **`B2M16::verify_bytes_against(bytes, expected)`** pins all 64 entries of `expected` to
the bytes of `Cryptix.B2M16.root ⟨bytes.toArray⟩`, extends the heap, and records the
`B2M16::hash` call at the initial heap `h`. -/
theorem b2m16_verify_spec {bytes : List UInt8} {inp expected r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hs : Stream64 h bytes inp) (hlen : bytes.length < 18446744073709551616)
    (ev : ObsFn W "B2M16::verify_bytes_against" [inp, expected] h r h' cs) :
    Heap.Extends h h' ∧
    (⟨"B2M16::hash", [inp], h⟩ : Call F) ∈ cs ∧
    ∀ i, (hi : i < 64) →
      projectValue expected i = .ok (bv64 (digest64ToVec (Cryptix.B2M16.root ⟨bytes.toArray⟩))[i]) := by
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.B2M16.verify_bytes_against.lookup
    (by simp [IxVM_A.B2M16.verify_bytes_against, ControlLower.hasControl]) ev
  simp only [IxVM_A.B2M16.verify_bytes_against, List.map, List.zip, List.zipWith] at d0
  -- let h = hash(bytes)
  obtain ⟨_, _, _, _, _, dhash, hmt1, d1, rfl⟩ := d0.letValue_inv
  obtain rfl := matchPattern_bind_inv hmt1
  obtain ⟨_, _, _, _, argsH, evhash, rfl⟩ := dhash.call_inv
  rw [instanceName_plain_some] at evhash
  obtain ⟨_, _, _, _, _, rfl, dinp, aH, rfl⟩ := argsH.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := aH.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dinp
  obtain ⟨ext1, rfl⟩ := b2m16_hash_spec hs hlen evhash
  -- let actual = digest64_bytes(h)
  obtain ⟨_, _, _, _, dact, d2⟩ := obsLetBind_ix d1
  obtain ⟨_, _, _, _, dvh, evdb⟩ := obsCall1_ix dact
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dvh
  obtain ⟨rfl, rfl⟩ := digest64_bytes_spec evdb
  -- assert_eq!(address_to_fields(actual), address_to_fields(expected), ...)
  obtain ⟨_, _, _, _, dass, d3⟩ := obsLetWild_ix d2
  obtain ⟨_, _, _, _, dlhs, drhs⟩ := obsAssertEq_ix dass
  obtain ⟨_, _, _, _, dvact, evl⟩ := obsCall1_ix dlhs
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix obs_find_head_ix dvact
  obtain ⟨rfl, l1, rfl, hl1⟩ := address_to_fields64_spec evl
  obtain ⟨_, _, _, _, dvexp, evr⟩ := obsCall1_ix drhs
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_ix (by find_loc64) dvexp
  obtain ⟨rfl, l2, heql, hl2⟩ := address_to_fields64_spec evr
  obtain rfl := Value.tuple.inj heql
  -- ()
  obtain ⟨_, aend, -⟩ := d3.tuple_inv
  obtain ⟨rfl, rfl, rfl⟩ := aend.nil_inv
  refine ⟨ext1, by simp, fun i hi => ?_⟩
  rw [hl2 i hi, ← hl1 i hi, projectValue_addrCell64 _ i hi]

/-- **`B2M16::verify_bytes_against` hash-call projection.** -/
theorem b2m16_verify_hash_call {bytes : List UInt8} {inp expected r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hs : Stream64 h bytes inp) (hlen : bytes.length < 18446744073709551616)
    (ev : ObsFn W "B2M16::verify_bytes_against" [inp, expected] h r h' cs) :
    (⟨"B2M16::hash", [inp], h⟩ : Call F) ∈ cs :=
  (b2m16_verify_spec hs hlen ev).2.1

/-- **`B2M16::verify_bytes_against` accepts only the true 64-byte `B2M16` digest**: when
`expected` represents `addr : Address64`, an accepting derivation forces
`digest64ToVec (Cryptix.B2M16.root ⟨bytes.toArray⟩) = addr` (and hence
`Address.blake3Pure ⟨bytes.toArray⟩ = ixAddr addr`). -/
theorem b2m16_verify_bytes_against_spec {bytes : List UInt8} {addr : Address64}
    {inp expected r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hs : Stream64 h bytes inp) (ha : RepAddress64 h addr expected)
    (hlen : bytes.length < 18446744073709551616)
    (ev : ObsFn W "B2M16::verify_bytes_against" [inp, expected] h r h' cs) :
    Heap.Extends h h' ∧
    (⟨"B2M16::hash", [inp], h⟩ : Call F) ∈ cs ∧
    digest64ToVec (Cryptix.B2M16.root ⟨bytes.toArray⟩) = addr := by
  obtain ⟨ext, hcall, hproj⟩ := b2m16_verify_spec hs hlen ev
  refine ⟨ext, hcall, ?_⟩
  unfold RepAddress64 at ha
  subst ha
  apply Vector.ext
  intro i hi
  have hp := (projectValue_addrCell64 addr i hi).symm.trans (hproj i hi)
  exact (bv64_inj (ok_inj_ix hp)).symm

theorem b2m16_verify_addr_eq {bytes : List UInt8} {addr : Address64}
    {inp expected r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hs : Stream64 h bytes inp) (ha : RepAddress64 h addr expected)
    (hlen : bytes.length < 18446744073709551616)
    (ev : ObsFn W "B2M16::verify_bytes_against" [inp, expected] h r h' cs) :
    Address.blake3Pure ⟨bytes.toArray⟩ = ixAddr addr := by
  rw [blake3Pure_eq, (b2m16_verify_bytes_against_spec hs ha hlen ev).2.2]

end IxVM.Refinement.Ingress
