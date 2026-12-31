import IxCCAiur.Compression.Oracle.ObsFnGBridge
import IxCCAiur.Compression.Refine.Aggr.KeyHeaps
import IxCCAiur.Compression.Refine.Aggr.Entry

/-! Logged execution preserves the entry's address cells, including
across the instrumented verifier calls. -/

set_option autoImplicit false

namespace RefineG.AggrSlice

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open Oracle.ObsFnGBridge
open CompressWrapPureG
open Refine.Aggr (Preserves KeysAt loadSysName)
open Refine.Aggr.B2M16 (RepAddr64 Addr64)

section
variable {world : World F} {G : ByteOracleFn} {name : String} {args : List (SourceValue F)}
  {h t : Heap F} {r v a : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
  {vm aggr : Addr64}

theorem preserves_callsG (observed : ObsFnV6 world G name args h r t cs log) :
    Preserves h t cs := by
  induction observed using ObsFnG.rec
    (motive_1 := fun _ _ _ h _ t cs _ _ => Preserves h t cs)
    (motive_2 := fun _ _ _ h _ t cs _ _ => Preserves h t cs)
    (motive_4 := fun _ _ _ h _ _ t cs _ _ => Preserves h t cs)
    (motive_5 := fun _ _ _ h _ _ t cs _ _ => Preserves h t cs) with
  | literal | var | nil => exact ⟨Heap.Extends.refl _, fun _ h => nomatch h⟩
  | oracle _ spec => exact ⟨v6OracleRel_heap_extends spec, fun _ h => nomatch h⟩
  | block _ ih
  | blockExit _ ih
  | global _ _ _ ih
  | tuple _ ih
  | array _ ih
  | «repeat» _ ih
  | index _ _ ih
  | slice _ _ ih
  | builtin _ _ ih
  | update _ _ ih
  | record _ ih
  | member _ _ ih
  | construct _ ih
  | constructAs _ ih
  | project _ _ ih
  | load _ _ ih
  | hint _ _ ih
  | neg _ _ ih
  | intro _ _ _ ih
  | returned _ _ _ ih
  | exit _ ih
  | exitPayload _ ih
  | fromBlock _ _ ih
  | fromGlobal _ _ _ ih
  | fromTuple _ ih
  | fromArray _ ih
  | fromRepeat _ ih
  | fromIndex _ ih
  | fromSlice _ ih
  | fromBuiltin _ ih
  | fromUpdate _ ih
  | fromRecord _ ih
  | fromMember _ ih
  | fromConstruct _ ih
  | fromConstructAs _ ih
  | fromProject _ ih
  | fromLetValue _ ih
  | fromStore _ ih
  | fromLoad _ ih
  | fromHint _ ih
  | fromNeg _ ih
  | binaryLeft _ ih
  | fromCall _ ih
  | fromMatchValue _ ih
  | head _ ih => exact ih
  | store _ ih => exact ⟨ih.1.trans (Heap.Extends.snoc _ _), ih.2⟩
  | letValue _ _ _ ih₁ ih₂
  | binary _ _ _ ih₁ ih₂
  | matchValue _ _ _ ih₁ ih₂
  | cons _ _ ih₁ ih₂
  | letBody _ _ _ ih₁ ih₂
  | binaryRight _ _ ih₁ ih₂
  | matchBody _ _ _ ih₁ ih₂
  | tail _ _ ih₁ ih₂ => exact ih₁.append ih₂
  | call _ _ ih₁ ih₂ =>
    apply ih₁.append
    refine ⟨ih₂.1, ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Heap.Extends.refl _
    · exact ih₂.2 c hc

theorem keys_of_observationG (hv : RepAddr64 h vm v) (ha : RepAddr64 h aggr a)
    (ob : ObsFnV6 world G name args h r t cs log) : KeysAt v a vm aggr cs :=
  fun c mem _ =>
    let ext := (preserves_callsG ob).2 c mem
    ⟨hv.mono ext, ha.mono ext⟩

theorem keys_cons {n : String} (ne : n ≠ loadSysName) (valid : KeysAt v a vm aggr cs) :
    KeysAt v a vm aggr (⟨n, args, h⟩ :: cs) := by
  intro c mem he
  rcases List.mem_cons.mp mem with rfl | mem
  · exact (ne he).elim
  · exact valid c mem he

theorem keys_append {l r : List (Call F)} (hl : KeysAt v a vm aggr l)
    (hr : KeysAt v a vm aggr r) : KeysAt v a vm aggr (l ++ r) :=
  fun c mem => (List.mem_append.mp mem).elim (hl c) (hr c)

end

open StarkWire CompressWrapPure
open MultiStarkSource.Aggregate (W)
open Refine (natV Canon)
open Refine.Aggr (readSystemName streamArg AllIn Closed sourceCalls_toExpr
  leafNames body_of_check wordsV)
open Refine.Aggr.B2M16 (allowedV64 allowedA64 b2m16KeyDigest b2m16Addr)

/-- Every call recorded by an `ObsFnG` derivation lies in a closed set `S` when the root
function's prepared body has only call sites in `S`. -/
theorem obsG_calls_mem_of_body {α : Type} {world : World F} {S : String → Prop}
    {isOracle : String → Bool} {O : OracleSpec F α}
    (hS : Closed world S) {name : String} {args : List (SourceValue F)}
    {before after : Heap F} {result : SourceValue F} {calls : List (Call F)} {log : List α}
    (observed : ObsFnG world isOracle O name args before result after calls log)
    (hn : ∀ types locals expr, world.prepare name args = .ok (types, locals, expr) →
      AllIn S (sourceCalls types expr)) :
    ∀ c ∈ calls, S c.name := by
  revert hn
  induction observed using ObsFnG.rec
    (motive_1 := fun types _ e _ _ _ cs _ _ =>
      AllIn S (sourceCalls types e) → ∀ c ∈ cs, S c.name)
    (motive_2 := fun types _ es _ _ _ cs _ _ =>
      AllIn S (es.flatMap (sourceCalls types)) → ∀ c ∈ cs, S c.name)
    (motive_4 := fun types _ e _ _ _ _ cs _ _ =>
      AllIn S (sourceCalls types e) → ∀ c ∈ cs, S c.name)
    (motive_5 := fun types _ es _ _ _ _ cs _ _ =>
      AllIn S (es.flatMap (sourceCalls types)) → ∀ c ∈ cs, S c.name) with
  | literal _ c hc | var _ _ c hc | nil _ c hc => cases hc
  | oracle _ _ => intro _ c hc; cases hc
  | block _ ih h c hc | blockExit _ ih h c hc | «repeat» _ ih h c hc | index _ _ ih h c hc
  | slice _ _ ih h c hc | member _ _ ih h c hc
  | project _ _ ih h c hc | load _ _ ih h c hc | hint _ _ ih h c hc | neg _ _ ih h c hc
  | store _ ih h c hc
  | exit _ ih h c hc | exitPayload _ ih h c hc | fromBlock _ _ ih h c hc | fromRepeat _ ih h c hc
  | fromIndex _ ih h c hc
  | fromSlice _ ih h c hc | fromMember _ ih h c hc | fromProject _ ih h c hc
  | fromStore _ ih h c hc | fromLoad _ ih h c hc
  | fromHint _ ih h c hc | fromNeg _ ih h c hc =>
    simp only [sourceCalls] at h; exact ih h c hc
  | tuple _ ih h c hc | array _ ih h c hc | builtin _ _ ih h c hc | update _ _ ih h c hc
  | record _ ih h c hc | construct _ ih h c hc
  | constructAs _ ih h c hc | fromTuple _ ih h c hc | fromArray _ ih h c hc
  | fromBuiltin _ ih h c hc | fromUpdate _ ih h c hc
  | fromRecord _ ih h c hc | fromConstruct _ ih h c hc | fromConstructAs _ ih h c hc =>
    simp only [sourceCalls] at h; exact ih h c hc
  | global _ interpreted _ ih _ c hc | fromGlobal _ interpreted _ ih _ c hc =>
    exact ih (by rw [sourceCalls_toExpr [] _ _ le_rfl _ interpreted]; exact AllIn.nil S) c hc
  | letValue _ _ _ ih₁ ih₂ h c hc | binary _ _ _ ih₁ ih₂ h c hc | letBody _ _ _ ih₁ ih₂ h c hc
  | binaryRight _ _ ih₁ ih₂ h c hc =>
    simp only [sourceCalls] at h
    rcases List.mem_append.1 hc with hc | hc
    · exact ih₁ h.left c hc
    · exact ih₂ h.right c hc
  | fromLetValue _ ih h c hc | binaryLeft _ ih h c hc | fromMatchValue _ ih h c hc =>
    simp only [sourceCalls] at h; exact ih h.left c hc
  | matchValue _ selected _ ih₁ ih₂ h c hc | matchBody _ selected _ ih₁ ih₂ h c hc =>
    simp only [sourceCalls] at h
    obtain ⟨_, hmem, -⟩ := selectArm_mem selected
    rcases List.mem_append.1 hc with hc | hc
    · exact ih₁ h.left c hc
    · exact ih₂ (h.right.flatMap_mem (f := fun a => sourceCalls _ a.2) hmem) c hc
  | cons _ _ ih₁ ih₂ h c hc | tail _ _ ih₁ ih₂ h c hc =>
    rw [List.flatMap_cons] at h
    rcases List.mem_append.1 hc with hc | hc
    · exact ih₁ h.left c hc
    · exact ih₂ h.right c hc
  | head _ ih h c hc =>
    rw [List.flatMap_cons] at h
    exact ih h.left c hc
  | fromCall _ ih h c hc =>
    simp only [sourceCalls] at h; exact ih h.tail c hc
  | call _ _ ih₁ ih₂ h c hc =>
    simp only [sourceCalls] at h
    rcases List.mem_append.1 hc with hc | hc
    · exact ih₁ h.tail c hc
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact h _ (List.mem_cons_self ..)
      · exact ih₂ (fun _ _ _ hp => hS _ _ _ _ _ (h _ (List.mem_cons_self ..)) hp) c hc
  | intro _ prepared _ ih | returned _ prepared _ ih =>
    intro hn c hc
    exact ih (hn _ _ _ prepared) c hc

/-- Every call recorded by an `ObsFnG` derivation of a function in a closed set `S` stays in `S`. -/
theorem obsG_calls_mem_of_closed {α : Type} {world : World F} {S : String → Prop}
    {isOracle : String → Bool} {O : OracleSpec F α}
    (hS : Closed world S) {name : String} {args : List (SourceValue F)}
    {before after : Heap F} {result : SourceValue F} {calls : List (Call F)} {log : List α}
    (observed : ObsFnG world isOracle O name args before result after calls log)
    (hn : S name) : ∀ c ∈ calls, S c.name :=
  obsG_calls_mem_of_body hS observed fun _ _ _ hp => hS _ _ _ _ _ hn hp

/-- The non-controller entry calls, including both halves of each key read,
neither query the instrumented oracle nor load a child system. -/
def headerNames := "Aggregation::aggr_read_address" :: "Aggregation::aggr_read_32" ::
  "Aggregation::aggr_read_byte" :: leafNames

private theorem headerClosed : Closed W (· ∈ headerNames) :=
  Refine.Aggr.closed_of_check (s := MultiStarkSource.Aggregate.source) (by decide +kernel)

private theorem headerFree : headerNames.all (fun n => !v6IsOracle n) = true := by
  decide +kernel

theorem keys_header {v a : SourceValue F} {vm aggr : Addr64}
    {G : ByteOracleFn} {name : String} {args : List (SourceValue F)} {h t : Heap F}
    {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G name args h r t cs log) (mem : name ∈ headerNames) :
    KeysAt v a vm aggr cs := by
  intro c hc he
  have ne : loadSysName ∉ headerNames := by decide +kernel
  exact (ne (he ▸ obsG_calls_mem_of_closed headerClosed ob mem c hc)).elim

private theorem drop_header {G : ByteOracleFn} {name : String}
    {args : List (SourceValue F)} {h t : Heap F}
    {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G name args h r t cs log) (mem : name ∈ headerNames) :
    ObsFn W name args h r t cs := by
  have free : ∀ n ∈ headerNames, v6IsOracle n = false := fun n hn => by
    simpa using List.all_eq_true.mp headerFree n hn
  exact (obsFnG_v6_toObsFn_of_no_oracle ob (free name mem) fun c hc =>
    free _ (obsG_calls_mem_of_closed headerClosed ob mem c hc)).1

/-- Drop the instrumentation only after checking the complete loader's call graph. -/
theorem load_observed {G : ByteOracleFn} {args : List (SourceValue F)} {h t : Heap F}
    {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (ob : ObsFnV6 W G "Aggregation::aggr_load_sys" args h r t cs log) :
    ObsFn W "Aggregation::aggr_load_sys" args h r t cs := by
  have hall : ∀ c ∈ cs, c.name ∈ leafNames ∨ c.name = readSystemName :=
    obsG_calls_mem_of_body Refine.Aggr.closed_leaf_readSystem ob fun _ _ _ hp =>
      (body_of_check (L := readSystemName :: leafNames)
        MultiStarkSource.Aggregate.Aggregation.aggr_load_sys.lookup (by decide +kernel) _ _ _ _
        hp).mono fun _ h => (List.mem_cons.1 h).elim Or.inr Or.inl
  refine (obsFnG_v6_toObsFn_of_no_oracle ob rfl ?_).1
  intro c mem
  rcases hall c mem with leaf | sys
  · have ok := List.all_eq_true.mp headerFree c.name (by simp [headerNames, leaf])
    simpa using ok
  · rw [sys]; rfl

theorem entry_blobG {G : ByteOracleFn}
    {vi ai aidx vb dh vpd addr1 as1 w1 as2 addr2 as3 w2 astop : SourceValue F}
    {mV mA h m1 mh mpd m2 m3 m4 m5 : Heap F}
    {cV cA cs1 csh cspd c2 c3 c4 c5 : List (Call F)}
    {lg1 lgh lgp lg2 lg3 lg4 lg5 lgV lgA : List V6Entry}
    (ev1 : ObsFnV6 W G "StarkIO::read_byte_stream" [.field 3, aidx, .field 144] h vb m1 cs1 lg1)
    (evh : ObsFnV6 W G "B2M16::hash" [vb] m1 dh mh csh lgh)
    (evp : ObsFnV6 W G "B2M16::pack_digest" [dh] mh vpd mpd cspd lgp)
    (era1 : ObsFnV6 W G "Aggregation::aggr_read_address" [vb] mpd (.tuple [addr1, as1]) m2 c2 lg2)
    (eu1 : ObsFnV6 W G "ProofDeserialize::read_u64" [as1] m2 (.tuple [w1, as2]) m3 c3 lg3)
    (era2 : ObsFnV6 W G "Aggregation::aggr_read_address" [as2] m3 (.tuple [addr2, as3]) m4 c4 lg4)
    (eu2 : ObsFnV6 W G "ProofDeserialize::read_u64" [as3] m4 (.tuple [w2, astop]) m5 c5 lg5)
    (evi : ObsFnV6 W G "UInt64::to_field" [w1] m5 vi mV cV lgV)
    (eai : ObsFnV6 W G "UInt64::to_field" [w2] mV ai mA cA lgA) :
    ∃ blob : List UInt8, blob.length = 144 ∧ vpd = wordsV (b2m16KeyDigest blob) ∧
      RepAddr64 mA (allowedV64 blob) addr1 ∧ RepAddr64 mA (allowedA64 blob) addr2 ∧
      vi = natV (Refine.Aggr.FixedAllowed.indexAt blob 64) ∧ ai = natV (Refine.Aggr.FixedAllowed.indexAt blob 136) ∧
      Canon (Refine.Aggr.FixedAllowed.indexAt blob 64) ∧ Canon (Refine.Aggr.FixedAllowed.indexAt blob 136) :=
  Refine.Aggr.FixedAllowed.entry_blob
    (drop_header ev1 (by decide +kernel)) (drop_header evh (by decide +kernel))
    (drop_header evp (by decide +kernel)) (drop_header era1 (by decide +kernel))
    (drop_header eu1 (by decide +kernel)) (drop_header era2 (by decide +kernel))
    (drop_header eu2 (by decide +kernel)) (drop_header evi (by decide +kernel))
    (drop_header eai (by decide +kernel))

end RefineG.AggrSlice
