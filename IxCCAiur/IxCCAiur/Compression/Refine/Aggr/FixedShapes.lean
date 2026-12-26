import IxCCAiur.Compression.Refine.Aggr.FixedRangeEntry
import IxCCAiur.Compression.Refine.Aggr.FixedBinding
import IxCCAiur.Compression.Refine.Aggr.FixedParent
import IxCCAiur.Compression.Refine.Aggr.FixedEntry
import IxCCAiur.Compression.Refine.Aggr.FixedPair

/-! # Child extraction from the fixed 64-byte `B2M16` entry

The first ten shapes execute one or two whole-batch children. The
binding controllers also expose their child preimages. Dynamic links
use a separate external verifier. Range controllers retain their own
observations. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Refine.Aggr.FixedParent

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure AggregatePure WireBridge Refine.Lenient
open Refine.Aggr.B2M16 (RepAddr64 AllowedParams64 allowedV64 allowedA64
  b2m16Addr b2m16KeyDigest b2m16KeyDigest_canon assertSameContextBase64)
open FixedAllowed (params indexAt)
open FixedPair (context)

def check (s : Source F) : Bool :=
  FixedEntry.check s && FixedPair.check s &&
  FixedBinding.check s && FixedRangeEntry.check s

def PairResult (kb : ByteArray) (ap : AllowedParams64) (ad od : Digest32Words)
    (left right : Bool) : Prop :=
  ∃ l r o : List UInt8, od = b2m16KeyDigest o ∧
    Child kb ap ad left (b2m16KeyDigest l) ∧ Child kb ap ad right (b2m16KeyDigest r) ∧
    (context l).ok = 1 ∧ (context r).ok = 1 ∧ (context o).ok = 1 ∧
    assertSameContextBase64 (context l).ctx (context r).ctx = 1 ∧
    assertSameContextBase64 (context l).ctx (context o).ctx = 1

/-- The shape index determines the kind of each child slot. -/
def Whole (kb : ByteArray) (ap : AllowedParams64) (ad od : Digest32Words) : Nat → Prop
  | 0 => Child kb ap ad false od
  | 1 => Child kb ap ad true od
  | 2 | 6 => PairResult kb ap ad od false false
  | 3 | 7 => PairResult kb ap ad od false true
  | 4 | 8 => PairResult kb ap ad od true false
  | 5 | 9 => PairResult kb ap ad od true true
  | _ => False

def TwoChildren (kb : ByteArray) (ap : AllowedParams64) (ad od : Digest32Words)
    (left right : Bool) : Prop :=
  ∃ l r o : List UInt8, od = b2m16KeyDigest o ∧
    Child kb ap ad left (b2m16KeyDigest l) ∧ Child kb ap ad right (b2m16KeyDigest r)

/-- The external verifier runs in slot zero. Only a parsed bridge
request triggers the ordinary child verifier in slot one. -/
def Linked (s : Source F) (kb : ByteArray) (ap : AllowedParams64)
    (ad od : Digest32Words) (cs : List (Call F)) : Prop :=
  ∃ (o : List UInt8) (sys claim : SourceValue F) (m n : Heap F) (external : List (Call F)),
    od = b2m16KeyDigest o ∧ ObsFn s.world "Aggregation::aggr_verify_child"
      [sys, .field 0] m claim n external ∧ external ⊆ cs ∧
    ∃ u v b vk entry ins outs opt calls, MultiStarkSource.Aggregate.Leaf.Stream u o b ∧
      ObsFn s.world "Aggregation::aggr_parse_dynamic_link" [b] u
        (.tuple [vk, entry, ins, outs, opt]) v calls ∧ calls ⊆ cs ∧
      (opt = .construct "Aggregation::AggrOptBridge" "NoBridge" [] ∨
        ((∃ spec binding target codec cert,
          opt = .construct "Aggregation::AggrOptBridge" "SomeBridge"
            [spec, binding, target, codec, cert]) ∧
          ∃ kind bytes, Child kb ap ad kind (b2m16KeyDigest bytes)))

def BindingResult (s : Source F) (kb : ByteArray) (ap : AllowedParams64)
    (ad od : Digest32Words) (cs : List (Call F)) : Nat → Prop
  | 13 => TwoChildren kb ap ad od false false
  | 14 => TwoChildren kb ap ad od true false
  | 15 | 16 => TwoChildren kb ap ad od true true
  | 17 => Linked s kb ap ad od cs
  | 18 => ∃ l r, TwoChildren kb ap ad od l r
  | _ => False

variable {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
  {ad od : Digest32Words} {h t : Heap F} {cs : List (Call F)} {r : SourceValue F}

def Ranges (s : Source F) (kb : ByteArray) (ap : AllowedParams64) (ad od : Digest32Words)
    (h : Heap F) (r : SourceValue F) (t : Heap F) (cs : List (Call F)) : Nat → Prop
  | 10 => FixedRangeEntry.Leaf s ap.ixvmVkAddr (b2m16Addr kb.data.toList) (wordsV od) r t cs
  | 11 => FixedRangeEntry.Join s ap ad (wordsV od) h r t cs
  | 12 => FixedRangeEntry.Root s ap ad (b2m16Addr kb.data.toList) (wordsV od) h r t cs
  | _ => False

/-- Each branch records checks made by the selected controller. A
recursive child's own execution is a separate extraction obligation. -/
def Observed (s : Source F) (kb : ByteArray) (ad od : Digest32Words)
    (r : SourceValue F) (t : Heap F) (cs : List (Call F)) : Prop :=
    ∃ blob : List UInt8, blob.length = 144 ∧ ad = b2m16KeyDigest blob ∧
      Canon (indexAt blob 64) ∧ Canon (indexAt blob 136) ∧
      ∃ (shape : Nat) (vAddr aAddr : SourceValue F) (m : Heap F) (calls : List (Call F)),
        shape < 19 ∧ calls ⊆ cs ∧
        RepAddr64 m (allowedV64 blob) vAddr ∧ RepAddr64 m (allowedA64 blob) aAddr ∧
        (⟨FixedEntry.name shape, FixedEntry.args shape vAddr aAddr blob (wordsV od), m⟩ : Call F) ∈ cs ∧
        ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape vAddr aAddr blob (wordsV od)) m r t calls ∧
        (shape < 10 → Whole kb (params blob) ad od shape) ∧
        (10 ≤ shape → shape ≤ 12 → Ranges s kb (params blob) ad od m r t calls shape) ∧
        (13 ≤ shape → BindingResult s kb (params blob) ad od calls shape)

theorem extract
    (code : check s = true)
    (checks : FixedVerifier.programChecks s kb tbl = true)
    (valid : FixedChild.checkKey kb = true)
    (table : FixedChild.tableFor kb = some tbl) (klen : kb.size < 2 ^ 40)
    (auth : WordsCanon ad) (output : WordsCanon od)
    (ob : ObsFn s.world "MultiStark::ix_aggr" [wordsV ad, wordsV od] h r t cs)
    (bound : FieldArgsBounded cs callBound) (samples : SampleBound 64 cs) :
    Observed s kb ad od r t cs := by
  obtain ⟨combined, ranges⟩ := Bool.and_eq_true_iff.mp code
  obtain ⟨basic, bindings⟩ := Bool.and_eq_true_iff.mp combined
  obtain ⟨entry, pairs⟩ := Bool.and_eq_true_iff.mp basic
  obtain ⟨b, len, eq, vi, ai, n, vAddr, aAddr, m, trace, range, sub, vRep, aRep, member, obs⟩ :=
    FixedEntry.result entry ob
  have ha := wordsV_inj auth (b2m16KeyDigest_canon b) eq
  subst ad
  refine ⟨b, len, rfl, vi, ai, n, vAddr, aAddr, m, trace, range, sub, vRep, aRep, member, obs, ?_⟩
  let a := params b
  have step : ∀ (k : Bool) {key out : SourceValue F} {u v : Heap F} {ds : List (Call F)},
      Heap.Extends m u →
      ObsFn s.world "Aggregation::aggr_child_check_env_digest"
        [tag k, key, vAddr, aAddr, natV a.verifyIdx,
         natV a.aggrIdx, wordsV (b2m16KeyDigest b)] u out v ds → ds ⊆ trace →
      ∃ d, out = wordsV d ∧ WordsCanon d ∧ Child kb a (b2m16KeyDigest b) k d := by
    intro k key out u v ds ext call inc
    have part := List.Subset.trans inc sub
    exact child (ap := a) checks valid table klen (vRep.mono ext) (aRep.mono ext)
      vi ai auth k call (bound.mono part) (samples.mono fun _ hx => part hx)
  have wrap (k : Bool)
      (run : ObsFn s.world "Aggregation::aggr_wrap"
        [tag k, vAddr, aAddr, natV a.verifyIdx,
         natV a.aggrIdx, wordsV (b2m16KeyDigest b), wordsV od] m r t trace) :
      Child kb a (b2m16KeyDigest b) k od := by
    obtain ⟨_, _, _, call, inc, same⟩ := FixedPair.wrap pairs run
    obtain ⟨d, e, dc, result⟩ := step k (Heap.Extends.refl _) call inc
    exact same d e dc output ▸ result
  have join (l r' : Bool)
      (run : FixedPair.Pair s (tag l) (tag r') vAddr aAddr
        (natV a.verifyIdx) (natV a.aggrIdx) (wordsV (b2m16KeyDigest b)) (wordsV od) m trace) :
      PairResult kb a (b2m16KeyDigest b) od l r' := by
    obtain ⟨x, y, z, _, _, _, _, left, right, il, ir, eo, ctx⟩ := run
    obtain ⟨_, el, cl, hl⟩ := step l (Heap.Extends.refl _) left il
    obtain ⟨_, er, cr, hr⟩ := step r' left.heap_extends right ir
    rw [← wordsV_inj (b2m16KeyDigest_canon x) cl el] at hl
    rw [← wordsV_inj (b2m16KeyDigest_canon y) cr er] at hr
    exact ⟨x, y, z, wordsV_inj output (b2m16KeyDigest_canon z) eo, hl, hr, ctx⟩
  have args := bound.mono sub
  constructor
  · intro lt
    interval_cases n
    · exact wrap false obs
    · exact wrap true obs
    · exact join false false (FixedPair.pair pairs obs args)
    · exact join false true (FixedPair.pair pairs obs args)
    · exact join true false (FixedPair.pair pairs obs args)
    · exact join true true (FixedPair.pair pairs obs args)
    · exact join false false (FixedPair.structural pairs obs args)
    · exact join false true (FixedPair.structural pairs obs args)
    · exact join true false (FixedPair.structural pairs obs args)
    · exact join true true (FixedPair.structural pairs obs args)
  constructor
  · intro lower upper
    have digest : FixedKeyDigest.check s (b2m16Addr kb.data.toList) = true := by
      rw [← FixedBatch.tableDigest_eq table]
      simp only [FixedVerifier.programChecks, FixedExecution.programChecks,
        FixedPolicy.programChecks, FixedBatch.sourceChecks, Bool.and_eq_true] at checks
      exact checks.1.1.1.2.1.2
    have samples' : SampleBound 64 trace := samples.mono fun _ hx => sub hx
    interval_cases n
    · exact FixedRangeEntry.leaf (vk := a.ixvmVkAddr) ranges digest vRep obs args
    · exact FixedRangeEntry.join (ap := a) ranges aRep ai auth obs args samples'
    · exact FixedRangeEntry.root (ap := a) ranges digest vRep aRep ai auth obs args samples'
  intro lower
  have two (l r' : Bool) {u : Heap F} (extU : Heap.Extends m u)
      (run : FixedBinding.Two s (tag l) (tag r') vAddr aAddr
        (natV a.verifyIdx) (natV a.aggrIdx) (wordsV (b2m16KeyDigest b)) (wordsV od) u trace) :
      TwoChildren kb a (b2m16KeyDigest b) od l r' := by
    obtain ⟨x, y, z, _, _, _, _, left, right, il, ir, eo⟩ := run
    obtain ⟨_, el, cl, hl⟩ := step l extU left il
    obtain ⟨_, er, cr, hr⟩ := step r' (extU.trans left.heap_extends) right ir
    rw [← wordsV_inj (b2m16KeyDigest_canon x) cl el] at hl
    rw [← wordsV_inj (b2m16KeyDigest_canon y) cr er] at hr
    exact ⟨x, y, z, wordsV_inj output (b2m16KeyDigest_canon z) eo, hl, hr⟩
  interval_cases n
  · exact two false false (Heap.Extends.refl _) (FixedBinding.discharge bindings obs args)
  · exact two true false (Heap.Extends.refl _) (FixedBinding.discharge bindings obs args)
  · exact two true true (Heap.Extends.refl _) (FixedBinding.cross bindings obs args)
  · exact two true true (Heap.Extends.refl _) (FixedBinding.catalog bindings obs args)
  · obtain ⟨o, sys, claim, start, stop, ext, eo, verify, inside,
        u, v, data, vk, idx, ins, outs, opt, ds, stream, parse, contained, bridge⟩ :=
      FixedBinding.dynamic bindings obs args
    refine ⟨o, sys, claim, start, stop, ext, wordsV_inj output (b2m16KeyDigest_canon o) eo,
      verify, inside, u, v, data, vk, idx, ins, outs, opt, ds, stream, parse, contained, ?_⟩
    rcases bridge with no | ⟨someBridge, k, x, _, _, _, extC, call, inc⟩
    · exact .inl no
    obtain ⟨_, e, c, result⟩ := step k extC call inc
    rw [← wordsV_inj (b2m16KeyDigest_canon x) c e] at result
    exact .inr ⟨someBridge, k, x, result⟩
  · obtain ⟨l, r', _, extU, run⟩ := FixedBinding.eval bindings obs args
    exact ⟨l, r', two l r' extU run⟩

/-- info: 'Refine.Aggr.FixedParent.extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extract

end Refine.Aggr.FixedParent
