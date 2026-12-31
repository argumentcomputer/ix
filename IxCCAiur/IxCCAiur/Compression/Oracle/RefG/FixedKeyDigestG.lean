import IxCCAiur.Compression.Oracle.RefG.KeyHeapsG
import IxCCAiur.Compression.Refine.Aggr.FixedKeyDigest

/-! # The instrumented fixed-key check reads all sixteen words

The source check pins the two fixed functions and the shared byte conversion.
Their bodies only call each other, so a logged execution of the check has
no oracle queries. -/

set_option autoImplicit false

namespace RefineG.FixedDispatch

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Transfer
open CompressWrapPureG Oracle.ObsFnGBridge
open Refine.Aggr
open Refine.Aggr.B2M16 (Addr64 RepAddr64)
open private Refine.Aggr.FixedKeyDigest.code Refine.Aggr.FixedKeyDigest.packLe4Code
  from IxCCAiur.Compression.Refine.Aggr.FixedKeyDigest

private def keyDigestNames : List String :=
  ["FixedIxvmKey::assert_vk_digest", "FixedIxvmKey::pack_le4", "UInt8::to_field"]

private theorem keyDigestClosed {s : Source F} {expected : Addr64}
    (ok : FixedKeyDigest.check s expected = true) :
    Refine.Aggr.Closed s.world (· ∈ keyDigestNames) := by
  simp only [FixedKeyDigest.check, Bool.and_eq_true, and_assoc] at ok
  obtain ⟨chk, pack, byte, -⟩ := ok
  intro name args types locals expr mem prepared
  simp only [keyDigestNames, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact body_of_check (L := keyDigestNames) (FixedDispatch.lookup_of_match chk)
      (by decide +kernel) args types locals expr prepared
  · exact body_of_check (L := keyDigestNames) (FixedDispatch.lookup_of_match pack)
      (by decide +kernel) args types locals expr prepared
  · rw [(sharedCalls_agree byte).1 "UInt8::to_field" (by simp) args] at prepared
    exact body_of_check (L := keyDigestNames) MultiStarkSource.Aggregate.UInt8.to_field.lookup
      (by decide +kernel) args types locals expr prepared

/-- The fixed key is checked against the full address in the input heap.
The check records calls but produces no oracle entries. -/
theorem fixedKeyDigest_eq_of_obsG {s : Source F} {G : ByteOracleFn}
    {d expected : Addr64} {v r : SourceValue F} {h h' : Heap F}
    {calls : List (Call F)} {log : List V6Entry}
    (ok : FixedKeyDigest.check s expected = true) (hd : RepAddr64 h d v)
    (ev : ObsFnV6 s.world G "FixedIxvmKey::assert_vk_digest" [v] h r h' calls log) :
    d = expected ∧ log = [] := by
  have free : keyDigestNames.all (fun n => !v6IsOracle n) = true := by decide +kernel
  have inside := RefineG.AggrSlice.obsG_calls_mem_of_closed
    (keyDigestClosed ok) ev (by decide +kernel)
  obtain ⟨pure, empty⟩ := obsFnG_v6_toObsFn_of_no_oracle ev rfl
    (fun c hc => by simpa using List.all_eq_true.mp free c.name (inside c hc))
  exact ⟨FixedKeyDigest.eq_of_obs ok hd pure, empty⟩

/-- info: 'RefineG.FixedDispatch.fixedKeyDigest_eq_of_obsG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedKeyDigest_eq_of_obsG

end RefineG.FixedDispatch
