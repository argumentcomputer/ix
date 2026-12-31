import IxCCAiur.Compression.Oracle.RefG.TranscriptG
import IxCCAiur.Compression.Oracle.RefG.MmcsG
import IxCCAiur.Compression.Oracle.RefG.PcsSmallG

/-! Shared sampler and PCS callees for narrow recursion and aggregation. -/

set_option autoImplicit false

namespace RefineG.Combine
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open CompressWrapPureG

/-- Upgrade `RefineG.Transcript.SampleBoundG` to `RefineG.PcsSmall.SampleBoundG` using the
unconditional query-log inclusion of `RefineG.Transcript.ch_sample_ext_refinesGF`. -/
theorem pcsSmallSampleBoundG_of_transcript {G : ByteOracleFn} {fuel : Nat} {cs : List (Call F)}
    (hs : RefineG.Transcript.SampleBoundG G fuel cs) :
    RefineG.PcsSmall.SampleBoundG G fuel cs := by
  intro st ip op r h h' cs' log' hsub hrep ob
  obtain ⟨ext, hok, hr, hlog⟩ := RefineG.Transcript.ch_sample_ext_refinesGF hrep (hs.mono hsub) ob
  exact ⟨hok, ext, hr, fun _ => hlog⟩

/-- Closed instantiation of `RefineG.PcsSmall.SmallCalleesG G fuel`. -/
theorem smallCalleesG (G : ByteOracleFn) (fuel : Nat) :
    RefineG.PcsSmall.SmallCalleesG G fuel where
  ch_sample_ext hrep hok ob := by
    obtain ⟨ext, hr, hlog⟩ := RefineG.Transcript.ch_sample_ext_fuel_refinesG fuel hrep hok ob
    exact ⟨ext, hr, fun _ => hlog⟩
  ch_sample_bits hrep hn ob :=
    RefineG.Transcript.ch_sample_bits_refinesG hrep hn ob
  mmcs_verify_multi hcap hrows hl hi hp hlm hok hlens ob :=
    RefineG.Mmcs.mmcs_verify_multi_refinesG hcap hrows hl hi hp hlm hok hlens ob

end RefineG.Combine
