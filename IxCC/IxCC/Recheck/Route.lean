import IxCC.Recheck.RouteCore
import IxCC.Lir.Opt.TraceCodecRoundTrip

/-!
# Route-tagged replay certificates — Round-Trip Proofs (`IxCC.Recheck.Route`)

Re-exports `IxCC.Recheck.RouteCore` (`RouteCert`, `toBytes`, `ofBytesAt`, `ofBytes`,
`ofBytes_eq`) and proves round-trip (`RouteCert.ofBytesAt_toBytes`,
`RouteCert.ofBytes_toBytes`) for every certificate whose parts the part decoders read back
(`RouteCert.Fits`). Soundness never depends on this codec: what is read is what is replayed.
-/

set_option autoImplicit false

namespace IxCC.Recheck

open X86.Exe.Cert (Route)
open Codec

namespace RouteCert

/-! ## Round trip -/

/-- The trace's symbolic expressions nest within the trace decoder's depth bound
(`Trace.fits`, under which `TraceCodec.decode_encode` reads the trace back) and its encoding
takes fewer than `natBound` bytes. -/
def TraceFits (t : Lir.Opt.Trace) : Prop :=
  t.fits = true ∧ (Lir.Opt.TraceCodec.encode t).size < natBound

/-- The parts of a certificate the part decoders read back: the base certificate (`Cert.fits`),
the ownership proposal (`Proposal.fits`) and the trace (`TraceFits`). -/
def Fits : RouteCert → Prop
  | .plain c => c.fits = true
  | .opt c => c.base.fits = true ∧ TraceFits c.trace
  | .rc c => c.base.fits = true ∧ c.own.fits = true
  | .rcOpt c => c.rc.base.fits = true ∧ c.rc.own.fits = true ∧ TraceFits c.trace

theorem getTrace_putTrace {t : Lir.Opt.Trace} (h : TraceFits t) (r : List UInt8) :
    OptReplay.getTrace (OptReplay.putTrace t ++ r) = some (t, r) := by
  simp [OptReplay.getTrace, OptReplay.putTrace, getBytes_putBytes _ h.2 r,
    Lir.Opt.TraceCodec.decode_encode t h.1, bind,
    Option.bind, pure]

/-- **Round trip**: a certificate whose parts the part decoders read back is read from its file
along its route. -/
theorem ofBytesAt_toBytes {rc : RouteCert} (h : rc.Fits) : ofBytesAt rc.route rc.toBytes = .ok rc := by
  cases rc with
  | plain c =>
    show RouteCert.plain <$> Cert.ofBytes c.toBytes = _
    rw [Cert.ofBytes_toBytes (show c.fits = true from h)]
    rfl
  | opt c =>
    obtain ⟨hb, ht⟩ := h
    have ht' := getTrace_putTrace ht []
    rw [List.append_nil] at ht'
    have hc : OptReplay.getOptCert (OptReplay.putOptCert c) = some (c, []) := by
      simp [OptReplay.getOptCert, OptReplay.putOptCert, getCert_fits hb, ht', bind, Option.bind,
        pure]
    show RouteCert.opt <$> OptReplay.OptReplayCert.ofBytes (frame .opt (OptReplay.putOptCert c)) = _
    rw [show OptReplay.OptReplayCert.ofBytes (frame .opt (OptReplay.putOptCert c)) = .ok c from
      ofFrame_frame hc]
    rfl
  | rc c =>
    obtain ⟨hb, ho⟩ := h
    show RouteCert.rc <$> RcReplay.Cert.ofBytes c.toBytes = _
    rw [RcReplay.Cert.ofBytes_toBytes hb ho]
    rfl
  | rcOpt c =>
    obtain ⟨hb, ho, ht⟩ := h
    have ht' := getTrace_putTrace ht []
    rw [List.append_nil] at ht'
    have hc : OptReplay.getRcOptCert (OptReplay.putRcOptCert c) = some (c, []) := by
      simp [OptReplay.getRcOptCert, OptReplay.putRcOptCert, getRcCert_putRcCert hb ho, ht', bind,
        Option.bind, pure]
    show RouteCert.rcOpt <$>
      OptReplay.RcOptReplayCert.ofBytes (frame .rcOpt (OptReplay.putRcOptCert c)) = _
    rw [show OptReplay.RcOptReplayCert.ofBytes (frame .rcOpt (OptReplay.putRcOptCert c)) = .ok c
      from ofFrame_frame hc]
    rfl

/-- **Round trip** through the header: `ofBytes` reads a fitting certificate from its file. -/
theorem ofBytes_toBytes {rc : RouteCert} (h : rc.Fits) : ofBytes rc.toBytes = .ok rc := by
  simp only [ofBytes, route_toBytes, ofBytesAt_toBytes h]

end RouteCert

/-! Hostile-input route codec guards live in `IxCCTests.ProdGuards` (`tests-guards`). -/

end IxCC.Recheck
