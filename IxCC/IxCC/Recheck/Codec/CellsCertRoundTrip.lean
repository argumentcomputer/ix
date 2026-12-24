import IxCC.Recheck.Codec.CellsCertFile
import IxCC.Recheck.Route

/-! # Round-trip proofs for counted-cells binary certificate codecs (`CellsCertRoundTrip`)

Proves exact binary round-trip decoding for `CellsCert` (`decodeCells_encodeCells`) and
`CellsOptCert` (`decodeCellsOpt_encodeCellsOpt`), separated from `CellsCertFile.lean` so
production code importing the binary codec does not pull in `Lir.Opt.TraceCodecRoundTrip`. -/

set_option autoImplicit false

namespace IxCC.Recheck.RcReplay

open IxCC.Recheck.Codec

/-- Decoder-bound predicate for an unoptimized counted-cells certificate. -/
def CellsCert.Fits (c : CellsCert) : Prop :=
  c.base.fits = true ∧ c.own.fits = true

/-- Decoder-bound predicate for an optimized counted-cells certificate. -/
def CellsOptCert.Fits (c : CellsOptCert) : Prop :=
  c.cells.Fits ∧ RouteCert.TraceFits c.trace

/-- **Round trip** for `encodeCells` / `decodeCells`. -/
theorem decodeCells_encodeCells {c : CellsCert} (h : c.Fits) :
    decodeCells (encodeCells c) = .ok c :=
  CellsCert.ofBytes_toBytes h.1 h.2

/-- **Round trip** for `CellsOptCert` body encoding and decoding. -/
theorem getCellsOptCert_putCellsOptCert {c : CellsOptCert} (h : c.Fits) (r : List UInt8) :
    getCellsOptCert (putCellsOptCert c ++ r) = some (c, r) := by
  obtain ⟨⟨hb, ho⟩, ht⟩ := h
  simp [getCellsOptCert, putCellsOptCert, List.append_assoc,
    getCellsCert_putCellsCert hb ho, RouteCert.getTrace_putTrace ht r, bind, Option.bind, pure]

/-- **Round trip** for `CellsOptCert.toBytes` / `CellsOptCert.ofBytes`. -/
theorem CellsOptCert.ofBytes_toBytes {c : CellsOptCert} (h : c.Fits) :
    CellsOptCert.ofBytes c.toBytes = .ok c := by
  have hc := getCellsOptCert_putCellsOptCert h []
  rw [List.append_nil] at hc
  exact ofCellsFrame_frameCells hc

/-- **Round trip** for `encodeCellsOpt` / `decodeCellsOpt`. -/
theorem decodeCellsOpt_encodeCellsOpt {c : CellsOptCert} (h : c.Fits) :
    decodeCellsOpt (encodeCellsOpt c) = .ok c :=
  CellsOptCert.ofBytes_toBytes h

end IxCC.Recheck.RcReplay
