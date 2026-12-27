import IxCC.Recheck.OptReplayCore
import IxCC.X86.Exe.Cert

/-!
# Route-tagged replay certificates — Executable Core (`IxCC.Recheck.RouteCore`)

Executable `RouteCert` type, encoders/decoders (`toBytes`, `ofBytesAt`, `ofBytes`),
and canonicality proofs (`ofBytesAt_ok`, `ofBytes_eq`, `route_toBytes`), separated
from `IxCC.Recheck.Route` so production binaries (`CompileClaim`, `ixcc`) do not
pull in `IxCC.Lir.Opt.TraceCodecRoundTrip`.
-/

set_option autoImplicit false

namespace IxCC.Recheck

open X86.Exe.Cert (Route)
open Codec

/-- A replay certificate, tagged by its route: `plain` (immortal or zero-RC), `opt` (its
LIR-optimised form), `rc` (plain reference counting) and `rcOpt` (its LIR-optimised form). -/
inductive RouteCert where
  | plain (cert : Cert)
  | opt (cert : OptReplay.OptReplayCert)
  | rc (cert : RcReplay.Cert)
  | rcOpt (cert : OptReplay.RcOptReplayCert)
  deriving Inhabited

namespace RouteCert

/-- The route a certificate replays along. -/
def route : RouteCert → Route
  | .plain _ => .plain
  | .opt _ => .opt
  | .rc _ => .rc
  | .rcOpt _ => .rcOpt

/-- The base replay certificate every route carries. -/
def base : RouteCert → Cert
  | .plain c => c
  | .opt c => c.base
  | .rc c => c.base
  | .rcOpt c => c.rc.base

/-- The certificate's `TableCert`. -/
def table (rc : RouteCert) : Src.Table.TableCert := rc.base.table

/-- The certificate's relevance annotation. -/
def relevance (rc : RouteCert) : Src.Relevance.Ann := rc.base.relevance

/-- The certificate's file. -/
def toBytes : RouteCert → ByteArray
  | .plain c => c.toBytes
  | .opt c => c.toBytes
  | .rc c => c.toBytes
  | .rcOpt c => c.toBytes

/-- Read a certificate file with `route`'s reader: a file for another route is refused. -/
def ofBytesAt (route : Route) (bs : ByteArray) : Except Err RouteCert :=
  match route with
  | .plain => .plain <$> Cert.ofBytes bs
  | .opt => .opt <$> OptReplay.OptReplayCert.ofBytes bs
  | .rc => .rc <$> RcReplay.Cert.ofBytes bs
  | .rcOpt => .rcOpt <$> OptReplay.RcOptReplayCert.ofBytes bs

/-- Read a certificate file along the route its header names. -/
def ofBytes (bs : ByteArray) : Except Err RouteCert :=
  match routeOf? bs with
  | some route => ofBytesAt route bs
  | none => .error { stage := .cert, code := "cert.parse", message := "not a certificate file" }

private theorem map_ok {ε α β : Type} {f : α → β} {x : Except ε α} {b : β}
    (h : f <$> x = .ok b) : ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, by cases h; rfl⟩

/-- A successful `ofBytesAt route` is a certificate for `route` whose file is the bytes read. -/
theorem ofBytesAt_ok {route : Route} {bs : ByteArray} {rc : RouteCert}
    (h : ofBytesAt route bs = .ok rc) : rc.route = route ∧ rc.toBytes = bs := by
  cases route with
  | plain =>
    obtain ⟨c, hc, rfl⟩ := map_ok h
    exact ⟨rfl, Cert.ofBytes_eq hc⟩
  | opt =>
    obtain ⟨c, hc, rfl⟩ := map_ok h
    exact ⟨rfl, OptReplay.OptReplayCert.ofBytes_eq hc⟩
  | rc =>
    obtain ⟨c, hc, rfl⟩ := map_ok h
    exact ⟨rfl, RcReplay.Cert.ofBytes_eq hc⟩
  | rcOpt =>
    obtain ⟨c, hc, rfl⟩ := map_ok h
    exact ⟨rfl, OptReplay.RcOptReplayCert.ofBytes_eq hc⟩

theorem ofBytes_ofBytesAt {bs : ByteArray} {rc : RouteCert} (h : ofBytes bs = .ok rc) :
    ofBytesAt rc.route bs = .ok rc := by
  unfold ofBytes at h
  split at h
  · have hr := (ofBytesAt_ok h).1
    subst hr
    exact h
  · cases h

/-- **Canonical**: the file a certificate is read from is its encoding. -/
theorem ofBytes_eq {bs : ByteArray} {rc : RouteCert} (h : ofBytes bs = .ok rc) :
    rc.toBytes = bs :=
  (ofBytesAt_ok (ofBytes_ofBytesAt h)).2

theorem route_toBytes (rc : RouteCert) : routeOf? rc.toBytes = some rc.route := by
  cases rc <;> exact routeOf?_frame _ _

end RouteCert

end IxCC.Recheck
