import IxCC.Recheck.OptReplayCore
import IxCC.X86.Exe.Cert

/-!
# Route-tagged replay certificates

`RouteCert` is the replay certificate as the checker consumes it: a typed value whose
constructor is the replay route. The checker never reads certificate text; `decodeText` is the
untrusted-facing text reader used by the text entry points, and no theorem depends on what it
does beyond its constructor matching the route it was asked for.
-/

namespace IxCC.Recheck

open X86.Exe.Cert (Route)

/-- A replay certificate, tagged by its route: `plain` (`ixcc/cert/1`, immortal or zero-RC),
`opt` (its LIR-optimised form), `rc` (plain reference counting, `ixcc/rc-cert/2`) and `rcOpt`
(its LIR-optimised form). -/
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

/-- Read certificate text as the format `route` names (one parse, no recognition of the text).
Untrusted-facing: the checker takes a `RouteCert`, never text. -/
def decodeText (route : Route) (text : String) : Except Err RouteCert :=
  match route with
  | .plain => .plain <$> Cert.ofText text
  | .opt => .opt <$> OptReplay.OptReplayCert.parse text
  | .rc => .rc <$> RcReplay.Cert.parse text
  | .rcOpt => .rcOpt <$> OptReplay.RcOptReplayCert.parse text

/-- `text` reads as `rc` under its route's text reader. -/
def ReadsText (text : String) : RouteCert → Prop
  | .plain c => Cert.ofText text = .ok c
  | .opt c => OptReplay.OptReplayCert.ofText text = .ok c
  | .rc c => RcReplay.Cert.ofText text = .ok c
  | .rcOpt c => OptReplay.RcOptReplayCert.ofText text = .ok c

private theorem map_ok {ε α β : Type} {f : α → β} {x : Except ε α} {b : β}
    (h : f <$> x = .ok b) : ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, by cases h; rfl⟩

private theorem mapError_ok {ε₁ ε₂ α : Type} {f : ε₁ → ε₂} {x : Except ε₁ α} {a : α}
    (h : x.mapError f = .ok a) : x = .ok a := by
  cases x with
  | error e => cases h
  | ok b => cases h; rfl

/-- A successful `decodeText route text` has route `route` and is what `text` reads as. -/
theorem decodeText_ok {route : Route} {text : String} {rc : RouteCert}
    (h : decodeText route text = .ok rc) : rc.route = route ∧ rc.ReadsText text := by
  cases route with
  | plain =>
    obtain ⟨c, hc, rfl⟩ := map_ok h
    exact ⟨rfl, hc⟩
  | opt =>
    obtain ⟨c, hc, rfl⟩ := map_ok h
    exact ⟨rfl, mapError_ok hc⟩
  | rc =>
    obtain ⟨c, hc, rfl⟩ := map_ok h
    exact ⟨rfl, mapError_ok hc⟩
  | rcOpt =>
    obtain ⟨c, hc, rfl⟩ := map_ok h
    exact ⟨rfl, mapError_ok hc⟩

/-- Text that reads as `rc` decodes, along `rc`'s route, to `rc`. -/
theorem decodeText_of_readsText {text : String} {rc : RouteCert} (h : rc.ReadsText text) :
    decodeText rc.route text = .ok rc := by
  cases rc with
  | plain c =>
    show RouteCert.plain <$> Cert.ofText text = _
    rw [show Cert.ofText text = .ok c from h]
    rfl
  | opt c =>
    show RouteCert.opt <$> OptReplay.OptReplayCert.parse text = _
    unfold OptReplay.OptReplayCert.parse
    rw [show OptReplay.OptReplayCert.ofText text = .ok c from h]
    rfl
  | rc c =>
    show RouteCert.rc <$> RcReplay.Cert.parse text = _
    unfold RcReplay.Cert.parse
    rw [show RcReplay.Cert.ofText text = .ok c from h]
    rfl
  | rcOpt c =>
    show RouteCert.rcOpt <$> OptReplay.RcOptReplayCert.parse text = _
    unfold OptReplay.RcOptReplayCert.parse
    rw [show OptReplay.RcOptReplayCert.ofText text = .ok c from h]
    rfl

end RouteCert

end IxCC.Recheck
