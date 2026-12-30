/-! # Ownership vocabulary

Parameter modes and value kinds of the Own IR. They live below Fir because Fir's
constructor info records a kind per field (`Fir.CtorInfo.fieldKinds`, from
v3 field contracts, default `shared`).

In the Phase 1 fragment every kind is `shared` and every mode
`owned`. In W2-I mode-driven lowering, `Mode.borrowed false` marks a
non-escaping local view (OxCaml `local_`), `Kind.unique dup` marks a
statically unique cell (`rc = 1`; `dup = false` forbids duplication and
freezing), and `Kind.region` marks a frame-scoped arena allocation reclaimed
in bulk on exit from its enclosing `regionFrame`. -/

set_option autoImplicit false

namespace IxCC.Own

/-- How a parameter is passed. `borrowed esc`: `esc = false` is a local view
(no `inc`, store or return — equivalent to OxCaml `local_`). -/
inductive Mode where
  | owned
  | borrowed (esc : Bool)
  deriving DecidableEq, Repr, Inhabited

namespace Mode

def isOwned : Mode → Bool
  | .owned => true
  | .borrowed _ => false

def isBorrowed : Mode → Bool
  | .owned => false
  | .borrowed _ => true

/-- Whether a value of this mode is a strictly local, non-escaping view
(OxCaml `local_`: cannot be `inc`'d, stored in an outer frame, or returned). -/
def isLocal : Mode → Bool
  | .borrowed false => true
  | _ => false

/-- Whether a value of this mode may escape the enclosing lexical frame. -/
def canEscape : Mode → Bool
  | .borrowed false => false
  | _ => true

/-- Whether a value of this mode may be passed to a callee parameter expecting `calleeMode`. -/
def compatArg (argMode calleeMode : Mode) : Bool :=
  match argMode, calleeMode with
  | .borrowed false, .owned => false
  | .borrowed false, .borrowed true => false
  | _, _ => true

end Mode

/-- A value kind. `unique dup`: `dup = false` holds non-duplicable fields and
is never frozen; `region`: the current frame's region (tier 2, frame-scoped
zero-RC allocation). -/
inductive Kind where
  | shared
  | unique (dup : Bool)
  | region
  deriving DecidableEq, Repr, Inhabited

namespace Kind

def isShared : Kind → Bool
  | .shared => true
  | _ => false

def isUnique : Kind → Bool
  | .unique _ => true
  | _ => false

def isRegion : Kind → Bool
  | .region => true
  | _ => false

/-- Whether a value of this kind may be duplicated (`inc` / aliased). -/
def canDup : Kind → Bool
  | .unique false => false
  | _ => true

/-- Whether a value of this kind may be frozen into a shared/immortal cell. -/
def canFreeze : Kind → Bool
  | .unique false => false
  | .region => false
  | _ => true

/-- Whether a value of this kind may escape its enclosing region frame. -/
def canEscape : Kind → Bool
  | .region => false
  | _ => true

/-- Whether a value of this kind carries a static `rc = 1` ownership guarantee
(zero dynamic `rc == 1` tests, zero COW fallbacks). -/
def hasStaticRc1 : Kind → Bool
  | .unique _ => true
  | _ => false

/-- Whether a value of this kind skips all reference-counting ops entirely
(frame-scoped bump allocation bulk-reclaimed on frame exit). -/
def isZeroRcKind : Kind → Bool
  | .region => true
  | _ => false

/-- Whether a field of kind `fieldK` may be stored inside a container of kind `parentK`.
- Non-duplicable unique fields (`unique false`) cannot live inside a `shared` container
  (which could freeze/duplicate the field).
- Region fields (`region`) cannot be stored inside an escaping `shared` or `unique` container. -/
def fieldAllowedIn (fieldK parentK : Kind) : Bool :=
  match parentK, fieldK with
  | .shared, .unique false => false
  | .shared, .region => false
  | .unique _, .region => false
  | _, _ => true

/-- Whether a value of kind `argK` satisfies a callee parameter expecting `calleeK`. -/
def compatArg (argK calleeK : Kind) : Bool :=
  match argK, calleeK with
  | _, .shared => argK.canFreeze
  | .unique _, .unique false => true
  | .unique true, .unique true => true
  | .unique false, .unique true => false
  | .shared, .unique _ => false
  | .region, .unique _ => false
  | .region, .region => true
  | _, .region => false

end Kind

end IxCC.Own
