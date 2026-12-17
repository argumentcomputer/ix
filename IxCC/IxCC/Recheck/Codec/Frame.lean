import IxCC.Recheck.Codec.Prim
import IxCC.Recheck.Err
import IxCC.X86.Exe.Cert

/-! # The certificate file's frame

Every certificate file is the magic `IXCC`, the format version, the route byte
(`Route.toUInt8`), then the route's body. `readFrame route put get` reads a file for one route:
its header must name that route, `get` must read the body to its last byte, and the file must be
exactly `frame route (put a)` of the value `a` read. So a reader built on it is canonical: no two
byte strings read as the same value (`readFrame_eq`). -/

set_option autoImplicit false

namespace IxCC.Recheck.Codec

open IxCC.X86.Exe.Cert (Route)

/-- The four bytes `IXCC` that open a certificate file. -/
def certMagic : List UInt8 := [0x49, 0x58, 0x43, 0x43]

/-- The format version this module reads and writes. -/
def certVersion : UInt8 := 1

/-- The file of a body for `route`. -/
def frame (route : Route) (body : List UInt8) : ByteArray :=
  ⟨(certMagic ++ certVersion :: route.toUInt8 :: body).toArray⟩

/-- The route a file's header names, when its magic and version are this module's. -/
def routeOf? (bs : ByteArray) : Option Route :=
  match bs.data.toList with
  | m0 :: m1 :: m2 :: m3 :: v :: r :: _ =>
    if [m0, m1, m2, m3] = certMagic ∧ v = certVersion then Route.ofUInt8? r else none
  | _ => none

/-- The body of a file whose header names `route`. -/
def body? (route : Route) (bs : ByteArray) : Option (List UInt8) :=
  match bs.data.toList with
  | m0 :: m1 :: m2 :: m3 :: v :: r :: rest =>
    if [m0, m1, m2, m3] = certMagic ∧ v = certVersion ∧ r = route.toUInt8 then some rest
    else none
  | _ => none

/-- Read a file for `route`: `get` reads its body to the end, and the file is the encoding of
what was read. -/
def readFrame {α : Type} (route : Route) (put : α → List UInt8) (get : Dec α) (bs : ByteArray) :
    Option α :=
  match body? route bs with
  | some b =>
    match get b with
    | some (a, []) => if (frame route (put a)).data = bs.data then some a else none
    | _ => none
  | none => none

/-- `readFrame` with its refusal as the verifier reports it (`cert: cert.parse: …`). -/
def ofFrame {α : Type} (route : Route) (put : α → List UInt8) (get : Dec α) (bs : ByteArray) :
    Except Err α :=
  match readFrame route put get bs with
  | some a => .ok a
  | none => .error { stage := .cert, code := "cert.parse",
                     message := s!"not a well-formed {route.render} certificate file" }

/-- A length, then that many bytes. -/
def putBytes (b : ByteArray) : List UInt8 := putNat b.size ++ b.data.toList

def getBytes : Dec ByteArray := fun bs => do
  let (n, bs) ← getNat bs
  if !hasAtLeast n bs then none
  pure (⟨(bs.take n).toArray⟩, bs.drop n)

/-! ## Canonical files and the round trip -/

theorem bytes_eq {a b : ByteArray} (h : a.data = b.data) : a = b := by
  cases a; cases b; cases h; rfl

/-- **Canonical**: a file `readFrame` reads `a` from is `a`'s encoding. -/
theorem readFrame_eq {α : Type} {route : Route} {put : α → List UInt8} {get : Dec α}
    {bs : ByteArray} {a : α} (h : readFrame route put get bs = some a) :
    frame route (put a) = bs := by
  unfold readFrame at h
  split at h
  · split at h
    · split at h
      · cases h; exact bytes_eq ‹_›
      · cases h
    · cases h
  · cases h

theorem ofFrame_some {α : Type} {route : Route} {put : α → List UInt8} {get : Dec α}
    {bs : ByteArray} {a : α} (h : ofFrame route put get bs = .ok a) :
    readFrame route put get bs = some a := by
  unfold ofFrame at h
  split at h <;> simp_all

theorem ofFrame_eq {α : Type} {route : Route} {put : α → List UInt8} {get : Dec α}
    {bs : ByteArray} {a : α} (h : ofFrame route put get bs = .ok a) :
    frame route (put a) = bs :=
  readFrame_eq (ofFrame_some h)

theorem body?_frame (route : Route) (b : List UInt8) : body? route (frame route b) = some b := by
  simp [body?, frame, certMagic]

theorem routeOf?_frame (route : Route) (b : List UInt8) : routeOf? (frame route b) = some route := by
  simp [routeOf?, frame, certMagic]

/-- **Round trip**: a value `get` reads back from its body is read back from its file. -/
theorem readFrame_frame {α : Type} {route : Route} {put : α → List UInt8} {get : Dec α} {a : α}
    (h : get (put a) = some (a, [])) : readFrame route put get (frame route (put a)) = some a := by
  simp [readFrame, body?_frame, h]

theorem ofFrame_frame {α : Type} {route : Route} {put : α → List UInt8} {get : Dec α} {a : α}
    (h : get (put a) = some (a, [])) : ofFrame route put get (frame route (put a)) = .ok a := by
  simp [ofFrame, readFrame_frame h]

theorem getBytes_putBytes (b : ByteArray) (h : b.size < natBound) (r : List UInt8) :
    getBytes (putBytes b ++ r) = some (b, r) := by
  have hn := getNat_putNat b.size (b.data.toList ++ r) h
  have hsz : b.data.toList.length = b.size := Array.length_toList
  have hhas : hasAtLeast b.size (b.data.toList ++ r) = true :=
    (hasAtLeast_iff _ _).2 (by rw [List.length_append, hsz]; omega)
  simp only [getBytes, putBytes, List.append_assoc, hn, hhas, Bool.not_true, Bool.false_eq_true,
    ite_false, bind, Option.bind, List.take_left' hsz, List.drop_left' hsz, pure,
    Array.toArray_toList]

/-! ## Hostile headers -/

private def unitFile (bs : List UInt8) : Option Unit :=
  readFrame .plain (fun () => []) (fun r => some ((), r)) ⟨bs.toArray⟩

#guard unitFile (certMagic ++ [certVersion, 0]) == some ()
#guard unitFile (([0x49, 0x58, 0x43, 0x44] : List UInt8) ++ [certVersion, 0]) == none
#guard unitFile (certMagic ++ [certVersion + 1, 0]) == none
#guard unitFile (certMagic ++ [certVersion, 1]) == none
#guard unitFile (certMagic ++ [certVersion, 0, 0]) == none
#guard unitFile (certMagic ++ [certVersion]) == none
#guard routeOf? (frame .rcOpt []) == some .rcOpt
#guard routeOf? ⟨(certMagic ++ [certVersion, 4]).toArray⟩ == none

end IxCC.Recheck.Codec
