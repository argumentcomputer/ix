module

public import Ix.HostAdmission.Codec

/-! # Framing the artifact accepted by the host

The envelope header and the first two sections can be compared to the
original image without allocating a second image. The rows are sorted by
address and checked in a tail-recursive scan. Constant bodies come from the
original lazy windows, never the optional decoded cache.
-/

@[expose] public section

namespace Ix.HostAdmission.FileFrame

open Ixon

def tag (artifact : Ixon.Env) : ByteArray :=
  runPut (putTagN 4 Env.FLAG artifact.envelopeVersion)

/-- The fields immediately following the header's content root. -/
def fields (artifact : Ixon.Env) : ByteArray := runPut do
  match artifact.main with
  | none => putU8 0
  | some a => putU8 1 *> Serialize.put a
  let assumptions := artifact.assumptions.toList.mergeSort fun a b => a.cmpBytes b == .lt
  putTagN 0 0 assumptions.length.toUInt64
  for a in assumptions do Serialize.put a
  Env.putBindingHeader artifact.roleBinding

def countBytes (n : Nat) : ByteArray := runPut (putTagN 0 0 n.toUInt64)

def rowHeader (a : Address) (n : Nat) : ByteArray := runPut do
  Serialize.put a
  putTagN 0 0 n.toUInt64

def atOffset (file : ByteArray) (off : Nat) (bytes : ByteArray) : Bool :=
  off + bytes.size ≤ file.size && file.extract off (off + bytes.size) == bytes

def sorted {α : Type} (rows : List (Address × α)) : List (Address × α) :=
  rows.mergeSort fun x y => x.1.cmpBytes y.1 == .lt

def scan {α : Type} (file : ByteArray) (body : α → ByteArray)
    (off : Nat) : List (Address × α) → Option Nat
  | [] => some off
  | (a, v) :: rows =>
    let bytes := body v
    let hdr := rowHeader a bytes.size
    let start := off + hdr.size
    if a.hash.size == 32 && bytes.size < UInt64.size &&
        atOffset file off hdr && atOffset file start bytes then
      scan file body (start + bytes.size) rows
    else none

def sectionEnd {α : Type} (file : ByteArray) (body : α → ByteArray)
    (off : Nat) (rows : List (Address × α)) : Option Nat :=
  let count := countBytes rows.length
  if rows.length < UInt64.size && atOffset file off count then
    scan file body (off + count.size) (sorted rows)
  else none

/-- Recheck the accepted header, blob and constant sections against the
file and the certified root. Names, hints and circuit data are separate
sections outside this commitment. -/
def check (file : ByteArray) (artifact : Ixon.Env) (root : Address) : Bool :=
  let header := fields artifact
  root.hash.size == 32 && atOffset file 0 (tag artifact) && atOffset file 1 root.hash &&
    atOffset file 33 header &&
    match sectionEnd file id (33 + header.size) artifact.blobs.toList with
    | none => false
    | some off => (sectionEnd file LazyConstant.rawBytes off artifact.consts.toList).isSome

end Ix.HostAdmission.FileFrame
