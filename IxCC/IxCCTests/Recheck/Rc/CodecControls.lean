import IxCC.Own.Plain.Certificate
import IxCC.Own.Plain.Live
import IxCC.Recheck.Codec.Own

set_option autoImplicit false
namespace IxCCTests.Recheck.Rc.CodecControls
open IxCC Lean System
open IxCC.Own.Plain (Action)
open IxCC.Own.Plain.Certificate (Step Skel SkelMap Proposal)

/-- Replace the first element `f` rewrites. -/
def firstSome {α : Type} (f : α → Option α) : List α → Option (List α)
  | [] => none
  | x :: xs => match f x with
    | some y => some (y :: xs)
    | none => (firstSome f xs).map (x :: ·)

/-- Rewrite the first skeleton node, in pre-order, that `r` rewrites. -/
def mutateSkel (r : Skel → Option Skel) : Nat → Skel → Option Skel
  | 0, _ => none
  | fuel + 1, sk =>
    match r sk with
    | some result => some result
    | none =>
      match sk with
      | .seq steps k => (mutateSkel r fuel k).map (.seq steps ·)
      | .act a k => (mutateSkel r fuel k).map (.act a ·)
      | .bind k => (mutateSkel r fuel k).map .bind
      | .reset s x ci fs u k => (mutateSkel r fuel k).map (.reset s x ci fs u ·)
      | .reuse s u k => (mutateSkel r fuel k).map (.reuse s u ·)
      | .dropSlot s k => (mutateSkel r fuel k).map (.dropSlot s ·)
      | .ensureUnique k => (mutateSkel r fuel k).map .ensureUnique
      | .join captured b k =>
        match mutateSkel r fuel b with
        | some b' => some (.join captured b' k)
        | none => (mutateSkel r fuel k).map (.join captured b ·)
      | .case alts dflt =>
        match firstSome (mutateSkel r fuel) alts with
        | some alts' => some (.case alts' dflt)
        | none => match dflt with
          | some d => (mutateSkel r fuel d).map fun d' => .case alts (some d')
          | none => none
      | .jump | .ret | .tail | .trap => none

/-- Rewrite the first function-map node or body skeleton, in pre-order, that `rm` or `rs`
rewrites. -/
def mutateMap (rm : SkelMap → Option SkelMap) (rs : Skel → Option Skel) :
    Nat → SkelMap → Option SkelMap
  | 0, _ => none
  | fuel + 1, m =>
    match rm m with
    | some result => some result
    | none =>
      match m with
      | .leaf => none
      | .node v z o =>
        match v.bind (mutateSkel rs fuel) with
        | some v' => some (.node (some v') z o)
        | none =>
          match mutateMap rm rs fuel z with
          | some z' => some (.node v z' o)
          | none => (mutateMap rm rs fuel o).map (.node v z ·)

/-- Rewrite the first action of a skeleton node, whether a node of its own or a step of a flat
`seq` block. -/
def onAction (f : Action → Option Action) : Skel → Option Skel
  | .act a k => (f a).map (.act · k)
  | .seq steps k =>
    let step (st : Step) : Option Step := match st with
      | .act a => (f a).map Step.act
      | _ => none
    (firstSome step steps).map (.seq · k)
  | _ => none

def removeFirstAct : List Step → Option (List Step)
  | [] => none
  | .act _ :: rest => some rest
  | st :: rest => (removeFirstAct rest).map (st :: ·)

structure Mutation where
  map : SkelMap → Option SkelMap := fun _ => none
  skel : Skel → Option Skel := fun _ => none

def mutation : String → Mutation
  | "remove-action" => { skel := fun
      | .act _ k => some k
      | .seq steps k => (removeFirstAct steps).map (.seq · k)
      | _ => none }
  | "inc-count" => { skel := onAction fun
      | .inc x n => some (.inc x (n + 1))
      | _ => none }
  | "dec-variable" => { skel := onAction fun
      | .dec x => some (.dec (x + 4096))
      | _ => none }
  | "natural-at-bound" => { skel := onAction fun
      | .inc x _ => some (.inc x Recheck.Codec.natBound)
      | _ => none }
  | "extra-map-node" => { map := fun
      | .leaf => some (.node none .leaf .leaf)
      | _ => none }
  | "wrong-control-shape" => { skel := fun
      | .ret => some .trap
      | _ => none }
  | "capture-remove" => { skel := fun
      | .join captured b k => some (.join captured.dropLast b k)
      | _ => none }
  | "capture-duplicate" => { skel := fun
      | .join captured b k => some (.join (captured ++ [captured.headD 0]) b k)
      | _ => none }
  | "capture-order" => { skel := fun
      | .join captured b k => some (.join captured.reverse b k)
      | _ => none }
  | "branch-remove" => { skel := fun
      | .case alts dflt => some (.case alts.dropLast dflt)
      | _ => none }
  | "branch-extra" => { skel := fun
      | .case alts dflt => some (.case (alts ++ alts.take 1) dflt)
      | _ => none }
  | "default-remove" => { skel := fun
      | .case alts (some _) => some (.case alts none)
      | _ => none }
  | "occupied-entry-null" => { map := fun
      | .node (some _) z o => some (.node none z o)
      | _ => none }
  | "empty-entry-code" => { map := fun
      | .node none z o => some (.node (some .ret) z o)
      | _ => none }
  | _ => {}

def mutate (kind : String) (p : Proposal) : Option Proposal :=
  let m := mutation kind
  (mutateMap m.map m.skel 4096 p.bodies).map fun bodies => { p with bodies }

def encodedEq (a b : Proposal) : Bool :=
  Recheck.Codec.Own.putProposal a == Recheck.Codec.Own.putProposal b

/-- Decode a certificate file's bytes and admit them against `F`. -/
def admitBytes (F : Fir.Program) (bytes : ByteArray) : Except String Own.Plain.Program :=
  match Own.Plain.Certificate.Proposal.decode bytes with
  | none => .error "own.cert.codec: undecodable ownership certificate"
  | some p => Own.Plain.Certificate.admit F p

def refusedBytes (F : Fir.Program) (label : String) (bytes : ByteArray) : IO Unit := do
  match admitBytes F bytes with
  | .error _ => IO.println s!"PASS refusal {label}"
  | .ok _ => throw (IO.userError s!"damaged ownership certificate accepted: {label}")

def refused (F : Fir.Program) (label : String) (p : Proposal) : IO Unit :=
  refusedBytes F label p.encode

def withByte (bytes : ByteArray) (i : Nat) (b : UInt8) : ByteArray :=
  bytes.set! i b

/-- Damaged copies of an admitted ownership certificate file, `bytes`, all refused: three
byte-level controls on the framing, a missing body map, and six typed corruptions of the first
matching node. -/
def negatives (F : Fir.Program) (bytes : ByteArray) : IO Unit := do
  let some p := Own.Plain.Certificate.Proposal.decode bytes |
    throw (IO.userError "producer ownership certificate does not decode")
  unless bytes.size ≥ 2 do throw (IO.userError "unexpected producer encoding")
  refusedBytes F "format-tag" (withByte bytes 0 4)
  refusedBytes F "trailing-byte" (bytes.push 0)
  refusedBytes F "truncated" (bytes.extract 0 (bytes.size - 1))
  refused F "missing-complete-map" { p with bodies := .leaf }
  for kind in ["remove-action", "inc-count", "dec-variable", "extra-map-node",
      "wrong-control-shape", "natural-at-bound"] do
    let some corrupted := mutate kind p |
      throw (IO.userError s!"control {kind} did not actually mutate the certificate")
    refused F kind corrupted

/-- Decoder controls use a small explicit source with joins, branch/default
and an empty optional map slot. This is not the real-source correctness gate. -/
def syntheticControls : IO Unit := do
  let body : Fir.Code := .jp 0 [2] false (.ret (.var 2))
    (.case 0 [.mk default (.ret (.var 1))] (some (.ret (.var 0))))
  let fd : Fir.Fun := { key := default, params := [(0, .tobj), (1, .tobj)], body }
  let F : Fir.Program := {
    funs := .node (some fd) (.node none .leaf .leaf) .leaf
    size := 1, exports := [0], ctors := [], known := {} }
  let candidate := Own.Plain.Program.canonical F
  let p := Own.Plain.Certificate.proposal candidate.bodies
  let bytes := p.encode
  let _ ← IO.ofExcept (admitBytes F bytes)
  for kind in ["capture-remove", "capture-duplicate", "branch-remove",
      "branch-extra", "default-remove", "occupied-entry-null", "empty-entry-code"] do
    let some corrupted := mutate kind p |
      throw (IO.userError s!"synthetic control {kind} did not mutate")
    if encodedEq corrupted p then throw (IO.userError s!"synthetic control {kind} was a no-op")
    refused F kind corrupted
  -- The ownership checker treats a join's captured list as a set of variables, so the reversed
  -- list is another placement it types, and admission accepts it. `OwnedIO.capturedOrder` takes
  -- such a certificate through the whole verifier and runs its object.
  let some reordered := mutate "capture-order" p |
    throw (IO.userError "synthetic control capture-order did not mutate")
  if encodedEq reordered p then throw (IO.userError "synthetic control capture-order was a no-op")
  match admitBytes F reordered.encode with
  | .ok _ => IO.println "PASS acceptance capture-order (another placement the checker types)"
  | .error e => throw (IO.userError s!"reordered captured list refused: {e}")
  let sk := Own.Plain.Certificate.skelOf [] (Own.Plain.lowerCode [0, 1] [] body)
  let encoded : ByteArray := ⟨(Recheck.Codec.Own.putSkel sk).toArray⟩
  let some decoded := Recheck.Codec.decodeAll (Recheck.Codec.Own.getSkel 4096) encoded |
    throw (IO.userError "skeleton does not decode")
  match Own.Plain.Certificate.code? F.ctors 0 decoded body with
  | .error _ => IO.println "PASS refusal action-depth"
  | .ok _ => throw (IO.userError "zero code depth accepted")
  let encodedMap : ByteArray :=
    ⟨(Recheck.Codec.Own.putSkelMap (Own.Plain.Certificate.skelMapOf [] candidate.bodies)).toArray⟩
  let some decodedMap := Recheck.Codec.decodeAll (Recheck.Codec.Own.getSkelMap 4096) encodedMap |
    throw (IO.userError "function map does not decode")
  match Own.Plain.Certificate.bodyMap? F.ctors 1 decodedMap F.funs with
  | .error _ => IO.println "PASS refusal map-depth"
  | .ok _ => throw (IO.userError "insufficient map depth accepted")
  -- Hostile bytes: empty, every proper prefix, a trailing byte.
  if (Own.Plain.Certificate.Proposal.decode ByteArray.empty).isSome then
    throw (IO.userError "empty ownership certificate decoded")
  for n in List.range bytes.size do
    if (Own.Plain.Certificate.Proposal.decode (bytes.extract 0 n)).isSome then
      throw (IO.userError s!"ownership certificate truncated to {n} bytes decoded")
  if (Own.Plain.Certificate.Proposal.decode (bytes.push 0)).isSome then
    throw (IO.userError "ownership certificate with a trailing byte decoded")
  IO.println "PASS refusal malformed-bytes (empty, every truncation, trailing byte)"
  -- Depth fuel: a skeleton decodes under fuel at least its depth and is refused under less.
  if (Recheck.Codec.decodeAll (Recheck.Codec.Own.getSkel 0) encoded).isSome then
    throw (IO.userError "skeleton decoded with no fuel")
  if (Recheck.Codec.decodeAll (Recheck.Codec.Own.getSkel 2) encoded).isSome then
    throw (IO.userError "nested skeleton decoded with fuel 2")
  let deep : Skel :=
    (List.range Own.Plain.Certificate.maxDepth).foldl (fun (k : Skel) _ => Skel.bind k) Skel.ret
  let deepEncoded : ByteArray := ⟨(Recheck.Codec.Own.putSkel deep).toArray⟩
  if (Recheck.Codec.decodeAll (Recheck.Codec.Own.getSkel Own.Plain.Certificate.maxDepth)
      deepEncoded).isSome then
    throw (IO.userError "skeleton deeper than maxDepth decoded")
  if (Recheck.Codec.decodeAll (Recheck.Codec.Own.getSkel (Own.Plain.Certificate.maxDepth + 1))
      deepEncoded).isNone then
    throw (IO.userError "skeleton of depth maxDepth + 1 refused under fuel maxDepth + 1")
  if (Own.Plain.Certificate.Proposal.decode
      (Own.Plain.Certificate.Proposal.encode
        { format := .v1, bodies := .node (some deep) .leaf .leaf })).isSome then
    throw (IO.userError "ownership certificate nested past maxDepth decoded")
  IO.println "PASS refusal depth-fuel (getSkel 0, getSkel 2, maxDepth + 1 levels)"
  -- A deep straight-line chain encodes as one flat `seq` block, so it decodes within
  -- `maxDepth` and admission accepts it.
  let mut deepBody : Fir.Code := .ret (.var 700)
  for k in List.range 700 do
    let v := 700 - k
    deepBody := .bind v (.prim .natAdd [.var (v - 1), .lit (.nat 1)]) deepBody
  let deepFd : Fir.Fun := { key := default, params := [(0, .tobj)], body := deepBody, vars := 701 }
  let deepF : Fir.Program := {
    funs := .node (some deepFd) .leaf .leaf
    size := 1, exports := [0], ctors := [], known := {} }
  let deepBodies := Own.Plain.Live.liveMap deepF
  match admitBytes deepF (Own.Plain.Certificate.proposal deepBodies).encode with
  | .ok _ => IO.println "PASS acceptance deep-flat-seq (700 straight-line bindings within maxDepth)"
  | .error e => throw (IO.userError s!"deep flat seq certificate refused: {e}")

end IxCCTests.Recheck.Rc.CodecControls
