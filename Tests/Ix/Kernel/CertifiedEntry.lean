import LSpec
import IxCK.Kernel.Admission.Theorems
import Ix.Ixon.Authenticated.Theorems
import Tests.Ix.Kernel.Reader

/-! # The certified Ixon API

The public entries — `Ixon.Authenticated.checkBytes`, the certified entry
`Ix.Kernel.Admission.checkBytes` at the admission hash (BLAKE3), and its
projection-reconstructing variant `Ixon.Authenticated.checkBytesProjection` —
run the verified checker behind
the Ixon reader. These fixtures are the reader fixtures
(`Tests.Ix.Kernel.Reader`, re-keyed to their BLAKE3 addresses) through the
public names, the failure classification at the Ix API (`e.outcome`), a
theorem of the pinned `False` that is not accepted, and the public theorems
applied. The byte stage and the shared Ixon record fixtures are tested in
`Tests.Ix.Kernel.ByteAdmission`, projection reconstruction in
`Tests.Ix.Kernel.Projection`, authentication in
`Tests.Ix.Kernel.Authentication`. -/

open Ix.Kernel (ConstRef)
open Ix.Kernel.Reader (isSingleton SingletonRead)
open Tests.Ix.Kernel.Reader

namespace Tests.Ix.Kernel.CertifiedEntry

def check (cs : List (Address × Ixon.Constant)) (blobs : List (Address × ByteArray) := []) :
    Except Ix.Kernel.Admission.Error (Ix.Kernel.Env .anon) :=
  let r := rekeyed cs blobs
  Ixon.Authenticated.checkBytes builtinBinding limits r.encoded r.blobs

def accepted (cs : List (Address × Ixon.Constant)) (blobs : List (Address × ByteArray) := []) : Bool :=
  (check cs blobs).isOk

def outcomeOf (cs : List (Address × Ixon.Constant)) (blobs : List (Address × ByteArray) := []) :
    Option Ix.Kernel.Admission.Outcome :=
  match check cs blobs with
  | .ok _ => none
  | .error e => some (e.outcome)

/-- A payload under its BLAKE3 address. -/
def authentic (bytes : ByteArray) : Address × ByteArray := (hash bytes, bytes)

/-! ## Duplicate keys -/

def two : Address × ByteArray := authentic ⟨#[2]⟩
def litRecords : Ix.Kernel.Admission.Records := (rekeyed [(address 42, litEq)] [(address 41, ⟨#[2]⟩)]).encoded

/-! ## No theorem of `False` -/

def false_ := bound Ix.Kernel.Role.false

/-! ## Projection reconstruction -/

def omitted : Ix.Kernel.Admission.Records :=
  encode ((rekeyed twoFixture).records.filter fun (_, c) => !Ix.Kernel.Ingress.isProjection c.info)

def twoKey : Address := (rekeyed twoFixture).rename (address 20)
def twoAgain : Ix.Kernel.Admission.Records := omitted ++ (omitted.filter (·.1 == twoKey))

/-! ## The public theorems, applied -/

example (V : Type) [Ix.Kernel.SetTheory V] {env : Ix.Kernel.Env .anon}
    (h : Ixon.Authenticated.checkBytes builtinBinding limits (rekeyed definitions).encoded [] = .ok env) :
    Nonempty (Ix.Kernel.Model V env) :=
  Ixon.Authenticated.checkBytes_has_model V h

example (V : Type) [Ix.Kernel.SetTheory V] {records : Ix.Kernel.Admission.Records}
    {blobs : List (Address × ByteArray)} {env : Ix.Kernel.Env .anon}
    (h : Ixon.Authenticated.checkBytes builtinBinding limits records blobs = .ok env) :
    ∀ ci ∈ env.consts, ci.toConstantVal.type = .const Ix.Kernel.falseName [] → False :=
  Ixon.Authenticated.checkBytes_no_proof_of_False V h

example (V : Type) [Ix.Kernel.SetTheory V] {records : Ix.Kernel.Admission.Records}
    {blobs : List (Address × ByteArray)} {env : Ix.Kernel.Env .anon}
    (h : Ixon.Authenticated.checkBytes builtinBinding limits records blobs = .ok env) :
    ∃ M : Ix.Kernel.Model V env, ∀ cv value hint, Ix.Kernel.ConstantInfo.defnInfo cv value hint ∈ env.consts →
      ∀ φ ρ, Ix.Kernel.Denotes M.cval env φ ρ value (M.cval cv.name φ) :=
  Ix.Kernel.Admission.checkBytes_has_model_values V h

/-- Authentication at the API: every record and blob of accepted bytes is
stored under the BLAKE3 hash of its bytes, and so is the role table's
binding section. -/
example {binding : Ix.Kernel.Admission.Binding} {records : Ix.Kernel.Admission.Records}
    {blobs : List (Address × ByteArray)} {env : Ix.Kernel.Env .anon}
    (h : Ixon.Authenticated.checkBytes binding limits records blobs = .ok env) :
    ((∀ entry ∈ records, entry.1 = Address.blake3Pure entry.2) ∧
      ∀ entry ∈ blobs, entry.1 = Address.blake3Pure entry.2) ∧
      Address.blake3Pure binding.bytes = binding.address :=
  Ixon.Authenticated.checkBytes_authentic h

/-- Fidelity at a record: each accepted singleton record's declaration is
installed under its name with its kind. -/
example {binding : Ix.Kernel.Admission.Binding} {records : Ix.Kernel.Admission.Records}
    {blobs : List (Address × ByteArray)} {env : Ix.Kernel.Env .anon}
    (h : Ixon.Authenticated.checkBytes binding limits records blobs = .ok env) :
    ∃ t pre constants, Ix.Kernel.Admission.RecordsRead limits records constants ∧
      ∀ owner c, (owner, c) ∈ constants → isSingleton c.info = true →
        ∃ st decl, SingletonRead (Ix.Kernel.Admission.streamContext Address.blake3Pure t pre constants
          blobs (fun _ => none)) st owner c decl ∧
          ∀ s, Ix.Kernel.Cached.declSkel decl = some s →
            ∃ ci ∈ env.consts, Ix.Kernel.Cached.ciSkel ci = s := by
  obtain ⟨t, pre, _, _, _, _, _, constants, _, reading, _, installed⟩ :=
    Ixon.Authenticated.checkBytes_reading h
  refine ⟨t, pre, constants, reading, fun owner c hmem hs => ?_⟩
  obtain ⟨st, decl, _, _, _, hread, _, _, hinst⟩ := installed.singleton hmem hs
  exact ⟨st, decl, hread, hinst⟩

/-- Key uniqueness at the API: no two records and no two blobs of accepted
bytes share an address, and no two of the decoded records the reader read
(`Installed.keys`), each of which is stored under the BLAKE3 hash of its
canonical encoding. -/
example {binding : Ix.Kernel.Admission.Binding} {records : Ix.Kernel.Admission.Records}
    {blobs : List (Address × ByteArray)} {env : Ix.Kernel.Env .anon}
    (h : Ixon.Authenticated.checkBytes binding limits records blobs = .ok env) :
    (records.map Prod.fst).Nodup ∧ (blobs.map Prod.fst).Nodup ∧
      ∃ t pre constants, Ix.Kernel.Admission.RecordsRead limits records constants ∧
        Ix.Kernel.Admission.Installed Address.blake3Pure t pre constants blobs (fun _ => none) env ∧
        (constants.map Prod.fst).Nodup ∧
        ∀ entry ∈ constants, entry.1 = Address.blake3Pure (Ixon.serConstant entry.2) := by
  obtain ⟨t, pre, _, _, _, keys, _, constants, _, reading, hashed, installed⟩ :=
    Ixon.Authenticated.checkBytes_reading h
  exact ⟨keys.1, keys.2, t, pre, constants, reading, installed, installed.keys, hashed⟩

example (V : Type) [Ix.Kernel.SetTheory V] {records : Ix.Kernel.Admission.Records}
    {blobs : List (Address × ByteArray)} {env : Ix.Kernel.Env .anon}
    (h : Ixon.Authenticated.checkBytesProjection builtinBinding 16 limits records blobs = .ok env) :
    Nonempty (Ix.Kernel.Model V env) :=
  Ixon.Authenticated.checkBytesProjection_has_model V h

/-! ## The prelude's shape (S1, fact (ii))

`preludeFor` checks that the prelude it reads names the pinned prelude roles,
declaration by declaration. A table `RoleTable.check` admits but that binds a
prelude role elsewhere (here `And`, at an address no record has) leaves the
prelude's `And` record under an input key, and the prelude fails, naming the
declaration. -/

/-- The default table with `And` bound at another address. -/
def andElsewhere : Except String Ix.Kernel.RoleTable := do
  let t ← Ix.Kernel.Reader.defaultTable
  pure { t with bound := t.bound.map fun (r, a) => if r == .and then (r, address 99) else (r, a) }

/-! ## `sorryAx` has its type -/

/-- `axiom evil : False`. -/
def evilFalse : Ixon.Constant := ⟨.axio ⟨false, 0, .ref 0 #[]⟩, #[], #[bound .false], #[], #[]⟩

/-- `axiom sorryAx.{u} (α : Sort u) (synthetic : Bool) : α`. -/
def sorryAxRecord : Ixon.Constant :=
  ⟨.axio ⟨false, 1, .leanAll (.sort 0) (.leanAll (.ref 0 #[]) (.var 1))⟩, #[], #[bound .bool],
   #[.var 0], #[]⟩

/-! The committed fallback has singleton recursors. This check is separate
from declaration role shape and leaves explicit readPrelude inputs flexible. -/

def fallbackOf (c : Ixon.Constant) : Ix.Kernel.Reader.Prelude .anon :=
  { evidence := #[(address 98, c)] }

def singletonRecFallback : Ixon.Constant := ⟨.recr default, #[], #[], #[], #[]⟩
def mutualRecFallback : Ixon.Constant := ⟨.muts #[.indc default, .recr default], #[], #[], #[], #[]⟩

def fallbackRefused (pre : Ix.Kernel.Reader.Prelude .anon) : Bool :=
  match Ix.Kernel.Reader.checkFallbackRecursors pre with
  | .error "prelude fallback contains a mutual recursor" => true
  | _ => false

def suite : LSpec.Spec := do
  LSpec.describe "certified entry is the kernel entry" do
    itBool "accepts definitions" (accepted definitions)
    itBool "accepts twoFixture" (accepted twoFixture)
    itBool "accepts pFixture" (accepted pFixture)
    itBool "accepts quotIota" (accepted [(address 40, quotIota)])
    itBool "accepts litEq with blob 2" (accepted [(address 42, litEq)] [(address 41, ⟨#[2]⟩)])
    itBool "accepts levelStream (Geran fallback)"
      ((Ixon.Authenticated.checkBytes builtinBinding limits levelStream []).isOk)
    itBool "empty stream installs 27 prelude constants" (
      match check [] with
      | .ok env => env.consts.length == 27
      | .error _ => false)

  LSpec.describe "failure outcome taxonomy" do
    itBool "false equation declines"
      (outcomeOf [(address 10, idNat), (address 11, twoDef),
        (address 12, defn .thm (apps (ref 0 [0]) [ref 1, ref 2, ref 4]) (apps (ref 5 [0]) [ref 1, ref 4])
          [eq, nat, address 11, natSucc, natZero, eqRefl] [one])] == some .declined)
    itBool "block without recursor declines" (outcomeOf (twoFixture.take 4) == some .declined)
    itBool "missing literal blob rejects" (outcomeOf [(address 42, litEq)] == some .rejected)
    itBool "non-canonical record rejects" (
      match Ixon.Authenticated.checkBytes builtinBinding limits [authentic ⟨#[0xff]⟩] [] with
      | .error e => e.outcome == .rejected
      | .ok _ => false)
    itBool "record key mismatch rejects" (
      match Ixon.Authenticated.checkBytes builtinBinding limits (encode definitions) [] with
      | .error e@(.mismatch .records 0 a) => a == address 10 && e.outcome == .rejected
      | _ => false)
    itBool "blob key mismatch rejects" (
      match Ixon.Authenticated.checkBytes builtinBinding limits
          (rekeyed [(address 42, litEq)] [(address 41, ⟨#[2]⟩)]).encoded
          [(address 41, ⟨#[2]⟩)] with
      | .error e@(.mismatch .blobs 0 a) => a == address 41 && e.outcome == .rejected
      | _ => false)
    itBool "batch maxRecords limit declines" (
      match Ixon.Authenticated.checkBytes builtinBinding { limits with maxRecords := 0 }
          (rekeyed definitions).encoded [] with
      | .error e => e.outcome == .declined
      | .ok _ => false)

  LSpec.describe "duplicate keys" do
    itBool "duplicate disagreeing blob rejects at index 1" (
      match Ixon.Authenticated.checkBytes builtinBinding limits litRecords [two, (two.1, ⟨#[3]⟩)] with
      | .error (.duplicate .blobs 1 a) => a == two.1
      | _ => false)
    itBool "duplicate identical blob rejects"
      (outcomeOf [(address 42, litEq)] [(address 41, ⟨#[2]⟩), (address 41, ⟨#[2]⟩)] == some .rejected)
    itBool "duplicate unused blob rejects" (
      match check definitions [(address 43, ⟨#[2]⟩), (address 43, ⟨#[2]⟩)] with
      | .error (.duplicate .blobs 1 a) => a == two.1
      | _ => false)
    itBool "duplicate identical constant rejects at index 3" (
      match check (definitions ++ [(address 10, idNat)]) with
      | .error (.duplicate .records 3 a) => a == (rekeyed definitions).rename (address 10)
      | _ => false)
    itBool "duplicate constant key with different payload rejects" (
      match Ixon.Authenticated.checkBytes builtinBinding limits
          ((rekeyed [(address 10, idNat)]).encoded ++ [((rekeyed [(address 10, idNat)]).rename (address 10),
            Ixon.serConstant twoDef)]) [] with
      | .error e@(.duplicate .records 1 _) => e.outcome == .rejected
      | _ => false)
    itBool "control: distinct blobs accepted with litEq"
      (accepted [(address 42, litEq)] [(address 41, ⟨#[2]⟩), (address 43, ⟨#[3]⟩)])
    itBool "control: unused distinct blob accepted"
      (accepted definitions [(address 43, ⟨#[2]⟩)])
    itBool "control: same bytes as record and blob accepted"
      (accepted [(address 10, idNat)] [(address 10, Ixon.serConstant idNat)])

  LSpec.describe "no theorem of False" do
    itBool "False role is bound" (false_ != address 0)
    itBool "False self-ref theorem rejected" (!accepted [(address 50, defn .thm (ref 0) (ref 0) [false_])])
    itBool "False lam theorem rejected" (!accepted [(address 50, defn .thm (ref 0) (lam (ref 0) (var 0)) [false_])])

  LSpec.describe "projection reconstruction" do
    itBool "omitted and twoAgain fixture lengths" (omitted.length == 3 && twoAgain.length == 4)
    itBool "checkBytesProjection accepts omitted projections"
      ((Ixon.Authenticated.checkBytesProjection builtinBinding 16 limits omitted []).isOk)
    itBool "checkBytes without reconstruction fails on omitted projections"
      (!(Ixon.Authenticated.checkBytes builtinBinding limits omitted []).isOk)
    itBool "projection limit 0 declines" (
      match Ixon.Authenticated.checkBytesProjection builtinBinding 0 limits omitted [] with
      | .error e@(.reconstruction .limit) => e.outcome == .declined
      | _ => false)
    itBool "duplicate blob rejects before reconstruction" (
      match Ixon.Authenticated.checkBytesProjection builtinBinding 16 limits omitted
          [(address 43, ⟨#[2]⟩), (address 43, ⟨#[2]⟩)] with
      | .error e@(.reconstruction (.admission (.duplicate .blobs 1 _))) => e.outcome == .rejected
      | _ => false)
    itBool "duplicate record rejects before reconstruction" (
      match Ixon.Authenticated.checkBytesProjection builtinBinding 16 limits twoAgain [] with
      | .error (.reconstruction (.admission (.duplicate .records 3 _))) => true
      | _ => false)

  LSpec.describe "prelude shape, sorryAx, fallback recursors, and H-9 regression" do
    itBool "andElsewhere passes table check" (
      match andElsewhere with
      | .ok t => t.check.isOk
      | .error _ => false)
    itBool "andElsewhere preludeFor fails at declaration 10" (
      match andElsewhere with
      | .ok t =>
        match (Ix.Kernel.Reader.preludeFor t : Except String (Ix.Kernel.Reader.Prelude .anon)) with
        | .error e =>
          decide ((e.splitOn "pinned prelude roles").length > 1) &&
            decide ((e.splitOn "declaration 10").length > 1)
        | .ok _ => false
      | .error _ => false)
    itBool "default table prelude passes at .anon"
      ((Ix.Kernel.Reader.builtinPrelude : Except String (Ix.Kernel.Reader.Prelude .anon)).isOk)
    itBool "default table prelude passes at .source"
      ((Ix.Kernel.Reader.builtinPrelude : Except String (Ix.Kernel.Reader.Prelude .source)).isOk)
    itBool "evilFalse rejected under default table" (!accepts [(address 60, evilFalse)])
    itBool "evilFalse rejected even when bound to sorryAx"
      (!accepts [(address 60, evilFalse)] [] (rebind [(.sorryAx, address 60)]))
    itBool "sorryAxRecord accepted when bound to sorryAx"
      (accepts [(address 61, sorryAxRecord)] [] (rebind [(.sorryAx, address 61)]))
    itBool "checkFallbackRecursors accepts singleton rec fallback"
      ((Ix.Kernel.Reader.checkFallbackRecursors (fallbackOf singletonRecFallback)).isOk)
    itBool "checkFallbackRecursors accepts indc muts fallback"
      ((Ix.Kernel.Reader.checkFallbackRecursors (fallbackOf ⟨.muts #[.indc default], #[], #[], #[], #[]⟩)).isOk)
    itBool "checkFallbackRecursors accepts defn muts fallback"
      ((Ix.Kernel.Reader.checkFallbackRecursors (fallbackOf ⟨.muts #[.defn default], #[], #[], #[], #[]⟩)).isOk)
    itBool "checkFallbackRecursors refuses mutual rec in evidence" (fallbackRefused (fallbackOf mutualRecFallback))
    itBool "checkFallbackRecursors refuses mutual rec in records"
      (fallbackRefused { records := #[(address 98, mutualRecFallback)] })
    itBool "readPrelude allows custom fallback mutual rec"
      ((Ix.Kernel.Reader.readPrelude (md := .anon) default #[] #[(address 98, mutualRecFallback)]).isOk)
    itBool "actual builtinPrelude passes checkFallbackRecursors" (
      match (Ix.Kernel.Reader.builtinPrelude : Except String (Ix.Kernel.Reader.Prelude .anon)) with
      | .ok pre => (Ix.Kernel.Reader.checkFallbackRecursors pre).isOk
      | .error _ => false)
    itBool "default table prelude passes at .meta"
      ((Ix.Kernel.Reader.builtinPrelude : Except String (Ix.Kernel.Reader.Prelude .meta)).isOk)
    itBool "H-9 getTagN0ValuesFast matches getTagN0Values" (
      let vals : Array UInt64 := #[0, 1, 127, 128, 16512, 100000]
      let bytes := Ixon.runPut (for v in vals do Ixon.putTagN 0 0 v)
      (Ixon.runGet (Ixon.getTagN0Values vals.size) bytes).toOption == some vals.toList &&
        (Ixon.runGet (Ixon.getTagN0ValuesFast vals.size) bytes).toOption == some vals.toList)
    itBool "H-9 getBinderNode rejects count exceeding remaining bytes" (
      let forged := Ixon.runPut do
        Ixon.putU8 (Ixon.binderNodeByte 2 {})
        Ixon.putTagN 0 0 10000000
        Ixon.putU8 0
      match Ixon.runGet Ixon.getBinderNode forged with
      | .error e => e == "count exceeds remaining bytes"
      | .ok _ => false)

end Tests.Ix.Kernel.CertifiedEntry
