import Ix.Cert.Aggr.V7ChildSource
import MultiStark.Modules.V7.FixedHopV7Full
import Ix.Cert.Whir.V7ClaimLink

/-! # Observed execution of the v7 fixed-key shrinker

Function inversion uses the actual source and its tables. Only the
selected function declarations of the template are shared between keys.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Ix.Cert.Whir.FixedHopV7FullSound
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open Ix.Cert.Aggr.V7Child (checkFns)

abbrev W (s : Source F) := s.world

private theorem checkedLookup {s : Source F} {name : String} {sf : SourceFunction F}
    {p : Generic.Program F} (valid : checkFns s p = true)
    (h : p.sourceFunction? name = some sf) :
    s.program.sourceFunction? name = some sf := by
  unfold Program.sourceFunction? at h ⊢
  cases hsym : (Instance.ofSymbol name).toOption with
  | none => simp [hsym] at h
  | some sym =>
    cases hf : p.findFunction? sym.name with
    | none => simp [hsym, hf] at h
    | some f =>
      have mem : f ∈ p.functions := List.mem_of_find?_eq_some hf
      have hname : f.name = sym.name := by
        have eq := List.find?_some hf
        exact eq_of_beq eq
      have actual := eq_of_beq (List.all_eq_true.mp valid f mem)
      rw [hname] at actual
      simpa only [hsym, hf, actual, bind, Option.bind] using h

private theorem checkedFunctionInv {s : Source F} {name : String} {sf : SourceFunction F}
    {p : Generic.Program F} (valid : checkFns s p = true)
    (hfn : p.sourceFunction? name = some sf)
    (free : ControlLower.hasControl sf.body = false)
    {args : List (SourceValue F)} {calls : List (Call F)} {h h' : Heap F} {r : SourceValue F}
    (ob : ObsFn (W s) name args h r h' calls) :
    ObsExpr (W s) sf.types ((sf.params.map Prod.fst).zip args) sf.body h r h' calls :=
  ObsFn.function_inv (s := s) (checkedLookup valid hfn) free ob

end Ix.Cert.Whir.FixedHopV7FullSound

open Ix.Cert.Aggr.V7Child (checkFns renderPaths target) in
open _root_.MultiStark.V7.FixedHopV7Full (rootEntry withLibraries templateSource) in
run_cmd do
  let (prepared, _) ← Lean.ofExcept (MultiStarkSource.Elab.prepareProgram
    (MultiStark.V7.stripUnusedU8Tables (withLibraries templateSource)) rootEntry)
  let names := [rootEntry, "FixedIxvmKeyV7::verify_batch_fixed",
    "BatchVerifierV7::assert_same_claims", "BatchVerifierV7::assert_same_limbs",
    "FixedHopV7Full::pack_digest64", "Blake2b512::lo32", "Blake2b512::hi32", "UInt8::to_field"]
  let fs := prepared.program.functions.filter fun f => names.contains f.name
  unless fs.length == names.length do throwError "missing fixed-hop verifier functions"
  let prog : Aiur.Generic.Program MultiStark.F := { functions := fs }
  MultiStarkSource.Elab.emitPrepared `Ix.Cert.Whir.FixedHopV7FullSound.Decls prog [] .anonymous
  let ns := "Ix.Cert.Whir.FixedHopV7FullSound."
  letI : Aiur.Generic.Derive.Target MultiStark.F := {target "Hop" with
    program := ns ++ "Decls", source := ns ++ "Decls", obs := ns ++ "Obs"}
  Aiur.Generic.Derive.deriveLookup prog
  let (shared, text) ← Lean.ofExcept (renderPaths "Hop" prog)
  let adapt (s : String) := (((s.replace "Ix.Cert.Aggr.V7Child.HopObs" (ns ++ "Obs")).replace
    "Ix.Cert.Aggr.V7Child.Hop" (ns ++ "Decls")).replace "ctx : Checked" "ctx : Aiur.Generic.Source F").replace
    "ctx.src" "ctx"
  Aiur.Generic.Derive.elabText "fixed-hop names" ((adapt shared).replace "open MultiStark (F)" "open _root_.MultiStark (F)")
  Aiur.Generic.Derive.elabText "fixed-hop paths" ((adapt text).replace "open MultiStark (F)" "open _root_.MultiStark (F)")

namespace Ix.Cert.Whir.FixedHopV7FullSound
open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open _root_.MultiStark (F)
open Ix.Cert.Aggr.V7Child (checkFns)

abbrev Val := SourceValue F
abbrev Calls := List (Call F)

variable {s : Source F} {h h' : Heap F} {v r : Val} {calls : Calls}

private def b (d : ByteArray) (i : Nat) : Val :=
  .field ((d.data.getD i 0).toNat : F)

private def word (d : ByteArray) (i : Nat) : Val :=
  let lo := 4 * (2 * i)
  let hi := 4 * (2 * i + 1)
  .tuple [b d lo, b d (lo + 1), b d (lo + 2), b d (lo + 3),
    b d hi, b d (hi + 1), b d (hi + 2), b d (hi + 3)]

/-- In-memory eight-word digest in byte order. -/
def digest64 (d : ByteArray) : Val :=
  .tuple [word d 0, word d 1, word d 2, word d 3, word d 4, word d 5, word d 6, word d 7]

private def packed (d : ByteArray) (i : Nat) : F :=
  let byte (j : Nat) := (d.data.getD j 0).toNat
  ((byte (4*i) + 256 * byte (4*i + 1) + 65536 * byte (4*i + 2) +
    16777216 * byte (4*i + 3) : Nat) : F)

private theorem castByte (checked : checkFns s Decls.program = true)
    (run : ObsFn (W s) "UInt8::to_field" [v] h r h' calls) : r = v ∧ h' = h := by
  obtain ⟨ret, same, _⟩ := Obs.«UInt8::to_field».obs checked run
  exact ⟨ret, same⟩

private theorem lo32 (d : ByteArray) (i : Nat)
    (checked : checkFns s Decls.program = true)
    (run : ObsFn (W s) "Blake2b512::lo32" [word d i] h r h' calls) :
    r = .field (packed d (2 * i)) ∧ h' = h := by
  cases Obs.«Blake2b512::lo32».obs checked run
  rename_i p0 b0 p1 b1 m1 a1 p2 b2 m2 a2 p3 b3 m3 a3 trace
  cases p0
  obtain ⟨rfl, rfl⟩ := castByte checked b0
  cases p1
  obtain ⟨rfl, rfl⟩ := castByte checked b1
  cases m1
  cases a1
  cases p2
  obtain ⟨rfl, rfl⟩ := castByte checked b2
  cases m2
  cases a2
  cases p3
  obtain ⟨rfl, rfl⟩ := castByte checked b3
  cases m3
  cases a3
  refine ⟨?_, rfl⟩
  simp [packed]

private theorem hi32 (d : ByteArray) (i : Nat)
    (checked : checkFns s Decls.program = true)
    (run : ObsFn (W s) "Blake2b512::hi32" [word d i] h r h' calls) :
    r = .field (packed d (2 * i + 1)) ∧ h' = h := by
  cases Obs.«Blake2b512::hi32».obs checked run
  rename_i p0 b0 p1 b1 m1 a1 p2 b2 m2 a2 p3 b3 m3 a3 trace
  cases p0
  obtain ⟨rfl, rfl⟩ := castByte checked b0
  cases p1
  obtain ⟨rfl, rfl⟩ := castByte checked b1
  cases m1
  cases a1
  cases p2
  obtain ⟨rfl, rfl⟩ := castByte checked b2
  cases m2
  cases a2
  cases p3
  obtain ⟨rfl, rfl⟩ := castByte checked b3
  cases m3
  cases a3
  refine ⟨?_, rfl⟩
  simp [packed]

/-- The circuit's eight low and eight high projections, in order,
are precisely the sixteen host limbs. -/
theorem pack_digest64 (d : ByteArray)
    (checked : checkFns s Decls.program = true)
    (run : ObsFn (W s) "FixedHopV7Full::pack_digest64" [digest64 d] h r h' calls) :
    r = IxVM.Refinement.digestValue (IxVM.Refinement.packDigest ⟨d⟩) ∧ h' = h := by
  cases Obs.«FixedHopV7Full::pack_digest64».obs checked run
  rename_i p0 c0 p1 c1 p2 c2 p3 c3 p4 c4 p5 c5 p6 c6 p7 c7 p8 c8 p9 c9 p10 c10 p11 c11 p12 c12 p13 c13 p14 c14 p15 c15 result trace
  cases p0
  obtain ⟨rfl, rfl⟩ := lo32 d 0 checked c0
  cases p1
  obtain ⟨rfl, rfl⟩ := hi32 d 0 checked c1
  cases p2
  obtain ⟨rfl, rfl⟩ := lo32 d 1 checked c2
  cases p3
  obtain ⟨rfl, rfl⟩ := hi32 d 1 checked c3
  cases p4
  obtain ⟨rfl, rfl⟩ := lo32 d 2 checked c4
  cases p5
  obtain ⟨rfl, rfl⟩ := hi32 d 2 checked c5
  cases p6
  obtain ⟨rfl, rfl⟩ := lo32 d 3 checked c6
  cases p7
  obtain ⟨rfl, rfl⟩ := hi32 d 3 checked c7
  cases p8
  obtain ⟨rfl, rfl⟩ := lo32 d 4 checked c8
  cases p9
  obtain ⟨rfl, rfl⟩ := hi32 d 4 checked c9
  cases p10
  obtain ⟨rfl, rfl⟩ := lo32 d 5 checked c10
  cases p11
  obtain ⟨rfl, rfl⟩ := hi32 d 5 checked c11
  cases p12
  obtain ⟨rfl, rfl⟩ := lo32 d 6 checked c12
  cases p13
  obtain ⟨rfl, rfl⟩ := hi32 d 6 checked c13
  cases p14
  obtain ⟨rfl, rfl⟩ := lo32 d 7 checked c14
  cases p15
  obtain ⟨rfl, rfl⟩ := hi32 d 7 checked c15
  subst_vars
  exact ⟨rfl, rfl⟩

/-- The entry body consumes a whole claims stream, checks the sixteen
packed limbs, constrains the batch end offset, checks one header and
compares the claims returned by the fixed verifier. -/
def RootChecks (s : Source F) (input : Val) (h : Heap F) (calls : Calls) (hash : Val) : Prop :=
  ∃ cidx clen bytes claims rest flat init idx len stop headers messages proofs pinned found
      h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀,
    let batch : Val := Value.construct "ProofDeserializeV7::BatchV7" "Mk" [headers, messages, proofs, pinned]
    ObsFn (W s) "StarkIO::read_byte_stream" [.field 2, cidx, clen] h bytes h₁ c₁ ∧
    ObsFn (W s) "BatchVerifierV7::read_claims" [bytes] h₁ (.tuple [claims, rest]) h₂ c₂ ∧
    loadValue h₂ rest = .ok (.construct Obs.Names.«Lists::Node<Field>» "Nil" []) ∧
    ObsFn (W s) "FixedHopV7Full::flatten_claims" [claims] h₂ flat h₃ c₃ ∧
    ObsFn (W s) "TranscriptV7::init_v7_vk" [] h₃ init h₄ c₄ ∧
    ObsFn (W s) "ChallengerV7::hash_stream" [init, flat] h₄ hash h₅ c₅ ∧
    ObsFn (W s) "FixedHopV7Full::pack_digest64" [hash] h₅ input h₆ c₆ ∧
    ObsFn (W s) "ProofDeserializeV7::read_batch" [idx] h₆ (.tuple [batch, stop]) h₇ c₇ ∧
    evalBinOp .add idx len = .ok stop ∧
    ObsFn (W s) Obs.Names.«Lists::length<ProofDeserializeV7::ShardHeaderV7>» [headers]
      h₇ (.field 1) h₈ c₈ ∧
    ObsFn (W s) "FixedIxvmKeyV7::verify_batch_fixed" [batch] h₈ found h₉ c₉ ∧
    Obs.«FixedIxvmKeyV7::verify_batch_fixed».Path s batch h₈ found h₉ c₉ ∧
    ObsFn (W s) "BatchVerifierV7::assert_same_claims" [found, claims] h₉ (.field 1) h₁₀ c₁₀ ∧
    (⟨"FixedHopV7Full::pack_digest64", [hash], h₅⟩ : Call F) ∈ calls

theorem root_checks (checked : checkFns s Decls.program = true)
    (run : ObsFn (W s) _root_.MultiStark.V7.FixedHopV7Full.rootEntry [v] h r h' calls) :
    ∃ hash, RootChecks s v h calls hash := by
  cases Obs.«FixedHopV7Full::verify_root».obs checked run
  case n0 =>
    rename_i read parse done flat init hash pack words _ _ body add stop count one fixed same success carrier trace
    subst_vars
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, read, parse, done, flat, init, hash, pack, body, add,
      count, fixed, Obs.«FixedIxvmKeyV7::verify_batch_fixed».obs checked fixed, same, by simp⟩
  case other =>
    rename_i read parse done flat init hash pack words _ _ body add stop count one fixed same success _ _ _ trace
    subst_vars
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, read, parse, done, flat, init, hash, pack, body, add,
      count, fixed, Obs.«FixedIxvmKeyV7::verify_batch_fixed».obs checked fixed, same, by simp⟩

open _root_.MultiStark.V7.FixedHopV7Full (programWithInnerVk rootEntry)
open Cryptix.CertiFRI.P3 (Goldilocks Digest64)
open Cryptix.CertiFRI.P3.Wire (decodeClaims)
open Ix.Cert.MultiStark (baseToFp)
open Ix.Cert.MultiStark.V7PureVerifier (v7ClaimDigest64)
open Ix.Cert.IxVMBridge.WhirDispatch (accepted_narrow_root narrowWords narrow_payload)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open Ix.Cli.PureStarkVerifier (aggrClaimsBytes)
open IxVM.Refinement (packDigest digestValue packDigest_inj)

/-- Reuse the fixed-key exporter's preparation up to the source semantics.
The equality check is on the declarations of this actual prepared source. -/
def checkedSource (innerVk : ByteArray) : Except String (Source F) := do
  let p ← programWithInnerVk innerVk
  let prepared ← Modules.prepareWithKey ZMod.val p [rootEntry]
  let src := prepared.environment.source
  if checkFns src Decls.program then return src
  else throw "fixed-hop verifier declaration mismatch"

private theorem source_checked {innerVk : ByteArray} (ok : checkedSource innerVk = .ok s) :
    checkFns s Decls.program = true := by
  unfold checkedSource at ok
  cases hp : programWithInnerVk innerVk with
  | error e => simp [hp, bind, Except.bind] at ok
  | ok p =>
    cases hd : Modules.prepareWithKey ZMod.val p [rootEntry] with
    | error e => simp [hp, hd, bind, Except.bind] at ok
    | ok result =>
      cases test : checkFns result.environment.source Decls.program <;>
        simp [hp, hd, test, bind, Except.bind, pure, Except.pure, throw, throwThe,
          MonadExceptOf.throw] at ok
      exact ok ▸ test

/-- Read the actual input of the packer from a supplied execution trace.
The comparison uses the unpacked eight words and makes no reference to
the expected wire, hash function or public limbs. -/
def recorded (calls : Calls) (d : ByteArray) : Bool :=
  d.size == 64 &&
  calls.any (fun c => c.name == "FixedHopV7Full::pack_digest64") &&
  calls.all fun c =>
    if c.name == "FixedHopV7Full::pack_digest64" then c.args == [digest64 d] else true

def payload (row : Array Goldilocks) : Val :=
  .tuple ((((row.toList.drop 1).take 16).map baseToFp).map Value.field)

private theorem payload_eq (d : ByteArray) :
    payload ((narrowWords d).map Goldilocks.ofNat).toArray =
      digestValue (packDigest ⟨d⟩) := by
  simp only [payload, narrow_payload, digestValue, List.map_ofFn,
    Function.comp_def]

private theorem packed_injective {d e : ByteArray} (ds : d.size = 64) (es : e.size = 64)
    (eq : digestValue (packDigest ⟨d⟩) = digestValue (packDigest ⟨e⟩)) : d = e := by
  have fields : (fun i => (Value.field (packDigest ⟨d⟩ i) : Val)) =
      (fun i => Value.field (packDigest ⟨e⟩ i)) := List.ofFn_injective (Value.tuple.inj eq)
  exact congrArg Address.hash (packDigest_inj (a := ⟨d⟩) (b := ⟨e⟩) ds es
    (funext fun i => Value.field.inj (congrFun fields i)))

private theorem recorded_root {d : ByteArray} (checked : checkFns s Decls.program = true)
    (run : ObsFn (W s) rootEntry [v] h r h' calls) (observed : recorded calls d = true) :
    RootChecks s v h calls (digest64 d) ∧ v = digestValue (packDigest ⟨d⟩) ∧ d.size = 64 := by
  obtain ⟨hash, path⟩ := root_checks checked run
  have saved := path
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, pack, _, _, _, _, _, _, mem⟩ := path
  simp only [recorded, Bool.and_eq_true, beq_iff_eq] at observed
  have arg := List.all_eq_true.mp observed.2 _ mem
  have eq : hash = digest64 d := by simpa using arg
  subst hash
  exact ⟨saved, (pack_digest64 d checked pack).1, observed.1.1⟩

/-- An observed execution on the narrow public row binds the eight
unpacked words at the hash call to the complete claim digest of the
installed host wire. The observation, key preparation and header check
are all required. This conclusion does not assert correctness of the
hash implementation or acceptance of the inner proof. -/
theorem root_wire {vk env allowed statement narrow innerVk d : ByteArray} {idx : Nat}
    {hdr : WhirEnvelopeHeaderV2} {outer : Array Goldilocks}
    (prepared : checkedSource innerVk = .ok s)
    (hn : v7Backend.hop25NarrowClaimsBytes 1 (aggrClaimsBytes allowed idx statement) = .ok narrow)
    (ok : v7Backend.verifyWhirV2Envelope vk narrow env = .ok hdr)
    (row : decodeClaims narrow = some #[outer])
    (run : ObsFn (W s) rootEntry [payload outer] [] (.tuple []) h' calls)
    (observed : recorded calls d = true) :
    ∃ claim, decodeClaims (aggrClaimsBytes allowed idx statement) = some #[claim] ∧
      claim.toList.map baseToFp = Ix.Cert.IxVMBridge.aggrClaimFp idx
        (packDigest (Address.b2m16 allowed)) (packDigest (Address.b2m16 statement)) ∧
      hdr.claimDigest64.toBytes = v7ClaimDigest64 #[outer] ∧
      RootChecks s (payload outer) [] calls (digest64 d) ∧ d = v7ClaimDigest64 #[claim] := by
  obtain ⟨claim, wire, words, narrowRow, digest⟩ := accepted_narrow_root hn ok
  have eq : outer = ((narrowWords (v7ClaimDigest64 #[claim])).map Goldilocks.ofNat).toArray := by
    simpa using row.symm.trans narrowRow
  subst outer
  obtain ⟨path, packedEq, size⟩ := recorded_root (source_checked prepared) run observed
  exact ⟨claim, wire, words, digest, path, packed_injective size (Digest64.toBytes_size _)
    (packedEq.symm.trans (payload_eq _))⟩

/-- For a single observed packer call, recording its input requires both
the full byte length and the exact tuple. A missing call fails closed. -/
theorem recorded_single (d : ByteArray) (arg : Val) (heap : Heap F) :
    (recorded [⟨"FixedHopV7Full::pack_digest64", [arg], heap⟩] d = true ↔
      d.size = 64 ∧ arg = digest64 d) ∧ recorded [] d = false := by
  simp [recorded]

/-- info: 'Ix.Cert.Whir.FixedHopV7FullSound.recorded_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms recorded_single

/-- info: 'Ix.Cert.Whir.FixedHopV7FullSound.root_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms root_wire

/-- info: 'Ix.Cert.Whir.FixedHopV7FullSound.pack_digest64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pack_digest64

/-- info: 'Ix.Cert.Whir.FixedHopV7FullSound.root_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms root_checks

end Ix.Cert.Whir.FixedHopV7FullSound
