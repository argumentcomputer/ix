import Ix.Cert.Whir.SingleDigestAuditLimits

/-! # Direct envelope decisions as bounded online query programs

The decision tree is assembled from the bytes before any table is supplied.
Its first two calls on success address the framed claim and the graph. The
remaining calls run the actual shared challenges and per-shard jobs. A
separate proof places a cap on this tree for arbitrary answer sequences.
The pure verifier checks the observed answers. Rejected inputs can have a
different query sequence than a short-circuiting verifier. No deployment
limit or guard changes.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest.Footprint.Online

open Cryptix.CertiFRI Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 (Goldilocks GoldilocksExt5 Digest64)
open Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.P3.Wire.Decoder
open Cryptix.CertiFRI.P3.V7 (Blake2bDomain)
open Cryptix.CertiFRI.Oracle (OracleComp)
open Ix.Cert.MultiStark.V7PureVerifier (ixV7RomPolicy)
open private read_header from Ix.Cert.Whir.SingleDigestExecution
open _root_.MultiStark.V7.PureVerifierV7
open private decodeV7KeyReader decodeV7ZkKeyReader validateV7Circuit
  v7VkDigestPreimage digest64Dec keyCommit64Dec from MultiStark.Modules.V7.PureVerifierV7

variable {A B : Type}

/-- A decoder for the graph message agrees with the production key reader
whenever the latter succeeds, even on a different table at all other inputs. -/
private def Locates (p : Decoder ByteArray) (read : (ByteArray → Digest64) → Decoder A) : Prop :=
  ∀ f bytes k, (read f).runList bytes = some k →
    ∃ msg, p.runList bytes = some msg ∧
      ∀ g, g msg = f msg → (read g).runList bytes = some k

private theorem advance (p : Decoder B) {a : B → Decoder ByteArray}
    {read : (ByteArray → Digest64) → B → Decoder A}
    (step : ∀ v, Locates (a v) (fun f => read f v)) :
    Locates (p >>= a) (fun f => p >>= read f) := by
  intro f bytes k h
  cases hv : p bytes with
  | none => simp [bind, Decoder.bind, Decoder.runList, hv] at h
  | some pair =>
    obtain ⟨v, rest⟩ := pair
    have move {T : Type} (next : B → Decoder T) :
        (p >>= next).runList bytes = (next v).runList rest := by
      simp [bind, Decoder.bind, Decoder.runList, hv]
    obtain ⟨msg, hm, stable⟩ := step v f rest k ((move _).symm ▸ h)
    exact ⟨msg, (move _).trans hm, fun g same => (move _).trans (stable g same)⟩

private theorem graph (k : A) (d : Digest64) (msg : ByteArray) (p q : Bool) :
    Locates (pure msg) (fun f => do
      Decoder.ensure (f msg == d && p)
      Decoder.ensure q
      pure k) := by
  intro f bytes v h
  have guard : (f msg == d && p) = true := by
    by_contra bad
    simp only [bind, Decoder.runList, Decoder.bind, Decoder.ensure, bad, ↓reduceIte] at h
    cases h
  have ok : q = true := by
    by_contra bad
    simp only [bind, Decoder.runList, Decoder.bind, Decoder.ensure, guard, bad, ↓reduceIte] at h
    cases h
  cases bytes <;> simp only [bind, Decoder.runList, Decoder.bind, Decoder.ensure, guard, ok,
    ↓reduceIte, pure, Decoder.pure, Option.some.injEq] at h
  · subst v
    refine ⟨msg, rfl, fun g same => ?_⟩
    simp only [bind, Decoder.runList, Decoder.bind, Decoder.ensure, same, guard, ok,
      ↓reduceIte, pure, Decoder.pure]
  · cases h

private def plainMessage : Decoder ByteArray := do
    let version ← u16; ensure (version == 8)
    let extDeg ← u16; ensure (extDeg == 5)
    let batching ← u16; ensure (batching == 1)
    let _ ← digest64Dec
    let logBlowup ← u16
    let capHeight ← u16
    let logFinalPolyLen ← u16
    let maxLogArity ← u16
    let numQueries ← u16
    let commitPowBits ← u16
    let queryPowBits ← u16
    let pinning ← u16
    let fri : FriParams := {
      logBlowup, logFinalPolyLen, maxLogArity, numQueries, commitPowBits, queryPowBits
    }
    let maxLogDeg := v7MaxLogDegree logBlowup false
    ensure (capHeight == 0 && pinning == 1 && maxLogDeg > 0
      && commitPowBits ≤ maxPowBits && queryPowBits ≤ maxPowBits
      && meetsCdhz25FloorFri capHeight fri)
    let n ← u16
    ensure (n > 0)
    let circuits ← many keyCircuit n
    let _ ← keyCommit64Dec
    let _ ← many prepIndex n
    match circuits.mapM (validateV7Circuit logBlowup false) with
    | none => fail
    | some userMax =>
      pure (v7VkDigestPreimage circuits userMax)

private theorem plain_locates :
    Locates plainMessage (decodeV7KeyReader ixV7RomPolicy) := by
  unfold plainMessage decodeV7KeyReader
  repeat' (apply advance; intro)
  split <;> rename_i h <;> simp only [h]
  · intro f bs k invalid
    cases invalid
  · apply graph

private def hiddenMessage : Decoder ByteArray := do
    let version ← u16; ensure (version == 9)
    let extDeg ← u16; ensure (extDeg == 5)
    let batching ← u16; ensure (batching == 1)
    let _ ← digest64Dec
    let logBlowup ← u16
    let capHeight ← u16
    let logFinalPolyLen ← u16
    let maxLogArity ← u16
    let numQueries ← u16
    let commitPowBits ← u16
    let queryPowBits ← u16
    let pinning ← u16
    let fixedOuterShape ← u16
    let randomizerWidth ← u16
    let minLogDegree ← u16
    let fri : FriParams := {
      logBlowup, logFinalPolyLen, maxLogArity, numQueries, commitPowBits, queryPowBits
    }
    let maxLogDeg := v7MaxLogDegree logBlowup true
    ensure (capHeight == 0 && pinning == 1 && fixedOuterShape == 1
      && 8 ≤ randomizerWidth && maxLogDeg > 0
      && minLogDegree ≤ maxLogDeg
      && commitPowBits ≤ maxPowBits && queryPowBits ≤ maxPowBits
      && meetsCdhz25FloorFri capHeight fri
      && v7ZkMinLogDegreeOk numQueries maxLogArity minLogDegree)
    let n ← u16
    ensure (n > 0)
    let circuits ← many keyCircuit n
    let _ ← keyCommit64Dec
    let _ ← many prepIndex n
    match circuits.mapM (validateV7Circuit logBlowup true) with
    | none => fail
    | some userMax =>
      pure (v7VkDigestPreimage circuits userMax)

private theorem hidden_locates :
    Locates hiddenMessage (decodeV7ZkKeyReader ixV7RomPolicy) := by
  unfold hiddenMessage decodeV7ZkKeyReader
  repeat' (apply advance; intro)
  split <;> rename_i h <;> simp only [h]
  · intro f bs k invalid
    cases invalid
  · apply graph

private def each (step : A → Job B) : List A → Job Unit
  | [] => .pure ()
  | x :: xs => (step x).bind fun _ => each step xs

private theorem calls_each (H : Oracle) (step : A → Job B) (xs : List A) :
    calls H (each step xs) = xs.flatMap fun x => calls H (step x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [each, calls_bind, ih, List.flatMap_cons]

private def batch {P : Type} (init : Job State) (sys : System Goldilocks Digest64)
    (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P) (step : Batch.Step P) :
    Job Unit :=
  (Batch.prefixJob init sys pb).bind fun ctx =>
    each (fun (pair, i) => step ctx (pb.pinned.getD i #[]) i pair.2)
      (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx

private theorem calls_batch {P : Type} (H : Oracle) (init : Job State)
    (sys : System Goldilocks Digest64)
    (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P) (step : Batch.Step P) :
    calls H (batch init sys pb step) = Batch.records H init sys pb step := by
  rw [batch, calls_bind, calls_each]
  rfl

private def plain (body : ByteArray) (k : DecodedV7Key) : Job Unit :=
  match decodeV7ProofBytes body with
  | none => .pure ()
  | some pb => batch (beginBatchJob k) k.sys pb (Batch.plainJob k)

private def hidden (body : ByteArray) (k : DecodedV7ZkKey) : Job Unit :=
  match decodeV7ZkProofBytes body with
  | none => .pure ()
  | some pb => batch (beginZkBatchJob k) k.sys pb (Batch.hiddenJob k)

private theorem calls_plain (H : Oracle) (body : ByteArray) (k : DecodedV7Key) :
    calls H (plain body k) = checkCalls H k body := by
  unfold plain checkCalls
  cases decodeV7ProofBytes body with
  | none => rfl
  | some pb => exact calls_batch _ _ _ _ _

private theorem calls_hidden (H : Oracle) (body : ByteArray) (k : DecodedV7ZkKey) :
    calls H (hidden body k) = checkZkCalls H k body := by
  unfold hidden checkZkCalls
  cases decodeV7ZkProofBytes body with
  | none => rfl
  | some pb => exact calls_batch _ _ _ _ _

/-- Query the address determined by the bytes. Its single answer is supplied to
the full deployed key reader, which validates the binding before the batch. -/
private def probe (d : Blake2bDomain) (p : Decoder ByteArray)
    (read : (ByteArray → Digest64) → Decoder A) (step : A → Job Unit)
    (vk wire : ByteArray) : Job Unit :=
  .queryBind (query .v7Claim wire) fun _ =>
    match p.run vk with
    | none => .pure ()
    | some msg => .queryBind (query d msg) fun digest =>
      match (read fun _ => digest).run vk with
      | none => .pure ()
      | some k => step k

variable {H : Oracle} {zk : Bool} {vk wire env : ByteArray}

private theorem calls_probe (d : Blake2bDomain) {p : Decoder ByteArray}
    {read : (ByteArray → Digest64) → Decoder A} (step : A → Job Unit)
    (loc : Locates p read) {k : A} {rows : Array (Array Goldilocks)}
    (framed : wire = encodeClaims rows)
    (key : (read fun m => H (query d m)).run vk = some k) :
    ∃ msg, calls H (probe d p read step vk wire) =
        headerCalls H d wire msg ++ calls H (step k) ∧
      ∀ G, Agrees G (headerCalls H d wire msg) →
        ((read fun m => G (query d m)).run vk, Direct.digest G rows) =
          ((read fun m => H (query d m)).run vk, Direct.digest H rows) := by
  obtain ⟨msg, found, stable⟩ := loc (fun m => H (query d m)) vk.data.toList k key
  have msgEq : p.run vk = some msg := found
  have atKey : (read (fun _ => H (query d msg))).run vk = some k := stable _ rfl
  refine ⟨msg, ?_, ?_⟩
  · simp only [probe, calls, msgEq, atKey, headerCalls, List.cons_append, List.nil_append]
  · intro G agree
    have kg : (read fun m => G (query d m)).run vk = some k :=
      stable _ (agree _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have cd : G (query .v7Claim wire) = H (query .v7Claim wire) := agree _ List.mem_cons_self
    rw [kg, key, Direct.digest, Direct.digest, ← framed, cd]

/-- Generate the actual batch query sequence from the first two answers,
the decoded proof and each earlier sampler result. -/
def plan (zk : Bool) (vk wire env : ByteArray) : Job Unit :=
  if zk then probe .v7ZkVerifyingKey hiddenMessage (decodeV7ZkKeyReader ixV7RomPolicy)
    (hidden (env.extract 141 env.size)) vk wire
  else probe .v7VerifyingKey plainMessage (decodeV7KeyReader ixV7RomPolicy)
    (plain (env.extract 141 env.size)) vk wire

/-- On success the online sequence has exactly the two verified header
addresses and the actual dynamic body. The same transcript replays the
verifier and is bounded by its byte-specific cost. -/
theorem plan_success (ok : Direct.verify H zk vk wire env = .ok ()) :
    let log := calls H (plan zk vk wire env)
    Covers H (fun G => Direct.verify G zk vk wire env) log ∧
      log.length ≤ envelopeCost zk vk env := by
  obtain ⟨_, _, _, _, rows, decoded, framed, _, mode⟩ := Direct.accepted ok
  cases zk with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at mode
    obtain ⟨k, key, head, body⟩ := mode
    have floor : meetsCdhz25FloorFri 0 k.sys.fri = true :=
      (Direct.accepted_floor ok : ∀ a, Direct.key H vk = some a →
        meetsCdhz25FloorFri 0 a.sys.fri = true) k key
    obtain ⟨msg, logs, header⟩ := calls_probe .v7VerifyingKey
      (plain (env.extract 141 env.size)) plain_locates (H := H) (vk := vk) (k := k) framed key
    simp only [plan, Bool.false_eq_true, ↓reduceIte, logs, calls_plain]
    constructor
    · refine ⟨?_, ?_⟩
      · rw [← calls_plain, ← logs]
        exact valid H _
      · intro G agree
        exact transparent_join decoded key
          (header G fun e he => agree e (List.mem_append_left _ he))
          ((covers_check floor body).2 G fun e he => agree e (List.mem_append_right _ he))
    · obtain ⟨_, _, _, stable⟩ := key_read key
      have fixed := stable (fun _ => k.vkDigest64) rfl
      simp only [headerCalls, List.length_append, List.length_cons, List.length_nil,
        envelopeCost, Bool.false_eq_true, ↓reduceIte, head, read_header,
        Option.getD_some, fixed]
      exact Nat.add_le_add_left (bound_check H k _ floor) 2
  | true =>
    simp only [↓reduceIte] at mode
    obtain ⟨k, key, head, body⟩ := mode
    have floor : meetsCdhz25FloorFri 0 k.sys.fri = true :=
      (Direct.accepted_floor ok : ∀ a, Direct.zkKey H vk = some a →
        meetsCdhz25FloorFri 0 a.sys.fri = true) k key
    obtain ⟨msg, logs, header⟩ := calls_probe .v7ZkVerifyingKey
      (hidden (env.extract 141 env.size)) hidden_locates (H := H) (vk := vk) (k := k) framed key
    simp only [plan, ↓reduceIte, logs, calls_hidden]
    constructor
    · refine ⟨?_, ?_⟩
      · rw [← calls_hidden, ← logs]
        exact valid H _
      · intro G agree
        exact hiding_join decoded key
          (header G fun e he => agree e (List.mem_append_left _ he))
          ((covers_checkZk floor body).2 G fun e he => agree e (List.mem_append_right _ he))
    · obtain ⟨_, _, _, stable⟩ := zk_key_read key
      have fixed := stable (fun _ => k.vkDigest64) rfl
      simp only [headerCalls, List.length_append, List.length_cons, List.length_nil,
        envelopeCost, ↓reduceIte, head, read_header,
        Option.getD_some, fixed]
      exact Nat.add_le_add_left (bound_checkZk H k _ floor) 2

/-- Record each answer online. Repeated calls are retained. -/
private def collect : Job A → Job (List Entry)
  | .pure _ => .pure []
  | .queryBind x k => .queryBind x fun y =>
    (collect (k y)).bind fun tail => .pure ((x, y) :: tail)

private theorem run_collect (c : Job A) (H : Oracle) :
    (collect c).run H = calls H c := by
  induction c with
  | pure _ => rfl
  | queryBind x k ih =>
    simp only [collect, OracleComp.run_queryBind, OracleComp.run_bind, OracleComp.run_pure,
      calls, ih]

private theorem calls_collect (c : Job A) (H : Oracle) :
    calls H (collect c) = calls H c := by
  induction c with
  | pure _ => rfl
  | queryBind x k ih =>
    simp only [collect, calls, calls_bind, ih, List.append_nil]

/-- A total function on addresses for the pure verifier. Only the finite
list comes from the oracle. We prove independence of the entire remainder. -/
private def table (rest : Oracle) : List Entry → Oracle
  | [] => rest
  | (q, a) :: entries => fun x => if x = q then a else table rest entries x

private theorem table_agrees (rest : Oracle) {entries : List Entry} (h : Agrees H entries) :
    Agrees (table rest entries) entries := by
  induction entries with
  | nil => simp [Agrees]
  | cons e entries ih =>
    obtain ⟨q,a⟩ := e
    intro x mem
    simp only [table]
    split
    · rename_i eq
      have answer : H q = a := h _ List.mem_cons_self
      rw [← answer, ← eq]
      exact h x mem
    · rename_i ne
      rcases List.mem_cons.mp mem with same | tail
      · exact (ne (congrArg Prod.fst same)).elim
      · exact ih (fun e he => h e (List.mem_cons_of_mem _ he)) x tail

def accepted : Except String Unit → Bool
  | .ok _ => true
  | .error _ => false

theorem accepted_iff {result : Except String Unit} :
    accepted result = true ↔ result = .ok () := by
  cases result <;> simp [accepted]

/-- Evaluate the unmodified production guards on a finite record. If such
a table accepts, replay of the same plan recovers the *same* record and
transports acceptance back to the actual table. This proves both directions,
including inputs which fail a guard or cannot even be decoded. -/
private theorem evaluate (rest : Oracle) (H : Oracle) (zk : Bool) (vk wire env : ByteArray) :
    let log := calls H (plan zk vk wire env)
    accepted (Direct.verify (table rest log) zk vk wire env) =
      accepted (Direct.verify H zk vk wire env) := by
  let c := plan zk vk wire env
  let T := table rest (calls H c)
  have h : Agrees T (calls H c) := table_agrees rest (valid H c)
  have identical : calls T c = calls H c := (replay c h).2
  apply Bool.eq_iff_iff.mpr
  rw [accepted_iff, accepted_iff]
  constructor
  · intro ok
    have original : Agrees H (calls T c) := identical.symm ▸ valid H c
    exact ((plan_success ok).1.2 H original).trans ok
  · intro ok
    exact ((plan_success ok).1.2 T h).trans ok

private def raw (rest : Oracle) (zk : Bool) (vk wire env : ByteArray) : Job Bool :=
  (collect (plan zk vk wire env)).bind fun log =>
    .pure (accepted (Direct.verify (table rest log) zk vk wire env))

private theorem run_raw (rest H : Oracle) (zk : Bool) (vk wire env : ByteArray) :
    (raw rest zk vk wire env).run H = accepted (Direct.verify H zk vk wire env) := by
  rw [raw, OracleComp.run_bind, OracleComp.run_pure, run_collect]
  exact evaluate rest H zk vk wire env

private theorem calls_raw (rest H : Oracle) (zk : Bool) (vk wire env : ByteArray) :
    calls H (raw rest zk vk wire env) = calls H (plan zk vk wire env) := by
  rw [raw, calls_bind, calls_collect, calls, List.append_nil]

/-- Fuel limits the proof program even on inconsistent sequences of answers.
Failure at the limit cannot remove an accepted deployed input. -/
private def limit : Job Bool → Nat → Job Bool
  | .pure x, _ => .pure x
  | .queryBind _ _, 0 => .pure false
  | .queryBind x k, n+1 => .queryBind x fun y => limit (k y) n

private theorem bound_limit (c : Job Bool) (n : Nat) : (limit c n).QueryBound n := by
  induction c generalizing n with
  | pure _ => exact OracleComp.queryBound_pure _ _
  | queryBind x k ih =>
    cases n with
    | zero => exact OracleComp.queryBound_pure _ _
    | succ n => exact fun y => ih y n

private theorem run_limit (c : Job Bool) (H : Oracle) (n : Nat) :
    (limit c n).run H = true ↔ c.run H = true ∧ (calls H c).length ≤ n := by
  induction c generalizing n with
  | pure _ => simp [limit, calls]
  | queryBind x k ih =>
    cases n with
    | zero => simp [limit, calls]
    | succ n =>
      simp only [limit, calls, OracleComp.run_queryBind, ih, List.length_cons,
        Nat.succ_le_succ_iff]

private theorem calls_limit (c : Job Bool) (H : Oracle) (n : Nat)
    (small : (calls H c).length ≤ n) : calls H (limit c n) = calls H c := by
  induction c generalizing n with
  | pure _ => rfl
  | queryBind x k ih =>
    cases n with
    | zero => simp [calls] at small
    | succ n =>
      rw [limit, calls, calls, ih _ n (Nat.le_of_succ_le_succ small)]

/-- The complete header is 141 bytes. Check both deployed size limits
before reading the two-byte query count or running any decoder. -/
def inRange (env : ByteArray) : Bool :=
  decide (141 ≤ env.size ∧ env.size ≤ 141 + MAX_PROOF_BYTES)

private theorem accepted_size (ok : Direct.verify H zk vk wire env = .ok ()) :
    inRange env = true :=
  decide_eq_true ⟨(Direct.accepted ok).1, (Direct.accepted ok).2.1⟩

def budget (env : ByteArray) : Nat :=
  if inRange env then Limits.envelope (Limits.queries env) else 0

theorem budget_upper (env : ByteArray) : budget env ≤ Limits.envelope 65535 := by
  unfold budget
  split
  · exact Limits.upper env
  · exact Nat.zero_le _

/-- A direct decision program, chosen before any answers are known. The
assignment outside the finite record can be any function fixed in advance.
The theorem run_with_remainder proves independence from that assignment. -/
def withRemainder (rest : Oracle) (zk : Bool) (vk wire env : ByteArray) : Job Bool :=
  if inRange env then limit (raw rest zk vk wire env) (budget env)
  else .pure false

private theorem enough (ok : Direct.verify H zk vk wire env = .ok ()) :
    (calls H (plan zk vk wire env)).length ≤ budget env := by
  rw [budget, ite_eq_left (accepted_size ok)]
  exact (plan_success ok).2.trans (Limits.accepted_cost ok)

theorem run_with_remainder (rest H : Oracle) (zk : Bool) (vk wire env : ByteArray) :
    (withRemainder rest zk vk wire env).run H = accepted (Direct.verify H zk vk wire env) := by
  unfold withRemainder
  split
  · apply Bool.eq_iff_iff.mpr
    rw [run_limit, run_raw, calls_raw, accepted_iff]
    exact ⟨And.left, fun ok => ⟨ok, enough ok⟩⟩
  · rename_i bad
    rw [OracleComp.run_pure]
    exact (Bool.eq_false_iff.mpr fun good => bad (accepted_size (accepted_iff.mp good))).symm

/-- Both F9 00 and F9 02. No table is required to construct the program. -/
def job (zk : Bool) (vk wire env : ByteArray) : Job Bool :=
  withRemainder (fun _ => default) zk vk wire env

/-- Decision equality for all byte strings and all oracles. The Boolean
result preserves acceptance and rejection, without error strings. -/
theorem run_job (H : Oracle) (zk : Bool) (vk wire env : ByteArray) :
    (job zk vk wire env).run H = accepted (Direct.verify H zk vk wire env) :=
  run_with_remainder _ _ _ _ _ _

theorem job_iff :
    (job zk vk wire env).run H = true ↔ Direct.verify H zk vk wire env = .ok () := by
  rw [run_job, accepted_iff]

theorem bound_job (zk : Bool) (vk wire env : ByteArray) :
    (job zk vk wire env).QueryBound (budget env) := by
  unfold job withRemainder
  split
  · exact bound_limit _ _
  · exact OracleComp.queryBound_pure _ _

theorem uniform (zk : Bool) (vk wire env : ByteArray) :
    (job zk vk wire env).QueryBound (Limits.envelope 65535) :=
  (bound_job zk vk wire env).mono (budget_upper _)

theorem success_log (ok : Direct.verify H zk vk wire env = .ok ()) :
    calls H (job zk vk wire env) = calls H (plan zk vk wire env) := by
  rw [job, withRemainder, ite_eq_left (accepted_size ok), calls_limit, calls_raw]
  rw [calls_raw]
  exact enough ok

/-- Rejection may stop the proof job at its limit. Even then the
record suffices to decide the verifier on every agreeing table. -/
theorem recorded (H : Oracle) (zk : Bool) (vk wire env : ByteArray) :
    let log := calls H (job zk vk wire env)
    Covers H (fun G => accepted (Direct.verify G zk vk wire env)) log ∧
      log.length ≤ budget env ∧ log.length < 2 ^ 40 := by
  have n : (calls H (job zk vk wire env)).length ≤ budget env := length_le (bound_job _ _ _ _)
  exact ⟨covers H _ (fun G => run_job G zk vk wire env), n,
    lt_of_le_of_lt (n.trans (budget_upper _)) Limits.uniform⟩

theorem installed (zk : Bool) (vk wire env : ByteArray) :
    (job zk vk wire env).run concrete = accepted
      (Ix.Cli.PureStarkVerifierKernel.v7Backend.verifyV7Envelope zk vk wire env) := by
  rw [run_job, Direct.installed]

theorem size_rejected (zk : Bool) (vk wire env : ByteArray)
    (bad : env.size < 141 ∨ 141 + MAX_PROOF_BYTES < env.size) :
    job zk vk wire env = .pure false ∧ budget env = 0 := by
  have no : ¬ inRange env = true := by
    simp only [inRange, decide_eq_true_eq]
    omega
  rw [job, withRemainder, ite_eq_right no, budget, ite_eq_right no]
  exact ⟨rfl, rfl⟩

theorem short_controls (H : Oracle) (vk wire : ByteArray) :
    (job false vk wire ByteArray.empty).run H = false ∧
    calls H (job true vk wire ⟨#[0xF9, 0x02, 0, 6, 3, 0, 142]⟩) = [] := by
  rw [(size_rejected false vk wire ByteArray.empty (by decide)).1,
      (size_rejected true vk wire ⟨#[0xF9, 0x02, 0, 6, 3, 0, 142]⟩ (by decide)).1]
  exact ⟨rfl, rfl⟩

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Online.plan_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms plan_success

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Online.run_with_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run_with_remainder

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Online.run_job' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms run_job

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Online.job_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms job_iff

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Online.bound_job' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bound_job

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Online.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniform

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Online.success_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms success_log

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Online.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms recorded

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Online.installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms installed

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Online.size_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms size_rejected

/-- info: 'Ix.Cert.Whir.SingleDigest.Footprint.Online.short_controls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms short_controls

end Ix.Cert.Whir.SingleDigest.Footprint.Online
