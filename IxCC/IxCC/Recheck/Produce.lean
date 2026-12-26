import IxCC.Recheck.Run
import IxCC.Recheck.DefAsserts
import IxCC.Recheck.Codec.CertFile
import IxCC.Src.Hints
import IxCC.Src.AutoHints
import IxCC.Ixon.V3.Env
import IxCC.Src.Ingress
import IxCC.Src.Pinned
import IxCC.Src.Hints
import IxCC.Src.Table.Build
import IxCC.Src.KernelFront.Annotate
import IxCC.Src.Admit
import IxCC.Xv.Alloc.Driver
import IxCC.Xv.Stacking.Run
import IxCC.X86.Layout.Tunnel

/-! # Ingress, `produce` and `compile`

The untrusted half of the compiler (D17) and the whole compiler:

* `ingress` (not on the recheck path): Ixon v5 decoding, the
  `ixcc/k1-equations/1` sidecar (the roots chosen by name, and the
  table proposals), the certified kernel's acceptance of the whole
  role-bound environment (`Src.KernelFront.accept`, the kernel's tiered
  entry: not optional, and an unbound environment is refused), the
  records the seeds reach (`Src.Ingress.reach`, each within the consumer
  budget), the N5 mode-checker hook (`Src.KernelFront.ModeCheckHook`),
  ingress of those records into a `Src.Program`
  with the pinned identities of the kernel's admitted role table, and the
  program read against the kernel's reading
  (`Src.KernelFront.Reading.build`);
* `produce cfg input`: every search and oracle, natively and unconstrained
  (arrays, hash maps): `Table.build` on the sidecar's proposals, the
  relevance annotator over the kernel (`Src.KernelFront.Kernel.annotateChecked`),
  `Admit` (a producer gate: a program outside the
  admitted fragment is declined here), the middle end's default oracles
  (`Anf.Pipeline.produce`), then the closures step as the replay runs it
  (`Recheck.closuresOf`: the roots' entries and P8, a deterministic step that
  is not in the certificate), linear scan with its validated all-slots
  fallback (`Alloc.runProducer`), and the frame-layout and block-order oracles; the
  result is the certificate, read back from its file through the verifier's reader
  (`Cert.readBack`: every limit of `Cert.ofBytes`), so `produce` returns the certificate a
  verifier reads from the file it writes;
* `compile = ingress; produce; Recheck.run`: the object is `run`'s, never
  `produce`'s. -/

namespace IxCC.Recheck

open IxCC.Ixon
open IxCC.Src (CId)

/-- Ingress's output: the program `run` starts from, and what `produce`
also reads (the decoded environment; the kernel's acceptance and reading, which
the annotator asks; the sidecar for the table proposals and the roots'
names). -/
structure Input where
  env : V3.Env
  hints : Src.Hints
  program : Src.Program
  /-- The roots' names, by root position (the sidecar's; `root<i>` where
  it has none). -/
  names : List String
  /-- What the certified kernel accepted, and the program keyed to its
  reading. -/
  kernel : Src.KernelFront.Kernel

/-- The sidecar roots named `names`, in that order (every root when `names`
is empty); an unknown or repeated name is an error. -/
def selectRoots (roots : Array (Ixon.Address × Option String)) (names : List String) :
    Except Err (Array (Ixon.Address × Option String)) := do
  if names.isEmpty then return roots
  let mut out := #[]
  for n in names do
    if out.any (·.2 == some n) then
      throw { stage := .cli, code := "cli.root", message := s!"root {n} is named twice" }
    match roots.find? (·.2 == some n) with
    | some r => out := out.push r
    | none =>
      let known := roots.toList.filterMap (·.2)
      throw { stage := .cli, code := "cli.root", message := s!"no root named {n} in the sidecar (it names {known})" }
  return out

/-- The error code of a kernel refusal that is a decline by a limit: `kernel.limit.<field>`, the
field of `Admission.Limits` that bounds it (`ixcc` exits 6 on it and names the setting). -/
def kernelLimitCode : Ix.Kernel.Admission.Resource → String
  | .records => "kernel.limit.maxRecords"
  | .blobs => "kernel.limit.maxBlobs"
  | .totalBytes => "kernel.limit.maxTotalBytes"
  | .recordBytes => "kernel.limit.maxRecordBytes"
  | .recordUnivNodes => "kernel.limit.maxRecordUnivNodes"
  | .depth => "kernel.limit.maxDepth"
  | .levelBudget => "kernel.limit.levelBudget"

/-- The sidecar's `eqn` pairs at the kernel's addresses, from which the mode check binds its run
table (`Src.KernelFront.runTableOf`). -/
def modeCheckEqns (h : Src.Hints) : List (Src.KernelFront.KAddr × Src.KernelFront.KAddr) :=
  h.eqns.map fun (f, t) => (Src.KernelFront.kaddr f, Src.KernelFront.kaddr t)

/-- The ceiling on the envelope bytes `decodeEnvAt` admits however far a caller raises
`maxTotalBytes`, so the decoder's memory stays bounded. -/
def maxDecodeTotalBytes : Nat := 256 * 1024 * 1024

/-- The ceiling on the envelope's entries (records and blobs) `decodeEnvAt` admits. -/
def maxDecodeEntries : Nat := 262144

/-- The ceiling on one object's bytes `decodeEnvAt` admits. -/
def maxDecodeObjectBytes : Nat := 16 * 1024 * 1024

/-- The wire decoder's caps (total bytes, entries, bytes per object) under the kernel limits
`limits`: the decoder's defaults (16 MiB, 16384 entries, 1 MiB per object) raised to the limits a
caller raised, never lowered below those defaults, and never raised above the ceilings
`maxDecodeTotalBytes`, `maxDecodeEntries` and `maxDecodeObjectBytes`. -/
def decodeCaps (limits : Ix.Kernel.Admission.Limits) : Nat × Nat × Nat :=
  (min maxDecodeTotalBytes (max (16 * 1024 * 1024) limits.maxTotalBytes),
   min maxDecodeEntries (max 16384 (max limits.maxRecords limits.maxBlobs)),
   min maxDecodeObjectBytes (max (1024 * 1024) limits.maxRecordBytes))

/-- The envelope's decode under the kernel limits `limits`: `V3.decodeAnonymousEnv` at
`decodeCaps limits`. So a closure over 16 MiB decodes when the caller raised `maxTotalBytes`,
and a lowered limit is still the kernel's decline (`Src.KernelFront.accept`, code
`kernel.limit.*`) rather than a decode error. At `Src.KernelFront.defaultLimits` this is the wire
decoder at its defaults (`decodeEnvAt_defaultLimits`). -/
def decodeEnvAt (bytes : ByteArray) (limits : Ix.Kernel.Admission.Limits) :
    Except String V3.Env :=
  V3.decodeAnonymousEnv bytes (decodeCaps limits).1 (decodeCaps limits).2.1
    (decodeCaps limits).2.2

/-! ### Parallel `decodeEnvAt` (provably identical via `@[csimp]`) -/

private def validateObjEntry (constants : Bool) (maxObjectBytes : Nat)
    (entry : Ixon.Address × ByteArray) : Except String Unit :=
  let (address, bytes) := entry
  if !(Ixon.Address.blake3Pure bytes == address) then
    .error "ixon-v4: object hash mismatch"
  else if constants then
    match _root_.Ixon.Canonical.deConstant maxObjectBytes V3.univNodeLimit bytes with
    | .ok c =>
      if V3.withinKernelDepth c then .ok ()
      else .error s!"ixon-v4: record {address} nests deeper than the kernel reads ({V3.kernelDepthLimit}, shares expanded)"
    | .error error => .error error
  else .ok ()

private def frameOneObjEntry (maxObjectBytes : Nat) (prev : Option Ixon.Address) :
    V3.EnvM (Ixon.Address × ByteArray) := do
  let address ← V3.getAddress
  V3.requireAscending prev address
  let size ← V3.getNat
  if size > maxObjectBytes then throw "ixon-v4: object byte budget exceeded"
  let bytes ← _root_.Ixon.getBytes size
  return (address, bytes)

private def frameObjEntries (maxObjectBytes : Nat) :
    Nat → Array (Ixon.Address × ByteArray) → _root_.Ixon.GetState →
      Array (Ixon.Address × ByteArray) × Option String × _root_.Ixon.GetState
  | 0, acc, st => (acc, none, st)
  | n + 1, acc, st =>
    match frameOneObjEntry maxObjectBytes (acc.back?.map Prod.fst) st with
    | .error e st' => (acc, some e, st')
    | .ok entry st' => frameObjEntries maxObjectBytes n (acc.push entry) st'

private def firstValidationError : List (Except String Unit) → Option String
  | [] => none
  | .error e :: _ => some e
  | .ok () :: rest => firstValidationError rest

private def getAnonymousEnvFast (maxEntries : Nat := 16384)
    (maxObjectBytes : Nat := 1024 * 1024) : V3.EnvM V3.Env := do
  let tag ← _root_.Ixon.getTagN 4
  unless tag.flag == 0xE && (tag.value == V3.envVersion || tag.value == V3.boundEnvVersion) do
    throw "ixon-v4: expected environment format 4 (unbound) or 5 (role-bound)"
  let root ← V3.getAddress
  let main ← V3.getOptionalAddress
  let assumptions ← V3.getAddressList maxEntries
  let binding ← if tag.value == V3.boundEnvVersion then some <$> V3.getBinding else pure none
  let blobCount ← V3.getBoundedCount maxEntries 33
  let stBlobs ← get
  let (blobEntries, blobTailErr?, stAfterBlobs) :=
    frameObjEntries maxObjectBytes blobCount (Array.mkEmpty blobCount) stBlobs
  let blobValTask := Task.spawn fun _ =>
    firstValidationError (Src.KernelFront.parMap 32 (validateObjEntry false maxObjectBytes) blobEntries).toList
  match blobTailErr? with
  | some tailErr =>
    match blobValTask.get with
    | some e => throw e
    | none => throw tailErr
  | none =>
    let blobsMapTask := Task.spawn fun _ =>
      blobEntries.foldl (fun table (address, bytes) => table.insert address bytes)
        (Src.AddrMap.empty : Src.AddrMap ByteArray)
    match V3.getBoundedCount maxEntries 33 stAfterBlobs with
    | .error e _ =>
      match blobValTask.get with
      | some be => throw be
      | none => throw e
    | .ok constCount stConsts =>
      let (constEntries, constTailErr?, stAfterConsts) :=
        frameObjEntries maxObjectBytes constCount (Array.mkEmpty constCount) stConsts
      let constValTask := Task.spawn fun _ =>
        firstValidationError (Src.KernelFront.parMap 32 (validateObjEntry true maxObjectBytes) constEntries).toList
      let merkleTask := Task.spawn fun _ =>
        Merkle.rootCanonicalBy Address.blake3Pure (constEntries.map Prod.fst)
      let constsMapTask := Task.spawn fun _ =>
        constEntries.foldl (fun table (address, bytes) => table.insert address bytes)
          (Src.AddrMap.empty : Src.AddrMap ByteArray)
      match blobValTask.get with
      | some be => throw be
      | none =>
        match constValTask.get with
        | some ce => throw ce
        | none =>
          match constTailErr? with
          | some tailErr => throw tailErr
          | none =>
            set stAfterConsts
            unless merkleTask.get == root do
              throw "ixon-v4: constant root mismatch"
            let consts := constsMapTask.get
            if let some address := main then
              unless consts.contains address do throw "ixon-v4: main is absent from constants"
            let count ← V3.getBoundedCount constEntries.size 2
            let mut cursor := 0
            let mut hints := #[]
            for _ in [:count] do
              let delta ← V3.getNat
              if delta == 0 then throw "ixon-v4: zero hint delta"
              let index := cursor + delta - 1
              let some (address, _) := constEntries[index]?
                | throw "ixon-v4: hint index out of range"
              let hint := (← _root_.Ixon.getTagN 0).value
              if hint.toNat > UInt32.size + 1 then throw "ixon-v4: hint height out of range"
              hints := hints.push (address, hint)
              cursor := index + 1
            let state ← get
            let metadata ← _root_.Ixon.getBytes (state.bytes.size - state.idx)
            let blobs := blobsMapTask.get
            return { consts, blobs, root, main, assumptions, hints, metadata, binding }

/-- Parallel wire decoder for `.ixe` envelopes, provably identical to `decodeEnvAt`
(`decodeEnvAt_eq_fast`): frames object tables sequentially to preserve exact byte offsets and
first-error precedence, validates every blob and constant hash + canonical decode + kernel depth
32-way in parallel via `Src.KernelFront.parMap`, and overlaps `Merkle.rootCanonicalBy` and
`Src.AddrMap` construction concurrently via `Task.spawn`. -/
def decodeEnvAtFast (bytes : ByteArray) (limits : Ix.Kernel.Admission.Limits) :
    Except String V3.Env := do
  let caps := decodeCaps limits
  if bytes.size > caps.1 then throw "ixon-v4: environment byte budget exceeded"
  _root_.Ixon.runGetExact (getAnonymousEnvFast caps.2.1 caps.2.2) bytes

private def GetResEq {α : Type} :
    EStateM.Result String _root_.Ixon.GetState α →
    EStateM.Result String _root_.Ixon.GetState α → Prop
  | .ok a s₁, .ok b s₂ => a = b ∧ s₁ = s₂
  | .error e₁ _, .error e₂ _ => e₁ = e₂
  | _, _ => False

private theorem getResEq_refl {α : Type} (r : EStateM.Result String _root_.Ixon.GetState α) :
    GetResEq r r := by
  cases r with
  | ok _ _ => exact ⟨rfl, rfl⟩
  | error _ _ => rfl

private theorem getResEq_trans {α : Type} {r₁ r₂ r₃ : EStateM.Result String _root_.Ixon.GetState α}
    (h₁ : GetResEq r₁ r₂) (h₂ : GetResEq r₂ r₃) : GetResEq r₁ r₃ := by
  cases r₁ <;> cases r₂ <;> cases r₃ <;> simp only [GetResEq] at h₁ h₂ ⊢
  · exact ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  · exact h₁.trans h₂

private theorem es_bind {α β : Type} (m : V3.EnvM α) (k : α → V3.EnvM β) (st : _root_.Ixon.GetState) :
    (m >>= k) st = match m st with | .ok a s => k a s | .error e s => .error e s := by
  simp only [bind, EStateM.bind]
  cases m st <;> rfl

private theorem es_pure {α : Type} (a : α) (st : _root_.Ixon.GetState) :
    (pure a : V3.EnvM α) st = .ok a st := rfl

private theorem es_throw {α : Type} (e : String) (st : _root_.Ixon.GetState) :
    (throw e : V3.EnvM α) st = .error e st := rfl

private theorem es_get (st : _root_.Ixon.GetState) :
    (get : V3.EnvM _root_.Ixon.GetState) st = .ok st st := rfl

private theorem es_set (s st : _root_.Ixon.GetState) :
    (set s : V3.EnvM PUnit) st = .ok PUnit.unit s := rfl

private theorem es_bind_pure {α : Type} (m : V3.EnvM α) (st : _root_.Ixon.GetState) :
    (m >>= fun a => pure a) st = m st := by
  rw [es_bind]
  cases m st <;> rfl

private theorem forIn_range'_succ {β : Type} (start n : Nat) (b : β)
    (f : Nat → β → V3.EnvM (ForInStep β)) (st : _root_.Ixon.GetState) :
    forIn (m := V3.EnvM) (List.range' start (n + 1) 1) b f st =
      match f start b st with
      | .error e st' => .error e st'
      | .ok (.done b') st' => .ok b' st'
      | .ok (.yield b') st' => forIn (m := V3.EnvM) (List.range' (start + 1) n 1) b' f st' := by
  rw [List.range'_succ, List.forIn_cons, es_bind]
  cases f start b st with
  | error _ _ => rfl
  | ok step st' => cases step <;> rfl

private theorem array_extract_empty {α : Type} (xs : Array α) :
    (xs.extract xs.size xs.size).toList = [] := by
  rw [Array.toList_extract]
  simp only [List.extract, Nat.sub_self, List.take_zero]

private theorem getResEq_bind {α β : Type} {m₁ m₂ : V3.EnvM α} {k₁ k₂ : α → V3.EnvM β}
    {st : _root_.Ixon.GetState}
    (hm : GetResEq (m₁ st) (m₂ st))
    (hk : ∀ a st', m₁ st = .ok a st' → GetResEq (k₁ a st') (k₂ a st')) :
    GetResEq ((m₁ >>= k₁) st) ((m₂ >>= k₂) st) := by
  rw [es_bind, es_bind]
  cases h1 : m₁ st with
  | error e₁ s₁ =>
    cases h2 : m₂ st with
    | error e₂ s₂ => simp only [h1, h2, GetResEq] at hm; exact hm
    | ok _ _ => simp only [h1, h2, GetResEq] at hm
  | ok a₁ s₁ =>
    cases h2 : m₂ st with
    | error _ _ => simp only [h1, h2, GetResEq] at hm
    | ok a₂ s₂ =>
      simp only [h1, h2, GetResEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact hk a₁ s₁ h1

private theorem runGetExact_of_getResEq {α : Type} {m₁ m₂ : V3.EnvM α} {bytes : ByteArray}
    (h : GetResEq (m₁ { idx := 0, bytes }) (m₂ { idx := 0, bytes })) :
    _root_.Ixon.runGetExact m₁ bytes = _root_.Ixon.runGetExact m₂ bytes := by
  unfold _root_.Ixon.runGetExact EStateM.run
  cases h1 : m₁ { idx := 0, bytes } with
  | error e₁ s₁ =>
    cases h2 : m₂ { idx := 0, bytes } with
    | error e₂ s₂ => simp only [h1, h2, GetResEq] at h; rw [h]
    | ok _ _ => simp only [h1, h2, GetResEq] at h
  | ok a₁ s₁ =>
    cases h2 : m₂ { idx := 0, bytes } with
    | error _ _ => simp only [h1, h2, GetResEq] at h
    | ok a₂ s₂ =>
      simp only [h1, h2, GetResEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

private theorem frameObjEntries_prefix (maxObjectBytes : Nat) :
    ∀ (n : Nat) (acc : Array (Ixon.Address × ByteArray)) (st : _root_.Ixon.GetState),
      ∃ suf : List (Ixon.Address × ByteArray),
        (frameObjEntries maxObjectBytes n acc st).1.toList = acc.toList ++ suf
  | 0, acc, st => ⟨[], by simp [frameObjEntries]⟩
  | n + 1, acc, st => by
    unfold frameObjEntries
    cases frameOneObjEntry maxObjectBytes (acc.back?.map Prod.fst) st with
    | error _ _ => exact ⟨[], by simp⟩
    | ok entry st' =>
      obtain ⟨suf, hsuf⟩ := frameObjEntries_prefix maxObjectBytes n (acc.push entry) st'
      exact ⟨entry :: suf, by simp [hsuf, List.append_assoc]⟩

private theorem array_extract_toList_append {α : Type} (xs : Array α) (pref suf : List α)
    (h : xs.toList = pref ++ suf) :
    (xs.extract pref.length xs.size).toList = suf := by
  have h1 : (xs.extract pref.length xs.size).toList =
      (xs.toList.drop pref.length).take (xs.size - pref.length) := by
    rw [Array.toList_extract]
  rw [h1, h, List.drop_left]
  have hlen : xs.size = pref.length + suf.length := by
    rw [← Array.length_toList, h, List.length_append]
  rw [hlen, Nat.add_sub_cancel_left, List.take_length]

private theorem objTable_step_eq (constants : Bool) (maxObjectBytes : Nat)
    (result : Array (Ixon.Address × ByteArray)) (st : _root_.Ixon.GetState) :
    GetResEq
      ((do
        let address ← V3.getAddress
        V3.requireAscending (result.back?.map Prod.fst) address
        let size ← V3.getNat
        if size > maxObjectBytes then throw "ixon-v4: object byte budget exceeded"
        let bytes ← _root_.Ixon.getBytes size
        unless Address.blake3Pure bytes == address do throw "ixon-v4: object hash mismatch"
        if constants then
          match _root_.Ixon.Canonical.deConstant maxObjectBytes V3.univNodeLimit bytes with
          | .ok c =>
            unless V3.withinKernelDepth c do
              throw s!"ixon-v4: record {address} nests deeper than the kernel reads ({V3.kernelDepthLimit}, shares expanded)"
          | .error error => throw error
        pure (ForInStep.yield (result.push (address, bytes))) :
          V3.EnvM (ForInStep (Array (Ixon.Address × ByteArray)))) st)
      ((do
        let entry ← frameOneObjEntry maxObjectBytes (result.back?.map Prod.fst)
        match validateObjEntry constants maxObjectBytes entry with
        | .error e => throw e
        | .ok () => pure (ForInStep.yield (result.push entry)) :
          V3.EnvM (ForInStep (Array (Ixon.Address × ByteArray)))) st) := by
  unfold frameOneObjEntry validateObjEntry
  rw [es_bind, es_bind, es_bind]
  cases V3.getAddress st with
  | error _ _ => exact getResEq_refl _
  | ok address st1 =>
    dsimp only
    rw [es_bind, es_bind]
    cases V3.requireAscending (Option.map Prod.fst result.back?) address st1 with
    | error _ _ => exact getResEq_refl _
    | ok _ st2 =>
      dsimp only
      rw [es_bind, es_bind]
      cases V3.getNat st2 with
      | error _ _ => exact getResEq_refl _
      | ok size st3 =>
        dsimp only
        by_cases hsz : size > maxObjectBytes
        · simp only [hsz, ↓reduceIte, es_bind, es_throw, GetResEq]
        · simp only [hsz, ↓reduceIte, es_bind]
          cases _root_.Ixon.getBytes size st3 with
          | error _ _ => exact getResEq_refl _
          | ok bytes st4 =>
            dsimp only
            rw [es_pure]
            dsimp only
            cases hhash : (Address.blake3Pure bytes == address) with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, es_bind, es_throw, GetResEq]
            | true =>
              simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
              cases constants with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, es_pure]
                exact getResEq_refl _
              | true =>
                simp only [↓reduceIte]
                cases _root_.Ixon.Canonical.deConstant maxObjectBytes V3.univNodeLimit bytes with
                | error _ => simp only [es_bind, es_throw, GetResEq]
                | ok c =>
                  cases hkd : V3.withinKernelDepth c with
                  | false =>
                    simp only [hkd, Bool.false_eq_true, ↓reduceIte, es_bind, es_throw, GetResEq]
                  | true =>
                    simp only [hkd, ↓reduceIte, es_pure]
                    exact getResEq_refl _

private theorem forIn_envM_congr {α β : Type} {f g : α → β → V3.EnvM (ForInStep β)}
    (hfg : ∀ a b st, GetResEq (f a b st) (g a b st)) :
    ∀ (xs : List α) (b : β) (st : _root_.Ixon.GetState),
      GetResEq (forIn (m := V3.EnvM) xs b f st) (forIn (m := V3.EnvM) xs b g st)
  | [], _, _ => getResEq_refl _
  | a :: rest, b, st => by
    rw [List.forIn_cons, List.forIn_cons]
    apply getResEq_bind (hfg a b st)
    intro step st' _
    cases step with
    | done _ => exact getResEq_refl _
    | yield b' => exact forIn_envM_congr hfg rest b' st'

private theorem frameObjEntries_eq_forIn (maxObjectBytes : Nat)
    (validate : (Ixon.Address × ByteArray) → Except String Unit) :
    ∀ (n start : Nat) (acc : Array (Ixon.Address × ByteArray)) (st : _root_.Ixon.GetState)
      (entries : Array (Ixon.Address × ByteArray)) (tailErr? : Option String) (finalSt : _root_.Ixon.GetState),
      frameObjEntries maxObjectBytes n acc st = (entries, tailErr?, finalSt) →
      GetResEq
        ((forIn (m := V3.EnvM) (List.range' start n 1) acc fun _ result => do
          let entry ← frameOneObjEntry maxObjectBytes (result.back?.map Prod.fst)
          match validate entry with
          | .error e => throw e
          | .ok () => pure (ForInStep.yield (result.push entry))) st)
        (match firstValidationError
            ((entries.extract acc.size entries.size).toList.map validate) with
         | some e => .error e finalSt
         | none =>
           match tailErr? with
           | some e => .error e finalSt
           | none => .ok entries finalSt)
  | 0, _, acc, st, entries, tailErr?, finalSt, hrec => by
    simp only [frameObjEntries, Prod.mk.injEq] at hrec
    obtain ⟨rfl, rfl, rfl⟩ := hrec
    rw [List.range'_zero, List.forIn_nil, array_extract_empty]
    exact ⟨rfl, rfl⟩
  | n + 1, start, acc, st, entries, tailErr?, finalSt, hrec => by
    rw [forIn_range'_succ, es_bind]
    unfold frameObjEntries at hrec
    cases hf : frameOneObjEntry maxObjectBytes (acc.back?.map Prod.fst) st with
    | error e st' =>
      rw [hf] at hrec
      simp only [Prod.mk.injEq] at hrec
      obtain ⟨rfl, rfl, rfl⟩ := hrec
      rw [array_extract_empty]
      rfl
    | ok entry st' =>
      rw [hf] at hrec
      dsimp only at hrec ⊢
      cases frameObjEntries_prefix maxObjectBytes n (acc.push entry) st' with
      | intro suf hsuf =>
        rw [hrec] at hsuf
        dsimp only at hsuf
        have ih := frameObjEntries_eq_forIn maxObjectBytes validate n (start + 1)
          (acc.push entry) st' entries tailErr? finalSt hrec
        have hlist : entries.toList = acc.toList ++ (entry :: suf) := by
          rw [hsuf, Array.toList_push, List.append_assoc, List.singleton_append]
        have hex1 : (entries.extract acc.size entries.size).toList = entry :: suf := by
          rw [← Array.length_toList (xs := acc)]
          exact array_extract_toList_append entries acc.toList (entry :: suf) hlist
        have hex2 : (entries.extract (acc.push entry).size entries.size).toList = suf := by
          rw [← Array.length_toList (xs := acc.push entry)]
          exact array_extract_toList_append entries (acc.push entry).toList suf hsuf
        rw [hex1, List.map_cons]
        rw [hex2] at ih
        cases hv : validate entry with
        | error e =>
          simp only [firstValidationError, es_throw, GetResEq]
        | ok u =>
          cases u
          simp only [firstValidationError, es_pure]
          exact ih

private theorem getObjectTable_eq_frame (constants : Bool) (maxEntries maxObjectBytes : Nat)
    (st : _root_.Ixon.GetState) :
    GetResEq (V3.getObjectTable constants maxEntries maxObjectBytes st)
      (match V3.getBoundedCount maxEntries 33 st with
       | .error e st' => .error e st'
       | .ok count st' =>
         let (entries, tailErr?, finalSt) :=
           frameObjEntries maxObjectBytes count (Array.mkEmpty count) st'
         let valErr? := firstValidationError
           (Src.KernelFront.parMap 32 (validateObjEntry constants maxObjectBytes) entries).toList
         match valErr? with
         | some e => .error e finalSt
         | none =>
           match tailErr? with
           | some e => .error e finalSt
           | none => .ok entries finalSt) := by
  unfold V3.getObjectTable
  rw [es_bind]
  cases hcnt : V3.getBoundedCount maxEntries 33 st with
  | error e st' => exact getResEq_refl _
  | ok count st' =>
    dsimp only
    rw [es_bind_pure]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
    have hmkEmpty : Array.mkEmpty count = (#[] : Array (Ixon.Address × ByteArray)) := rfl
    rw [hmkEmpty]
    cases hrec : frameObjEntries maxObjectBytes count #[] st' with
    | mk entries rest =>
      cases rest with
      | mk tailErr? finalSt =>
        dsimp only
        have hpar : (Src.KernelFront.parMap 32 (validateObjEntry constants maxObjectBytes) entries).toList =
            (entries.extract (#[] : Array (Ixon.Address × ByteArray)).size entries.size).toList.map
              (validateObjEntry constants maxObjectBytes) := by
          rw [Src.KernelFront.parMap_eq, Array.toList_map, Array.size_empty, Array.toList_extract]
          simp only [List.extract, List.drop_zero, Nat.sub_zero, List.map_take]
          rw [← Array.length_toList, ← List.length_map (f := validateObjEntry constants maxObjectBytes),
            List.take_length]
        rw [hpar]
        exact getResEq_trans
          (forIn_envM_congr (fun _ result s => objTable_step_eq constants maxObjectBytes result s)
            (List.range' 0 count 1) #[] st')
          (frameObjEntries_eq_forIn maxObjectBytes (validateObjEntry constants maxObjectBytes)
            count 0 #[] st' entries tailErr? finalSt hrec)

private theorem getAnonymousEnv_tail_eq (maxEntries maxObjectBytes : Nat)
    (root : Ixon.Address) (main : Option Ixon.Address)
    (assumptions : Array Ixon.Address) (binding : Option V3.Binding)
    (st5 : _root_.Ixon.GetState) :
    GetResEq
      ((do
        let blobs ← V3.getObjectTable false maxEntries maxObjectBytes
        let constants ← V3.getObjectTable true maxEntries maxObjectBytes
        unless Merkle.rootCanonicalBy Address.blake3Pure (constants.map Prod.fst) == root do
          throw "ixon-v4: constant root mismatch"
        let consts := constants.foldl (fun table (address, bytes) => table.insert address bytes)
          (Src.AddrMap.empty : Src.AddrMap ByteArray)
        if let some address := main then
          unless consts.contains address do throw "ixon-v4: main is absent from constants"
        let count ← V3.getBoundedCount constants.size 2
        let mut cursor := 0
        let mut hints := #[]
        for _ in [:count] do
          let delta ← V3.getNat
          if delta == 0 then throw "ixon-v4: zero hint delta"
          let index := cursor + delta - 1
          let some (address, _) := constants[index]?
            | throw "ixon-v4: hint index out of range"
          let hint := (← _root_.Ixon.getTagN 0).value
          if hint.toNat > UInt32.size + 1 then throw "ixon-v4: hint height out of range"
          hints := hints.push (address, hint)
          cursor := index + 1
        let state ← get
        let metadata ← _root_.Ixon.getBytes (state.bytes.size - state.idx)
        let blobs := blobs.foldl (fun table (address, bytes) => table.insert address bytes)
          (Src.AddrMap.empty : Src.AddrMap ByteArray)
        return { consts, blobs, root, main, assumptions, hints, metadata, binding } : V3.EnvM V3.Env) st5)
      ((do
        let blobCount ← V3.getBoundedCount maxEntries 33
        let stBlobs ← get
        let (blobEntries, blobTailErr?, stAfterBlobs) :=
          frameObjEntries maxObjectBytes blobCount (Array.mkEmpty blobCount) stBlobs
        let blobValTask := Task.spawn fun _ =>
          firstValidationError (Src.KernelFront.parMap 32 (validateObjEntry false maxObjectBytes) blobEntries).toList
        match blobTailErr? with
        | some tailErr =>
          match blobValTask.get with
          | some e => throw e
          | none => throw tailErr
        | none =>
          let blobsMapTask := Task.spawn fun _ =>
            blobEntries.foldl (fun table (address, bytes) => table.insert address bytes)
              (Src.AddrMap.empty : Src.AddrMap ByteArray)
          match V3.getBoundedCount maxEntries 33 stAfterBlobs with
          | .error e _ =>
            match blobValTask.get with
            | some be => throw be
            | none => throw e
          | .ok constCount stConsts =>
            let (constEntries, constTailErr?, stAfterConsts) :=
              frameObjEntries maxObjectBytes constCount (Array.mkEmpty constCount) stConsts
            let constValTask := Task.spawn fun _ =>
              firstValidationError (Src.KernelFront.parMap 32 (validateObjEntry true maxObjectBytes) constEntries).toList
            let merkleTask := Task.spawn fun _ =>
              Merkle.rootCanonicalBy Address.blake3Pure (constEntries.map Prod.fst)
            let constsMapTask := Task.spawn fun _ =>
              constEntries.foldl (fun table (address, bytes) => table.insert address bytes)
                (Src.AddrMap.empty : Src.AddrMap ByteArray)
            match blobValTask.get with
            | some be => throw be
            | none =>
              match constValTask.get with
              | some ce => throw ce
              | none =>
                match constTailErr? with
                | some tailErr => throw tailErr
                | none =>
                  set stAfterConsts
                  unless merkleTask.get == root do
                    throw "ixon-v4: constant root mismatch"
                  let consts := constsMapTask.get
                  if let some address := main then
                    unless consts.contains address do throw "ixon-v4: main is absent from constants"
                  let count ← V3.getBoundedCount constEntries.size 2
                  let mut cursor := 0
                  let mut hints := #[]
                  for _ in [:count] do
                    let delta ← V3.getNat
                    if delta == 0 then throw "ixon-v4: zero hint delta"
                    let index := cursor + delta - 1
                    let some (address, _) := constEntries[index]?
                      | throw "ixon-v4: hint index out of range"
                    let hint := (← _root_.Ixon.getTagN 0).value
                    if hint.toNat > UInt32.size + 1 then throw "ixon-v4: hint height out of range"
                    hints := hints.push (address, hint)
                    cursor := index + 1
                  let state ← get
                  let metadata ← _root_.Ixon.getBytes (state.bytes.size - state.idx)
                  let blobs := blobsMapTask.get
                  return { consts, blobs, root, main, assumptions, hints, metadata, binding } : V3.EnvM V3.Env) st5) := by
  have hsp : ∀ {α : Type} (x : α), (Task.spawn fun _ => x).get = x := fun _ => rfl
  have hblobs := getObjectTable_eq_frame false maxEntries maxObjectBytes st5
  rw [es_bind, es_bind]
  cases hbc : V3.getBoundedCount maxEntries 33 st5 with
  | error e stB =>
    rw [hbc] at hblobs
    cases horig : V3.getObjectTable false maxEntries maxObjectBytes st5 with
    | ok _ _ => simp [horig, GetResEq] at hblobs
    | error e' _ =>
      simp only [horig, GetResEq] at hblobs ⊢
      exact hblobs
  | ok blobCount stB =>
    rw [hbc] at hblobs
    dsimp only
    rw [es_bind, es_get]
    dsimp only
    cases hfB : frameObjEntries maxObjectBytes blobCount (Array.mkEmpty blobCount) stB with
    | mk blobEntries restB =>
      cases restB with
      | mk blobTailErr? stAfterBlobs =>
        simp only [hfB] at hblobs
        dsimp only
        cases hbv : firstValidationError
            (Src.KernelFront.parMap 32 (validateObjEntry false maxObjectBytes) blobEntries).toList with
        | some be =>
          simp only [hbv] at hblobs
          cases horig : V3.getObjectTable false maxEntries maxObjectBytes st5 with
          | ok _ _ => simp [horig, GetResEq] at hblobs
          | error e' _ =>
            simp only [horig, GetResEq] at hblobs
            cases blobTailErr? with
            | some _ =>
              dsimp only
              rw [hsp]
              dsimp only
              rw [es_throw]
              exact hblobs
            | none =>
              dsimp only
              cases V3.getBoundedCount maxEntries 33 stAfterBlobs with
              | error _ _ =>
                dsimp only
                rw [hsp]
                dsimp only
                rw [es_throw]
                exact hblobs
              | ok constCount stC =>
                dsimp only
                rw [hsp]
                dsimp only
                rw [es_throw]
                exact hblobs
        | none =>
          simp only [hbv] at hblobs
          cases blobTailErr? with
          | some te =>
            cases horig : V3.getObjectTable false maxEntries maxObjectBytes st5 with
            | ok _ _ => simp [horig, GetResEq] at hblobs
            | error e' _ =>
              simp only [horig, GetResEq] at hblobs
              dsimp only
              rw [hsp]
              dsimp only
              rw [es_throw]
              exact hblobs
          | none =>
            cases horig : V3.getObjectTable false maxEntries maxObjectBytes st5 with
            | error _ _ => simp [horig, GetResEq] at hblobs
            | ok bOrig stOrig =>
              simp only [horig, GetResEq] at hblobs
              obtain ⟨rfl, rfl⟩ := hblobs
              dsimp only
              rw [es_bind]
              have hconsts := getObjectTable_eq_frame true maxEntries maxObjectBytes stOrig
              cases hcc : V3.getBoundedCount maxEntries 33 stOrig with
              | error e stC =>
                rw [hcc] at hconsts
                cases hcOrig : V3.getObjectTable true maxEntries maxObjectBytes stOrig with
                | ok _ _ => simp [hcOrig, GetResEq] at hconsts
                | error e' _ =>
                  simp only [hcOrig, GetResEq] at hconsts
                  dsimp only
                  rw [hsp]
                  dsimp only
                  rw [es_throw]
                  exact hconsts
              | ok constCount stC =>
                rw [hcc] at hconsts
                dsimp only
                cases hfC : frameObjEntries maxObjectBytes constCount (Array.mkEmpty constCount) stC with
                | mk constEntries restC =>
                  cases restC with
                  | mk constTailErr? stAfterConsts =>
                    simp only [hfC] at hconsts
                    dsimp only
                    rw [hsp]
                    dsimp only
                    cases hcv : firstValidationError
                        (Src.KernelFront.parMap 32 (validateObjEntry true maxObjectBytes) constEntries).toList with
                    | some ce =>
                      simp only [hcv] at hconsts
                      cases hcOrig : V3.getObjectTable true maxEntries maxObjectBytes stOrig with
                      | ok _ _ => simp [hcOrig, GetResEq] at hconsts
                      | error e' _ =>
                        simp only [hcOrig, GetResEq] at hconsts
                        rw [hsp]
                        dsimp only
                        rw [es_throw]
                        exact hconsts
                    | none =>
                      simp only [hcv] at hconsts
                      rw [hsp]
                      dsimp only
                      cases constTailErr? with
                      | some te =>
                        cases hcOrig : V3.getObjectTable true maxEntries maxObjectBytes stOrig with
                        | ok _ _ => simp [hcOrig, GetResEq] at hconsts
                        | error e' _ =>
                          simp only [hcOrig, GetResEq] at hconsts
                          dsimp only
                          rw [es_throw]
                          exact hconsts
                      | none =>
                        cases hcOrig : V3.getObjectTable true maxEntries maxObjectBytes stOrig with
                        | error _ _ => simp [hcOrig, GetResEq] at hconsts
                        | ok cOrig stCOrig =>
                          simp only [hcOrig, GetResEq] at hconsts
                          obtain ⟨rfl, rfl⟩ := hconsts
                          dsimp only
                          rw [es_bind, es_set]
                          dsimp only
                          exact getResEq_refl _

private theorem getAnonymousEnv_eq_fast (maxEntries maxObjectBytes : Nat)
    (st : _root_.Ixon.GetState) :
    GetResEq (V3.getAnonymousEnv maxEntries maxObjectBytes st)
      (getAnonymousEnvFast maxEntries maxObjectBytes st) := by
  unfold V3.getAnonymousEnv getAnonymousEnvFast
  apply getResEq_bind (getResEq_refl _)
  intro tag st1 _
  cases (tag.flag == 0xE && (tag.value == V3.envVersion || tag.value == V3.boundEnvVersion)) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact getResEq_refl _
  | true =>
    simp only [↓reduceIte]
    apply getResEq_bind (getResEq_refl _)
    intro root st2 _
    apply getResEq_bind (getResEq_refl _)
    intro main st3 _
    apply getResEq_bind (getResEq_refl _)
    intro assumptions st4 _
    cases (tag.value == V3.boundEnvVersion) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply getResEq_bind (getResEq_refl _)
      intro binding st5 _
      exact getAnonymousEnv_tail_eq maxEntries maxObjectBytes root main assumptions binding st5
    | true =>
      simp only [↓reduceIte]
      apply getResEq_bind (getResEq_refl _)
      intro binding st5 _
      exact getAnonymousEnv_tail_eq maxEntries maxObjectBytes root main assumptions binding st5

@[csimp] theorem decodeEnvAt_eq_fast : @decodeEnvAt = @decodeEnvAtFast := by
  funext bytes limits
  unfold decodeEnvAt decodeEnvAtFast V3.decodeAnonymousEnv
  cases hsz : decide (bytes.size > (decodeCaps limits).1) with
  | true =>
    have hgt : bytes.size > (decodeCaps limits).1 := of_decide_eq_true hsz
    simp only [hgt, ↓reduceIte]
    rfl
  | false =>
    have hle : ¬ bytes.size > (decodeCaps limits).1 := of_decide_eq_false hsz
    simp only [hle, ↓reduceIte]
    exact runGetExact_of_getResEq (getAnonymousEnv_eq_fast (decodeCaps limits).2.1 (decodeCaps limits).2.2 _)

/-- **Ingress**: decode the envelope (`decodeEnvAt` under `limits`), choose the roots, the
certified kernel's
acceptance of the whole environment (refused with the kernel's reason and
classification, code `kernel`, or `kernelLimitCode` for a decline by a limit; only role-bound environments
are accepted; the kernel runs under `limits`, IxCC's decoder caps by default), the records the
seeds reach (`Src.Ingress.reach` from the seeds of the whole sidecar and the kernel's admitted
role table, `Seeds.of`; a reached record over IxCC's consumer budget is refused with code
`decode`, before the mode check reads it), the N5 mode-checker hook (`modeCheck`, defaulting to
`Src.KernelFront.defaultModeCheck`, which runs `IxCK.Resource.check`), IxCC's reading of
them into the table-free `Src.Program` for the chosen roots with the pinned
identities of the kernel's admitted role table (`pinsOfTable`), and the program
read against the kernel's reading (`Reading.build`, code `faithful`). The sidecar is the typed
`Src.Hints`; `ingress` is the same over its `ixcc/k1-equations/1` JSON text. -/
def ingressHints (bytes : ByteArray) (sidecar : Src.Hints) (roots : List String := [])
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (modeCheck : Src.KernelFront.ModeCheckHook := Src.KernelFront.defaultModeCheck) :
    Except Err Input := do
  let env ← (decodeEnvAt bytes limits).mapError fun m => { stage := .ingress, code := "decode", message := m }
  let chosen ← selectRoots sidecar.roots roots
  if chosen.isEmpty then
    throw { stage := .ingress, code := "roots", message := "the sidecar names no root" }
  let hints := { sidecar with roots := chosen }
  let acc ← (Src.KernelFront.accept env limits).mapError fun r =>
    { stage := .ingress, code := (r.limit.map kernelLimitCode).getD "kernel", message := r.report }
  let records ← (Src.Ingress.reach env (Src.Ingress.Seeds.of sidecar
      (Src.KernelFront.pinsOfTable acc.table))).mapError fun m =>
    { stage := .ingress, code := "decode", message := m }
  (modeCheck { acc with eqns := modeCheckEqns sidecar }).mapError fun r =>
    { stage := .ingress, code := "mode-check", message := r.report }
  let p ← (Src.Ingress.readConsts env records (chosen.map (·.1))).mapError fun m =>
    { stage := .ingress, code := "ingress", message := m }
  let p := { p with known := { pins := Src.KernelFront.pinsOfTable acc.table } }
  let p := { p with known := Src.Pinned.known p }
  let rd ← (Src.KernelFront.Reading.build acc p).mapError fun m =>
    { stage := .ingress, code := "faithful", message := m }
  let names := chosen.toList.zipIdx.map fun ((_, n), i) => n.getD s!"root{i}"
  pure { env, hints, program := p, names, kernel := { acc, rd, fe := Ix.Kernel.mkFEnv acc.env } }

/-- The sidecar's JSON text read by `Src.Hints.ofK1Json` (refused with code `hints`). -/
def hintsOfJson (equations : Lean.Json) : Except Err Src.Hints :=
  (Src.Hints.ofK1Json equations).mapError fun m => { stage := .ingress, code := "hints", message := m }

/-- `ingressHints` over the sidecar's JSON text (`hintsOfJson`). -/
def ingress (bytes : ByteArray) (equations : Lean.Json) (roots : List String := [])
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (modeCheck : Src.KernelFront.ModeCheckHook := Src.KernelFront.defaultModeCheck) :
    Except Err Input := do
  ingressHints bytes (← hintsOfJson equations) roots limits modeCheck

/-- Auto-discovered ingress without an equations sidecar: decodes `bytes`, resolves `roots`
(`NAME`, `<64-hex>`, `NAME=<64-hex>`, or default `entry`/`main`), runs kernel acceptance,
discovers `.eqn`/`.word`/`.array` proposals via `Src.AutoHints.discover`, reaches seeds, runs
`modeCheck` with discovered equations, reads the `Src.Program`, and builds the faithful reading. -/
def ingressAuto (bytes : ByteArray) (roots : List String := [])
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (modeCheck : Src.KernelFront.ModeCheckHook := Src.KernelFront.defaultModeCheck)
    (extraProposals : Array Src.Proposal := #[]) :
    Except Err Input := do
  let env ← (decodeEnvAt bytes limits).mapError fun m => { stage := .ingress, code := "decode", message := m }
  let chosen ← (Src.AutoHints.resolveRoots env roots).mapError fun m => { stage := .cli, code := "cli.root", message := m }
  let acc ← (Src.KernelFront.accept env limits).mapError fun r =>
    { stage := .ingress, code := (r.limit.map kernelLimitCode).getD "kernel", message := r.report }
  let feTask := Task.spawn fun _ => Ix.Kernel.mkFEnv acc.env
  let pins := Src.KernelFront.pinsOfTable acc.table
  let names := chosen.toList.zipIdx.map fun ((_, n), i) => n.getD s!"root{i}"
  let namedRoots := chosen.zipIdx.map fun ((a, n), i) => (a, some (n.getD s!"root{i}"))
  let hints : Src.Hints := { roots := namedRoots, proposals := Src.AutoHints.discover env pins ++ extraProposals }
  let records ← (Src.Ingress.reach env (Src.Ingress.Seeds.of hints pins)).mapError fun m =>
    { stage := .ingress, code := "decode", message := m }
  -- Overlap `readConsts` + `Reading.build` with `modeCheck`, while preserving exact error precedence.
  let readTask := Task.spawn fun _ => do
    let p ← (Src.Ingress.readConsts env records (namedRoots.map (·.1))).mapError fun m =>
      { stage := .ingress, code := "ingress", message := m }
    let p := { p with known := { pins } }
    let p := { p with known := Src.Pinned.known p }
    let rd ← (Src.KernelFront.Reading.build acc p).mapError fun m =>
      { stage := .ingress, code := "faithful", message := m }
    pure (p, rd)
  (modeCheck { acc with eqns := modeCheckEqns hints }).mapError fun r =>
    { stage := .ingress, code := "mode-check", message := r.report }
  let (p, rd) ← readTask.get
  pure { env, hints, program := p, names, kernel := { acc, rd, fe := feTask.get } }

/-- What `produce` found beside the certificate, for reports. -/
structure Produced where
  cert : Cert
  /-- The certificate's file, which `cert` was read back from (`Cert.readBack`). -/
  bytes : ByteArray
  read : Cert.ofBytes bytes = .ok cert
  tableDiags : Array Src.Diag
  tableStats : Src.Table.Stats
  fires : Anf.Walk.Fires
  /-- Anf's stages as the producer computed them. -/
  stages : List (String × Anf.Program)
  alloc : List Xv.Alloc.Outcome
  /-- The word hints after admission (`Src.Table.wordHints`, stage W1). -/
  wordHints : Array Src.Diag := #[]

/-- Untrusted names from the sidecar, for diagnostics. -/
def sidecarName (h : Src.Hints) (a : Ixon.Address) : Option String :=
  match h.roots.find? (·.1 == a) with
  | some (_, n) => n
  | none => (h.proposals.find? (·.subject == a)).bind (·.name?)

/-- What the producer's front half makes: the unfolding table it built from the
sidecar's proposals (with the builder's diagnostics and statistics), the
relevance oracle's annotation, and the checked source with its relevance
evidence. -/
structure ProducedSource where
  table : Src.Table
  tableDiags : Array Src.Diag
  tableStats : Src.Table.Stats
  ann : Src.Relevance.Ann
  src : Src.Program
  checked : Src.Relevance.Checked
  /-- The word hints after admission (`Src.Table.wordHints`, stage W1). -/
  wordHints : Array Src.Diag := #[]

/-- The producer's front half: the table built from the sidecar's proposals
and validated, the relevance oracle, the annotation installed and checked
(`Src.Recheck.annotation`: tiers S and C, the canonical check, `Lazify`), and
the admission policy. Its `src` is the program SrcEval runs; `produceWith`
continues from it. -/
def produceSource (cfg : Config) (inp : Input) : Except Err ProducedSource := do
  let P := inp.program
  let (table, tableDiags, tableStats) := Src.Table.build cfg.table P inp.hints.proposals
  let p0 := { P with table }
  (Src.Table.validate cfg.table p0).mapError fun m => { stage := .table, code := "table.entry", message := m }
  let ann ← (inp.kernel.annotateChecked p0).mapError fun m =>
    { stage := .relevance, code := "relevance-oracle", message := m }
  let (src, checked) ← match Src.Recheck.annotation p0 ann with
    | .ok r => pure r
    | .error (.install m) => throw { stage := .relevance, code := "relevance-S1", message := m }
    | .error (.relevance errs) =>
      throw { stage := .relevance, code := s!"relevance-{(errs[0]?.map (·.rule)).getD "S1"}"
              message := "; ".intercalate (errs.toList.take 8 |>.map (·.render p0)) }
    | .error (.table m) => throw { stage := .table, code := "table.entry", message := m }
  let adm ← match Src.admit src (sidecarName inp.hints) cfg.admit with
    | .ok adm => pure adm
    | .error diags =>
      let d := diags[0]?.getD (Src.Diag.of "admit" "rejected")
      throw { Err.ofDiag .admit d with message := "; ".intercalate (diags.toList.map fun d => (splitCode d.render).2) }
  pure { table, tableDiags, tableStats, ann, src, checked
         wordHints := Src.Table.wordHints src adm.reached }

/-- Collect all source `CId`s carrying non-default Ixon v5 `DefAsserts` or written
`@borrowed`/`@unique` parameter/result contracts so the ANF inline oracle never erases
an annotated definition into a different caller. -/
def assertedOrigins (rd : Src.KernelFront.Reading) (src : Src.Program) : Src.NatSet :=
  let fromAsserts :=
    (rd.assertsMap src).toList.filterMap fun (c, a) =>
      if a == ({} : _root_.Ixon.DefAsserts) then none else some c
  let fromContracts := (DefAsserts.writtenContractOrigins src).toList.map (·.1)
  Src.NatSet.ofList (fromAsserts ++ fromContracts)

/-- Merge `assertedOrigins` (both `DefAsserts` and written `@borrowed`/`@unique`
contract origins) into `budgets.inline.noInlineOrigins`. -/
def withAssertedNoInline (rd : Src.KernelFront.Reading) (src : Src.Program)
    (budgets : Anf.Pipeline.Budgets) : Anf.Pipeline.Budgets :=
  let origins := assertedOrigins rd src
  if origins.toList.isEmpty then budgets
  else
    let merged := origins.toList.foldl (fun s (c, _) => s.insert c) budgets.inline.noInlineOrigins
    { budgets with inline := { budgets.inline with noInlineOrigins := merged } }

/-- Produce an ANF middle-end trace under `budgets` (keeps `Anf.Pipeline.produce`
centralized inside `Recheck.Produce`). -/
def produceAnf (budgets : Anf.Pipeline.Budgets) (lam : Lam.Program) :
    Except Err Anf.Pipeline.Trace :=
  (Anf.Pipeline.produce budgets lam).mapError fun m =>
    { stage := .anf, code := "anf.produce", message := m }

/-- Array lowering can reject the representation of a word comparison after
size-based inlining has partially expanded it into tagged Nat arithmetic. On
limb arrays, retry that failure with only the structural inlining rules. Both
schedules use the usual ANF producer and the same representation check. -/
def produceArrayFir (src : Src.Program) (lam : Lam.Program)
    (info : Lam.Erase.Array.ArrayEraseInfo) (budgets : Anf.Pipeline.Budgets := {})
    (lower := Fir.lower) :
    Except Err (Anf.Pipeline.Trace × Anf.Program × Fir.Program × Fir.Rep.Cert) := do
  let attempt (inlineBudget : Anf.Inline.Budgets) := do
    let trace ← produceAnf { budgets with inline := inlineBudget } lam
    let (anf, _) ← produceClosures src trace
    let fir ← (lower anf).mapError Err.ofFir
    pure (trace, anf, fir, Fir.Rep.inferWithArrays fir info)
  let inlining := { budgets.inline with noInline := budgets.inline.noInline ++ info.noInline }
  let original@(_, _, fir, rep) ← attempt inlining
  if info.arrayKind == .limbs && !Fir.Rep.checkWithArrays fir rep then
    let mut fallback? : Option (Anf.Pipeline.Trace × Anf.Program × Fir.Program × Fir.Rep.Cert) := none
    for sz in [48, 40, 16, 0] do
      if inlining.size > sz then
        if let .ok retry@(tr', _, fir', rep') := attempt { inlining with size := sz } then
          if Fir.Rep.checkWithArrays fir' rep' then
            if tr'.postOut.isNone then return retry
            if fallback?.isNone then fallback? := some retry
    if let some retry := fallback? then return retry
  return original

/-- The producer: every oracle, run natively (see the module note). -/
def produceWith (cfg : Config) (inp : Input) : Except Err Produced := do
  let ⟨table, tableDiags, tableStats, ann, src, checked, wordHints⟩ ← produceSource cfg inp
  let (lam, _) ← (Lam.erase src checked).mapError Err.ofErase
  let trace ← produceAnf (withAssertedNoInline inp.kernel.rd src cfg.budgets) lam
  -- the closures step, as the replay runs it (`Recheck.anfOf`)
  let (anf, stages) ← produceClosures src trace
  let fir ← (Fir.lower anf).mapError Err.ofFir
  let C := Cfg.lower (Own.immortal fir)
  checkParams cfg C (C.exports.zipIdx.map fun (f, i) => (i, f))
  if !(Rt.lowerStrs C).isEmpty then
    throw { stage := .rt, code := "rt.string",
            message := "surviving string literal on the Phase 1 Rt.lower path requires DR3/DR4 Rt.lowerRep" }
  let lowered ← (Rt.lower { names := cfg.names } C).mapError Err.ofRt
  let (xv, _) ← (Xv.Select.runFor cfg.isa lowered.program).mapError Err.ofSelect
  let r ← (Xv.Alloc.runProducer cfg.env xv).mapError fun m => { stage := .alloc, code := "alloc.fallback", message := m }
  let layouts := Xv.Stacking.produce r.program
  let stacked ← (Xv.Stacking.run r.program layouts lowered.reps cfg.env).mapError (Err.ofBackend ∘ .stacking)
  let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
  -- the certificate as the verifier reads it: its file, read back through `Cert.ofBytes`
  let built : Cert := { table := Src.Table.TableCert.ofTable table, relevance := ann, mid := trace.cert,
                        alloc := r.outs, frames := layouts, order, allowRbp := cfg.env.allowRbp }
  let ⟨bytes, cert, read⟩ ← Cert.readBack built
  pure { cert, bytes, read, tableDiags, tableStats, fires := trace.fires, stages, alloc := r.outcomes
         wordHints }

/-- **Stage A**: `rel` is exactly the annotation the relevance annotator over
the kernel (`Src.KernelFront.Kernel.annotateChecked`) gives on the
theorem-validated table built from `tableCert` (independent of `inp.hints`).
The comparison is `Ann.eqb`, which runs in constant stack however long the
annotation's lists are. -/
def checkCanonicalRelevance (cfg : Config) (inp : Input)
    (tableCert : Src.Table.TableCert) (rel : Src.Relevance.Ann) : Bool :=
  match Src.Table.ofCert cfg.table inp.program tableCert with
  | .error _ => false
  | .ok table =>
    match inp.kernel.annotateChecked { inp.program with table } with
    | .ok ann => ann.eqb rel
    | .error _ => false

theorem checkCanonicalRelevance_iff (cfg : Config) (inp : Input)
    (tableCert : Src.Table.TableCert) (rel : Src.Relevance.Ann) :
    checkCanonicalRelevance cfg inp tableCert rel = true ↔
      ∃ table,
        Src.Table.ofCert cfg.table inp.program tableCert = .ok table ∧
        inp.kernel.annotateChecked { inp.program with table } = .ok rel := by
  unfold checkCanonicalRelevance
  cases htab : Src.Table.ofCert cfg.table inp.program tableCert with
  | error _ =>
    simp
  | ok table =>
    simp only [Except.ok.injEq, exists_eq_left']
    cases hann : inp.kernel.annotateChecked { inp.program with table } with
    | error _ => simp
    | ok ann =>
      simp only [Src.Relevance.Ann.eqb_iff, Except.ok.injEq]

/-- `produce` (D17): the certificate. -/
def produce (cfg : Config) (inp : Input) : Except Err Cert :=
  (·.cert) <$> produceWith cfg inp

/-- Front-half producer up to `Fir`: table, relevance annotation, admission, middle-end oracles,
closures, and `Fir.lower`. Skips ownership, Cfg, SysV parameter limits (`maxParams`), `rt.string`,
and the native x86 back end (`Rt`/`Xv`/`X86`). Returns a `Cert` with empty native back-end fields,
sufficient for `Recheck.runFir`. -/
def produceFir (cfg : Config) (inp : Input) : Except Err Cert := do
  let ⟨table, _, _, ann, src, checked, _⟩ ← produceSource cfg inp
  let (lam, _) ← (Lam.erase src checked).mapError Err.ofErase
  let trace ← produceAnf (withAssertedNoInline inp.kernel.rd src cfg.budgets) lam
  let (anf, _) ← produceClosures src trace
  let _ ← (Fir.lower anf).mapError Err.ofFir
  pure { table := Src.Table.TableCert.ofTable table, relevance := ann, mid := trace.cert }

/-- The configuration for an input: its root names unless the configuration
gives some, and the FIR copy gate over the assertions the kernel reading decodes. -/
def Config.forInput (cfg : Config) (inp : Input) : Config :=
  if cfg.names.isEmpty then
    { cfg with names := inp.names, copyGate := inp.kernel.rd.assertsMap inp.program }
  else { cfg with copyGate := inp.kernel.rd.assertsMap inp.program }

/-- The compiler on an ingested program: `produce`, `run`, and decoded Ixon v5
`DefAsserts` enforcement (`DefAsserts.runWithReading`). -/
def compileInput (cfg : Config) (inp : Input) : Except Err (Cert × Artifact) := do
  let cfg := cfg.forInput inp
  let c ← produce cfg inp
  let a ← DefAsserts.runWithReading cfg inp.program inp.kernel.rd c
  pure (c, a)

/-- The configuration without the middle end's inline-round retry
(`Anf.Pipeline.Budgets.retryInline`). -/
def Config.noRetry (cfg : Config) : Config :=
  { cfg with budgets := { cfg.budgets with retryInline := false } }

/-- `compileInput` with the inline-round retry the configuration asks for and,
if that fails at any stage, `compileInput` again without it: a retried round's
larger program may fail a budget that the program without it passes. Each run
is `compileInput` at its own configuration, so `compileInput_parts` and the
theorems after it cover whichever succeeds. -/
def compileInputRetry (cfg : Config) (inp : Input) : Except Err (Cert × Artifact) :=
  Anf.Pipeline.withRetryFallback cfg.budgets.retryInline fun retry =>
    compileInput (if retry then cfg else cfg.noRetry) inp

/-- The compiler on a typed sidecar: `ingressHints`, `produce`, `run`. -/
def compileHints (cfg : Config) (bytes : ByteArray) (hints : Src.Hints) (roots : List String := []) :
    Except Err (Cert × Artifact) := do
  compileInput cfg (← ingressHints bytes hints roots)

/-- `compileHints` over the sidecar's JSON text (`hintsOfJson`). -/
def compile (cfg : Config) (bytes : ByteArray) (equations : Lean.Json) (roots : List String := []) :
    Except Err (Cert × Artifact) := do
  compileHints cfg bytes (← hintsOfJson equations) roots

end IxCC.Recheck
