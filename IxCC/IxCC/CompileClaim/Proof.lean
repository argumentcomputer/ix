import IxCC.CompileClaim
import IxCC.Compiler.Proof
import IxCC.Recheck.Proof.Soundness
import IxCC.Recheck.Rc.Proof.ObjectSound
import IxCC.Recheck.Proof.RootShape
import IxCC.Recheck.Rc.Proof.RootTree
import IxCC.Recheck.OptReplay

/-! # `CompileClaim.Proof`: Wire Roundtrip & End-to-End Soundness Theorems

Proves canonical wire serialization roundtrip (`ofPayloadBytes_toPayloadBytes`,
`ofClaimBytes_toClaimBytes`) and end-to-end verification soundness across all
three policies (`.immortal`, `.zeroRc`, `.plainRc`):

- `verifyProgram_immortal_sound`, `verifyProgram_zeroRc_sound`, `verifyProgram_plainRc_sound`
- `verifyBytes_immortal_sound`, `verifyBytes_zeroRc_sound`, `verifyBytes_plainRc_sound`

## Scope and Trust Boundary Notes

1. **Ingress and the certified kernel's acceptance**:
   - `verifyBytes` runs `Recheck.ingress`, whose acceptance by the certified kernel is not
     optional, and `verifyBytes_*_sound` explicitly exposes
     `Recheck.ingress envBytes equations (selectTargetRoots cfg equations c.target) = .ok inp`,
     `Ixon.V3.decodeAnonymousEnv envBytes = .ok inp.env`, the kernel's tiered entry having
     accepted exactly the envelope's binding section, records and blobs
     (`Src.KernelFront.accept`, `AcceptedFrom`, `checkBytesTieredUsing … = .ok …`). The acceptance is of the whole artifact
     under its own table and prelude; it is not the end-to-end statements' first premise
     (the closure of the seeds under the default table and the committed prelude).

2. **Front-End Recheck Step**:
   - Every soundness theorem exposes `Recheck.front cfg P cert = .ok (a.src, a.checked)`
     (or `Recheck.front cfg P cert.base = .ok (a.front.src, a.front.checked)` under
     `.plainRc`). `Recheck.front` runs `Src.Table.ofCert`, then
     `Src.Recheck.annotation`, which installs the annotation and runs
     `Relevance.check`, then `Relevance.checkCanonical` (on every program, whatever
     its pinned identities), then `Lazify.run`.
   - Note (stage S): `CheckedProgram` evaluates `a.src` after table installation,
     relevance annotation recheck, and `Lazify` under `SrcEval` (`Lam.Erase.Proof`).
     These theorems state that `front` ran, not what it preserves. The byte-level
     `verifyBytes_*_sound` also state how `a.src` was built from `inp.program`
     (`Table.ofCert`, the annotation equal to the kernel annotator's output,
     `install`, `check`, `WellAnnotated`, `Lazify.run`, which changes only
     application modes: `Lazify.run_modeEq`). None of these relates `a.src` to
     `inp.program` semantically (open item S6 in `IxCC/docs/certification-design.md`), and nothing
     relates either to the kernel's meaning of `c.target` (open item S8 in
     `IxCC/docs/certification-design.md`). The value clause is relative to SrcEval on `a.src` and
     disjoined with `a.front.GoesWrong`, which no theorem bounds.

3. **Observable Roots & `Nat`-Parameter ABI**:
   - `verifyProgram` rejects roots with `root.ty = none`, a declaration whose
     Π-telescope length is not `root.params` or whose parameters are not `Nat`
     (`rootParamsAllNat`), and, on the immortal/`.zeroRc` paths, return types
     other than `Nat` or an enumeration of field-less constructors
     (`isImmortalViewType`). These checks make the value clause observe the
     root's result (a root without a readback type observes nothing).
   - On the immortal and `.zeroRc` paths the view reads back every result of
     the shape the root's declared type describes (`Recheck.ResultShape`: a
     `Nat`, a pinned `Bool` constructor, or a constructor of the result
     enumeration), so the view-rejection case of `Front.GoesWrong` happens at
     the claim's root only for a result off that shape, or, on the pinned-`Bool`
     route, when a pinned `Bool` constructor has no row in the constructor table
     (`verifyProgram_immortal_rootShape` and its `.zeroRc` and `verifyBytes`
     forms). This does not bound `Front.GoesWrong`: nothing proves that SrcEval
     on `a.src` returns a result of that shape, or does not get stuck. -/

set_option autoImplicit false

namespace IxCC.CompileClaim

open IxCC.Sem (Obs Lang)
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.X86.Exe.Cert (Route)

theorem checkWellFormed_iff (c : CompileClaim) :
    c.checkWellFormed = true ↔ c.WellFormed := by
  simp [checkWellFormed, WellFormed]

/-! ### The `N0` code of `abiArity` -/

theorem leBytes_length (x w : Nat) : (leBytes x w).length = w := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => simp [leBytes, ih]

theorem leValue_leBytes {x w : Nat} (h : x < 256 ^ w) : leValue (leBytes x w) = x := by
  induction w generalizing x with
  | zero => simp [leBytes, leValue]; omega
  | succ w ih =>
    have hdiv : x / 256 < 256 ^ w := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa [Nat.pow_succ] using h
    simp only [leBytes, leValue, ih hdiv, UInt8.toNat_ofNat']
    omega

/-- Below `2 ^ 64`, the header of `n0Bytes v` announces its payload width and the
header and payload denote `v`. -/
theorem n0_spec {v : Nat} (hv : v < 2 ^ 64) :
    n0Width (n0Header v) = some (n0Payload v).length ∧
      n0Value (n0Header v) (n0Payload v) = v := by
  by_cases h1 : v < 128
  · have hh : (n0Header v).toNat = v := by
      simp only [n0Header, h1, ite_true, UInt8.toNat_ofNat']
      omega
    simp [n0Width, n0Value, n0Payload, hh, h1]
  by_cases h2 : v < 16512
  · have hh : (n0Header v).toNat = 128 + (v - 128) / 256 := by
      simp only [n0Header, h1, h2, ite_true, ite_false, UInt8.toNat_ofNat']
      omega
    have hp : n0Payload v = leBytes ((v - 128) % 256) 1 := by simp [n0Payload, h1, h2]
    have hlv : leValue (leBytes ((v - 128) % 256) 1) = (v - 128) % 256 :=
      leValue_leBytes (by omega)
    refine ⟨?_, ?_⟩
    · simp only [n0Width, hh, hp, leBytes_length]
      split <;> first | omega | (split <;> first | rfl | omega)
    · simp only [n0Value, hh, hp, hlv]
      split
      · omega
      · split
        · omega
        · omega
  by_cases h3 : v < 82048
  · have hh : n0Header v = 0xC0 := by simp [n0Header, h1, h2, h3]
    have hp : n0Payload v = leBytes (v - 16512) 2 := by simp [n0Payload, h1, h2, h3]
    have hlv := leValue_leBytes (x := v - 16512) (w := 2) (by omega)
    refine ⟨?_, ?_⟩
    · simp [n0Width, hh, hp, leBytes_length]
    · simp [n0Value, hh, hp, hlv]; omega
  by_cases h4 : v < 16859264
  · have hh : n0Header v = 0xC1 := by simp [n0Header, h1, h2, h3, h4]
    have hp : n0Payload v = leBytes (v - 82048) 3 := by simp [n0Payload, h1, h2, h3, h4]
    have hlv := leValue_leBytes (x := v - 82048) (w := 3) (by omega)
    refine ⟨?_, ?_⟩
    · simp [n0Width, hh, hp, leBytes_length]
    · simp [n0Value, hh, hp, hlv]; omega
  by_cases h5 : v < 4311826560
  · have hh : n0Header v = 0xC2 := by simp [n0Header, h1, h2, h3, h4, h5]
    have hp : n0Payload v = leBytes (v - 16859264) 4 := by simp [n0Payload, h1, h2, h3, h4, h5]
    have hlv := leValue_leBytes (x := v - 16859264) (w := 4) (by omega)
    refine ⟨?_, ?_⟩
    · simp [n0Width, hh, hp, leBytes_length]
    · simp [n0Value, hh, hp, hlv]; omega
  · have hh : n0Header v = 0xC3 := by simp [n0Header, h1, h2, h3, h4, h5]
    have hp : n0Payload v = leBytes (v - 4311826560) 8 := by simp [n0Payload, h1, h2, h3, h4, h5]
    have hlv := leValue_leBytes (x := v - 4311826560) (w := 8) (by omega)
    refine ⟨?_, ?_⟩
    · simp [n0Width, hh, hp, leBytes_length]
    · simp [n0Value, hh, hp, hlv]; omega

theorem getN0_eq : getN0 = (Ixon.getU8 >>= fun header =>
    match n0Width header with
    | some width => Ixon.getBytes width >>= n0Finish header
    | none => throw "CompileClaim: invalid abiArity code") := by
  rfl

/-- `getN0` reads `n0Bytes v` back as `v` for every `v < 2 ^ 64`. -/
theorem getN0_encoded_spec {v : Nat} (hv : v < 2 ^ 64) :
    Ixon.GetSpec getN0 (n0Bytes v) v := by
  obtain ⟨hw, hval⟩ := n0_spec hv
  let payload : ByteArray := ⟨(n0Payload v).toArray⟩
  have hsize : payload.size = (n0Payload v).length := by simp [payload, ByteArray.size]
  have hlist : payload.data.toList = n0Payload v := by simp [payload]
  have hcheck : v < 2 ^ 64 ∧ n0Bytes v = Ixon.u8Bytes (n0Header v) ++ payload := ⟨hv, rfl⟩
  have hb : n0Bytes v = Ixon.u8Bytes (n0Header v) ++ (payload ++ ByteArray.empty) := by
    simp [n0Bytes, payload]
  have hfinish : n0Finish (n0Header v) payload = pure v := by
    simp only [n0Finish, hlist, hval]
    exact ite_eq_left hcheck
  rw [hb, getN0_eq]
  refine Ixon.GetSpec.bind (Ixon.getU8_spec (n0Header v)) ?_
  simp only [hw]
  rw [← hsize]
  refine Ixon.GetSpec.bind (Ixon.getBytes_spec payload) ?_
  rw [hfinish]
  exact Ixon.GetSpec.pure v

/-- Every successful `getN0` read returns a value below `2 ^ 64` and consumed
exactly its `N0` code: the reader is canonical. -/
theorem getN0_sound (pre rest : ByteArray) {value : Nat} {st' : Ixon.GetState}
    (h : getN0.run ⟨pre ++ rest, pre.size⟩ = .ok (value, st')) :
    value < 2 ^ 64 ∧ ∃ suffix,
      rest = n0Bytes value ++ suffix ∧
      st' = ⟨pre ++ rest, pre.size + (n0Bytes value).size⟩ := by
  rw [getN0_eq] at h
  simp only [StateT.run_bind] at h
  cases hh : Ixon.getU8.run ⟨pre ++ rest, pre.size⟩ with
  | error e => rw [hh] at h; contradiction
  | ok r =>
    rcases r with ⟨header, mid⟩
    rw [hh] at h
    simp only [bind, Except.bind] at h
    obtain ⟨afterHead, hrest, hmid⟩ := Ixon.getU8_canonical pre rest hh
    let headPre := pre ++ Ixon.u8Bytes header
    have hmid' : mid = ⟨headPre ++ afterHead, headPre.size⟩ := by
      rw [hmid]
      simp [headPre, hrest, ByteArray.append_assoc]
    rw [hmid'] at h
    cases hw : n0Width header with
    | none =>
      simp only [hw] at h
      change (Except.error _) = Except.ok (value, st') at h
      contradiction
    | some width =>
      simp only [hw] at h
      change ((Ixon.getBytes width >>= n0Finish header).run
        ⟨headPre ++ afterHead, headPre.size⟩) = .ok (value, st') at h
      simp only [StateT.run_bind] at h
      cases hp : (Ixon.getBytes width).run ⟨headPre ++ afterHead, headPre.size⟩ with
      | error e => rw [hp] at h; contradiction
      | ok r2 =>
        rcases r2 with ⟨payload, after⟩
        rw [hp] at h
        simp only [bind, Except.bind] at h
        obtain ⟨suffix, hafter, hst⟩ := Ixon.getBytes_canonical width headPre afterHead hp
        change (n0Finish header payload).run after = .ok (value, st') at h
        unfold n0Finish at h
        split at h
        · rename_i hcond
          obtain ⟨hlt, hbytes⟩ := hcond
          change Except.ok (n0Value header payload.data.toList, after) = Except.ok (value, st') at h
          cases h
          refine ⟨hlt, suffix, ?_, ?_⟩
          · rw [hrest, hafter, hbytes]
            simp [ByteArray.append_assoc]
          · rw [hst, hbytes]
            simp [headPre, hrest, ByteArray.size_append, ByteArray.append_assoc, Nat.add_assoc]
        · change (Except.error _) = Except.ok (value, st') at h
          contradiction

theorem getN0_canonical : Ixon.GetCanonical getN0 n0Bytes :=
  fun pre rest _ _ h => (getN0_sound pre rest h).2

theorem optAddrRest_zero : optAddrRest 0 = pure none := by
  unfold optAddrRest
  rw [ite_eq_left rfl]

theorem optAddrRest_one :
    optAddrRest 1 = ((Ixon.Serialize.get : Ixon.GetM Ixon.Address) >>= fun a => pure (some a)) := by
  unfold optAddrRest
  rw [ite_eq_right (by decide), ite_eq_left rfl]

/-- `getOptAddr` consumes the role-table field of `o` and returns `o`. -/
theorem getOptAddr_spec (o : Option Ixon.Address) :
    Ixon.GetSpec getOptAddr (optAddrBytes o) o := by
  cases o with
  | none =>
    have hrest : Ixon.GetSpec (optAddrRest 0) ByteArray.empty none := by
      rw [optAddrRest_zero]
      exact Ixon.GetSpec.pure none
    have h := Ixon.GetSpec.bind (next := optAddrRest) (Ixon.getU8_spec 0) hrest
    simpa [getOptAddr, optAddrBytes, ByteArray.append_empty] using h
  | some a =>
    have hrest : Ixon.GetSpec (optAddrRest 1) a.hash (some a) := by
      rw [optAddrRest_one]
      have h := Ixon.GetSpec.bind
        (next := fun a => (pure (some a) : Ixon.GetM (Option Ixon.Address)))
        (Ixon.Address.get_spec a) (Ixon.GetSpec.pure (some a))
      simpa [ByteArray.append_empty] using h
    exact Ixon.GetSpec.bind (next := optAddrRest) (Ixon.getU8_spec 1) hrest

/-- `getPayloadM` consumes `c.toPayloadBytes` and returns `c` for any well-formed `CompileClaim`. -/
theorem getPayloadM_spec {c : CompileClaim} (hwf : c.WellFormed) :
    Ixon.GetSpec getPayloadM c.toPayloadBytes c := by
  have henv : Ixon.GetSpec (Ixon.Serialize.get : Ixon.GetM Ixon.Address) c.env.hash c.env :=
    Ixon.Address.get_spec c.env
  have hrole : Ixon.GetSpec getOptAddr (optAddrBytes c.roleTable) c.roleTable :=
    getOptAddr_spec c.roleTable
  have htarget : Ixon.GetSpec (Ixon.Serialize.get : Ixon.GetM Ixon.Address) c.target.hash c.target :=
    Ixon.Address.get_spec c.target
  have hpol : Ixon.GetSpec Ixon.getU8 (Ixon.u8Bytes c.policy.toUInt8) c.policy.toUInt8 :=
    Ixon.getU8_spec c.policy.toUInt8
  have harity : Ixon.GetSpec getN0 (n0Bytes c.abiArity) c.abiArity :=
    getN0_encoded_spec hwf
  have helf : Ixon.GetSpec (Ixon.Serialize.get : Ixon.GetM Ixon.Address) c.elfHash.hash c.elfHash :=
    Ixon.Address.get_spec c.elfHash
  have hstep4 : Ixon.GetSpec (do
      let elfHash ← (Ixon.Serialize.get : Ixon.GetM Ixon.Address)
      pure ({
        env := c.env
        roleTable := c.roleTable
        target := c.target
        policy := c.policy
        abiArity := c.abiArity
        elfHash
      } : CompileClaim)) c.elfHash.hash c := by
    have hpure : Ixon.GetSpec (pure ({
      env := c.env
      roleTable := c.roleTable
      target := c.target
      policy := c.policy
      abiArity := c.abiArity
      elfHash := c.elfHash
    } : CompileClaim)) ByteArray.empty ({
      env := c.env
      roleTable := c.roleTable
      target := c.target
      policy := c.policy
      abiArity := c.abiArity
      elfHash := c.elfHash
    } : CompileClaim) := Ixon.GetSpec.pure _
    have h := Ixon.GetSpec.bind (next := fun elfHash => pure ({
      env := c.env
      roleTable := c.roleTable
      target := c.target
      policy := c.policy
      abiArity := c.abiArity
      elfHash
    } : CompileClaim)) helf hpure
    rcases c with ⟨env, roleTable, target, pol, arity, elfHash⟩
    simpa [ByteArray.append_empty] using h
  unfold getPayloadM toPayloadBytes
  simp only [ByteArray.append_assoc]
  refine Ixon.GetSpec.bind henv ?_
  refine Ixon.GetSpec.bind hrole ?_
  refine Ixon.GetSpec.bind htarget ?_
  refine Ixon.GetSpec.bind hpol ?_
  rw [CompilePolicy.ofUInt8?_toUInt8]
  dsimp only
  refine Ixon.GetSpec.bind harity ?_
  exact hstep4

/-- `getClaimM` consumes `c.toClaimBytes` and returns `c` for any well-formed `CompileClaim`. -/
theorem getClaimM_spec {c : CompileClaim} (hwf : c.WellFormed) :
    Ixon.GetSpec getClaimM c.toClaimBytes c := by
  have hhdr : Ixon.GetSpec (Ixon.getBytes 4) validatorHeader validatorHeader := by
    have hsize : validatorHeader.size = 4 := rfl
    simpa [hsize] using Ixon.getBytes_spec validatorHeader
  let next (hdr : ByteArray) : Ixon.GetM CompileClaim := do
    if hdr != validatorHeader then
      throw "CompileClaim: invalid validator header"
    getPayloadM
  have hnext : Ixon.GetSpec (next validatorHeader) c.toPayloadBytes c := by
    have hfalse : (validatorHeader != validatorHeader) = false := by decide
    simpa [next, hfalse] using getPayloadM_spec hwf
  simpa [getClaimM, next, toClaimBytes] using Ixon.GetSpec.bind (next := next) hhdr hnext

/-- Canonical payload serialization roundtrip. -/
theorem ofPayloadBytes_toPayloadBytes {c : CompileClaim} (hwf : c.WellFormed) :
    ofPayloadBytes c.toPayloadBytes = some c := by
  unfold ofPayloadBytes
  rw [Ixon.runGet_eq_ok_of_spec (getPayloadM_spec hwf)]
  rfl

/-- Canonical full wire-envelope serialization roundtrip. -/
theorem ofClaimBytes_toClaimBytes {c : CompileClaim} (hwf : c.WellFormed) :
    ofClaimBytes c.toClaimBytes = some c := by
  unfold ofClaimBytes
  rw [Ixon.runGet_eq_ok_of_spec (getClaimM_spec hwf)]
  rfl

/-- Canonical address reader inversion: every accepted 32-byte address slice equals `a.hash`. -/
theorem address_get_canonical :
    Ixon.GetCanonical (Ixon.Serialize.get : Ixon.GetM Ixon.Address) (fun a => a.hash) := by
  intro pre rest a st' h
  change (do
    let bytes ← Ixon.getBytes 32
    match Ixon.Address.ofBytes? bytes with
    | some a => return a
    | none => throw "internal: getBytes returned a non-32-byte address").run
      ⟨pre ++ rest, pre.size⟩ = .ok (a, st') at h
  simp only [StateT.run_bind] at h
  cases hb : (Ixon.getBytes 32).run ⟨pre ++ rest, pre.size⟩ with
  | error err => rw [hb] at h; contradiction
  | ok res =>
    rcases res with ⟨bytes, mid⟩
    rw [hb] at h
    simp only [bind, Except.bind] at h
    obtain ⟨suffix, hrest, hmid⟩ := Ixon.getBytes_canonical 32 pre rest hb
    cases haddr : Ixon.Address.ofBytes? bytes with
    | none => rw [haddr] at h; contradiction
    | some a' =>
      rw [haddr] at h
      cases h
      unfold Ixon.Address.ofBytes? at haddr
      split at haddr <;> cases haddr
      exact ⟨suffix, hrest, hmid⟩

/-- Converse of `getOptAddr_spec`: every successful parse of the role-table field
consumes exactly its canonical encoding. -/
theorem getOptAddr_canonical : Ixon.GetCanonical getOptAddr optAddrBytes := by
  intro pre rest o st' h
  unfold getOptAddr at h
  simp only [StateT.run_bind] at h
  cases ht : Ixon.getU8.run ⟨pre ++ rest, pre.size⟩ with
  | error e => rw [ht] at h; contradiction
  | ok r =>
    rcases r with ⟨tag, st1⟩
    rw [ht] at h
    simp only [bind, Except.bind] at h
    obtain ⟨rest1, hrest1, hst1⟩ := Ixon.getU8_canonical pre rest ht
    by_cases h0 : tag = 0
    · subst h0
      rw [optAddrRest_zero] at h
      change Except.ok (none, st1) = Except.ok (o, st') at h
      cases h
      refine ⟨rest1, ?_, ?_⟩
      · simpa [optAddrBytes] using hrest1
      · simpa [optAddrBytes] using hst1
    · by_cases h1 : tag = 1
      · subst h1
        rw [optAddrRest_one] at h
        simp only [StateT.run_bind] at h
        let pre1 := pre ++ Ixon.u8Bytes 1
        have hst1' : st1 = ⟨pre1 ++ rest1, pre1.size⟩ := by
          rw [hst1]; simp [pre1, hrest1, ByteArray.append_assoc]
        rw [hst1'] at h
        cases ha : (Ixon.Serialize.get : Ixon.GetM Ixon.Address).run ⟨pre1 ++ rest1, pre1.size⟩ with
        | error e => rw [ha] at h; contradiction
        | ok r2 =>
          rcases r2 with ⟨a, st2⟩
          rw [ha] at h
          change Except.ok (some a, st2) = Except.ok (o, st') at h
          cases h
          obtain ⟨suffix, hrest2, hst2⟩ := address_get_canonical pre1 rest1 ha
          refine ⟨suffix, ?_, ?_⟩
          · rw [hrest1, hrest2]; simp [optAddrBytes, ByteArray.append_assoc]
          · rw [hst2]
            simp [pre1, hrest1, hrest2, optAddrBytes, ByteArray.append_assoc, Nat.add_assoc]
      · have hthrow : optAddrRest tag = throw "CompileClaim: invalid role table tag" := by
          unfold optAddrRest
          rw [ite_eq_right h0, ite_eq_right h1]
        rw [hthrow] at h
        change Except.error _ = Except.ok (o, st') at h
        contradiction

theorem CompilePolicy.toUInt8_ofUInt8? {b : UInt8} {p : CompilePolicy}
    (h : CompilePolicy.ofUInt8? b = some p) : p.toUInt8 = b := by
  unfold CompilePolicy.ofUInt8? at h
  split at h <;> cases h <;> rfl

/-- Converse payload reader specification: every successful `getPayloadM` parse
yields a well-formed `CompileClaim` and consumes its exact `toPayloadBytes` prefix. -/
theorem getPayloadM_canonical (pre rest : ByteArray) {c : CompileClaim} {st' : Ixon.GetState}
    (h : getPayloadM.run ⟨pre ++ rest, pre.size⟩ = .ok (c, st')) :
    c.WellFormed ∧
      ∃ suffix,
        rest = c.toPayloadBytes ++ suffix ∧
        st' = ⟨pre ++ rest, pre.size + c.toPayloadBytes.size⟩ := by
  unfold getPayloadM at h
  simp only [StateT.run_bind] at h
  cases henv : (Ixon.Serialize.get : Ixon.GetM Ixon.Address).run ⟨pre ++ rest, pre.size⟩ with
  | error e => rw [henv] at h; contradiction
  | ok r1 =>
    rcases r1 with ⟨env, st1⟩
    rw [henv] at h
    simp only [bind, Except.bind] at h
    obtain ⟨rest1, hrest1, hst1⟩ := address_get_canonical pre rest henv
    let pre1 := pre ++ env.hash
    have hst1' : st1 = ⟨pre1 ++ rest1, pre1.size⟩ := by
      rw [hst1]; simp [pre1, hrest1, ByteArray.append_assoc]
    rw [hst1'] at h
    cases hrole : getOptAddr.run ⟨pre1 ++ rest1, pre1.size⟩ with
    | error e => rw [hrole] at h; contradiction
    | ok rR =>
      rcases rR with ⟨roleTable, stR⟩
      rw [hrole] at h
      dsimp only at h
      obtain ⟨restR, hrestR, hstR⟩ := getOptAddr_canonical pre1 rest1 hrole
      let preR := pre1 ++ optAddrBytes roleTable
      have hstR' : stR = ⟨preR ++ restR, preR.size⟩ := by
        rw [hstR]; simp [preR, hrestR, ByteArray.append_assoc]
      rw [hstR'] at h
      cases htarget : (Ixon.Serialize.get : Ixon.GetM Ixon.Address).run ⟨preR ++ restR, preR.size⟩ with
      | error e => rw [htarget] at h; contradiction
      | ok r2 =>
        rcases r2 with ⟨target, st2⟩
        rw [htarget] at h
        dsimp only at h
        obtain ⟨rest2, hrest2, hst2⟩ := address_get_canonical preR restR htarget
        let pre2 := preR ++ target.hash
        have hst2' : st2 = ⟨pre2 ++ rest2, pre2.size⟩ := by
          rw [hst2]; simp [pre2, hrest2, ByteArray.append_assoc]
        rw [hst2'] at h
        cases hpol : Ixon.getU8.run ⟨pre2 ++ rest2, pre2.size⟩ with
        | error e => rw [hpol] at h; contradiction
        | ok r3 =>
          rcases r3 with ⟨polByte, st3⟩
          rw [hpol] at h
          dsimp only at h
          obtain ⟨rest3, hrest3, hst3⟩ := Ixon.getU8_canonical pre2 rest2 hpol
          cases hpolOpt : CompilePolicy.ofUInt8? polByte with
          | none =>
            rw [hpolOpt] at h
            change Except.error _ = Except.ok (c, st') at h
            contradiction
          | some policy =>
            rw [hpolOpt] at h
            change (do
              let abiArity ← getN0
              let elfHash ← (Ixon.Serialize.get : Ixon.GetM Ixon.Address)
              pure ({ env, roleTable, target, policy, abiArity, elfHash } : CompileClaim)).run st3 =
                .ok (c, st') at h
            simp only [StateT.run_bind] at h
            have hpolEq : policy.toUInt8 = polByte := CompilePolicy.toUInt8_ofUInt8? hpolOpt
            let pre3 := pre2 ++ Ixon.u8Bytes polByte
            have hst3' : st3 = ⟨pre3 ++ rest3, pre3.size⟩ := by
              rw [hst3]; simp [pre3, hrest3, ByteArray.append_assoc]
            rw [hst3'] at h
            cases harity : getN0.run ⟨pre3 ++ rest3, pre3.size⟩ with
            | error e => rw [harity] at h; contradiction
            | ok r4 =>
              rcases r4 with ⟨abiArity, st4⟩
              rw [harity] at h
              simp only [bind, Except.bind] at h
              obtain ⟨harityLt, rest4, hrest4, hst4⟩ := getN0_sound pre3 rest3 harity
              let pre4 := pre3 ++ n0Bytes abiArity
              have hst4' : st4 = ⟨pre4 ++ rest4, pre4.size⟩ := by
                rw [hst4]; simp [pre4, hrest4, ByteArray.append_assoc]
              rw [hst4'] at h
              cases helf : (Ixon.Serialize.get : Ixon.GetM Ixon.Address).run ⟨pre4 ++ rest4, pre4.size⟩ with
              | error e => rw [helf] at h; contradiction
              | ok r5 =>
                rcases r5 with ⟨elfHash, st5⟩
                rw [helf] at h
                change Except.ok ({ env, roleTable, target, policy, abiArity, elfHash }, st5) =
                  Except.ok (c, st') at h
                cases h
                obtain ⟨suffix, hrest5, hst5⟩ := address_get_canonical pre4 rest4 helf
                have hwf : ({ env, roleTable, target, policy, abiArity, elfHash } : CompileClaim).WellFormed :=
                  harityLt
                refine ⟨hwf, suffix, ?_, ?_⟩
                · rw [hrest1, hrestR, hrest2, hrest3, hrest4, hrest5]
                  simp [toPayloadBytes, hpolEq, ByteArray.append_assoc]
                · rw [hst5]
                  simp [pre4, pre3, pre2, preR, pre1, hrest1, hrestR, hrest2, hrest3, hrest4, hrest5,
                    toPayloadBytes, hpolEq, ByteArray.append_assoc, Nat.add_assoc]

private theorem byteArray_eq_empty_of_size_zero {bs : ByteArray} (h : bs.size = 0) :
    bs = ByteArray.empty := by
  rcases bs with ⟨data⟩
  have hdata : data = #[] := Array.eq_empty_of_size_eq_zero h
  subst hdata
  rfl

private theorem runGet_toOption_some {α : Type} {m : Ixon.GetM α} {bs : ByteArray} {a : α}
    (h : (Ixon.runGet m bs).toOption = some a) :
    ∃ st, m.run ⟨bs, 0⟩ = .ok (a, st) ∧ st.idx = st.bytes.size := by
  unfold Ixon.runGet at h
  cases hrun : m.run ⟨bs, 0⟩ with
  | error e => rw [hrun] at h; cases h
  | ok res =>
    rcases res with ⟨a', st⟩
    rw [hrun] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i htrail
      cases h
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at htrail
      exact ⟨st, rfl, htrail⟩

/-- Decoding payload bytes recovers a well-formed `CompileClaim` whose canonical
encoding equals `bs`. -/
theorem toPayloadBytes_ofPayloadBytes (bs : ByteArray) (c : CompileClaim)
    (h : ofPayloadBytes bs = some c) :
    c.toPayloadBytes = bs ∧ c.WellFormed := by
  obtain ⟨st, hrun, htrail⟩ := runGet_toOption_some h
  have hrun' : getPayloadM.run ⟨ByteArray.empty ++ bs, ByteArray.empty.size⟩ = .ok (c, st) := by
    simpa [ByteArray.empty_append, ByteArray.size_empty] using hrun
  obtain ⟨hwf, suffix, hbs, hst⟩ := getPayloadM_canonical ByteArray.empty bs hrun'
  simp only [ByteArray.empty_append, ByteArray.size_empty, Nat.zero_add] at hst
  subst hst
  have hsufSize : suffix.size = 0 := by
    have := congrArg ByteArray.size hbs
    simp only [ByteArray.size_append] at this htrail
    omega
  have hsufEmpty : suffix = ByteArray.empty := byteArray_eq_empty_of_size_zero hsufSize
  subst hsufEmpty
  rw [ByteArray.append_empty] at hbs
  exact ⟨hbs.symm, hwf⟩

/-- Decoding full wire-envelope claim bytes recovers a well-formed `CompileClaim`
whose canonical wire encoding equals `bs`. -/
theorem toClaimBytes_ofClaimBytes (bs : ByteArray) (c : CompileClaim)
    (h : ofClaimBytes bs = some c) :
    c.toClaimBytes = bs ∧ c.WellFormed := by
  obtain ⟨st2, hrun, htrail⟩ := runGet_toOption_some h
  unfold getClaimM at hrun
  simp only [StateT.run_bind] at hrun
  have hinit : (⟨bs, 0⟩ : Ixon.GetState) = ⟨ByteArray.empty ++ bs, ByteArray.empty.size⟩ := by
    simp [ByteArray.empty_append, ByteArray.size_empty]
  rw [hinit] at hrun
  cases hhdr : (Ixon.getBytes 4).run ⟨ByteArray.empty ++ bs, ByteArray.empty.size⟩ with
  | error e => rw [hhdr] at hrun; cases hrun
  | ok r1 =>
    rcases r1 with ⟨hdr, st1⟩
    rw [hhdr] at hrun
    simp only [bind, Except.bind] at hrun
    obtain ⟨rest1, hbs, hst1⟩ := Ixon.getBytes_canonical 4 ByteArray.empty bs hhdr
    split at hrun
    · cases hrun
    · rename_i hhdrEq
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hhdrEq
      subst hhdrEq
      have hst1' : st1 = ⟨validatorHeader ++ rest1, validatorHeader.size⟩ := by
        rw [hst1]; simp [hbs, ByteArray.empty_append]
      rw [hst1'] at hrun
      obtain ⟨hwf, suffix, hrest1, hst2⟩ := getPayloadM_canonical validatorHeader rest1 hrun
      subst hst2
      have hsufSize : suffix.size = 0 := by
        have := congrArg ByteArray.size hrest1
        simp only [ByteArray.size_append] at this htrail
        omega
      have hsufEmpty : suffix = ByteArray.empty := byteArray_eq_empty_of_size_zero hsufSize
      subst hsufEmpty
      rw [ByteArray.append_empty] at hrest1
      rw [hrest1] at hbs
      exact ⟨hbs.symm, hwf⟩

/-! ## Certified `--opt` replay helper lemmas (`OptArtifact`, `RcOptArtifact`) -/

/-- `OptReplay.runOpt` computes `a.roots` from `a.front` via `Recheck.rootsOf`. -/
theorem optRun_roots {cfg : Recheck.Config} {P : Src.Program}
    {cert : Recheck.OptReplay.OptReplayCert} {a : Recheck.OptReplay.OptArtifact}
    (h : Recheck.OptReplay.runOpt cfg P cert = .ok a) :
    a.roots = Recheck.rootsOf cfg a.front.src a.front.cfg a.front.lowered
      ((List.range a.front.src.roots.length).zip
        (a.front.src.roots.zip (a.front.cfg.exports.zip a.front.lowered.roots))) :=
  Recheck.OptReplay.runOpt_roots h

/-- Projection from `OptReplay.runOpt` to `Recheck.front`. -/
theorem optRun_front {cfg : Recheck.Config} {P : Src.Program}
    {cert : Recheck.OptReplay.OptReplayCert} {a : Recheck.OptReplay.OptArtifact}
    (h : Recheck.OptReplay.runOpt cfg P cert = .ok a) :
    Recheck.front cfg P cert.base = .ok (a.front.src, a.front.checked) :=
  (Recheck.runLir_spec (Recheck.OptReplay.runOpt_parts h).1).1

/-- A certified `--opt` zero-RC / immortal claim's inputs are covered. -/
theorem optRun_covered_head {cfg : Recheck.Config} {P : Src.Program}
    {cert : Recheck.OptReplay.OptReplayCert} {a : Recheck.OptReplay.OptArtifact}
    (h : Recheck.OptReplay.runOpt cfg P cert = .ok a) {root : Recheck.Root}
    (hhead : a.roots.head? = some root) (hnat : rootParamsAllNat a.front.src root = true)
    {ns : List Nat} (hlen : ns.length = root.params) : a.front.Covered cert.base (0, ns) := by
  rw [optRun_roots h] at hhead
  exact Recheck.covered_rootsOf_head hhead hnat hlen

/-- Decompose `OptReplay.runOptWithContracts` into `runOpt`, `checkContractPlainMap`,
and contract-ownership refinement on `a.front`. -/
theorem optRunWithContracts_parts {cfg : Recheck.Config} {P : Src.Program}
    {cert : Recheck.OptReplay.OptReplayCert} {a : Recheck.OptReplay.OptArtifact}
    (h : Recheck.OptReplay.runOptWithContracts cfg P cert = .ok a) :
    Recheck.OptReplay.runOpt cfg P cert = .ok a ∧
    Own.Plain.checkContractPlainMap a.front.fir (Own.Plain.Program.canonical a.front.fir).bodies = true ∧
    Sem.RefinesOn (a.front.Covered cert.base) (⟨a.front.src, a.front.checked⟩ : CheckedProgram)
      (Own.Plain.Program.canonical a.front.fir) := by
  obtain ⟨hrun, -, hown⟩ := Recheck.OptReplay.runOptWithContracts_parts h
  have hcheck : Own.Plain.checkContractPlainMap a.front.fir
      (Own.Plain.Program.canonical a.front.fir).bodies = true := by
    have h1 := (Recheck.Artifact.checkContractOwn_iff a.toRecheckArtifact).mp hown
    simpa [Recheck.OptReplay.OptArtifact.toRecheckArtifact, Recheck.Artifact.front] using h1
  obtain ⟨_, ⟨_, herase⟩, hanf, hfir, _, _, _, _⟩ :=
    Recheck.runLir_spec (Recheck.OptReplay.runOpt_parts hrun).1
  exact ⟨hrun, hcheck, Sem.RefinesOn.refines_trans (Lam.Erase.Proof.erase_refines herase)
    ((Recheck.anfOf_refines hanf).trans_refines
      (Own.Plain.checked_contract_lower_refines hfir hcheck))⟩

/-- Front half, root constant, and immortal view type for `OptReplay.runOpt`. -/
theorem optRun_immortalRoot {cfg : Recheck.Config} {P : Src.Program}
    {cert : Recheck.OptReplay.OptReplayCert} {a : Recheck.OptReplay.OptArtifact}
    (hrun : Recheck.OptReplay.runOpt cfg P cert = .ok a) {root : Recheck.Root}
    (hhead : a.roots.head? = some root) (hok : checkImmortalRoot a.front.src root = true) :
    Recheck.runLir cfg P cert.base = .ok a.front ∧
      (∃ addr, a.front.src.roots[0]? = some (addr, root.const)) ∧
      ∃ sig ty, a.front.tys 0 = some (sig, ty) ∧ isImmortalViewType sig ty = true := by
  have hf := (Recheck.OptReplay.runOpt_parts hrun).1
  rw [optRun_roots hrun, List.head?_eq_getElem?] at hhead
  obtain ⟨j, addr, fx, fn, sym, hrow, hrty⟩ := Recheck.rootsOf_get_const hhead
  simp only [List.getElem?_zip_eq_some] at hrow
  obtain ⟨-, hsrc0, -⟩ := hrow
  simp only [checkImmortalRoot, Bool.and_eq_true] at hok
  obtain ⟨-, hok⟩ := hok
  cases hty : root.ty with
  | none => rw [hty] at hok; cases hok
  | some st =>
    obtain ⟨sig, ty⟩ := st
    rw [hty] at hok
    refine ⟨hf, ⟨addr, hsrc0⟩, sig, ty, ?_, hok⟩
    rw [Recheck.Front.tys_root hf hsrc0, ← hrty, hty]

/-- Certified `--opt` twin of `Recheck.RootWrongOffShape`. -/
def OptRootWrongOffShape (a : Recheck.OptReplay.OptArtifact) (root : Recheck.Root) : Prop :=
  ∀ ns : List Nat, a.front.GoesWrong (0, ns) →
    (∃ k, (Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) (0, ns) k).GoesWrong) ∨
      ∃ k v, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) (0, ns) k = .ok v ∧
        ¬ Recheck.ResultShapeOpt a.front.src root.const (Lang.obs v)

theorem optRun_goesWrong_immortalRoot {cfg : Recheck.Config} {P : Src.Program}
    {cert : Recheck.OptReplay.OptReplayCert} {a : Recheck.OptReplay.OptArtifact}
    (hrun : Recheck.OptReplay.runOpt cfg P cert = .ok a) {root : Recheck.Root}
    (hhead : a.roots.head? = some root) (hok : checkImmortalRoot a.front.src root = true) :
    OptRootWrongOffShape a root := by
  intro ns hgw
  obtain ⟨hf, ⟨_, hsrc0⟩, _, _, htys, hview⟩ := optRun_immortalRoot hrun hhead hok
  exact Recheck.Front.goesWrong_resultShape hf hsrc0 htys hview hgw

/-- Certified `--opt` twin of `Recheck.ShapeClaim`. -/
def OptShapeClaim (a : Recheck.OptReplay.OptArtifact) (cert : Recheck.OptReplay.OptReplayCert)
    (root : Recheck.Root) (D : X86.Driver) : Prop :=
  ∀ ns : List Nat, a.front.Covered cert.base (0, ns) →
    (∀ k w, Lang.run (a.linked D) (0, ns) k = .ok w →
      (∃ k' v, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) (0, ns) k' = .ok v ∧
        a.front.shapeView 0 (Lang.obs v) = some w) ∨ a.front.ShapeGoesWrong (0, ns)) ∧
    (¬ a.front.ShapeGoesWrong (0, ns) → ∀ k, ¬ (Lang.run (a.linked D) (0, ns) k).GoesWrong) ∧
    (a.front.ShapeGoesWrong (0, ns) ↔
      (∃ k, (Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) (0, ns) k).GoesWrong) ∨
        ∃ k v, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) (0, ns) k = .ok v ∧
          ¬ Recheck.ResultShapeOpt a.front.src root.const (Lang.obs v))

theorem optRun_shapeClaim {cfg : Recheck.Config} {P : Src.Program}
    {cert : Recheck.OptReplay.OptReplayCert} {a : Recheck.OptReplay.OptArtifact}
    (hrun : Recheck.OptReplay.runOpt cfg P cert = .ok a) {root : Recheck.Root}
    (hhead : a.roots.head? = some root) (hok : checkImmortalRoot a.front.src root = true)
    (D : X86.Driver)
    (hview : ∀ ns : List Nat, a.front.Covered cert.base (0, ns) →
      (∀ k w, Lang.run (a.linked D) (0, ns) k = .ok w →
        (∃ k' v, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) (0, ns) k' = .ok v ∧
          a.front.view 0 (Lang.obs v) = some w) ∨ a.front.GoesWrong (0, ns)) ∧
      (¬ a.front.GoesWrong (0, ns) → ∀ k, ¬ (Lang.run (a.linked D) (0, ns) k).GoesWrong)) :
    OptShapeClaim a cert root D := by
  obtain ⟨hf, ⟨_, hsrc0⟩, _, _, htys, hvt⟩ := optRun_immortalRoot hrun hhead hok
  intro ns hcov
  exact ⟨fun k w hw => Recheck.Front.sound_shape (f := a.front) (i := (0, ns)) ((hview ns hcov).1 k w hw),
    Recheck.Front.safe_shape (f := a.front) (i := (0, ns)) (hview ns hcov).2,
    Recheck.Front.shapeGoesWrong_iff hf hsrc0 htys hvt ns⟩

/-- `OptReplay.runOptRc` computes `a.roots` from `a.front` via `Recheck.rootsOf`. -/
theorem rcOptRun_roots {cfg : Recheck.Config} {P : Src.Program}
    {cert : Recheck.OptReplay.RcOptReplayCert} {a : Recheck.OptReplay.RcOptArtifact}
    (h : Recheck.OptReplay.runOptRc cfg P cert = .ok a) :
    a.roots = Recheck.rootsOf cfg a.front.src a.front.cfg.base a.front.lowered
      ((List.range a.front.src.roots.length).zip
        (a.front.src.roots.zip (a.front.cfg.base.exports.zip a.front.lowered.roots))) :=
  Recheck.OptReplay.runOptRc_roots h

/-- Projection from `OptReplay.runOptRc` to `Recheck.front`. -/
theorem rcOptRun_front {cfg : Recheck.Config} {P : Src.Program}
    {cert : Recheck.OptReplay.RcOptReplayCert} {a : Recheck.OptReplay.RcOptArtifact}
    (h : Recheck.OptReplay.runOptRc cfg P cert = .ok a) :
    Recheck.front cfg P cert.rc.base = .ok (a.front.src, a.front.checked) :=
  (Recheck.RcReplay.runFrontUnified_spec (Recheck.OptReplay.runOptRc_parts h).1).1

/-- A certified `--opt` plain-RC claim's inputs are covered. -/
theorem rcOptRun_covered_head {cfg : Recheck.Config} {P : Src.Program}
    {cert : Recheck.OptReplay.RcOptReplayCert} {a : Recheck.OptReplay.RcOptArtifact}
    (h : Recheck.OptReplay.runOptRc cfg P cert = .ok a) {root : Recheck.Root}
    (hhead : a.roots.head? = some root) (hnat : rootParamsAllNat a.front.src root = true)
    {ns : List Nat} (hlen : ns.length = root.params) : a.front.Covered cert.rc (0, ns) := by
  rw [rcOptRun_roots h] at hhead
  exact Recheck.covered_rootsOf_head hhead hnat hlen

/-- Certified `--opt` plain-RC twin of `Recheck.RcReplay.RootWrongOffPlainShape`. -/
def RcOptRootWrongOffPlainShape (a : Recheck.OptReplay.RcOptArtifact) (root : Recheck.Root) : Prop :=
  ∀ ns : List Nat, a.front.GoesWrong (0, ns) →
    (∃ k, (Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) (0, ns) k).GoesWrong) ∨
      ∃ k v, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) (0, ns) k = .ok v ∧
        ¬ Recheck.PlainShapeOpt a.front.src root.const (Lang.obs v)

theorem rcOptRun_goesWrong_plainRoot {cfg : Recheck.Config} {P : Src.Program}
    {cert : Recheck.OptReplay.RcOptReplayCert} {a : Recheck.OptReplay.RcOptArtifact}
    (hrun : Recheck.OptReplay.runOptRc cfg P cert = .ok a) {root : Recheck.Root}
    (hhead : a.roots.head? = some root) (hok : checkPlainRcRoot a.front.src root = true) :
    RcOptRootWrongOffPlainShape a root := by
  intro ns hgw
  have hf := (Recheck.OptReplay.runOptRc_parts hrun).1
  rw [rcOptRun_roots hrun, List.head?_eq_getElem?] at hhead
  obtain ⟨j, addr, fx, fn, sym, hrow, hrty⟩ := Recheck.rootsOf_get_const hhead
  simp only [List.getElem?_zip_eq_some] at hrow
  obtain ⟨-, hsrc0, -⟩ := hrow
  simp only [checkPlainRcRoot, Bool.and_eq_true] at hok
  obtain ⟨-, hok⟩ := hok
  cases hty : root.ty with
  | none => rw [hty] at hok; cases hok
  | some st =>
    obtain ⟨sig, ty⟩ := st
    have htys : a.front.tys 0 = some (sig, ty) := by
      simp only [Recheck.RcReplay.Front.tys, hsrc0, Option.bind_some]
      rw [← hrty, hty]
    exact Recheck.RcReplay.Front.goesWrong_plainShape_unified hf hsrc0 htys hgw

/-! ## Program-level soundness (`verifyProgram`: standard `"ixcc/cert/1"` / `"ixcc/rc-cert/2"`
and certified `--opt` `"ixcc/opt-cert/1"` / `"ixcc/rc-opt-cert/1"`) -/

/-- `verifyProgram` on text that reads as `rc` is `verifyProgramRc` on `rc`. -/
theorem verifyProgram_eq_of_decodeText {cfg : Recheck.Config} {P : Src.Program}
    {c : CompileClaim} {route : Route} {certText : String} {rc : Recheck.RouteCert}
    (h : Recheck.RouteCert.decodeText route certText = .ok rc) :
    verifyProgram cfg P c route certText = verifyProgramRc cfg P c rc := by
  unfold verifyProgram
  simp only [h]

/-- Soundness of `CompileClaim.verifyProgramRc` on a standard certificate
under `.immortal` policy. -/
theorem verifyProgramRc_immortal_sound_std {cfg : Recheck.Config} {P : Src.Program}
    {c : CompileClaim} {cert : Recheck.Cert}
    (hpol : c.policy = .immortal)
    (hver : verifyProgramRc cfg P c (.plain cert) = true) :
    ∃ (a : Recheck.Artifact) (rootId : Src.CId) (root : Recheck.Root)
      (sig : Rt.Sig) (ty : Rt.FoTy),
      c.WellFormed ∧
      P.roots.head? = some (c.target, rootId) ∧
      Recheck.run cfg P cert = .ok a ∧
      Recheck.front cfg P cert = .ok (a.src, a.checked) ∧
      a.roots.head? = some root ∧
      rootParamsAllNat a.src root = true ∧
      root.ty = some (sig, ty) ∧
      isImmortalViewType sig ty = true ∧
      root.params = c.abiArity ∧
      Ixon.Address.blake3Pure a.object = c.elfHash ∧
      Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program = true ∧
      (∀ ns : List Nat, ns.length = c.abiArity → a.front.Covered cert (0, ns)) ∧
      ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size →
        Sem.RefinesOn (a.front.Covered cert) a.front.source (a.linked D) ∧
        ∀ (i : Nat × List Nat), a.front.Covered cert i →
          (∀ k w, Lang.run (a.linked D) i k = .ok w →
            (∃ k' v, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k' = .ok v ∧
              a.front.view i.1 (Lang.obs v) = some w) ∨ a.front.GoesWrong i) ∧
          (¬ a.front.GoesWrong i → ∀ k, ¬ (Lang.run (a.linked D) i k).GoesWrong) ∧
          ((∀ k, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k = .timeout) →
            (∀ k, Lang.run (a.linked D) i k = .timeout) ∨
              ∃ k failure, Lang.run (a.linked D) i k = .resource failure) := by
  unfold verifyProgramRc at hver
  rw [Bool.and_eq_true] at hver
  rcases hver with ⟨hwf_b, hver⟩
  have hwf := (checkWellFormed_iff c).mp hwf_b
  cases hhead : P.roots.head? with
  | none => simp [hhead] at hver
  | some pair =>
    obtain ⟨rootAddr, rootId⟩ := pair
    simp only [hhead, hpol] at hver
    split at hver
    · next htarget =>
      have htargetEq : rootAddr = c.target := eq_of_beq htarget
      subst htargetEq
      cases hrun : Recheck.run cfg P cert with
      | error _ => simp [hrun] at hver
      | ok a =>
        simp only [hrun] at hver
        cases hahead : a.roots.head? with
        | none => simp [hahead] at hver
        | some root =>
          simp only [hahead, Bool.and_eq_true, beq_iff_eq] at hver
          rcases hver with ⟨⟨⟨hrootOk, hparams⟩, hhash⟩, hisa⟩
          unfold checkImmortalRoot at hrootOk
          rw [Bool.and_eq_true] at hrootOk
          rcases hrootOk with ⟨hnatParams, htyOk⟩
          cases hty : root.ty with
          | none => simp [hty] at htyOk
          | some st =>
            rcases st with ⟨sig, ty⟩
            simp only [hty] at htyOk
            refine ⟨a, rootId, root, sig, ty, hwf, rfl, rfl,
              Recheck.run_front hrun, hahead, hnatParams, hty, htyOk, hparams, hhash, hisa,
              fun ns hl => Recheck.Artifact.covered_head hrun hahead hnatParams (hl.trans hparams.symm), ?_⟩
            intro D hD
            exact ⟨Recheck.object_refines hrun D hD, fun i hi => Recheck.sound hrun D hD i hi⟩
    · cases hver

/-- Soundness of `CompileClaim.verifyProgramRc` under `.immortal` policy (covering both
standard `"ixcc/cert/1"` via `Recheck.sound` and certified `--opt` `"ixcc/opt-cert/1"`
via `OptReplay.runOpt_sound`). -/
theorem verifyProgramRc_immortal_sound {cfg : Recheck.Config} {P : Src.Program}
    {c : CompileClaim} {rc : Recheck.RouteCert}
    (hpol : c.policy = .immortal)
    (hver : verifyProgramRc cfg P c rc = true) :
    (∃ (cert : Recheck.Cert) (a : Recheck.Artifact) (rootId : Src.CId) (root : Recheck.Root)
      (sig : Rt.Sig) (ty : Rt.FoTy),
      c.WellFormed ∧
      P.roots.head? = some (c.target, rootId) ∧
      rc = .plain cert ∧
      Recheck.run cfg P cert = .ok a ∧
      Recheck.front cfg P cert = .ok (a.src, a.checked) ∧
      a.roots.head? = some root ∧
      rootParamsAllNat a.src root = true ∧
      root.ty = some (sig, ty) ∧
      isImmortalViewType sig ty = true ∧
      root.params = c.abiArity ∧
      Ixon.Address.blake3Pure a.object = c.elfHash ∧
      Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program = true ∧
      (∀ ns : List Nat, ns.length = c.abiArity → a.front.Covered cert (0, ns)) ∧
      ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size →
        Sem.RefinesOn (a.front.Covered cert) a.front.source (a.linked D) ∧
        ∀ (i : Nat × List Nat), a.front.Covered cert i →
          (∀ k w, Lang.run (a.linked D) i k = .ok w →
            (∃ k' v, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k' = .ok v ∧
              a.front.view i.1 (Lang.obs v) = some w) ∨ a.front.GoesWrong i) ∧
          (¬ a.front.GoesWrong i → ∀ k, ¬ (Lang.run (a.linked D) i k).GoesWrong) ∧
          ((∀ k, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k = .timeout) →
            (∀ k, Lang.run (a.linked D) i k = .timeout) ∨
              ∃ k failure, Lang.run (a.linked D) i k = .resource failure)) ∨
    (
      ∃ (cert : Recheck.OptReplay.OptReplayCert) (a : Recheck.OptReplay.OptArtifact)
        (rootId : Src.CId) (root : Recheck.Root) (sig : Rt.Sig) (ty : Rt.FoTy),
        c.WellFormed ∧
        P.roots.head? = some (c.target, rootId) ∧
        rc = .opt cert ∧
        Recheck.OptReplay.runOpt cfg P cert = .ok a ∧
        Recheck.front cfg P cert.base = .ok (a.front.src, a.front.checked) ∧
        a.roots.head? = some root ∧
        rootParamsAllNat a.front.src root = true ∧
        root.ty = some (sig, ty) ∧
        isImmortalViewType sig ty = true ∧
        root.params = c.abiArity ∧
        Ixon.Address.blake3Pure a.backend.object = c.elfHash ∧
        Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program = true ∧
        (∀ ns : List Nat, ns.length = c.abiArity → a.front.Covered cert.base (0, ns)) ∧
        ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size →
          Sem.RefinesOn (a.front.Covered cert.base) a.front.source (a.linked D) ∧
          ∀ (i : Nat × List Nat), a.front.Covered cert.base i →
            (∀ k w, Lang.run (a.linked D) i k = .ok w →
              (∃ k' v, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) i k' = .ok v ∧
                a.front.view i.1 (Lang.obs v) = some w) ∨ a.front.GoesWrong i) ∧
            (¬ a.front.GoesWrong i → ∀ k, ¬ (Lang.run (a.linked D) i k).GoesWrong) ∧
            ((∀ k, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) i k = .timeout) →
              (∀ k, Lang.run (a.linked D) i k = .timeout) ∨
                ∃ k failure, Lang.run (a.linked D) i k = .resource failure)) := by
  cases rc with
  | plain cert =>
    obtain ⟨a, rootId, root, sig, ty, hwf, hhead, hrun, hfront, hahead, hnat, hty, htyOk,
      hparams, hhash, hisa, hcov, hsem⟩ := verifyProgramRc_immortal_sound_std hpol hver
    exact .inl ⟨cert, a, rootId, root, sig, ty, hwf, hhead, rfl, hrun, hfront, hahead,
      hnat, hty, htyOk, hparams, hhash, hisa, hcov, hsem⟩
  | opt cert =>
    right
    unfold verifyProgramRc at hver
    rw [Bool.and_eq_true] at hver
    rcases hver with ⟨hwf_b, hver⟩
    have hwf := (checkWellFormed_iff c).mp hwf_b
    cases hhead : P.roots.head? with
    | none => simp [hhead] at hver
    | some pair =>
      obtain ⟨rootAddr, rootId⟩ := pair
      simp only [hhead, hpol] at hver
      split at hver
      · next htarget =>
        have htargetEq : rootAddr = c.target := eq_of_beq htarget
        subst htargetEq
        cases hrun : Recheck.OptReplay.runOpt cfg P cert with
        | error _ => simp [hrun] at hver
        | ok a =>
          simp only [hrun] at hver
          cases hahead : a.roots.head? with
          | none => simp [hahead] at hver
          | some root =>
            simp only [hahead, Bool.and_eq_true, beq_iff_eq] at hver
            rcases hver with ⟨⟨⟨hrootOk, hparams⟩, hhash⟩, hisa⟩
            unfold checkImmortalRoot at hrootOk
            rw [Bool.and_eq_true] at hrootOk
            rcases hrootOk with ⟨hnatParams, htyOk⟩
            cases hty : root.ty with
            | none => simp [hty] at htyOk
            | some st =>
              rcases st with ⟨sig, ty⟩
              simp only [hty] at htyOk
              refine ⟨cert, a, rootId, root, sig, ty, hwf, rfl, rfl, hrun,
                optRun_front hrun, hahead, hnatParams, hty, htyOk, hparams, hhash, hisa,
                fun ns hl => optRun_covered_head hrun hahead hnatParams (hl.trans hparams.symm), ?_⟩
              intro D hD
              exact ⟨Recheck.OptReplay.runOpt_refines hrun D hD,
                fun i hi => Recheck.OptReplay.runOpt_sound hrun D hD i hi⟩
      · cases hver
  | rc _ | rcOpt _ =>
    exfalso
    unfold verifyProgramRc at hver
    cases hhead : P.roots.head? with
    | none => simp [hhead] at hver
    | some pair =>
      obtain ⟨rootAddr, rootId⟩ := pair
      simp [hhead, hpol] at hver

/-- Soundness of `CompileClaim.verifyProgramRc` on a standard certificate
under `.zeroRc` policy. -/
theorem verifyProgramRc_zeroRc_sound_std {cfg : Recheck.Config} {P : Src.Program}
    {c : CompileClaim} {cert : Recheck.Cert}
    (hpol : c.policy = .zeroRc)
    (hver : verifyProgramRc cfg P c (.plain cert) = true) :
    ∃ (a : Recheck.Artifact) (rootId : Src.CId) (root : Recheck.Root)
      (sig : Rt.Sig) (ty : Rt.FoTy),
      c.WellFormed ∧
      P.roots.head? = some (c.target, rootId) ∧
      Recheck.runWithContracts cfg P cert = .ok a ∧
      Recheck.run cfg P cert = .ok a ∧
      Recheck.front cfg P cert = .ok (a.src, a.checked) ∧
      Own.Plain.selectRcPolicyForSrc a.src a.front.fir = .zeroRc ∧
      Own.Plain.checkContractPlainMap a.front.fir (Own.Plain.Program.canonical a.front.fir).bodies = true ∧
      a.roots.head? = some root ∧
      rootParamsAllNat a.src root = true ∧
      root.ty = some (sig, ty) ∧
      isImmortalViewType sig ty = true ∧
      root.params = c.abiArity ∧
      Ixon.Address.blake3Pure a.object = c.elfHash ∧
      Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program = true ∧
      (∀ ns : List Nat, ns.length = c.abiArity → a.front.Covered cert (0, ns)) ∧
      ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size →
        Sem.RefinesOn (a.front.Covered cert) (⟨a.src, a.checked⟩ : CheckedProgram)
          (Own.Plain.Program.canonical a.fir) ∧
        Sem.RefinesOn (a.front.Covered cert) a.front.source (a.linked D) ∧
        ∀ (i : Nat × List Nat), a.front.Covered cert i →
          (∀ k w, Lang.run (a.linked D) i k = .ok w →
            (∃ k' v, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k' = .ok v ∧
              a.front.view i.1 (Lang.obs v) = some w) ∨ a.front.GoesWrong i) ∧
          (¬ a.front.GoesWrong i → ∀ k, ¬ (Lang.run (a.linked D) i k).GoesWrong) ∧
          ((∀ k, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k = .timeout) →
            (∀ k, Lang.run (a.linked D) i k = .timeout) ∨
              ∃ k failure, Lang.run (a.linked D) i k = .resource failure) := by
  unfold verifyProgramRc at hver
  rw [Bool.and_eq_true] at hver
  rcases hver with ⟨hwf_b, hver⟩
  have hwf := (checkWellFormed_iff c).mp hwf_b
  cases hhead : P.roots.head? with
  | none => simp [hhead] at hver
  | some pair =>
    obtain ⟨rootAddr, rootId⟩ := pair
    simp only [hhead, hpol] at hver
    split at hver
    · next htarget =>
      have htargetEq : rootAddr = c.target := eq_of_beq htarget
      subst htargetEq
      cases hrunC : Recheck.runWithContracts cfg P cert with
      | error _ => simp [hrunC] at hver
      | ok a =>
        simp only [hrunC] at hver
        cases hahead : a.roots.head? with
        | none => simp [hahead] at hver
        | some root =>
          simp only [hahead, Bool.and_eq_true, beq_iff_eq] at hver
          rcases hver with ⟨⟨⟨⟨hrootOk, hrcPol⟩, hparams⟩, hhash⟩, hisa⟩
          unfold checkImmortalRoot at hrootOk
          rw [Bool.and_eq_true] at hrootOk
          rcases hrootOk with ⟨hnatParams, htyOk⟩
          cases hty : root.ty with
          | none => simp [hty] at htyOk
          | some st =>
            rcases st with ⟨sig, ty⟩
            simp only [hty] at htyOk
            obtain ⟨hrun, hcheckMap⟩ := Recheck.runWithContracts_parts hrunC
            have hcheckOwn : a.checkContractOwn = true :=
              (Recheck.Artifact.checkContractOwn_iff a).mpr hcheckMap
            refine ⟨a, rootId, root, sig, ty, hwf, rfl, rfl, hrun,
              Recheck.run_front hrun, hrcPol, hcheckMap, hahead, hnatParams, hty, htyOk,
              hparams, hhash, hisa,
              fun ns hl => Recheck.Artifact.covered_head hrun hahead hnatParams (hl.trans hparams.symm), ?_⟩
            intro D hD
            exact ⟨Recheck.recheck_contract_own_refines hrun hcheckOwn,
              Recheck.object_refines hrun D hD,
              fun i hi => Recheck.sound hrun D hD i hi⟩
    · cases hver

/-- Soundness of `CompileClaim.verifyProgramRc` under `.zeroRc` policy (covering both
standard `"ixcc/cert/1"` and certified `--opt` `"ixcc/opt-cert/1"`). -/
theorem verifyProgramRc_zeroRc_sound {cfg : Recheck.Config} {P : Src.Program}
    {c : CompileClaim} {rc : Recheck.RouteCert}
    (hpol : c.policy = .zeroRc)
    (hver : verifyProgramRc cfg P c rc = true) :
    (∃ (cert : Recheck.Cert) (a : Recheck.Artifact) (rootId : Src.CId) (root : Recheck.Root)
      (sig : Rt.Sig) (ty : Rt.FoTy),
      c.WellFormed ∧
      P.roots.head? = some (c.target, rootId) ∧
      rc = .plain cert ∧
      Recheck.runWithContracts cfg P cert = .ok a ∧
      Recheck.run cfg P cert = .ok a ∧
      Recheck.front cfg P cert = .ok (a.src, a.checked) ∧
      Own.Plain.selectRcPolicyForSrc a.src a.front.fir = .zeroRc ∧
      Own.Plain.checkContractPlainMap a.front.fir (Own.Plain.Program.canonical a.front.fir).bodies = true ∧
      a.roots.head? = some root ∧
      rootParamsAllNat a.src root = true ∧
      root.ty = some (sig, ty) ∧
      isImmortalViewType sig ty = true ∧
      root.params = c.abiArity ∧
      Ixon.Address.blake3Pure a.object = c.elfHash ∧
      Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program = true ∧
      (∀ ns : List Nat, ns.length = c.abiArity → a.front.Covered cert (0, ns)) ∧
      ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size →
        Sem.RefinesOn (a.front.Covered cert) (⟨a.src, a.checked⟩ : CheckedProgram)
          (Own.Plain.Program.canonical a.fir) ∧
        Sem.RefinesOn (a.front.Covered cert) a.front.source (a.linked D) ∧
        ∀ (i : Nat × List Nat), a.front.Covered cert i →
          (∀ k w, Lang.run (a.linked D) i k = .ok w →
            (∃ k' v, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k' = .ok v ∧
              a.front.view i.1 (Lang.obs v) = some w) ∨ a.front.GoesWrong i) ∧
          (¬ a.front.GoesWrong i → ∀ k, ¬ (Lang.run (a.linked D) i k).GoesWrong) ∧
          ((∀ k, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k = .timeout) →
            (∀ k, Lang.run (a.linked D) i k = .timeout) ∨
              ∃ k failure, Lang.run (a.linked D) i k = .resource failure)) ∨
    (
      ∃ (cert : Recheck.OptReplay.OptReplayCert) (a : Recheck.OptReplay.OptArtifact)
        (rootId : Src.CId) (root : Recheck.Root) (sig : Rt.Sig) (ty : Rt.FoTy),
        c.WellFormed ∧
        P.roots.head? = some (c.target, rootId) ∧
        rc = .opt cert ∧
        Recheck.OptReplay.runOptWithContracts cfg P cert = .ok a ∧
        Recheck.OptReplay.runOpt cfg P cert = .ok a ∧
        Recheck.front cfg P cert.base = .ok (a.front.src, a.front.checked) ∧
        Own.Plain.selectRcPolicyForSrc a.front.src a.front.fir = .zeroRc ∧
        Own.Plain.checkContractPlainMap a.front.fir (Own.Plain.Program.canonical a.front.fir).bodies = true ∧
        a.roots.head? = some root ∧
        rootParamsAllNat a.front.src root = true ∧
        root.ty = some (sig, ty) ∧
        isImmortalViewType sig ty = true ∧
        root.params = c.abiArity ∧
        Ixon.Address.blake3Pure a.backend.object = c.elfHash ∧
        Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program = true ∧
        (∀ ns : List Nat, ns.length = c.abiArity → a.front.Covered cert.base (0, ns)) ∧
        ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size →
          Sem.RefinesOn (a.front.Covered cert.base) (⟨a.front.src, a.front.checked⟩ : CheckedProgram)
            (Own.Plain.Program.canonical a.front.fir) ∧
          Sem.RefinesOn (a.front.Covered cert.base) a.front.source (a.linked D) ∧
          ∀ (i : Nat × List Nat), a.front.Covered cert.base i →
            (∀ k w, Lang.run (a.linked D) i k = .ok w →
              (∃ k' v, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) i k' = .ok v ∧
                a.front.view i.1 (Lang.obs v) = some w) ∨ a.front.GoesWrong i) ∧
            (¬ a.front.GoesWrong i → ∀ k, ¬ (Lang.run (a.linked D) i k).GoesWrong) ∧
            ((∀ k, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) i k = .timeout) →
              (∀ k, Lang.run (a.linked D) i k = .timeout) ∨
                ∃ k failure, Lang.run (a.linked D) i k = .resource failure)) := by
  cases rc with
  | plain cert =>
    obtain ⟨a, rootId, root, sig, ty, hwf, hhead, hrunC, hrun, hfront, hrcPol, hcheckMap,
      hahead, hnat, hty, htyOk, hparams, hhash, hisa, hcov, hsem⟩ :=
      verifyProgramRc_zeroRc_sound_std hpol hver
    exact .inl ⟨cert, a, rootId, root, sig, ty, hwf, hhead, rfl, hrunC, hrun, hfront,
      hrcPol, hcheckMap, hahead, hnat, hty, htyOk, hparams, hhash, hisa, hcov, hsem⟩
  | opt cert =>
    right
    unfold verifyProgramRc at hver
    rw [Bool.and_eq_true] at hver
    rcases hver with ⟨hwf_b, hver⟩
    have hwf := (checkWellFormed_iff c).mp hwf_b
    cases hhead : P.roots.head? with
    | none => simp [hhead] at hver
    | some pair =>
      obtain ⟨rootAddr, rootId⟩ := pair
      simp only [hhead, hpol] at hver
      split at hver
      · next htarget =>
        have htargetEq : rootAddr = c.target := eq_of_beq htarget
        subst htargetEq
        cases hrunC : Recheck.OptReplay.runOptWithContracts cfg P cert with
        | error _ => simp [hrunC] at hver
        | ok a =>
          simp only [hrunC] at hver
          cases hahead : a.roots.head? with
          | none => simp [hahead] at hver
          | some root =>
            simp only [hahead, Bool.and_eq_true, beq_iff_eq] at hver
            rcases hver with ⟨⟨⟨⟨hrootOk, hrcPol⟩, hparams⟩, hhash⟩, hisa⟩
            unfold checkImmortalRoot at hrootOk
            rw [Bool.and_eq_true] at hrootOk
            rcases hrootOk with ⟨hnatParams, htyOk⟩
            cases hty : root.ty with
            | none => simp [hty] at htyOk
            | some st =>
              rcases st with ⟨sig, ty⟩
              simp only [hty] at htyOk
              obtain ⟨hrun, hcheckMap, hownRef⟩ := optRunWithContracts_parts hrunC
              refine ⟨cert, a, rootId, root, sig, ty, hwf, rfl, rfl,
                hrunC, hrun, optRun_front hrun, hrcPol, hcheckMap, hahead, hnatParams,
                hty, htyOk, hparams, hhash, hisa,
                fun ns hl => optRun_covered_head hrun hahead hnatParams (hl.trans hparams.symm), ?_⟩
              intro D hD
              exact ⟨hownRef, Recheck.OptReplay.runOpt_refines hrun D hD,
                fun i hi => Recheck.OptReplay.runOpt_sound hrun D hD i hi⟩
      · cases hver
  | rc _ | rcOpt _ =>
    exfalso
    unfold verifyProgramRc at hver
    cases hhead : P.roots.head? with
    | none => simp [hhead] at hver
    | some pair =>
      obtain ⟨rootAddr, rootId⟩ := pair
      simp [hhead, hpol] at hver

/-- Soundness of `CompileClaim.verifyProgramRc` on a standard certificate
under `.plainRc` policy. -/
theorem verifyProgramRc_plainRc_sound_std {cfg : Recheck.Config} {P : Src.Program}
    {c : CompileClaim} {cert : Recheck.RcReplay.Cert}
    (hpol : c.policy = .plainRc)
    (hver : verifyProgramRc cfg P c (.rc cert) = true) :
    ∃ (a : Recheck.RcReplay.Artifact) (rootId : Src.CId)
      (root : Recheck.Root) (sig : Rt.Sig) (ty : Rt.FoTy),
      c.WellFormed ∧
      P.roots.head? = some (c.target, rootId) ∧
      Recheck.RcReplay.runUnified cfg P cert = .ok a ∧
      Recheck.front cfg P cert.base = .ok (a.front.src, a.front.checked) ∧
      a.roots.head? = some root ∧
      rootParamsAllNat a.front.src root = true ∧
      root.ty = some (sig, ty) ∧
      root.params = c.abiArity ∧
      Ixon.Address.blake3Pure a.backend.object = c.elfHash ∧
      Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program = true ∧
      (∀ ns : List Nat, ns.length = c.abiArity → a.front.Covered cert (0, ns)) ∧
      ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size →
        Sem.RefinesOn (a.front.Covered cert) a.front.source (a.linked D) ∧
        ∀ (i : Nat × List Nat), a.front.Covered cert i →
          (∀ clock output, Lang.run (a.linked D) i clock = .ok output →
            (∃ sourceClock value,
              Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram)
                i sourceClock = .ok value ∧
              a.front.view i.1 (Lang.obs value) = some output) ∨ a.front.GoesWrong i) ∧
          (¬ a.front.GoesWrong i →
            ∀ clock, ¬ (Lang.run (a.linked D) i clock).GoesWrong) ∧
          ((∀ clock, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram)
              i clock = .timeout) →
            (∀ clock, Lang.run (a.linked D) i clock = .timeout) ∨
              ∃ clock resource, Lang.run (a.linked D) i clock = .resource resource) := by
  unfold verifyProgramRc at hver
  rw [Bool.and_eq_true] at hver
  rcases hver with ⟨hwf_b, hver⟩
  have hwf := (checkWellFormed_iff c).mp hwf_b
  cases hhead : P.roots.head? with
  | none => simp [hhead] at hver
  | some pair =>
    obtain ⟨rootAddr, rootId⟩ := pair
    simp only [hhead, hpol] at hver
    split at hver
    · next htarget =>
      have htargetEq : rootAddr = c.target := eq_of_beq htarget
      subst htargetEq
      cases hrun : Recheck.RcReplay.runUnified cfg P cert with
      | error _ => simp [hrun] at hver
      | ok a =>
        simp only [hrun] at hver
        cases hahead : a.roots.head? with
        | none => simp [hahead] at hver
        | some root =>
          simp only [hahead, Bool.and_eq_true, beq_iff_eq] at hver
          rcases hver with ⟨⟨⟨hrootOk, hparams⟩, hhash⟩, hisa⟩
          unfold checkPlainRcRoot at hrootOk
          rw [Bool.and_eq_true] at hrootOk
          rcases hrootOk with ⟨hnatParams, htySome⟩
          cases hty : root.ty with
          | none => simp [hty] at htySome
          | some st =>
            rcases st with ⟨sig, ty⟩
            refine ⟨a, rootId, root, sig, ty, hwf, rfl, rfl,
              Recheck.RcReplay.runUnified_front hrun, hahead, hnatParams, hty, hparams, hhash, hisa,
              fun ns hl => Recheck.RcReplay.Artifact.covered_head_unified hrun hahead hnatParams
                (hl.trans hparams.symm), ?_⟩
            intro D hD
            exact ⟨Recheck.RcReplay.object_refinesUnified hrun D hD,
              fun i hi => Recheck.RcReplay.soundUnified hrun D hD i hi⟩
    · cases hver

/-- Soundness of `CompileClaim.verifyProgramRc` under `.plainRc` policy (covering both
standard `"ixcc/rc-cert/2"` via `RcReplay.soundUnified` and certified `--opt`
`"ixcc/rc-opt-cert/1"` via `OptReplay.runOpt_rc_sound`). -/
theorem verifyProgramRc_plainRc_sound {cfg : Recheck.Config} {P : Src.Program}
    {c : CompileClaim} {rc : Recheck.RouteCert}
    (hpol : c.policy = .plainRc)
    (hver : verifyProgramRc cfg P c rc = true) :
    (∃ (cert : Recheck.RcReplay.Cert) (a : Recheck.RcReplay.Artifact) (rootId : Src.CId)
      (root : Recheck.Root) (sig : Rt.Sig) (ty : Rt.FoTy),
      c.WellFormed ∧
      P.roots.head? = some (c.target, rootId) ∧
      rc = .rc cert ∧
      Recheck.RcReplay.runUnified cfg P cert = .ok a ∧
      Recheck.front cfg P cert.base = .ok (a.front.src, a.front.checked) ∧
      a.roots.head? = some root ∧
      rootParamsAllNat a.front.src root = true ∧
      root.ty = some (sig, ty) ∧
      root.params = c.abiArity ∧
      Ixon.Address.blake3Pure a.backend.object = c.elfHash ∧
      Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program = true ∧
      (∀ ns : List Nat, ns.length = c.abiArity → a.front.Covered cert (0, ns)) ∧
      ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size →
        Sem.RefinesOn (a.front.Covered cert) a.front.source (a.linked D) ∧
        ∀ (i : Nat × List Nat), a.front.Covered cert i →
          (∀ clock output, Lang.run (a.linked D) i clock = .ok output →
            (∃ sourceClock value,
              Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram)
                i sourceClock = .ok value ∧
              a.front.view i.1 (Lang.obs value) = some output) ∨ a.front.GoesWrong i) ∧
          (¬ a.front.GoesWrong i →
            ∀ clock, ¬ (Lang.run (a.linked D) i clock).GoesWrong) ∧
          ((∀ clock, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram)
              i clock = .timeout) →
            (∀ clock, Lang.run (a.linked D) i clock = .timeout) ∨
              ∃ clock resource, Lang.run (a.linked D) i clock = .resource resource)) ∨
    (
      ∃ (cert : Recheck.OptReplay.RcOptReplayCert) (a : Recheck.OptReplay.RcOptArtifact)
        (rootId : Src.CId) (root : Recheck.Root) (sig : Rt.Sig) (ty : Rt.FoTy),
        c.WellFormed ∧
        P.roots.head? = some (c.target, rootId) ∧
        rc = .rcOpt cert ∧
        Recheck.OptReplay.runOptRc cfg P cert = .ok a ∧
        Recheck.front cfg P cert.rc.base = .ok (a.front.src, a.front.checked) ∧
        a.roots.head? = some root ∧
        rootParamsAllNat a.front.src root = true ∧
        root.ty = some (sig, ty) ∧
        root.params = c.abiArity ∧
        Ixon.Address.blake3Pure a.backend.object = c.elfHash ∧
        Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program = true ∧
        (∀ ns : List Nat, ns.length = c.abiArity → a.front.Covered cert.rc (0, ns)) ∧
        ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size →
          Sem.RefinesOn (a.front.Covered cert.rc) a.front.source (a.linked D) ∧
          ∀ (i : Nat × List Nat), a.front.Covered cert.rc i →
            (∀ clock output, Lang.run (a.linked D) i clock = .ok output →
              (∃ sourceClock value,
                Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram)
                  i sourceClock = .ok value ∧
                a.front.view i.1 (Lang.obs value) = some output) ∨ a.front.GoesWrong i) ∧
            (¬ a.front.GoesWrong i →
              ∀ clock, ¬ (Lang.run (a.linked D) i clock).GoesWrong) ∧
            ((∀ clock, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram)
                i clock = .timeout) →
              (∀ clock, Lang.run (a.linked D) i clock = .timeout) ∨
                ∃ clock resource, Lang.run (a.linked D) i clock = .resource resource)) := by
  cases rc with
  | rc cert =>
    obtain ⟨a, rootId, root, sig, ty, hwf, hhead, hrun, hfront, hahead, hnat, hty,
      hparams, hhash, hisa, hcov, hsem⟩ := verifyProgramRc_plainRc_sound_std hpol hver
    exact .inl ⟨cert, a, rootId, root, sig, ty, hwf, hhead, rfl, hrun, hfront, hahead,
      hnat, hty, hparams, hhash, hisa, hcov, hsem⟩
  | rcOpt cert =>
    right
    unfold verifyProgramRc at hver
    rw [Bool.and_eq_true] at hver
    rcases hver with ⟨hwf_b, hver⟩
    have hwf := (checkWellFormed_iff c).mp hwf_b
    cases hhead : P.roots.head? with
    | none => simp [hhead] at hver
    | some pair =>
      obtain ⟨rootAddr, rootId⟩ := pair
      simp only [hhead, hpol] at hver
      split at hver
      · next htarget =>
        have htargetEq : rootAddr = c.target := eq_of_beq htarget
        subst htargetEq
        cases hrun : Recheck.OptReplay.runOptRc cfg P cert with
        | error _ => simp [hrun] at hver
        | ok a =>
          simp only [hrun] at hver
          cases hahead : a.roots.head? with
          | none => simp [hahead] at hver
          | some root =>
            simp only [hahead, Bool.and_eq_true, beq_iff_eq] at hver
            rcases hver with ⟨⟨⟨hrootOk, hparams⟩, hhash⟩, hisa⟩
            unfold checkPlainRcRoot at hrootOk
            rw [Bool.and_eq_true] at hrootOk
            rcases hrootOk with ⟨hnatParams, htySome⟩
            cases hty : root.ty with
            | none => simp [hty] at htySome
            | some st =>
              rcases st with ⟨sig, ty⟩
              refine ⟨cert, a, rootId, root, sig, ty, hwf, rfl, rfl, hrun,
                rcOptRun_front hrun, hahead, hnatParams, hty, hparams, hhash, hisa,
                fun ns hl => rcOptRun_covered_head hrun hahead hnatParams (hl.trans hparams.symm), ?_⟩
              intro D hD
              exact ⟨Recheck.OptReplay.runOpt_rc_refines hrun D hD,
                fun i hi => Recheck.OptReplay.runOpt_rc_sound hrun D hD i hi⟩
      · cases hver
  | plain _ | opt _ =>
    exfalso
    unfold verifyProgramRc at hver
    cases hhead : P.roots.head? with
    | none => simp [hhead] at hver
    | some pair =>
      obtain ⟨rootAddr, rootId⟩ := pair
      simp [hhead, hpol] at hver

/-- Standard-certificate (`Recheck.Cert.ofText`) soundness of `CompileClaim.verifyProgram`
under `.immortal` policy. -/
theorem verifyProgram_immortal_sound_std {cfg : Recheck.Config} {P : Src.Program}
    {c : CompileClaim} {certText : String} {cert : Recheck.Cert}
    (hpol : c.policy = .immortal)
    (hcert : Recheck.Cert.ofText certText = .ok cert)
    (hver : verifyProgram cfg P c .plain certText = true) :
    ∃ (a : Recheck.Artifact) (rootId : Src.CId) (root : Recheck.Root)
      (sig : Rt.Sig) (ty : Rt.FoTy),
      c.WellFormed ∧
      P.roots.head? = some (c.target, rootId) ∧
      Recheck.run cfg P cert = .ok a ∧
      Recheck.front cfg P cert = .ok (a.src, a.checked) ∧
      a.roots.head? = some root ∧
      rootParamsAllNat a.src root = true ∧
      root.ty = some (sig, ty) ∧
      isImmortalViewType sig ty = true ∧
      root.params = c.abiArity ∧
      Ixon.Address.blake3Pure a.object = c.elfHash ∧
      Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program = true ∧
      (∀ ns : List Nat, ns.length = c.abiArity → a.front.Covered cert (0, ns)) ∧
      ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size →
        Sem.RefinesOn (a.front.Covered cert) a.front.source (a.linked D) ∧
        ∀ (i : Nat × List Nat), a.front.Covered cert i →
          (∀ k w, Lang.run (a.linked D) i k = .ok w →
            (∃ k' v, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k' = .ok v ∧
              a.front.view i.1 (Lang.obs v) = some w) ∨ a.front.GoesWrong i) ∧
          (¬ a.front.GoesWrong i → ∀ k, ¬ (Lang.run (a.linked D) i k).GoesWrong) ∧
          ((∀ k, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k = .timeout) →
            (∀ k, Lang.run (a.linked D) i k = .timeout) ∨
              ∃ k failure, Lang.run (a.linked D) i k = .resource failure) := by
  exact verifyProgramRc_immortal_sound_std hpol
    ((verifyProgram_eq_of_decodeText
      (Recheck.RouteCert.decodeText_of_readsText (rc := .plain cert) hcert)).symm.trans hver)

/-- Soundness of `CompileClaim.verifyProgram` under `.immortal` policy (covering both
standard `"ixcc/cert/1"` via `Recheck.sound` and certified `--opt` `"ixcc/opt-cert/1"`
via `OptReplay.runOpt_sound`). -/
theorem verifyProgram_immortal_sound {cfg : Recheck.Config} {P : Src.Program}
    {c : CompileClaim} {route : Route} {certText : String}
    (hpol : c.policy = .immortal)
    (hver : verifyProgram cfg P c route certText = true) :
    (route = .plain ∧ ∃ (cert : Recheck.Cert) (a : Recheck.Artifact) (rootId : Src.CId) (root : Recheck.Root)
      (sig : Rt.Sig) (ty : Rt.FoTy),
      c.WellFormed ∧
      P.roots.head? = some (c.target, rootId) ∧
      Recheck.Cert.ofText certText = .ok cert ∧
      Recheck.run cfg P cert = .ok a ∧
      Recheck.front cfg P cert = .ok (a.src, a.checked) ∧
      a.roots.head? = some root ∧
      rootParamsAllNat a.src root = true ∧
      root.ty = some (sig, ty) ∧
      isImmortalViewType sig ty = true ∧
      root.params = c.abiArity ∧
      Ixon.Address.blake3Pure a.object = c.elfHash ∧
      Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program = true ∧
      (∀ ns : List Nat, ns.length = c.abiArity → a.front.Covered cert (0, ns)) ∧
      ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size →
        Sem.RefinesOn (a.front.Covered cert) a.front.source (a.linked D) ∧
        ∀ (i : Nat × List Nat), a.front.Covered cert i →
          (∀ k w, Lang.run (a.linked D) i k = .ok w →
            (∃ k' v, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k' = .ok v ∧
              a.front.view i.1 (Lang.obs v) = some w) ∨ a.front.GoesWrong i) ∧
          (¬ a.front.GoesWrong i → ∀ k, ¬ (Lang.run (a.linked D) i k).GoesWrong) ∧
          ((∀ k, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k = .timeout) →
            (∀ k, Lang.run (a.linked D) i k = .timeout) ∨
              ∃ k failure, Lang.run (a.linked D) i k = .resource failure)) ∨
    (route = .opt ∧
      ∃ (cert : Recheck.OptReplay.OptReplayCert) (a : Recheck.OptReplay.OptArtifact)
        (rootId : Src.CId) (root : Recheck.Root) (sig : Rt.Sig) (ty : Rt.FoTy),
        c.WellFormed ∧
        P.roots.head? = some (c.target, rootId) ∧
        Recheck.OptReplay.OptReplayCert.ofText certText = .ok cert ∧
        Recheck.OptReplay.runOpt cfg P cert = .ok a ∧
        Recheck.front cfg P cert.base = .ok (a.front.src, a.front.checked) ∧
        a.roots.head? = some root ∧
        rootParamsAllNat a.front.src root = true ∧
        root.ty = some (sig, ty) ∧
        isImmortalViewType sig ty = true ∧
        root.params = c.abiArity ∧
        Ixon.Address.blake3Pure a.backend.object = c.elfHash ∧
        Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program = true ∧
        (∀ ns : List Nat, ns.length = c.abiArity → a.front.Covered cert.base (0, ns)) ∧
        ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size →
          Sem.RefinesOn (a.front.Covered cert.base) a.front.source (a.linked D) ∧
          ∀ (i : Nat × List Nat), a.front.Covered cert.base i →
            (∀ k w, Lang.run (a.linked D) i k = .ok w →
              (∃ k' v, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) i k' = .ok v ∧
                a.front.view i.1 (Lang.obs v) = some w) ∨ a.front.GoesWrong i) ∧
            (¬ a.front.GoesWrong i → ∀ k, ¬ (Lang.run (a.linked D) i k).GoesWrong) ∧
            ((∀ k, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) i k = .timeout) →
              (∀ k, Lang.run (a.linked D) i k = .timeout) ∨
                ∃ k failure, Lang.run (a.linked D) i k = .resource failure)) := by
  unfold verifyProgram at hver
  cases hd : Recheck.RouteCert.decodeText route certText with
  | error _ => simp [hd] at hver
  | ok rc =>
    simp only [hd] at hver
    obtain ⟨hroute, hreads⟩ := Recheck.RouteCert.decodeText_ok hd
    subst hroute
    rcases verifyProgramRc_immortal_sound hpol hver with
      ⟨cert, a, rootId, root, sig, ty, hwf, hhead, hrc, rest⟩ |
      ⟨cert, a, rootId, root, sig, ty, hwf, hhead, hrc, rest⟩
    · subst hrc
      exact .inl ⟨rfl, cert, a, rootId, root, sig, ty, hwf, hhead, hreads, rest⟩
    · subst hrc
      exact .inr ⟨rfl, cert, a, rootId, root, sig, ty, hwf, hhead, hreads, rest⟩

/-- Standard-certificate (`Recheck.Cert.ofText`) soundness of `CompileClaim.verifyProgram`
under `.zeroRc` policy. -/
theorem verifyProgram_zeroRc_sound_std {cfg : Recheck.Config} {P : Src.Program}
    {c : CompileClaim} {certText : String} {cert : Recheck.Cert}
    (hpol : c.policy = .zeroRc)
    (hcert : Recheck.Cert.ofText certText = .ok cert)
    (hver : verifyProgram cfg P c .plain certText = true) :
    ∃ (a : Recheck.Artifact) (rootId : Src.CId) (root : Recheck.Root)
      (sig : Rt.Sig) (ty : Rt.FoTy),
      c.WellFormed ∧
      P.roots.head? = some (c.target, rootId) ∧
      Recheck.runWithContracts cfg P cert = .ok a ∧
      Recheck.run cfg P cert = .ok a ∧
      Recheck.front cfg P cert = .ok (a.src, a.checked) ∧
      Own.Plain.selectRcPolicyForSrc a.src a.front.fir = .zeroRc ∧
      Own.Plain.checkContractPlainMap a.front.fir (Own.Plain.Program.canonical a.front.fir).bodies = true ∧
      a.roots.head? = some root ∧
      rootParamsAllNat a.src root = true ∧
      root.ty = some (sig, ty) ∧
      isImmortalViewType sig ty = true ∧
      root.params = c.abiArity ∧
      Ixon.Address.blake3Pure a.object = c.elfHash ∧
      Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program = true ∧
      (∀ ns : List Nat, ns.length = c.abiArity → a.front.Covered cert (0, ns)) ∧
      ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size →
        Sem.RefinesOn (a.front.Covered cert) (⟨a.src, a.checked⟩ : CheckedProgram)
          (Own.Plain.Program.canonical a.fir) ∧
        Sem.RefinesOn (a.front.Covered cert) a.front.source (a.linked D) ∧
        ∀ (i : Nat × List Nat), a.front.Covered cert i →
          (∀ k w, Lang.run (a.linked D) i k = .ok w →
            (∃ k' v, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k' = .ok v ∧
              a.front.view i.1 (Lang.obs v) = some w) ∨ a.front.GoesWrong i) ∧
          (¬ a.front.GoesWrong i → ∀ k, ¬ (Lang.run (a.linked D) i k).GoesWrong) ∧
          ((∀ k, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k = .timeout) →
            (∀ k, Lang.run (a.linked D) i k = .timeout) ∨
              ∃ k failure, Lang.run (a.linked D) i k = .resource failure) := by
  exact verifyProgramRc_zeroRc_sound_std hpol
    ((verifyProgram_eq_of_decodeText
      (Recheck.RouteCert.decodeText_of_readsText (rc := .plain cert) hcert)).symm.trans hver)

/-- Soundness of `CompileClaim.verifyProgram` under `.zeroRc` policy (covering both
standard `"ixcc/cert/1"` and certified `--opt` `"ixcc/opt-cert/1"`). -/
theorem verifyProgram_zeroRc_sound {cfg : Recheck.Config} {P : Src.Program}
    {c : CompileClaim} {route : Route} {certText : String}
    (hpol : c.policy = .zeroRc)
    (hver : verifyProgram cfg P c route certText = true) :
    (route = .plain ∧ ∃ (cert : Recheck.Cert) (a : Recheck.Artifact) (rootId : Src.CId) (root : Recheck.Root)
      (sig : Rt.Sig) (ty : Rt.FoTy),
      c.WellFormed ∧
      P.roots.head? = some (c.target, rootId) ∧
      Recheck.Cert.ofText certText = .ok cert ∧
      Recheck.runWithContracts cfg P cert = .ok a ∧
      Recheck.run cfg P cert = .ok a ∧
      Recheck.front cfg P cert = .ok (a.src, a.checked) ∧
      Own.Plain.selectRcPolicyForSrc a.src a.front.fir = .zeroRc ∧
      Own.Plain.checkContractPlainMap a.front.fir (Own.Plain.Program.canonical a.front.fir).bodies = true ∧
      a.roots.head? = some root ∧
      rootParamsAllNat a.src root = true ∧
      root.ty = some (sig, ty) ∧
      isImmortalViewType sig ty = true ∧
      root.params = c.abiArity ∧
      Ixon.Address.blake3Pure a.object = c.elfHash ∧
      Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program = true ∧
      (∀ ns : List Nat, ns.length = c.abiArity → a.front.Covered cert (0, ns)) ∧
      ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size →
        Sem.RefinesOn (a.front.Covered cert) (⟨a.src, a.checked⟩ : CheckedProgram)
          (Own.Plain.Program.canonical a.fir) ∧
        Sem.RefinesOn (a.front.Covered cert) a.front.source (a.linked D) ∧
        ∀ (i : Nat × List Nat), a.front.Covered cert i →
          (∀ k w, Lang.run (a.linked D) i k = .ok w →
            (∃ k' v, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k' = .ok v ∧
              a.front.view i.1 (Lang.obs v) = some w) ∨ a.front.GoesWrong i) ∧
          (¬ a.front.GoesWrong i → ∀ k, ¬ (Lang.run (a.linked D) i k).GoesWrong) ∧
          ((∀ k, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k = .timeout) →
            (∀ k, Lang.run (a.linked D) i k = .timeout) ∨
              ∃ k failure, Lang.run (a.linked D) i k = .resource failure)) ∨
    (route = .opt ∧
      ∃ (cert : Recheck.OptReplay.OptReplayCert) (a : Recheck.OptReplay.OptArtifact)
        (rootId : Src.CId) (root : Recheck.Root) (sig : Rt.Sig) (ty : Rt.FoTy),
        c.WellFormed ∧
        P.roots.head? = some (c.target, rootId) ∧
        Recheck.OptReplay.OptReplayCert.ofText certText = .ok cert ∧
        Recheck.OptReplay.runOptWithContracts cfg P cert = .ok a ∧
        Recheck.OptReplay.runOpt cfg P cert = .ok a ∧
        Recheck.front cfg P cert.base = .ok (a.front.src, a.front.checked) ∧
        Own.Plain.selectRcPolicyForSrc a.front.src a.front.fir = .zeroRc ∧
        Own.Plain.checkContractPlainMap a.front.fir (Own.Plain.Program.canonical a.front.fir).bodies = true ∧
        a.roots.head? = some root ∧
        rootParamsAllNat a.front.src root = true ∧
        root.ty = some (sig, ty) ∧
        isImmortalViewType sig ty = true ∧
        root.params = c.abiArity ∧
        Ixon.Address.blake3Pure a.backend.object = c.elfHash ∧
        Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program = true ∧
        (∀ ns : List Nat, ns.length = c.abiArity → a.front.Covered cert.base (0, ns)) ∧
        ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size →
          Sem.RefinesOn (a.front.Covered cert.base) (⟨a.front.src, a.front.checked⟩ : CheckedProgram)
            (Own.Plain.Program.canonical a.front.fir) ∧
          Sem.RefinesOn (a.front.Covered cert.base) a.front.source (a.linked D) ∧
          ∀ (i : Nat × List Nat), a.front.Covered cert.base i →
            (∀ k w, Lang.run (a.linked D) i k = .ok w →
              (∃ k' v, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) i k' = .ok v ∧
                a.front.view i.1 (Lang.obs v) = some w) ∨ a.front.GoesWrong i) ∧
            (¬ a.front.GoesWrong i → ∀ k, ¬ (Lang.run (a.linked D) i k).GoesWrong) ∧
            ((∀ k, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) i k = .timeout) →
              (∀ k, Lang.run (a.linked D) i k = .timeout) ∨
                ∃ k failure, Lang.run (a.linked D) i k = .resource failure)) := by
  unfold verifyProgram at hver
  cases hd : Recheck.RouteCert.decodeText route certText with
  | error _ => simp [hd] at hver
  | ok rc =>
    simp only [hd] at hver
    obtain ⟨hroute, hreads⟩ := Recheck.RouteCert.decodeText_ok hd
    subst hroute
    rcases verifyProgramRc_zeroRc_sound hpol hver with
      ⟨cert, a, rootId, root, sig, ty, hwf, hhead, hrc, rest⟩ |
      ⟨cert, a, rootId, root, sig, ty, hwf, hhead, hrc, rest⟩
    · subst hrc
      exact .inl ⟨rfl, cert, a, rootId, root, sig, ty, hwf, hhead, hreads, rest⟩
    · subst hrc
      exact .inr ⟨rfl, cert, a, rootId, root, sig, ty, hwf, hhead, hreads, rest⟩

/-- Standard-certificate (`RcReplay.Cert.ofText`) soundness of `CompileClaim.verifyProgram`
under `.plainRc` policy. -/
theorem verifyProgram_plainRc_sound_std {cfg : Recheck.Config} {P : Src.Program}
    {c : CompileClaim} {certText : String} {cert : Recheck.RcReplay.Cert}
    (hpol : c.policy = .plainRc)
    (hcert : Recheck.RcReplay.Cert.ofText certText = .ok cert)
    (hver : verifyProgram cfg P c .rc certText = true) :
    ∃ (a : Recheck.RcReplay.Artifact) (rootId : Src.CId)
      (root : Recheck.Root) (sig : Rt.Sig) (ty : Rt.FoTy),
      c.WellFormed ∧
      P.roots.head? = some (c.target, rootId) ∧
      Recheck.RcReplay.runUnified cfg P cert = .ok a ∧
      Recheck.front cfg P cert.base = .ok (a.front.src, a.front.checked) ∧
      a.roots.head? = some root ∧
      rootParamsAllNat a.front.src root = true ∧
      root.ty = some (sig, ty) ∧
      root.params = c.abiArity ∧
      Ixon.Address.blake3Pure a.backend.object = c.elfHash ∧
      Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program = true ∧
      (∀ ns : List Nat, ns.length = c.abiArity → a.front.Covered cert (0, ns)) ∧
      ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size →
        Sem.RefinesOn (a.front.Covered cert) a.front.source (a.linked D) ∧
        ∀ (i : Nat × List Nat), a.front.Covered cert i →
          (∀ clock output, Lang.run (a.linked D) i clock = .ok output →
            (∃ sourceClock value,
              Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram)
                i sourceClock = .ok value ∧
              a.front.view i.1 (Lang.obs value) = some output) ∨ a.front.GoesWrong i) ∧
          (¬ a.front.GoesWrong i →
            ∀ clock, ¬ (Lang.run (a.linked D) i clock).GoesWrong) ∧
          ((∀ clock, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram)
              i clock = .timeout) →
            (∀ clock, Lang.run (a.linked D) i clock = .timeout) ∨
              ∃ clock resource, Lang.run (a.linked D) i clock = .resource resource) := by
  exact verifyProgramRc_plainRc_sound_std hpol
    ((verifyProgram_eq_of_decodeText
      (Recheck.RouteCert.decodeText_of_readsText (rc := .rc cert) hcert)).symm.trans hver)

/-- Soundness of `CompileClaim.verifyProgram` under `.plainRc` policy (covering both
standard `"ixcc/rc-cert/2"` via `RcReplay.soundUnified` and certified `--opt`
`"ixcc/rc-opt-cert/1"` via `OptReplay.runOpt_rc_sound`). -/
theorem verifyProgram_plainRc_sound {cfg : Recheck.Config} {P : Src.Program}
    {c : CompileClaim} {route : Route} {certText : String}
    (hpol : c.policy = .plainRc)
    (hver : verifyProgram cfg P c route certText = true) :
    (route = .rc ∧ ∃ (cert : Recheck.RcReplay.Cert) (a : Recheck.RcReplay.Artifact) (rootId : Src.CId)
      (root : Recheck.Root) (sig : Rt.Sig) (ty : Rt.FoTy),
      c.WellFormed ∧
      P.roots.head? = some (c.target, rootId) ∧
      Recheck.RcReplay.Cert.ofText certText = .ok cert ∧
      Recheck.RcReplay.runUnified cfg P cert = .ok a ∧
      Recheck.front cfg P cert.base = .ok (a.front.src, a.front.checked) ∧
      a.roots.head? = some root ∧
      rootParamsAllNat a.front.src root = true ∧
      root.ty = some (sig, ty) ∧
      root.params = c.abiArity ∧
      Ixon.Address.blake3Pure a.backend.object = c.elfHash ∧
      Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program = true ∧
      (∀ ns : List Nat, ns.length = c.abiArity → a.front.Covered cert (0, ns)) ∧
      ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size →
        Sem.RefinesOn (a.front.Covered cert) a.front.source (a.linked D) ∧
        ∀ (i : Nat × List Nat), a.front.Covered cert i →
          (∀ clock output, Lang.run (a.linked D) i clock = .ok output →
            (∃ sourceClock value,
              Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram)
                i sourceClock = .ok value ∧
              a.front.view i.1 (Lang.obs value) = some output) ∨ a.front.GoesWrong i) ∧
          (¬ a.front.GoesWrong i →
            ∀ clock, ¬ (Lang.run (a.linked D) i clock).GoesWrong) ∧
          ((∀ clock, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram)
              i clock = .timeout) →
            (∀ clock, Lang.run (a.linked D) i clock = .timeout) ∨
              ∃ clock resource, Lang.run (a.linked D) i clock = .resource resource)) ∨
    (route = .rcOpt ∧
      ∃ (cert : Recheck.OptReplay.RcOptReplayCert) (a : Recheck.OptReplay.RcOptArtifact)
        (rootId : Src.CId) (root : Recheck.Root) (sig : Rt.Sig) (ty : Rt.FoTy),
        c.WellFormed ∧
        P.roots.head? = some (c.target, rootId) ∧
        Recheck.OptReplay.RcOptReplayCert.ofText certText = .ok cert ∧
        Recheck.OptReplay.runOptRc cfg P cert = .ok a ∧
        Recheck.front cfg P cert.rc.base = .ok (a.front.src, a.front.checked) ∧
        a.roots.head? = some root ∧
        rootParamsAllNat a.front.src root = true ∧
        root.ty = some (sig, ty) ∧
        root.params = c.abiArity ∧
        Ixon.Address.blake3Pure a.backend.object = c.elfHash ∧
        Xv.Select.programAllowsIsa cfg.requireIsa a.backend.program = true ∧
        (∀ ns : List Nat, ns.length = c.abiArity → a.front.Covered cert.rc (0, ns)) ∧
        ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size →
          Sem.RefinesOn (a.front.Covered cert.rc) a.front.source (a.linked D) ∧
          ∀ (i : Nat × List Nat), a.front.Covered cert.rc i →
            (∀ clock output, Lang.run (a.linked D) i clock = .ok output →
              (∃ sourceClock value,
                Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram)
                  i sourceClock = .ok value ∧
                a.front.view i.1 (Lang.obs value) = some output) ∨ a.front.GoesWrong i) ∧
            (¬ a.front.GoesWrong i →
              ∀ clock, ¬ (Lang.run (a.linked D) i clock).GoesWrong) ∧
            ((∀ clock, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram)
                i clock = .timeout) →
              (∀ clock, Lang.run (a.linked D) i clock = .timeout) ∨
                ∃ clock resource, Lang.run (a.linked D) i clock = .resource resource)) := by
  unfold verifyProgram at hver
  cases hd : Recheck.RouteCert.decodeText route certText with
  | error _ => simp [hd] at hver
  | ok rc =>
    simp only [hd] at hver
    obtain ⟨hroute, hreads⟩ := Recheck.RouteCert.decodeText_ok hd
    subst hroute
    rcases verifyProgramRc_plainRc_sound hpol hver with
      ⟨cert, a, rootId, root, sig, ty, hwf, hhead, hrc, rest⟩ |
      ⟨cert, a, rootId, root, sig, ty, hwf, hhead, hrc, rest⟩
    · subst hrc
      exact .inl ⟨rfl, cert, a, rootId, root, sig, ty, hwf, hhead, hreads, rest⟩
    · subst hrc
      exact .inr ⟨rfl, cert, a, rootId, root, sig, ty, hwf, hhead, hreads, rest⟩

/-- End-to-end byte-level soundness of `CompileClaim.verifyBytes` under `.immortal` policy
(covering both standard `"ixcc/cert/1"` and certified `--opt` `"ixcc/opt-cert/1"`),
exposing `Recheck.ingress`, `Ixon.V3.decodeAnonymousEnv`, the certified kernel's acceptance of the whole
environment (`Src.KernelFront.accept`, `accept_spec`),
`Src.Ingress.readConsts` of the records the seeds reach
(`Src.Ingress.reach`) with the pins of the kernel's admitted table, the
program read against the kernel's reading (`Recheck.ingress_parts`), canonical relevance over the kernel
(`Recheck.checkCanonicalRelevance_iff`), `Recheck.front` (`Src.Relevance.Proof.WellAnnotated`),
and `verifyProgram_immortal_sound`. -/
theorem verifyBytes_immortal_sound {cfg : Recheck.Config} {envBytes : ByteArray}
    {equations : Lean.Json} {c : CompileClaim} {route : Route} {certText : String}
    (hpol : c.policy = .immortal)
    (hver : verifyBytes cfg envBytes equations c route certText = true) :
    ∃ (inp : Recheck.Input),
      c.WellFormed ∧
      Recheck.ingress envBytes equations (selectTargetRoots cfg equations c.target) = .ok inp ∧
      Ixon.V3.decodeAnonymousEnv envBytes = .ok inp.env ∧
      Src.KernelFront.accept inp.env Src.KernelFront.defaultLimits = .ok inp.kernel.acc ∧
      Src.KernelFront.AcceptedFrom inp.env Src.KernelFront.defaultLimits inp.kernel.acc ∧
      Ix.Kernel.Admission.checkBytesTieredUsing (Src.KernelFront.preludeSource inp.kernel.acc.pre)
        Src.KernelFront.hash inp.kernel.acc.binding inp.kernel.acc.limits inp.kernel.acc.records
        inp.kernel.acc.blobs inp.kernel.acc.hints.lookup = .ok (inp.kernel.acc.env, inp.kernel.acc.tier) ∧
      Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd ∧
      inp.kernel.fe = Ix.Kernel.mkFEnv inp.kernel.acc.env ∧
      (∃ rawHints chosen records rawProg,
        Src.Hints.ofK1Json equations = .ok rawHints ∧
        Recheck.selectRoots rawHints.roots (selectTargetRoots cfg equations c.target) = .ok chosen ∧
        chosen.isEmpty = false ∧
        Src.Ingress.reach inp.env (Src.Ingress.Seeds.of rawHints
          (Src.KernelFront.pinsOfTable inp.kernel.acc.table)) = .ok records ∧
        Src.Ingress.readConsts inp.env records (chosen.map (·.1)) = .ok rawProg ∧
        inp.program = { rawProg with
          known := Src.Pinned.known
            { rawProg with known := { pins := Src.KernelFront.pinsOfTable inp.kernel.acc.table } } }) ∧
      inp.env.root = c.env ∧
      inp.env.bindingAddress = c.roleTable ∧
      ((∃ (cert : Recheck.Cert) (a : Recheck.Artifact)
          (rootId : Src.CId) (root : Recheck.Root) (sig : Rt.Sig) (ty : Rt.FoTy),
        inp.program.roots.head? = some (c.target, rootId) ∧
        Recheck.Cert.ofText certText = .ok cert ∧
        Recheck.run cfg inp.program cert = .ok a ∧
        Recheck.front cfg inp.program cert = .ok (a.src, a.checked) ∧
        (∃ table installed,
          Src.Table.ofCert cfg.table inp.program cert.table = .ok table ∧
          inp.kernel.annotateChecked { inp.program with table } = .ok cert.relevance ∧
          Src.Relevance.install { inp.program with table } cert.relevance = .ok installed ∧
          Src.Relevance.check installed cert.relevance = .ok a.checked ∧
          Src.Relevance.Proof.WellAnnotated installed cert.relevance a.checked ∧
          a.src = Src.Lazify.run installed a.checked.keys) ∧
        a.roots.head? = some root ∧
        rootParamsAllNat a.src root = true ∧
        root.ty = some (sig, ty) ∧
        isImmortalViewType sig ty = true ∧
        root.params = c.abiArity ∧
        Ixon.Address.blake3Pure a.object = c.elfHash ∧
        (∀ ns : List Nat, ns.length = c.abiArity → a.front.Covered cert (0, ns)) ∧
        ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size →
          Sem.RefinesOn (a.front.Covered cert) a.front.source (a.linked D) ∧
          ∀ (i : Nat × List Nat), a.front.Covered cert i →
            (∀ k w, Lang.run (a.linked D) i k = .ok w →
              (∃ k' v, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k' = .ok v ∧
                a.front.view i.1 (Lang.obs v) = some w) ∨ a.front.GoesWrong i) ∧
            (¬ a.front.GoesWrong i → ∀ k, ¬ (Lang.run (a.linked D) i k).GoesWrong) ∧
            ((∀ k, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k = .timeout) →
              (∀ k, Lang.run (a.linked D) i k = .timeout) ∨
                ∃ k failure, Lang.run (a.linked D) i k = .resource failure)) ∨
       (∃ (cert : Recheck.OptReplay.OptReplayCert) (a : Recheck.OptReplay.OptArtifact)
          (rootId : Src.CId) (root : Recheck.Root) (sig : Rt.Sig) (ty : Rt.FoTy),
        inp.program.roots.head? = some (c.target, rootId) ∧
        Recheck.OptReplay.OptReplayCert.ofText certText = .ok cert ∧
        Recheck.OptReplay.runOpt cfg inp.program cert = .ok a ∧
        Recheck.front cfg inp.program cert.base = .ok (a.front.src, a.front.checked) ∧
        (∃ table installed,
          Src.Table.ofCert cfg.table inp.program cert.base.table = .ok table ∧
          inp.kernel.annotateChecked { inp.program with table } = .ok cert.base.relevance ∧
          Src.Relevance.install { inp.program with table } cert.base.relevance = .ok installed ∧
          Src.Relevance.check installed cert.base.relevance = .ok a.front.checked ∧
          Src.Relevance.Proof.WellAnnotated installed cert.base.relevance a.front.checked ∧
          a.front.src = Src.Lazify.run installed a.front.checked.keys) ∧
        a.roots.head? = some root ∧
        rootParamsAllNat a.front.src root = true ∧
        root.ty = some (sig, ty) ∧
        isImmortalViewType sig ty = true ∧
        root.params = c.abiArity ∧
        Ixon.Address.blake3Pure a.backend.object = c.elfHash ∧
        (∀ ns : List Nat, ns.length = c.abiArity → a.front.Covered cert.base (0, ns)) ∧
        ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size →
          Sem.RefinesOn (a.front.Covered cert.base) a.front.source (a.linked D) ∧
          ∀ (i : Nat × List Nat), a.front.Covered cert.base i →
            (∀ k w, Lang.run (a.linked D) i k = .ok w →
              (∃ k' v, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) i k' = .ok v ∧
                a.front.view i.1 (Lang.obs v) = some w) ∨ a.front.GoesWrong i) ∧
            (¬ a.front.GoesWrong i → ∀ k, ¬ (Lang.run (a.linked D) i k).GoesWrong) ∧
            ((∀ k, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) i k = .timeout) →
              (∀ k, Lang.run (a.linked D) i k = .timeout) ∨
                ∃ k failure, Lang.run (a.linked D) i k = .resource failure))) := by
  unfold verifyBytes at hver
  cases hing : Recheck.ingress envBytes equations (selectTargetRoots cfg equations c.target) with
  | error e => simp [hing] at hver
  | ok inp =>
    simp only [hing, Bool.and_eq_true] at hver
    obtain ⟨⟨⟨⟨⟨henv_b, hrole_b⟩, _hseed⟩, hcanonRel⟩, _hdefAsserts⟩, hprog⟩ := hver
    have henv : inp.env.root = c.env := eq_of_beq henv_b
    have hrole : inp.env.bindingAddress = c.roleTable := eq_of_beq hrole_b
    obtain ⟨hdec, hacc, hfrom, htier, hrd, hfe, hingProg⟩ := Recheck.ingress_parts hing
    rcases verifyProgram_immortal_sound hpol hprog with
      ⟨hr, cert, a, rootId, root, sig, ty, hwf, hhead, hcert, hrun, hfront, hahead,
        hnatParams, hty, htyOk, hparams, hhash, -, hcov, hsem⟩ |
      ⟨hr, cert, a, rootId, root, sig, ty, hwf, hhead, hoc, hrun, hfront, hahead,
        hnatParams, hty, htyOk, hparams, hhash, -, hcov, hsem⟩
    · simp only [checkCertCanonicalRelevance, hr, hpol, hcert] at hcanonRel
      obtain ⟨table₀, htab₀, hann⟩ :=
        (Recheck.checkCanonicalRelevance_iff cfg inp cert.table cert.relevance).mp hcanonRel
      obtain ⟨table, installed, htab, hinst, hchk, hwa, hlaz⟩ :=
        Recheck.front_wellAnnotated hfront
      have htabEq : table₀ = table := by
        rw [htab₀] at htab; cases htab; rfl
      subst htabEq
      exact ⟨inp, hwf, rfl, hdec, hacc, hfrom, htier, hrd, hfe, hingProg, henv, hrole,
        .inl ⟨cert, a, rootId, root, sig, ty, hhead, hcert, hrun, hfront,
          ⟨table₀, installed, htab₀, hann, hinst, hchk, hwa, hlaz⟩,
          hahead, hnatParams, hty, htyOk, hparams, hhash, hcov, hsem⟩⟩
    · simp only [checkCertCanonicalRelevance, hr, hpol, hoc] at hcanonRel
      obtain ⟨table₀, htab₀, hann⟩ :=
        (Recheck.checkCanonicalRelevance_iff cfg inp cert.base.table cert.base.relevance).mp hcanonRel
      obtain ⟨table, installed, htab, hinst, hchk, hwa, hlaz⟩ :=
        Recheck.front_wellAnnotated hfront
      have htabEq : table₀ = table := by
        rw [htab₀] at htab; cases htab; rfl
      subst htabEq
      exact ⟨inp, hwf, rfl, hdec, hacc, hfrom, htier, hrd, hfe, hingProg, henv, hrole,
        .inr ⟨cert, a, rootId, root, sig, ty, hhead, hoc, hrun, hfront,
          ⟨table₀, installed, htab₀, hann, hinst, hchk, hwa, hlaz⟩,
          hahead, hnatParams, hty, htyOk, hparams, hhash, hcov, hsem⟩⟩

/-- End-to-end byte-level soundness of `CompileClaim.verifyBytes` under `.zeroRc` policy
(covering both standard `"ixcc/cert/1"` and certified `--opt` `"ixcc/opt-cert/1"`),
exposing `Recheck.ingress`, `Ixon.V3.decodeAnonymousEnv`, the certified kernel's acceptance of the whole
environment (`Src.KernelFront.accept`, `accept_spec`),
`Src.Ingress.readConsts` of the records the seeds reach
(`Src.Ingress.reach`) with the pins of the kernel's admitted table, the
program read against the kernel's reading (`Recheck.ingress_parts`), canonical relevance over the kernel
(`Recheck.checkCanonicalRelevance_iff`), `Recheck.front` (`Src.Relevance.Proof.WellAnnotated`),
and `verifyProgram_zeroRc_sound`. -/
theorem verifyBytes_zeroRc_sound {cfg : Recheck.Config} {envBytes : ByteArray}
    {equations : Lean.Json} {c : CompileClaim} {route : Route} {certText : String}
    (hpol : c.policy = .zeroRc)
    (hver : verifyBytes cfg envBytes equations c route certText = true) :
    ∃ (inp : Recheck.Input),
      c.WellFormed ∧
      Recheck.ingress envBytes equations (selectTargetRoots cfg equations c.target) = .ok inp ∧
      Ixon.V3.decodeAnonymousEnv envBytes = .ok inp.env ∧
      Src.KernelFront.accept inp.env Src.KernelFront.defaultLimits = .ok inp.kernel.acc ∧
      Src.KernelFront.AcceptedFrom inp.env Src.KernelFront.defaultLimits inp.kernel.acc ∧
      Ix.Kernel.Admission.checkBytesTieredUsing (Src.KernelFront.preludeSource inp.kernel.acc.pre)
        Src.KernelFront.hash inp.kernel.acc.binding inp.kernel.acc.limits inp.kernel.acc.records
        inp.kernel.acc.blobs inp.kernel.acc.hints.lookup = .ok (inp.kernel.acc.env, inp.kernel.acc.tier) ∧
      Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd ∧
      inp.kernel.fe = Ix.Kernel.mkFEnv inp.kernel.acc.env ∧
      (∃ rawHints chosen records rawProg,
        Src.Hints.ofK1Json equations = .ok rawHints ∧
        Recheck.selectRoots rawHints.roots (selectTargetRoots cfg equations c.target) = .ok chosen ∧
        chosen.isEmpty = false ∧
        Src.Ingress.reach inp.env (Src.Ingress.Seeds.of rawHints
          (Src.KernelFront.pinsOfTable inp.kernel.acc.table)) = .ok records ∧
        Src.Ingress.readConsts inp.env records (chosen.map (·.1)) = .ok rawProg ∧
        inp.program = { rawProg with
          known := Src.Pinned.known
            { rawProg with known := { pins := Src.KernelFront.pinsOfTable inp.kernel.acc.table } } }) ∧
      inp.env.root = c.env ∧
      inp.env.bindingAddress = c.roleTable ∧
      ((∃ (cert : Recheck.Cert) (a : Recheck.Artifact)
          (rootId : Src.CId) (root : Recheck.Root) (sig : Rt.Sig) (ty : Rt.FoTy),
        inp.program.roots.head? = some (c.target, rootId) ∧
        Recheck.Cert.ofText certText = .ok cert ∧
        Recheck.runWithContracts cfg inp.program cert = .ok a ∧
        Recheck.run cfg inp.program cert = .ok a ∧
        Recheck.front cfg inp.program cert = .ok (a.src, a.checked) ∧
        (∃ table installed,
          Src.Table.ofCert cfg.table inp.program cert.table = .ok table ∧
          inp.kernel.annotateChecked { inp.program with table } = .ok cert.relevance ∧
          Src.Relevance.install { inp.program with table } cert.relevance = .ok installed ∧
          Src.Relevance.check installed cert.relevance = .ok a.checked ∧
          Src.Relevance.Proof.WellAnnotated installed cert.relevance a.checked ∧
          a.src = Src.Lazify.run installed a.checked.keys) ∧
        Own.Plain.selectRcPolicyForSrc a.src a.front.fir = .zeroRc ∧
        Own.Plain.checkContractPlainMap a.front.fir (Own.Plain.Program.canonical a.front.fir).bodies = true ∧
        a.roots.head? = some root ∧
        rootParamsAllNat a.src root = true ∧
        root.ty = some (sig, ty) ∧
        isImmortalViewType sig ty = true ∧
        root.params = c.abiArity ∧
        Ixon.Address.blake3Pure a.object = c.elfHash ∧
        (∀ ns : List Nat, ns.length = c.abiArity → a.front.Covered cert (0, ns)) ∧
        ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size →
          Sem.RefinesOn (a.front.Covered cert) (⟨a.src, a.checked⟩ : CheckedProgram)
            (Own.Plain.Program.canonical a.fir) ∧
          Sem.RefinesOn (a.front.Covered cert) a.front.source (a.linked D) ∧
          ∀ (i : Nat × List Nat), a.front.Covered cert i →
            (∀ k w, Lang.run (a.linked D) i k = .ok w →
              (∃ k' v, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k' = .ok v ∧
                a.front.view i.1 (Lang.obs v) = some w) ∨ a.front.GoesWrong i) ∧
            (¬ a.front.GoesWrong i → ∀ k, ¬ (Lang.run (a.linked D) i k).GoesWrong) ∧
            ((∀ k, Lang.run (⟨a.src, a.checked⟩ : CheckedProgram) i k = .timeout) →
              (∀ k, Lang.run (a.linked D) i k = .timeout) ∨
                ∃ k failure, Lang.run (a.linked D) i k = .resource failure)) ∨
       (∃ (cert : Recheck.OptReplay.OptReplayCert) (a : Recheck.OptReplay.OptArtifact)
          (rootId : Src.CId) (root : Recheck.Root) (sig : Rt.Sig) (ty : Rt.FoTy),
        inp.program.roots.head? = some (c.target, rootId) ∧
        Recheck.OptReplay.OptReplayCert.ofText certText = .ok cert ∧
        Recheck.OptReplay.runOptWithContracts cfg inp.program cert = .ok a ∧
        Recheck.OptReplay.runOpt cfg inp.program cert = .ok a ∧
        Recheck.front cfg inp.program cert.base = .ok (a.front.src, a.front.checked) ∧
        (∃ table installed,
          Src.Table.ofCert cfg.table inp.program cert.base.table = .ok table ∧
          inp.kernel.annotateChecked { inp.program with table } = .ok cert.base.relevance ∧
          Src.Relevance.install { inp.program with table } cert.base.relevance = .ok installed ∧
          Src.Relevance.check installed cert.base.relevance = .ok a.front.checked ∧
          Src.Relevance.Proof.WellAnnotated installed cert.base.relevance a.front.checked ∧
          a.front.src = Src.Lazify.run installed a.front.checked.keys) ∧
        Own.Plain.selectRcPolicyForSrc a.front.src a.front.fir = .zeroRc ∧
        Own.Plain.checkContractPlainMap a.front.fir (Own.Plain.Program.canonical a.front.fir).bodies = true ∧
        a.roots.head? = some root ∧
        rootParamsAllNat a.front.src root = true ∧
        root.ty = some (sig, ty) ∧
        isImmortalViewType sig ty = true ∧
        root.params = c.abiArity ∧
        Ixon.Address.blake3Pure a.backend.object = c.elfHash ∧
        (∀ ns : List Nat, ns.length = c.abiArity → a.front.Covered cert.base (0, ns)) ∧
        ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size →
          Sem.RefinesOn (a.front.Covered cert.base) (⟨a.front.src, a.front.checked⟩ : CheckedProgram)
            (Own.Plain.Program.canonical a.front.fir) ∧
          Sem.RefinesOn (a.front.Covered cert.base) a.front.source (a.linked D) ∧
          ∀ (i : Nat × List Nat), a.front.Covered cert.base i →
            (∀ k w, Lang.run (a.linked D) i k = .ok w →
              (∃ k' v, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) i k' = .ok v ∧
                a.front.view i.1 (Lang.obs v) = some w) ∨ a.front.GoesWrong i) ∧
            (¬ a.front.GoesWrong i → ∀ k, ¬ (Lang.run (a.linked D) i k).GoesWrong) ∧
            ((∀ k, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram) i k = .timeout) →
              (∀ k, Lang.run (a.linked D) i k = .timeout) ∨
                ∃ k failure, Lang.run (a.linked D) i k = .resource failure))) := by
  unfold verifyBytes at hver
  cases hing : Recheck.ingress envBytes equations (selectTargetRoots cfg equations c.target) with
  | error e => simp [hing] at hver
  | ok inp =>
    simp only [hing, Bool.and_eq_true] at hver
    obtain ⟨⟨⟨⟨⟨henv_b, hrole_b⟩, _hseed⟩, hcanonRel⟩, _hdefAsserts⟩, hprog⟩ := hver
    have henv : inp.env.root = c.env := eq_of_beq henv_b
    have hrole : inp.env.bindingAddress = c.roleTable := eq_of_beq hrole_b
    obtain ⟨hdec, hacc, hfrom, htier, hrd, hfe, hingProg⟩ := Recheck.ingress_parts hing
    rcases verifyProgram_zeroRc_sound hpol hprog with
      ⟨hr, cert, a, rootId, root, sig, ty, hwf, hhead, hcert, hrunC, hrun, hfront,
        hrcPol, hcheckMap, hahead, hnatParams, hty, htyOk, hparams, hhash, -, hcov, hsem⟩ |
      ⟨hr, cert, a, rootId, root, sig, ty, hwf, hhead, hoc, hrunC, hrun, hfront,
        hrcPol, hcheckMap, hahead, hnatParams, hty, htyOk, hparams, hhash, -, hcov, hsem⟩
    · simp only [checkCertCanonicalRelevance, hr, hpol, hcert] at hcanonRel
      obtain ⟨table₀, htab₀, hann⟩ :=
        (Recheck.checkCanonicalRelevance_iff cfg inp cert.table cert.relevance).mp hcanonRel
      obtain ⟨table, installed, htab, hinst, hchk, hwa, hlaz⟩ :=
        Recheck.front_wellAnnotated hfront
      have htabEq : table₀ = table := by
        rw [htab₀] at htab; cases htab; rfl
      subst htabEq
      exact ⟨inp, hwf, rfl, hdec, hacc, hfrom, htier, hrd, hfe, hingProg, henv, hrole,
        .inl ⟨cert, a, rootId, root, sig, ty, hhead, hcert, hrunC, hrun, hfront,
          ⟨table₀, installed, htab₀, hann, hinst, hchk, hwa, hlaz⟩,
          hrcPol, hcheckMap, hahead, hnatParams, hty, htyOk, hparams, hhash, hcov, hsem⟩⟩
    · simp only [checkCertCanonicalRelevance, hr, hpol, hoc] at hcanonRel
      obtain ⟨table₀, htab₀, hann⟩ :=
        (Recheck.checkCanonicalRelevance_iff cfg inp cert.base.table cert.base.relevance).mp hcanonRel
      obtain ⟨table, installed, htab, hinst, hchk, hwa, hlaz⟩ :=
        Recheck.front_wellAnnotated hfront
      have htabEq : table₀ = table := by
        rw [htab₀] at htab; cases htab; rfl
      subst htabEq
      exact ⟨inp, hwf, rfl, hdec, hacc, hfrom, htier, hrd, hfe, hingProg, henv, hrole,
        .inr ⟨cert, a, rootId, root, sig, ty, hhead, hoc, hrunC, hrun, hfront,
          ⟨table₀, installed, htab₀, hann, hinst, hchk, hwa, hlaz⟩,
          hrcPol, hcheckMap, hahead, hnatParams, hty, htyOk, hparams, hhash, hcov, hsem⟩⟩

/-- End-to-end byte-level soundness of `CompileClaim.verifyBytes` under `.plainRc` policy
(covering both standard `"ixcc/rc-cert/2"` and certified `--opt` `"ixcc/rc-opt-cert/1"`),
exposing `Recheck.ingress`, `Ixon.V3.decodeAnonymousEnv`, the certified kernel's acceptance of the whole
environment (`Src.KernelFront.accept`, `accept_spec`),
`Src.Ingress.readConsts` of the records the seeds reach
(`Src.Ingress.reach`) with the pins of the kernel's admitted table, the
program read against the kernel's reading (`Recheck.ingress_parts`), canonical relevance over the kernel
(`Recheck.checkCanonicalRelevance_iff`), `Recheck.front` (`Src.Relevance.Proof.WellAnnotated`),
and `verifyProgram_plainRc_sound`. -/
theorem verifyBytes_plainRc_sound {cfg : Recheck.Config} {envBytes : ByteArray}
    {equations : Lean.Json} {c : CompileClaim} {route : Route} {certText : String}
    (hpol : c.policy = .plainRc)
    (hver : verifyBytes cfg envBytes equations c route certText = true) :
    ∃ (inp : Recheck.Input),
      c.WellFormed ∧
      Recheck.ingress envBytes equations (selectTargetRoots cfg equations c.target) = .ok inp ∧
      Ixon.V3.decodeAnonymousEnv envBytes = .ok inp.env ∧
      Src.KernelFront.accept inp.env Src.KernelFront.defaultLimits = .ok inp.kernel.acc ∧
      Src.KernelFront.AcceptedFrom inp.env Src.KernelFront.defaultLimits inp.kernel.acc ∧
      Ix.Kernel.Admission.checkBytesTieredUsing (Src.KernelFront.preludeSource inp.kernel.acc.pre)
        Src.KernelFront.hash inp.kernel.acc.binding inp.kernel.acc.limits inp.kernel.acc.records
        inp.kernel.acc.blobs inp.kernel.acc.hints.lookup = .ok (inp.kernel.acc.env, inp.kernel.acc.tier) ∧
      Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd ∧
      inp.kernel.fe = Ix.Kernel.mkFEnv inp.kernel.acc.env ∧
      (∃ rawHints chosen records rawProg,
        Src.Hints.ofK1Json equations = .ok rawHints ∧
        Recheck.selectRoots rawHints.roots (selectTargetRoots cfg equations c.target) = .ok chosen ∧
        chosen.isEmpty = false ∧
        Src.Ingress.reach inp.env (Src.Ingress.Seeds.of rawHints
          (Src.KernelFront.pinsOfTable inp.kernel.acc.table)) = .ok records ∧
        Src.Ingress.readConsts inp.env records (chosen.map (·.1)) = .ok rawProg ∧
        inp.program = { rawProg with
          known := Src.Pinned.known
            { rawProg with known := { pins := Src.KernelFront.pinsOfTable inp.kernel.acc.table } } }) ∧
      inp.env.root = c.env ∧
      inp.env.bindingAddress = c.roleTable ∧
      ((∃ (cert : Recheck.RcReplay.Cert) (a : Recheck.RcReplay.Artifact)
          (rootId : Src.CId) (root : Recheck.Root) (sig : Rt.Sig) (ty : Rt.FoTy),
        inp.program.roots.head? = some (c.target, rootId) ∧
        Recheck.RcReplay.Cert.ofText certText = .ok cert ∧
        Recheck.RcReplay.runUnified cfg inp.program cert = .ok a ∧
        Recheck.front cfg inp.program cert.base = .ok (a.front.src, a.front.checked) ∧
        (∃ table installed,
          Src.Table.ofCert cfg.table inp.program cert.base.table = .ok table ∧
          inp.kernel.annotateChecked { inp.program with table } = .ok cert.base.relevance ∧
          Src.Relevance.install { inp.program with table } cert.base.relevance = .ok installed ∧
          Src.Relevance.check installed cert.base.relevance = .ok a.front.checked ∧
          Src.Relevance.Proof.WellAnnotated installed cert.base.relevance a.front.checked ∧
          a.front.src = Src.Lazify.run installed a.front.checked.keys) ∧
        a.roots.head? = some root ∧
        rootParamsAllNat a.front.src root = true ∧
        root.ty = some (sig, ty) ∧
        root.params = c.abiArity ∧
        Ixon.Address.blake3Pure a.backend.object = c.elfHash ∧
        (∀ ns : List Nat, ns.length = c.abiArity → a.front.Covered cert (0, ns)) ∧
        ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size →
          Sem.RefinesOn (a.front.Covered cert) a.front.source (a.linked D) ∧
          ∀ (i : Nat × List Nat), a.front.Covered cert i →
            (∀ clock output, Lang.run (a.linked D) i clock = .ok output →
              (∃ sourceClock value,
                Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram)
                  i sourceClock = .ok value ∧
                a.front.view i.1 (Lang.obs value) = some output) ∨ a.front.GoesWrong i) ∧
            (¬ a.front.GoesWrong i →
              ∀ clock, ¬ (Lang.run (a.linked D) i clock).GoesWrong) ∧
            ((∀ clock, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram)
                i clock = .timeout) →
              (∀ clock, Lang.run (a.linked D) i clock = .timeout) ∨
                ∃ clock resource, Lang.run (a.linked D) i clock = .resource resource)) ∨
       (∃ (cert : Recheck.OptReplay.RcOptReplayCert) (a : Recheck.OptReplay.RcOptArtifact)
          (rootId : Src.CId) (root : Recheck.Root) (sig : Rt.Sig) (ty : Rt.FoTy),
        inp.program.roots.head? = some (c.target, rootId) ∧
        Recheck.OptReplay.RcOptReplayCert.ofText certText = .ok cert ∧
        Recheck.OptReplay.runOptRc cfg inp.program cert = .ok a ∧
        Recheck.front cfg inp.program cert.rc.base = .ok (a.front.src, a.front.checked) ∧
        (∃ table installed,
          Src.Table.ofCert cfg.table inp.program cert.rc.base.table = .ok table ∧
          inp.kernel.annotateChecked { inp.program with table } = .ok cert.rc.base.relevance ∧
          Src.Relevance.install { inp.program with table } cert.rc.base.relevance = .ok installed ∧
          Src.Relevance.check installed cert.rc.base.relevance = .ok a.front.checked ∧
          Src.Relevance.Proof.WellAnnotated installed cert.rc.base.relevance a.front.checked ∧
          a.front.src = Src.Lazify.run installed a.front.checked.keys) ∧
        a.roots.head? = some root ∧
        rootParamsAllNat a.front.src root = true ∧
        root.ty = some (sig, ty) ∧
        root.params = c.abiArity ∧
        Ixon.Address.blake3Pure a.backend.object = c.elfHash ∧
        (∀ ns : List Nat, ns.length = c.abiArity → a.front.Covered cert.rc (0, ns)) ∧
        ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size →
          Sem.RefinesOn (a.front.Covered cert.rc) a.front.source (a.linked D) ∧
          ∀ (i : Nat × List Nat), a.front.Covered cert.rc i →
            (∀ clock output, Lang.run (a.linked D) i clock = .ok output →
              (∃ sourceClock value,
                Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram)
                  i sourceClock = .ok value ∧
                a.front.view i.1 (Lang.obs value) = some output) ∨ a.front.GoesWrong i) ∧
            (¬ a.front.GoesWrong i →
              ∀ clock, ¬ (Lang.run (a.linked D) i clock).GoesWrong) ∧
            ((∀ clock, Lang.run (⟨a.front.src, a.front.checked⟩ : CheckedProgram)
                i clock = .timeout) →
              (∀ clock, Lang.run (a.linked D) i clock = .timeout) ∨
                ∃ clock resource, Lang.run (a.linked D) i clock = .resource resource))) := by
  unfold verifyBytes at hver
  cases hing : Recheck.ingress envBytes equations (selectTargetRoots cfg equations c.target) with
  | error e => simp [hing] at hver
  | ok inp =>
    simp only [hing, Bool.and_eq_true] at hver
    obtain ⟨⟨⟨⟨⟨henv_b, hrole_b⟩, _hseed⟩, hcanonRel⟩, _hdefAsserts⟩, hprog⟩ := hver
    have henv : inp.env.root = c.env := eq_of_beq henv_b
    have hrole : inp.env.bindingAddress = c.roleTable := eq_of_beq hrole_b
    obtain ⟨hdec, hacc, hfrom, htier, hrd, hfe, hingProg⟩ := Recheck.ingress_parts hing
    rcases verifyProgram_plainRc_sound hpol hprog with
      ⟨hr, cert, a, rootId, root, sig, ty, hwf, hhead, hcert, hrun, hfront, hahead,
        hnatParams, hty, hparams, hhash, -, hcov, hsem⟩ |
      ⟨hr, cert, a, rootId, root, sig, ty, hwf, hhead, hoc, hrun, hfront, hahead,
        hnatParams, hty, hparams, hhash, -, hcov, hsem⟩
    · simp only [checkCertCanonicalRelevance, hr, hpol, hcert] at hcanonRel
      obtain ⟨table₀, htab₀, hann⟩ :=
        (Recheck.checkCanonicalRelevance_iff cfg inp cert.base.table cert.base.relevance).mp hcanonRel
      obtain ⟨table, installed, htab, hinst, hchk, hwa, hlaz⟩ :=
        Recheck.front_wellAnnotated hfront
      have htabEq : table₀ = table := by
        rw [htab₀] at htab; cases htab; rfl
      subst htabEq
      exact ⟨inp, hwf, rfl, hdec, hacc, hfrom, htier, hrd, hfe, hingProg, henv, hrole,
        .inl ⟨cert, a, rootId, root, sig, ty, hhead, hcert, hrun, hfront,
          ⟨table₀, installed, htab₀, hann, hinst, hchk, hwa, hlaz⟩,
          hahead, hnatParams, hty, hparams, hhash, hcov, hsem⟩⟩
    · simp only [checkCertCanonicalRelevance, hr, hpol, hoc] at hcanonRel
      obtain ⟨table₀, htab₀, hann⟩ :=
        (Recheck.checkCanonicalRelevance_iff cfg inp cert.rc.base.table cert.rc.base.relevance).mp hcanonRel
      obtain ⟨table, installed, htab, hinst, hchk, hwa, hlaz⟩ :=
        Recheck.front_wellAnnotated hfront
      have htabEq : table₀ = table := by
        rw [htab₀] at htab; cases htab; rfl
      subst htabEq
      exact ⟨inp, hwf, rfl, hdec, hacc, hfrom, htier, hrd, hfe, hingProg, henv, hrole,
        .inr ⟨cert, a, rootId, root, sig, ty, hhead, hoc, hrun, hfront,
          ⟨table₀, installed, htab₀, hann, hinst, hchk, hwa, hlaz⟩,
          hahead, hnatParams, hty, hparams, hhash, hcov, hsem⟩⟩


/-! ## The view's rejections at the claim's root

On the immortal and zero-RC paths the claim's root passes `checkImmortalRoot`,
so the last case of `a.front.GoesWrong` (the view rejects the result) happens
there only when the result is not of the root's result shape
(`Recheck.RootWrongOffShape`, `Recheck.Artifact.goesWrong_immortalRoot`). On
the shape view the same guarantees hold, and its last case is exactly a
result off the shape (`Recheck.ShapeClaim`, `verifyProgram_immortal_shape`
and its `.zeroRc` and `verifyBytes` forms). -/

/-- Standard-certificate (`Recheck.Cert.ofText`) root-shape guarantee under `.immortal`. -/
theorem verifyProgram_immortal_rootShape_std {cfg : Recheck.Config} {P : Src.Program}
    {c : CompileClaim} {certText : String} {cert : Recheck.Cert}
    (hpol : c.policy = .immortal)
    (hcert : Recheck.Cert.ofText certText = .ok cert)
    (hver : verifyProgram cfg P c .plain certText = true) :
    ∃ (a : Recheck.Artifact) (root : Recheck.Root),
      Recheck.run cfg P cert = .ok a ∧
      a.roots.head? = some root ∧
      checkImmortalRoot a.src root = true ∧
      Recheck.RootWrongOffShape a root := by
  obtain ⟨a, _, root, sig, ty, _, _, hrun, _, hahead, hnat, hty, hview, -⟩ :=
    verifyProgram_immortal_sound_std hpol hcert hver
  have hok : checkImmortalRoot a.src root = true := by
    simp [checkImmortalRoot, hnat, hty, hview]
  exact ⟨a, root, hrun, hahead, hok,
    Recheck.Artifact.goesWrong_immortalRoot hrun hahead hok⟩

/-- Under `.immortal`, `verifyProgram`'s artifact (standard or certified `--opt`) goes wrong
at the claim's root only off the root's result shape. -/
theorem verifyProgram_immortal_rootShape {cfg : Recheck.Config} {P : Src.Program}
    {c : CompileClaim} {route : Route} {certText : String}
    (hpol : c.policy = .immortal)
    (hver : verifyProgram cfg P c route certText = true) :
    (∃ (cert : Recheck.Cert) (a : Recheck.Artifact) (root : Recheck.Root),
      Recheck.Cert.ofText certText = .ok cert ∧
      Recheck.run cfg P cert = .ok a ∧
      a.roots.head? = some root ∧
      checkImmortalRoot a.src root = true ∧
      Recheck.RootWrongOffShape a root) ∨
    (∃ (cert : Recheck.OptReplay.OptReplayCert) (a : Recheck.OptReplay.OptArtifact) (root : Recheck.Root),
      Recheck.OptReplay.OptReplayCert.ofText certText = .ok cert ∧
      Recheck.OptReplay.runOpt cfg P cert = .ok a ∧
      a.roots.head? = some root ∧
      checkImmortalRoot a.front.src root = true ∧
      OptRootWrongOffShape a root) := by
  rcases verifyProgram_immortal_sound hpol hver with
    ⟨-, cert, a, _, root, sig, ty, _, _, hcert, hrun, _, hahead, hnat, hty, hview, -⟩ |
    ⟨-, cert, a, _, root, sig, ty, _, _, hoc, hrun, _, hahead, hnat, hty, hview, -⟩
  · have hok : checkImmortalRoot a.src root = true := by
      simp [checkImmortalRoot, hnat, hty, hview]
    exact .inl ⟨cert, a, root, hcert, hrun, hahead, hok,
      Recheck.Artifact.goesWrong_immortalRoot hrun hahead hok⟩
  · have hok : checkImmortalRoot a.front.src root = true := by
      simp [checkImmortalRoot, hnat, hty, hview]
    exact .inr ⟨cert, a, root, hoc, hrun, hahead, hok,
      optRun_goesWrong_immortalRoot hrun hahead hok⟩

/-- Standard-certificate (`Recheck.Cert.ofText`) root-shape guarantee under `.zeroRc`. -/
theorem verifyProgram_zeroRc_rootShape_std {cfg : Recheck.Config} {P : Src.Program}
    {c : CompileClaim} {certText : String} {cert : Recheck.Cert}
    (hpol : c.policy = .zeroRc)
    (hcert : Recheck.Cert.ofText certText = .ok cert)
    (hver : verifyProgram cfg P c .plain certText = true) :
    ∃ (a : Recheck.Artifact) (root : Recheck.Root),
      Recheck.run cfg P cert = .ok a ∧
      a.roots.head? = some root ∧
      checkImmortalRoot a.src root = true ∧
      Recheck.RootWrongOffShape a root := by
  obtain ⟨a, _, root, sig, ty, _, _, _, hrun, _, _, _, hahead, hnat, hty, hview, -⟩ :=
    verifyProgram_zeroRc_sound_std hpol hcert hver
  have hok : checkImmortalRoot a.src root = true := by
    simp [checkImmortalRoot, hnat, hty, hview]
  exact ⟨a, root, hrun, hahead, hok,
    Recheck.Artifact.goesWrong_immortalRoot hrun hahead hok⟩

/-- Under `.zeroRc`, `verifyProgram`'s artifact (standard or certified `--opt`) goes wrong
at the claim's root only off the root's result shape. -/
theorem verifyProgram_zeroRc_rootShape {cfg : Recheck.Config} {P : Src.Program}
    {c : CompileClaim} {route : Route} {certText : String}
    (hpol : c.policy = .zeroRc)
    (hver : verifyProgram cfg P c route certText = true) :
    (∃ (cert : Recheck.Cert) (a : Recheck.Artifact) (root : Recheck.Root),
      Recheck.Cert.ofText certText = .ok cert ∧
      Recheck.run cfg P cert = .ok a ∧
      a.roots.head? = some root ∧
      checkImmortalRoot a.src root = true ∧
      Recheck.RootWrongOffShape a root) ∨
    (∃ (cert : Recheck.OptReplay.OptReplayCert) (a : Recheck.OptReplay.OptArtifact) (root : Recheck.Root),
      Recheck.OptReplay.OptReplayCert.ofText certText = .ok cert ∧
      Recheck.OptReplay.runOpt cfg P cert = .ok a ∧
      a.roots.head? = some root ∧
      checkImmortalRoot a.front.src root = true ∧
      OptRootWrongOffShape a root) := by
  rcases verifyProgram_zeroRc_sound hpol hver with
    ⟨-, cert, a, _, root, sig, ty, _, _, hcert, _, hrun, _, _, _, hahead, hnat, hty, hview, -⟩ |
    ⟨-, cert, a, _, root, sig, ty, _, _, hoc, _, hrun, _, _, _, hahead, hnat, hty, hview, -⟩
  · have hok : checkImmortalRoot a.src root = true := by
      simp [checkImmortalRoot, hnat, hty, hview]
    exact .inl ⟨cert, a, root, hcert, hrun, hahead, hok,
      Recheck.Artifact.goesWrong_immortalRoot hrun hahead hok⟩
  · have hok : checkImmortalRoot a.front.src root = true := by
      simp [checkImmortalRoot, hnat, hty, hview]
    exact .inr ⟨cert, a, root, hoc, hrun, hahead, hok,
      optRun_goesWrong_immortalRoot hrun hahead hok⟩

/-- Under `.immortal`, `verifyBytes`'s artifact (on the ingested program) goes
wrong at the claim's root only off the root's result shape. -/
theorem verifyBytes_immortal_rootShape {cfg : Recheck.Config} {envBytes : ByteArray}
    {equations : Lean.Json} {c : CompileClaim} {route : Route} {certText : String}
    (hpol : c.policy = .immortal)
    (hver : verifyBytes cfg envBytes equations c route certText = true) :
    ∃ (inp : Recheck.Input),
      Recheck.ingress envBytes equations (selectTargetRoots cfg equations c.target) = .ok inp ∧
      ((∃ (cert : Recheck.Cert) (a : Recheck.Artifact) (root : Recheck.Root),
        Recheck.Cert.ofText certText = .ok cert ∧
        Recheck.run cfg inp.program cert = .ok a ∧
        a.roots.head? = some root ∧
        checkImmortalRoot a.src root = true ∧
        Recheck.RootWrongOffShape a root) ∨
       (∃ (cert : Recheck.OptReplay.OptReplayCert) (a : Recheck.OptReplay.OptArtifact) (root : Recheck.Root),
        Recheck.OptReplay.OptReplayCert.ofText certText = .ok cert ∧
        Recheck.OptReplay.runOpt cfg inp.program cert = .ok a ∧
        a.roots.head? = some root ∧
        checkImmortalRoot a.front.src root = true ∧
        OptRootWrongOffShape a root)) := by
  unfold verifyBytes at hver
  cases hing : Recheck.ingress envBytes equations (selectTargetRoots cfg equations c.target) with
  | error e => simp [hing] at hver
  | ok inp =>
    simp only [hing, Bool.and_eq_true] at hver
    exact ⟨inp, rfl, verifyProgram_immortal_rootShape hpol hver.2⟩

/-- Under `.zeroRc`, `verifyBytes`'s artifact (on the ingested program) goes
wrong at the claim's root only off the root's result shape. -/
theorem verifyBytes_zeroRc_rootShape {cfg : Recheck.Config} {envBytes : ByteArray}
    {equations : Lean.Json} {c : CompileClaim} {route : Route} {certText : String}
    (hpol : c.policy = .zeroRc)
    (hver : verifyBytes cfg envBytes equations c route certText = true) :
    ∃ (inp : Recheck.Input),
      Recheck.ingress envBytes equations (selectTargetRoots cfg equations c.target) = .ok inp ∧
      ((∃ (cert : Recheck.Cert) (a : Recheck.Artifact) (root : Recheck.Root),
        Recheck.Cert.ofText certText = .ok cert ∧
        Recheck.run cfg inp.program cert = .ok a ∧
        a.roots.head? = some root ∧
        checkImmortalRoot a.src root = true ∧
        Recheck.RootWrongOffShape a root) ∨
       (∃ (cert : Recheck.OptReplay.OptReplayCert) (a : Recheck.OptReplay.OptArtifact) (root : Recheck.Root),
        Recheck.OptReplay.OptReplayCert.ofText certText = .ok cert ∧
        Recheck.OptReplay.runOpt cfg inp.program cert = .ok a ∧
        a.roots.head? = some root ∧
        checkImmortalRoot a.front.src root = true ∧
        OptRootWrongOffShape a root)) := by
  unfold verifyBytes at hver
  cases hing : Recheck.ingress envBytes equations (selectTargetRoots cfg equations c.target) with
  | error e => simp [hing] at hver
  | ok inp =>
    simp only [hing, Bool.and_eq_true] at hver
    exact ⟨inp, rfl, verifyProgram_zeroRc_rootShape hpol hver.2⟩

/-- Under `.immortal`, `verifyProgram`'s artifact (standard or certified `--opt`) has
the shape-view guarantees at the claim's root, for every driver the object's text admits. -/
theorem verifyProgram_immortal_shape {cfg : Recheck.Config} {P : Src.Program}
    {c : CompileClaim} {route : Route} {certText : String}
    (hpol : c.policy = .immortal)
    (hver : verifyProgram cfg P c route certText = true) :
    (∃ (cert : Recheck.Cert) (a : Recheck.Artifact) (root : Recheck.Root),
      Recheck.Cert.ofText certText = .ok cert ∧
      Recheck.run cfg P cert = .ok a ∧
      a.roots.head? = some root ∧
      checkImmortalRoot a.src root = true ∧
      ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size → Recheck.ShapeClaim a cert root D) ∨
    (∃ (cert : Recheck.OptReplay.OptReplayCert) (a : Recheck.OptReplay.OptArtifact) (root : Recheck.Root),
      Recheck.OptReplay.OptReplayCert.ofText certText = .ok cert ∧
      Recheck.OptReplay.runOpt cfg P cert = .ok a ∧
      a.roots.head? = some root ∧
      checkImmortalRoot a.front.src root = true ∧
      ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size → OptShapeClaim a cert root D) := by
  rcases verifyProgram_immortal_sound hpol hver with
    ⟨-, cert, a, _, root, sig, ty, _, _, hcert, hrun, _, hahead, hnat, hty, hview, -, -, -, -, hsem⟩ |
    ⟨-, cert, a, _, root, sig, ty, _, _, hoc, hrun, _, hahead, hnat, hty, hview, -, -, -, -, hsem⟩
  · have hok : checkImmortalRoot a.src root = true := by
      simp [checkImmortalRoot, hnat, hty, hview]
    exact .inl ⟨cert, a, root, hcert, hrun, hahead, hok, fun D hD =>
      Recheck.Artifact.shapeClaim hrun hahead hok D fun ns hcv =>
        ⟨((hsem D hD).2 (0, ns) hcv).1, ((hsem D hD).2 (0, ns) hcv).2.1⟩⟩
  · have hok : checkImmortalRoot a.front.src root = true := by
      simp [checkImmortalRoot, hnat, hty, hview]
    exact .inr ⟨cert, a, root, hoc, hrun, hahead, hok, fun D hD =>
      optRun_shapeClaim hrun hahead hok D fun ns hcv =>
        ⟨((hsem D hD).2 (0, ns) hcv).1, ((hsem D hD).2 (0, ns) hcv).2.1⟩⟩

/-- Under `.zeroRc`, `verifyProgram`'s artifact (standard or certified `--opt`) has
the shape-view guarantees at the claim's root, for every driver the object's text admits. -/
theorem verifyProgram_zeroRc_shape {cfg : Recheck.Config} {P : Src.Program}
    {c : CompileClaim} {route : Route} {certText : String}
    (hpol : c.policy = .zeroRc)
    (hver : verifyProgram cfg P c route certText = true) :
    (∃ (cert : Recheck.Cert) (a : Recheck.Artifact) (root : Recheck.Root),
      Recheck.Cert.ofText certText = .ok cert ∧
      Recheck.run cfg P cert = .ok a ∧
      a.roots.head? = some root ∧
      checkImmortalRoot a.src root = true ∧
      ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size → Recheck.ShapeClaim a cert root D) ∨
    (∃ (cert : Recheck.OptReplay.OptReplayCert) (a : Recheck.OptReplay.OptArtifact) (root : Recheck.Root),
      Recheck.OptReplay.OptReplayCert.ofText certText = .ok cert ∧
      Recheck.OptReplay.runOpt cfg P cert = .ok a ∧
      a.roots.head? = some root ∧
      checkImmortalRoot a.front.src root = true ∧
      ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size → OptShapeClaim a cert root D) := by
  rcases verifyProgram_zeroRc_sound hpol hver with
    ⟨-, cert, a, _, root, sig, ty, _, _, hcert, _, hrun, _, _, _, hahead, hnat, hty, hview, -, -, -, -, hsem⟩ |
    ⟨-, cert, a, _, root, sig, ty, _, _, hoc, _, hrun, _, _, _, hahead, hnat, hty, hview, -, -, -, -, hsem⟩
  · have hok : checkImmortalRoot a.src root = true := by
      simp [checkImmortalRoot, hnat, hty, hview]
    exact .inl ⟨cert, a, root, hcert, hrun, hahead, hok, fun D hD =>
      Recheck.Artifact.shapeClaim hrun hahead hok D fun ns hcv =>
        ⟨((hsem D hD).2.2 (0, ns) hcv).1, ((hsem D hD).2.2 (0, ns) hcv).2.1⟩⟩
  · have hok : checkImmortalRoot a.front.src root = true := by
      simp [checkImmortalRoot, hnat, hty, hview]
    exact .inr ⟨cert, a, root, hoc, hrun, hahead, hok, fun D hD =>
      optRun_shapeClaim hrun hahead hok D fun ns hcv =>
        ⟨((hsem D hD).2.2 (0, ns) hcv).1, ((hsem D hD).2.2 (0, ns) hcv).2.1⟩⟩

/-- Under `.immortal`, `verifyBytes`'s artifact (on the ingested program) has
the shape-view guarantees at the claim's root. -/
theorem verifyBytes_immortal_shape {cfg : Recheck.Config} {envBytes : ByteArray}
    {equations : Lean.Json} {c : CompileClaim} {route : Route} {certText : String}
    (hpol : c.policy = .immortal)
    (hver : verifyBytes cfg envBytes equations c route certText = true) :
    ∃ (inp : Recheck.Input),
      Recheck.ingress envBytes equations (selectTargetRoots cfg equations c.target) = .ok inp ∧
      ((∃ (cert : Recheck.Cert) (a : Recheck.Artifact) (root : Recheck.Root),
        Recheck.Cert.ofText certText = .ok cert ∧
        Recheck.run cfg inp.program cert = .ok a ∧
        a.roots.head? = some root ∧
        checkImmortalRoot a.src root = true ∧
        ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size → Recheck.ShapeClaim a cert root D) ∨
       (∃ (cert : Recheck.OptReplay.OptReplayCert) (a : Recheck.OptReplay.OptArtifact) (root : Recheck.Root),
        Recheck.OptReplay.OptReplayCert.ofText certText = .ok cert ∧
        Recheck.OptReplay.runOpt cfg inp.program cert = .ok a ∧
        a.roots.head? = some root ∧
        checkImmortalRoot a.front.src root = true ∧
        ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size → OptShapeClaim a cert root D)) := by
  unfold verifyBytes at hver
  cases hing : Recheck.ingress envBytes equations (selectTargetRoots cfg equations c.target) with
  | error e => simp [hing] at hver
  | ok inp =>
    simp only [hing, Bool.and_eq_true] at hver
    exact ⟨inp, rfl, verifyProgram_immortal_shape hpol hver.2⟩

/-- Under `.zeroRc`, `verifyBytes`'s artifact (on the ingested program) has
the shape-view guarantees at the claim's root. -/
theorem verifyBytes_zeroRc_shape {cfg : Recheck.Config} {envBytes : ByteArray}
    {equations : Lean.Json} {c : CompileClaim} {route : Route} {certText : String}
    (hpol : c.policy = .zeroRc)
    (hver : verifyBytes cfg envBytes equations c route certText = true) :
    ∃ (inp : Recheck.Input),
      Recheck.ingress envBytes equations (selectTargetRoots cfg equations c.target) = .ok inp ∧
      ((∃ (cert : Recheck.Cert) (a : Recheck.Artifact) (root : Recheck.Root),
        Recheck.Cert.ofText certText = .ok cert ∧
        Recheck.run cfg inp.program cert = .ok a ∧
        a.roots.head? = some root ∧
        checkImmortalRoot a.src root = true ∧
        ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size → Recheck.ShapeClaim a cert root D) ∨
       (∃ (cert : Recheck.OptReplay.OptReplayCert) (a : Recheck.OptReplay.OptArtifact) (root : Recheck.Root),
        Recheck.OptReplay.OptReplayCert.ofText certText = .ok cert ∧
        Recheck.OptReplay.runOpt cfg inp.program cert = .ok a ∧
        a.roots.head? = some root ∧
        checkImmortalRoot a.front.src root = true ∧
        ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size → OptShapeClaim a cert root D)) := by
  unfold verifyBytes at hver
  cases hing : Recheck.ingress envBytes equations (selectTargetRoots cfg equations c.target) with
  | error e => simp [hing] at hver
  | ok inp =>
    simp only [hing, Bool.and_eq_true] at hver
    exact ⟨inp, rfl, verifyProgram_zeroRc_shape hpol hver.2⟩

/-! ## The view's rejections at a plain-RC claim's root

On the plain-RC path the claim's root passes `checkPlainRcRoot`, so the last
case of the plain-RC `GoesWrong` (the view rejects the result) happens there
only when the result is not of the root's plain-RC shape: the constructor
trees of its declared first-order type, or its `ResultShape` for a root
returning the pinned `Nat` or `Bool` (`Recheck.RcReplay.RootWrongOffPlainShape`,
`Recheck.RcReplay.Artifact.goesWrong_plainRoot`). -/

/-- Under `.plainRc`, `verifyProgram`'s artifact (standard or certified `--opt`) goes wrong
at the claim's root only off the root's plain-RC shape. -/
theorem verifyProgram_plainRc_rootShape {cfg : Recheck.Config} {P : Src.Program}
    {c : CompileClaim} {route : Route} {certText : String}
    (hpol : c.policy = .plainRc)
    (hver : verifyProgram cfg P c route certText = true) :
    (∃ (cert : Recheck.RcReplay.Cert) (a : Recheck.RcReplay.Artifact) (root : Recheck.Root),
      Recheck.RcReplay.Cert.ofText certText = .ok cert ∧
      Recheck.RcReplay.runUnified cfg P cert = .ok a ∧
      a.roots.head? = some root ∧
      checkPlainRcRoot a.front.src root = true ∧
      Recheck.RcReplay.RootWrongOffPlainShape a root) ∨
    (∃ (cert : Recheck.OptReplay.RcOptReplayCert) (a : Recheck.OptReplay.RcOptArtifact) (root : Recheck.Root),
      Recheck.OptReplay.RcOptReplayCert.ofText certText = .ok cert ∧
      Recheck.OptReplay.runOptRc cfg P cert = .ok a ∧
      a.roots.head? = some root ∧
      checkPlainRcRoot a.front.src root = true ∧
      RcOptRootWrongOffPlainShape a root) := by
  rcases verifyProgram_plainRc_sound hpol hver with
    ⟨-, cert, a, _, root, sig, ty, _, _, hcert, hrun, _, hahead, hnat, hty, -⟩ |
    ⟨-, cert, a, _, root, sig, ty, _, _, hoc, hrun, _, hahead, hnat, hty, -⟩
  · have hok : checkPlainRcRoot a.front.src root = true := by
      simp [checkPlainRcRoot, hnat, hty]
    exact .inl ⟨cert, a, root, hcert, hrun, hahead, hok,
      Recheck.RcReplay.Artifact.goesWrong_plainRoot_unified hrun hahead hok⟩
  · have hok : checkPlainRcRoot a.front.src root = true := by
      simp [checkPlainRcRoot, hnat, hty]
    exact .inr ⟨cert, a, root, hoc, hrun, hahead, hok,
      rcOptRun_goesWrong_plainRoot hrun hahead hok⟩

/-- Under `.plainRc`, `verifyBytes`'s artifact (on the ingested program) goes
wrong at the claim's root only off the root's plain-RC shape. -/
theorem verifyBytes_plainRc_rootShape {cfg : Recheck.Config} {envBytes : ByteArray}
    {equations : Lean.Json} {c : CompileClaim} {route : Route} {certText : String}
    (hpol : c.policy = .plainRc)
    (hver : verifyBytes cfg envBytes equations c route certText = true) :
    ∃ (inp : Recheck.Input),
      Recheck.ingress envBytes equations (selectTargetRoots cfg equations c.target) = .ok inp ∧
      ((∃ (cert : Recheck.RcReplay.Cert) (a : Recheck.RcReplay.Artifact) (root : Recheck.Root),
        Recheck.RcReplay.Cert.ofText certText = .ok cert ∧
        Recheck.RcReplay.runUnified cfg inp.program cert = .ok a ∧
        a.roots.head? = some root ∧
        checkPlainRcRoot a.front.src root = true ∧
        Recheck.RcReplay.RootWrongOffPlainShape a root) ∨
       (∃ (cert : Recheck.OptReplay.RcOptReplayCert) (a : Recheck.OptReplay.RcOptArtifact) (root : Recheck.Root),
        Recheck.OptReplay.RcOptReplayCert.ofText certText = .ok cert ∧
        Recheck.OptReplay.runOptRc cfg inp.program cert = .ok a ∧
        a.roots.head? = some root ∧
        checkPlainRcRoot a.front.src root = true ∧
        RcOptRootWrongOffPlainShape a root)) := by
  unfold verifyBytes at hver
  cases hing : Recheck.ingress envBytes equations (selectTargetRoots cfg equations c.target) with
  | error e => simp [hing] at hver
  | ok inp =>
    simp only [hing, Bool.and_eq_true] at hver
    exact ⟨inp, rfl, verifyProgram_plainRc_rootShape hpol hver.2⟩

/-! ## `KF-4` + `SP-0` Seed-Closure Logical Kernel Soundness & `FE-4` Checked Program Verification -/

private theorem checkCertSeedClosure_isOk {inp : Recheck.Input} {target : Ixon.Address}
    {policy : CompilePolicy} {route : Route} {certText : String}
    {limits : Ix.Kernel.Admission.Limits}
    (h : (checkCertSeedClosure inp target policy route certText limits).isOk = true) :
    ∃ (tc : Src.Table.TableCert) (cl : ClosureAccepted inp target tc limits),
      tableCertOfText policy route certText = .ok tc ∧
      checkSeedClosure inp target tc limits = .ok cl := by
  have hstep : ∀ (r1 : Except String Src.Table.TableCert)
      (f : (tc : Src.Table.TableCert) → Except String (ClosureAccepted inp target tc limits)),
      (do let tc ← r1
          let acc ← f tc
          pure (⟨tc, acc⟩ : Σ t, ClosureAccepted inp target t limits)).isOk = true →
      ∃ (tc : Src.Table.TableCert) (cl : ClosureAccepted inp target tc limits),
        r1 = .ok tc ∧ f tc = .ok cl := by
    intro r1 f hr
    cases r1 with
    | error e => cases hr
    | ok tc =>
      change (Except.bind (f tc)
        (fun acc => Except.ok (⟨tc, acc⟩ : Σ t, ClosureAccepted inp target t limits))).isOk = true at hr
      cases hft : f tc with
      | error e => rw [hft] at hr; cases hr
      | ok cl => exact ⟨tc, cl, rfl, hft⟩
  exact hstep (tableCertOfText policy route certText) (fun tc => checkSeedClosure inp target tc limits) h

/-- `verifyBytes` enforces `KF-4` + `SP-0`: the exact seed closure
`S = {c.target} ∪ theorems(table)` is accepted by the pure logical certified
kernel entry `Ix.Kernel.Admission.checkBytes` under committed `preludeFor` and
committed `defaultBinding`, the artifact role table is an exact restriction of
`defaultTable`, and `N5` `checkClosureModes` passes on the logical environment. -/
theorem verifyBytes_kf4_closure {cfg : Recheck.Config} {envBytes : ByteArray}
    {equations : Lean.Json} {c : CompileClaim} {route : Route} {certText : String}
    (hver : verifyBytes cfg envBytes equations c route certText = true) :
    ∃ (inp : Recheck.Input) (tc : Src.Table.TableCert)
      (cl : ClosureAccepted inp c.target tc Src.KernelFront.defaultLimits),
      Recheck.ingress envBytes equations (selectTargetRoots cfg equations c.target) = .ok inp ∧
      tableCertOfText c.policy route certText = .ok tc ∧
      checkSeedClosure inp c.target tc Src.KernelFront.defaultLimits = .ok cl ∧
      Ix.Kernel.Admission.defaultBinding = .ok cl.defBinding ∧
      Ix.Kernel.Admission.admitBinding Src.KernelFront.hash cl.defBinding = .ok cl.defTable ∧
      tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      Ix.Kernel.Reader.preludeFor cl.defTable = .ok cl.pre ∧
      tableTheoremAddrs inp.program tc = .ok (cl.seeds.extract 1 cl.seeds.size) ∧
      cl.seeds[0]? = some (Src.KernelFront.kaddr c.target) ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        Src.KernelFront.defaultLimits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () := by
  unfold verifyBytes at hver
  cases hing : Recheck.ingress envBytes equations (selectTargetRoots cfg equations c.target) with
  | error e => simp [hing] at hver
  | ok inp =>
    simp only [hing, Bool.and_eq_true] at hver
    obtain ⟨tc, cl, htc, hsc⟩ := checkCertSeedClosure_isOk hver.1.1.1.2
    exact ⟨inp, tc, cl, rfl, htc, hsc, cl.defaultBind, cl.admittedDefTable,
      cl.tableRestricted, cl.preludeOk, cl.seedsOk, cl.seedTarget, cl.accepted, cl.modesOk⟩

/-- `verifyBytes` succeeds iff there is a `KernelAccepted` witness for the same
`envBytes` and `equations` on which `verifyProgramChecked` succeeds (`FE-4`). -/
theorem verifyBytes_iff_kernelAccepted {cfg : Recheck.Config} {envBytes : ByteArray}
    {equations : Lean.Json} {c : CompileClaim} {route : Route} {certText : String} :
    verifyBytes cfg envBytes equations c route certText = true ↔
      ∃ (inp : Recheck.Input) (hk : KernelAccepted cfg inp.program c route certText),
        hk.envBytes = envBytes ∧ hk.equations = equations ∧
        verifyProgramChecked cfg inp.program c route certText hk = true := by
  constructor
  · intro hver
    unfold verifyBytes at hver
    cases hing : Recheck.ingress envBytes equations (selectTargetRoots cfg equations c.target) with
    | error e => simp [hing] at hver
    | ok inp =>
      simp only [hing, Bool.and_eq_true] at hver
      obtain ⟨⟨⟨⟨⟨henv_b, hrole_b⟩, hcl_b⟩, hrel⟩, hass⟩, hprog⟩ := hver
      cases hcl : checkCertSeedClosure inp c.target c.policy route certText with
      | error e => simp [hcl, Except.isOk, Except.toBool] at hcl_b
      | ok pair =>
        rcases pair with ⟨tc, cl⟩
        exact ⟨inp, {
          envBytes, equations, inp
          ingressOk := hing
          progEq := rfl
          envEq := eq_of_beq henv_b
          roleEq := eq_of_beq hrole_b
          tableCert := tc
          closure := cl
          closureOk := hcl
          canonRel := hrel
          defAsserts := hass
        }, rfl, rfl, hprog⟩
  · rintro ⟨inp, hk, henvB, heqJ, hprog⟩
    unfold verifyBytes
    dsimp only
    have hing : Recheck.ingress envBytes equations (selectTargetRoots cfg equations c.target) = .ok hk.inp := by
      rw [← henvB, ← heqJ]
      exact hk.ingressOk
    rw [hing]
    simp only [hk.envEq, hk.roleEq, hk.closureOk, Except.isOk, hk.canonRel, hk.defAsserts,
      beq_self_eq_true, Bool.and_true, Bool.true_and]
    rw [hk.progEq]
    exact hprog

/-- Any `KernelAccepted` witness + `verifyProgramChecked = true` directly implies
`verifyBytes = true` on `hk.envBytes` and `hk.equations`, together with pure
logical `KF-4` seed-closure kernel acceptance (`Ix.Kernel.Admission.checkBytes`
under committed `preludeFor` and `defaultBinding`, `tableRestrictsDefault`, and
`N5` `checkClosureModes`). -/
theorem verifyProgramChecked_sound {cfg : Recheck.Config} {P : Src.Program}
    {c : CompileClaim} {route : Route} {certText : String}
    (hk : KernelAccepted cfg P c route certText)
    (hver : verifyProgramChecked cfg P c route certText hk = true) :
    Ix.Kernel.Admission.checkBytes Src.KernelFront.hash hk.closure.defBinding
      Src.KernelFront.defaultLimits hk.closure.records hk.closure.blobs
      hk.closure.hints.lookup = .ok hk.closure.env ∧
    tableRestrictsDefault hk.inp.kernel.acc.table hk.closure.defTable = true ∧
    checkClosureModes hk.closure.defTable hk.closure.pre hk.closure.env
      hk.closure.constants hk.closure.blobs = .ok () ∧
    verifyBytes cfg hk.envBytes hk.equations c route certText = true := by
  refine ⟨hk.closure.accepted, hk.closure.tableRestricted, hk.closure.modesOk, ?_⟩
  unfold verifyBytes
  dsimp only
  rw [hk.ingressOk]
  simp only [hk.envEq, hk.roleEq, hk.closureOk, Except.isOk, hk.canonRel, hk.defAsserts,
    beq_self_eq_true, Bool.and_true, Bool.true_and]
  rw [hk.progEq]
  exact hver

/-- `verifyBytes` under `.immortal` policy enforces BOTH `verifyBytes_immortal_sound`
(standard or certified `--opt`) and pure logical `KF-4` + `SP-0` seed-closure kernel acceptance
(`Ix.Kernel.Admission.checkBytes` under committed `preludeFor` and committed `defaultBinding`,
`tableRestrictsDefault`, and `N5` `checkClosureModes`). -/
theorem verifyBytes_kf4_immortal_sound {cfg : Recheck.Config} {envBytes : ByteArray}
    {equations : Lean.Json} {c : CompileClaim} {route : Route} {certText : String}
    (hpol : c.policy = .immortal)
    (hver : verifyBytes cfg envBytes equations c route certText = true) :
    (∃ (inp : Recheck.Input) (tc : Src.Table.TableCert)
        (cl : ClosureAccepted inp c.target tc Src.KernelFront.defaultLimits),
      Recheck.ingress envBytes equations (selectTargetRoots cfg equations c.target) = .ok inp ∧
      tableCertOfText c.policy route certText = .ok tc ∧
      Ix.Kernel.Admission.defaultBinding = .ok cl.defBinding ∧
      Ix.Kernel.Admission.admitBinding Src.KernelFront.hash cl.defBinding = .ok cl.defTable ∧
      tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      Ix.Kernel.Reader.preludeFor cl.defTable = .ok cl.pre ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        Src.KernelFront.defaultLimits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok ()) ∧
    (∃ (inp : Recheck.Input),
      Recheck.ingress envBytes equations (selectTargetRoots cfg equations c.target) = .ok inp ∧
      ((∃ (cert : Recheck.Cert) (a : Recheck.Artifact) (root : Recheck.Root),
        Recheck.Cert.ofText certText = .ok cert ∧
        Recheck.run cfg inp.program cert = .ok a ∧
        a.roots.head? = some root ∧
        Ixon.Address.blake3Pure a.object = c.elfHash ∧
        ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size → Recheck.ShapeClaim a cert root D) ∨
       (∃ (cert : Recheck.OptReplay.OptReplayCert) (a : Recheck.OptReplay.OptArtifact) (root : Recheck.Root),
        Recheck.OptReplay.OptReplayCert.ofText certText = .ok cert ∧
        Recheck.OptReplay.runOpt cfg inp.program cert = .ok a ∧
        a.roots.head? = some root ∧
        Ixon.Address.blake3Pure a.backend.object = c.elfHash ∧
        ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size → OptShapeClaim a cert root D))) := by
  obtain ⟨inp, tc, cl, hing, htc, _, hdb, hadm, hrest, hpre, _, _, hchk, hmod⟩ :=
    verifyBytes_kf4_closure hver
  obtain ⟨inp2, _, hing2, _, _, _, _, _, _, _, _, _, hbranch⟩ := verifyBytes_immortal_sound hpol hver
  refine ⟨⟨inp, tc, cl, hing, htc, hdb, hadm, hrest, hpre, hchk, hmod⟩, ⟨inp2, hing2, ?_⟩⟩
  rcases hbranch with
    ⟨cert, a, _, root, sig, ty, _, hcert, hrun, _, _, hahead, hnat, hty, hview, _, hhash, _, hsem⟩ |
    ⟨cert, a, _, root, sig, ty, _, hoc, hrun, _, _, hahead, hnat, hty, hview, _, hhash, _, hsem⟩
  · have hok : checkImmortalRoot a.src root = true := by
      simp [checkImmortalRoot, hnat, hty, hview]
    exact .inl ⟨cert, a, root, hcert, hrun, hahead, hhash, fun D hD =>
      Recheck.Artifact.shapeClaim hrun hahead hok D fun ns hcv =>
        ⟨((hsem D hD).2 (0, ns) hcv).1, ((hsem D hD).2 (0, ns) hcv).2.1⟩⟩
  · have hok : checkImmortalRoot a.front.src root = true := by
      simp [checkImmortalRoot, hnat, hty, hview]
    exact .inr ⟨cert, a, root, hoc, hrun, hahead, hhash, fun D hD =>
      optRun_shapeClaim hrun hahead hok D fun ns hcv =>
        ⟨((hsem D hD).2 (0, ns) hcv).1, ((hsem D hD).2 (0, ns) hcv).2.1⟩⟩

/-- `verifyBytes` under `.zeroRc` policy enforces BOTH `verifyBytes_zeroRc_sound`
(standard or certified `--opt`) and pure logical `KF-4` + `SP-0` seed-closure kernel acceptance. -/
theorem verifyBytes_kf4_zeroRc_sound {cfg : Recheck.Config} {envBytes : ByteArray}
    {equations : Lean.Json} {c : CompileClaim} {route : Route} {certText : String}
    (hpol : c.policy = .zeroRc)
    (hver : verifyBytes cfg envBytes equations c route certText = true) :
    (∃ (inp : Recheck.Input) (tc : Src.Table.TableCert)
        (cl : ClosureAccepted inp c.target tc Src.KernelFront.defaultLimits),
      Recheck.ingress envBytes equations (selectTargetRoots cfg equations c.target) = .ok inp ∧
      tableCertOfText c.policy route certText = .ok tc ∧
      Ix.Kernel.Admission.defaultBinding = .ok cl.defBinding ∧
      Ix.Kernel.Admission.admitBinding Src.KernelFront.hash cl.defBinding = .ok cl.defTable ∧
      tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      Ix.Kernel.Reader.preludeFor cl.defTable = .ok cl.pre ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        Src.KernelFront.defaultLimits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok ()) ∧
    (∃ (inp : Recheck.Input),
      Recheck.ingress envBytes equations (selectTargetRoots cfg equations c.target) = .ok inp ∧
      ((∃ (cert : Recheck.Cert) (a : Recheck.Artifact) (root : Recheck.Root),
        Recheck.Cert.ofText certText = .ok cert ∧
        Recheck.runWithContracts cfg inp.program cert = .ok a ∧
        a.roots.head? = some root ∧
        Ixon.Address.blake3Pure a.object = c.elfHash ∧
        ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size → Recheck.ShapeClaim a cert root D) ∨
       (∃ (cert : Recheck.OptReplay.OptReplayCert) (a : Recheck.OptReplay.OptArtifact) (root : Recheck.Root),
        Recheck.OptReplay.OptReplayCert.ofText certText = .ok cert ∧
        Recheck.OptReplay.runOptWithContracts cfg inp.program cert = .ok a ∧
        a.roots.head? = some root ∧
        Ixon.Address.blake3Pure a.backend.object = c.elfHash ∧
        ∀ (D : X86.Driver), D.Ok a.backend.encoded.text.size → OptShapeClaim a cert root D))) := by
  obtain ⟨inp, tc, cl, hing, htc, _, hdb, hadm, hrest, hpre, _, _, hchk, hmod⟩ :=
    verifyBytes_kf4_closure hver
  obtain ⟨inp2, _, hing2, _, _, _, _, _, _, _, _, _, hbranch⟩ := verifyBytes_zeroRc_sound hpol hver
  refine ⟨⟨inp, tc, cl, hing, htc, hdb, hadm, hrest, hpre, hchk, hmod⟩, ⟨inp2, hing2, ?_⟩⟩
  rcases hbranch with
    ⟨cert, a, _, root, sig, ty, _, hcert, hrunC, hrun, _, _, _, _, hahead, hnat, hty, hview, _, hhash, _, hsem⟩ |
    ⟨cert, a, _, root, sig, ty, _, hoc, hrunC, hrun, _, _, _, _, hahead, hnat, hty, hview, _, hhash, _, hsem⟩
  · have hok : checkImmortalRoot a.src root = true := by
      simp [checkImmortalRoot, hnat, hty, hview]
    exact .inl ⟨cert, a, root, hcert, hrunC, hahead, hhash, fun D hD =>
      Recheck.Artifact.shapeClaim hrun hahead hok D fun ns hcv =>
        ⟨((hsem D hD).2.2 (0, ns) hcv).1, ((hsem D hD).2.2 (0, ns) hcv).2.1⟩⟩
  · have hok : checkImmortalRoot a.front.src root = true := by
      simp [checkImmortalRoot, hnat, hty, hview]
    exact .inr ⟨cert, a, root, hoc, hrunC, hahead, hhash, fun D hD =>
      optRun_shapeClaim hrun hahead hok D fun ns hcv =>
        ⟨((hsem D hD).2.2 (0, ns) hcv).1, ((hsem D hD).2.2 (0, ns) hcv).2.1⟩⟩

/-- `verifyBytes` under `.plainRc` policy enforces BOTH `verifyBytes_plainRc_sound`
(standard or certified `--opt`) and pure logical `KF-4` + `SP-0` seed-closure kernel acceptance. -/
theorem verifyBytes_kf4_plainRc_sound {cfg : Recheck.Config} {envBytes : ByteArray}
    {equations : Lean.Json} {c : CompileClaim} {route : Route} {certText : String}
    (hpol : c.policy = .plainRc)
    (hver : verifyBytes cfg envBytes equations c route certText = true) :
    (∃ (inp : Recheck.Input) (tc : Src.Table.TableCert)
        (cl : ClosureAccepted inp c.target tc Src.KernelFront.defaultLimits),
      Recheck.ingress envBytes equations (selectTargetRoots cfg equations c.target) = .ok inp ∧
      tableCertOfText c.policy route certText = .ok tc ∧
      Ix.Kernel.Admission.defaultBinding = .ok cl.defBinding ∧
      Ix.Kernel.Admission.admitBinding Src.KernelFront.hash cl.defBinding = .ok cl.defTable ∧
      tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      Ix.Kernel.Reader.preludeFor cl.defTable = .ok cl.pre ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        Src.KernelFront.defaultLimits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok ()) ∧
    (∃ (inp : Recheck.Input),
      Recheck.ingress envBytes equations (selectTargetRoots cfg equations c.target) = .ok inp ∧
      ((∃ (cert : Recheck.RcReplay.Cert) (a : Recheck.RcReplay.Artifact) (root : Recheck.Root),
        Recheck.RcReplay.Cert.ofText certText = .ok cert ∧
        Recheck.RcReplay.runUnified cfg inp.program cert = .ok a ∧
        a.roots.head? = some root ∧
        Ixon.Address.blake3Pure a.backend.object = c.elfHash ∧
        Recheck.RcReplay.RootWrongOffPlainShape a root) ∨
       (∃ (cert : Recheck.OptReplay.RcOptReplayCert) (a : Recheck.OptReplay.RcOptArtifact) (root : Recheck.Root),
        Recheck.OptReplay.RcOptReplayCert.ofText certText = .ok cert ∧
        Recheck.OptReplay.runOptRc cfg inp.program cert = .ok a ∧
        a.roots.head? = some root ∧
        Ixon.Address.blake3Pure a.backend.object = c.elfHash ∧
        RcOptRootWrongOffPlainShape a root))) := by
  obtain ⟨inp, tc, cl, hing, htc, _, hdb, hadm, hrest, hpre, _, _, hchk, hmod⟩ :=
    verifyBytes_kf4_closure hver
  obtain ⟨inp2, _, hing2, _, _, _, _, _, _, _, _, _, hbranch⟩ := verifyBytes_plainRc_sound hpol hver
  refine ⟨⟨inp, tc, cl, hing, htc, hdb, hadm, hrest, hpre, hchk, hmod⟩, ⟨inp2, hing2, ?_⟩⟩
  rcases hbranch with
    ⟨cert, a, _, root, sig, ty, _, hcert, hrun, _, _, hahead, hnat, hty, _, hhash, _, _⟩ |
    ⟨cert, a, _, root, sig, ty, _, hoc, hrun, _, _, hahead, hnat, hty, _, hhash, _, _⟩
  · have hok : checkPlainRcRoot a.front.src root = true := by
      simp [checkPlainRcRoot, hnat, hty]
    exact .inl ⟨cert, a, root, hcert, hrun, hahead, hhash,
      Recheck.RcReplay.Artifact.goesWrong_plainRoot_unified hrun hahead hok⟩
  · have hok : checkPlainRcRoot a.front.src root = true := by
      simp [checkPlainRcRoot, hnat, hty]
    exact .inr ⟨cert, a, root, hoc, hrun, hahead, hhash,
      rcOptRun_goesWrong_plainRoot hrun hahead hok⟩

end IxCC.CompileClaim
