import IxCC.Ground.PipelineT
import IxCC.Ground.ArrayLtRecord
import IxCC.Ground.ArrayLtRecordV437
import IxCC.Ground.ExtRead
import IxCC.Ground.StrRead

/-!
# The trap-free grounding hooks (`IxCC.Exe.CertTrapFree`)

The grounding decisions of the array routes with the trap-free decisions added: the array
grounding on the claim's kernel `k` (`groundShapeCheckSrcA`, `groundShapeCheckStdinA`,
`groundCheckAExtResR`), then the same grounding with `trapFreeOn` on a second kernel `k'`, both
about the same source program and root. Acceptance gives the claim's grounding on `k` and that
the source never traps at root 0 (`IxCC.Correct.groundShapeCheckSrcATB_sound`,
`IxCC.Correct.groundShapeCheckStdinATB_sound`). These are the grounded level's hooks on the array
routes: `trapFreeZ` and `trapFreeRcF` (`Check.groundedFor`, `Compile.checkGroundReplayT`),
`trapFreeStdin` (`Exe.Cert.checkArtifactGroundedBytesRc`), `trapFreeAExt` (the array
data-result gate) and `trapFreeAStr` (the `String`-result gate). The scalar route needs none: its
shape check already excludes a trap. What a hook accepts, the array grounding without the
trap-free decisions accepts (`trapFreeZ_A`, `trapFreeRcF_A`, `trapFreeStdin_A`, `trapFreeAExt_R`,
`trapFreeAStr_R`).

**The in-range record is untrusted data.** `k'` is the kernel's acceptance (`KernelFront.accept`)
of the closure's environment with the records of an extra Ixon environment added
(`trapFreeKernel`): every record, the extra ones included, is checked by the kernel again. The
soundness theorems hold for every kernel `k'`, so nothing about the extra bytes is assumed: a
truncated or extended record (any byte outside its decoded anonymous sections), or a corrupted
or ill-typed one, is refused (`trapFree.blob`), and a record whose
statement is not the in-range statement makes `arrayLtStmtOkB` refuse (`trapFree.arrayLt`). The
address `thm` of the in-range theorem (in production `arrayLtThm`) is likewise only a hint:
`ltKeysOf` maps every `getInternal` entry to it, and the gate checks the record found there.
-/

set_option autoImplicit false

namespace IxCC.Correct

/-- `env` with the records, blobs and hints of `extra` it lacks. -/
def mergeEnv (env extra : Ixon.V3.Env) : Ixon.V3.Env :=
  { env with
    consts := extra.consts.fold (fun m a x => if m.contains a then m else m.insert a x) env.consts
    blobs := extra.blobs.fold (fun m a x => if m.contains a then m else m.insert a x) env.blobs
    hints := env.hints ++ extra.hints.filter fun h => !env.consts.contains h.1 }

/-- **The second kernel**: the kernel's acceptance of `env` with the records of the Ixon
environment `extraBytes`, and the program read against it. -/
def trapFreeKernel (env : Ixon.V3.Env) (p : Src.Program) (extraBytes : ByteArray)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits) :
    Except String Src.KernelFront.Kernel := do
  let extra ← (Ixon.V3.decodeAnonymousEnv extraBytes).mapError
    fun m => s!"trapFree.blob: the in-range record does not decode: {m}"
  unless extra.metadata.size == 0 do
    throw s!"trapFree.blob: the in-range record has {extra.metadata.size} bytes after its anonymous \
      sections (a truncated or extended record)"
  let acc ← (Src.KernelFront.accept (mergeEnv env extra) limits).mapError
    fun r => s!"trapFree.blob: the kernel refuses the closure with the in-range record: {r.report}"
  let rd ← (Src.KernelFront.Reading.build acc p).mapError
    fun m => s!"trapFree.blob: the program does not read against the extended environment: {m}"
  pure { acc, rd, fe := Ix.Kernel.mkFEnv acc.env }

/-- Every `getInternal` entry of `src`, mapped to the address `thm`. -/
def ltKeysOf (src : Src.Program) (thm : Ixon.Address) : List (Src.CId × Ixon.Address) :=
  (List.range src.size).filterMap fun c =>
    match src.table.resolveOf c with
    | some (.array .getInternal _) => some (c, thm)
    | _ => none

/-- **The array grounding on `k`, trap-free on `k'`**, for the same source program and root:
`groundShapeCheckSrcA` on `k` (whose ABI is returned), then `groundShapeCheckSrcAT` on `k'`. -/
def groundShapeCheckSrcATB (k k' : Src.KernelFront.Kernel) (src : Src.Program)
    (checked : Src.Relevance.Checked) (ann : Src.Relevance.Ann) (view : View)
    (sc : SrcShape.Cert) (thm : Ixon.Address) (target : Ixon.Address) :
    Except String Abi :=
  match groundShapeCheckSrcA k src checked ann view sc target with
  | .error e => .error e
  | .ok abi =>
    match groundShapeCheckSrcAT k' src checked ann view sc (ltKeysOf src thm) target with
    | .ok _ => .ok abi
    | .error e => .error e

/-- `groundShapeCheckSrcATB` on a zero-RC / immortal artifact (`groundShapeCheckA`'s arguments). -/
def groundShapeCheckAT (k' : Src.KernelFront.Kernel) (thm : Ixon.Address)
    (inp : Recheck.Input) (c : Recheck.Cert) (a : Recheck.Artifact) (sc : SrcShape.Cert)
    (target : Ixon.Address) : Except String Abi :=
  groundShapeCheckSrcATB inp.kernel k' a.src a.checked c.relevance (a.front.view 0) sc thm target

/-- `groundShapeCheckSrcATB` on a replayed RC front (`groundShapeCheckRcFrontA`'s arguments). -/
def groundShapeCheckRcFrontAT (k' : Src.KernelFront.Kernel)
    (thm : Ixon.Address) (inp : Recheck.Input) (c : Recheck.RcReplay.Cert)
    (f : Recheck.RcReplay.Front) (sc : SrcShape.Cert) (target : Ixon.Address) :
    Except String Abi :=
  groundShapeCheckSrcATB inp.kernel k' f.src f.checked c.base.relevance (f.view 0) sc thm target

/-- **The standard-input grounding on `k`, trap-free on `k'`**, for the same source program and
root: `groundShapeCheckStdinA` on `k` (whose ABI is returned), then `groundShapeCheckStdinAT` on
`k'`. -/
def groundShapeCheckStdinATB (k k' : Src.KernelFront.Kernel) (src : Src.Program)
    (checked : Src.Relevance.Checked) (ann : Src.Relevance.Ann) (view : View)
    (ids : Exe.ByteArrayIds) (sc : SrcShape.Cert) (thm : Ixon.Address) (target : Ixon.Address) :
    Except String Abi :=
  match groundShapeCheckStdinA k src checked ann view ids sc target with
  | .error e => .error e
  | .ok abi =>
    match groundShapeCheckStdinAT k' src checked ann view ids sc (ltKeysOf src thm) target with
    | .ok _ => .ok abi
    | .error e => .error e

/-- The zero-RC / immortal grounding hook with the trap-free decisions, on the kernel's acceptance
of the replayed input's environment with the records of `record` added (`trapFreeKernel`). -/
def trapFreeZ (record : ByteArray) (thm : Ixon.Address) (inp : Recheck.Input)
    (c : Recheck.Cert) (a : Recheck.Artifact) (sc : SrcShape.Cert) (target : Ixon.Address) :
    Except String Abi := do
  let k' ← trapFreeKernel inp.env inp.program record
  groundShapeCheckAT k' thm inp c a sc target

/-- The plain-RC front grounding hook with the trap-free decisions (`trapFreeZ`'s kernel). -/
def trapFreeRcF (record : ByteArray) (thm : Ixon.Address) (inp : Recheck.Input)
    (c : Recheck.RcReplay.Cert) (f : Recheck.RcReplay.Front) (sc : SrcShape.Cert)
    (target : Ixon.Address) : Except String Abi := do
  let k' ← trapFreeKernel inp.env inp.program record
  groundShapeCheckRcFrontAT k' thm inp c f sc target

/-- The standard-input grounding hook with the trap-free decisions (`trapFreeZ`'s kernel). -/
def trapFreeStdin (record : ByteArray) (thm : Ixon.Address) (inp : Recheck.Input)
    (src : Src.Program) (checked : Src.Relevance.Checked) (ann : Src.Relevance.Ann)
    (view : View) (ids : Exe.ByteArrayIds) (sc : SrcShape.Cert) (target : Ixon.Address) :
    Except String Abi := do
  let k' ← trapFreeKernel inp.env inp.program record
  groundShapeCheckStdinATB inp.kernel k' src checked ann view ids sc thm target

/-- **The array data-result grounding, trap-free**: `groundCheckAExtRes`, and `trapFreeOn` the
closure it grounds (the root's closure with the result type's constructors). -/
def groundCheckAExtResT (k : Src.KernelFront.Kernel) (src : Src.Program)
    (ann : Src.Relevance.Ann) (n : Nat) (target : Ixon.Address)
    (ltKeys : List (Src.CId × Ixon.Address)) : Except String FoTyExtP :=
  match groundCheckAExtRes k src ann n target with
  | .error e => .error e
  | .ok res =>
    match src.roots.head? with
    | none => .error "noRoot"
    | some (_, root) =>
      match extSchemaOf? src (resTermOf src root) with
      | none => .error "resultType: the program has neither a Prod constructor nor a ByteArray \
          or Array result"
      | some sch =>
        let Sl := IxCC.Grounding.slWithArraysP src (closureOfExt src root (resultSeeds src sch res))
        match trapFreeOn k src ltKeys Sl with
        | .ok () => .ok res
        | .error e => .error e

/-- **The array data-result grounding with its reading on `k`, trap-free on `k'`**, for the same
source program and root: `groundCheckAExtResR` on `k` (whose result type is returned), then
`groundCheckAExtResT` on `k'`. -/
def groundCheckAExtResRTB (k k' : Src.KernelFront.Kernel) (src : Src.Program)
    (ann : Src.Relevance.Ann) (n : Nat) (target : Ixon.Address) (I : Lam.Erase.Input)
    (T : List Lam.CtorInfo) (ty0 : Option (Rt.Sig × Rt.FoTy)) (thm : Ixon.Address) :
    Except String FoTyExtP :=
  match groundCheckAExtResR k src ann n target I T ty0 with
  | .error e => .error e
  | .ok res =>
    match groundCheckAExtResT k' src ann n target (ltKeysOf src thm) with
    | .ok _ => .ok res
    | .error e => .error e

/-- The array data-result grounding hook with the trap-free decisions (`trapFreeZ`'s kernel). -/
def trapFreeAExt (record : ByteArray) (thm : Ixon.Address) (inp : Recheck.Input)
    (src : Src.Program) (ann : Src.Relevance.Ann) (n : Nat) (target : Ixon.Address)
    (I : Lam.Erase.Input) (T : List Lam.CtorInfo) (ty0 : Option (Rt.Sig × Rt.FoTy)) :
    Except String FoTyExtP := do
  let k' ← trapFreeKernel inp.env inp.program record
  groundCheckAExtResRTB inp.kernel k' src ann n target I T ty0 thm

/-- **The `String`-result grounding, trap-free**: `groundCheckAStrRes`, and `trapFreeOn` the
closure it grounds (the root's closure seeded with `String.ofByteArray` and the constructors a
`ByteArray` is built from, as `groundCheckAStrRes` builds it). -/
def groundCheckAStrResT (k : Src.KernelFront.Kernel) (src : Src.Program)
    (ann : Src.Relevance.Ann) (n : Nat) (target : Ixon.Address)
    (ltKeys : List (Src.CId × Ixon.Address)) : Except String Unit :=
  match groundCheckAStrRes k src ann n target with
  | .error e => .error e
  | .ok () =>
    match src.roots.head? with
    | none => .error "noRoot"
    | some (_, root) =>
      match strResIds? src root with
      | none => .error "strResIds: root 0's declared result is not the String of the pinned \
          String.ofByteArray"
      | some (_, ofBA, baTy) =>
        match extSchemaOf? src baTy with
        | none => .error "strSchema: the program has no schema for String.ofByteArray's field 0"
        | some sch =>
          let Sl := IxCC.Grounding.slWithArraysP src
            (closureOfExt src root (ofBA :: resultSeeds src sch .byteArray))
          trapFreeOn k src ltKeys Sl

/-- **The `String`-result grounding with its reading on `k`, trap-free on `k'`**, for the same
source program and root: `groundCheckAStrResR` on `k`, then `groundCheckAStrResT` on `k'`. -/
def groundCheckAStrResRTB (k k' : Src.KernelFront.Kernel) (src : Src.Program)
    (ann : Src.Relevance.Ann) (n : Nat) (target : Ixon.Address) (I : Lam.Erase.Input)
    (T : List Lam.CtorInfo) (ty0 : Option (Rt.Sig × Rt.FoTy)) (thm : Ixon.Address) :
    Except String Unit :=
  match groundCheckAStrResR k src ann n target I T ty0 with
  | .error e => .error e
  | .ok () => groundCheckAStrResT k' src ann n target (ltKeysOf src thm)

/-- The `String`-result grounding hook with the trap-free decisions (`trapFreeZ`'s kernel). -/
def trapFreeAStr (record : ByteArray) (thm : Ixon.Address) (inp : Recheck.Input)
    (src : Src.Program) (ann : Src.Relevance.Ann) (n : Nat) (target : Ixon.Address)
    (I : Lam.Erase.Input) (T : List Lam.CtorInfo) (ty0 : Option (Rt.Sig × Rt.FoTy)) :
    Except String Unit := do
  let k' ← trapFreeKernel inp.env inp.program record
  groundCheckAStrResRTB inp.kernel k' src ann n target I T ty0 thm

/-! ### The trap-free hooks accept only what the array hooks accept -/

theorem groundShapeCheckSrcATB_A {k k' : Src.KernelFront.Kernel} {src : Src.Program}
    {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann} {view : View}
    {sc : SrcShape.Cert} {thm target : Ixon.Address} {abi : Abi}
    (h : groundShapeCheckSrcATB k k' src checked ann view sc thm target = .ok abi) :
    groundShapeCheckSrcA k src checked ann view sc target = .ok abi := by
  unfold groundShapeCheckSrcATB at h
  cases hA : groundShapeCheckSrcA k src checked ann view sc target with
  | error e => rw [hA] at h; cases h
  | ok abi' =>
    rw [hA] at h
    dsimp only at h
    split at h
    · cases h; rfl
    · cases h

theorem groundShapeCheckStdinATB_A {k k' : Src.KernelFront.Kernel} {src : Src.Program}
    {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann} {view : View}
    {ids : Exe.ByteArrayIds} {sc : SrcShape.Cert} {thm target : Ixon.Address} {abi : Abi}
    (h : groundShapeCheckStdinATB k k' src checked ann view ids sc thm target = .ok abi) :
    groundShapeCheckStdinA k src checked ann view ids sc target = .ok abi := by
  unfold groundShapeCheckStdinATB at h
  cases hA : groundShapeCheckStdinA k src checked ann view ids sc target with
  | error e => rw [hA] at h; cases h
  | ok abi' =>
    rw [hA] at h
    dsimp only at h
    split at h
    · cases h; rfl
    · cases h

/-- What `trapFreeZ` accepts, `groundShapeCheckA` accepts with the same ABI. -/
theorem trapFreeZ_A {record : ByteArray} {thm : Ixon.Address} {inp : Recheck.Input}
    {c : Recheck.Cert} {a : Recheck.Artifact} {sc : SrcShape.Cert} {target : Ixon.Address}
    {abi : Abi} (h : trapFreeZ record thm inp c a sc target = .ok abi) :
    groundShapeCheckA inp c a sc target = .ok abi := by
  unfold trapFreeZ at h
  cases hk : trapFreeKernel inp.env inp.program record with
  | error e => rw [hk] at h; cases h
  | ok k' =>
    rw [hk] at h
    have h' : groundShapeCheckSrcATB inp.kernel k' a.src a.checked c.relevance (a.front.view 0) sc
        thm target = .ok abi := h
    exact groundShapeCheckSrcATB_A h'

/-- What `trapFreeRcF` accepts, `groundShapeCheckRcFrontA` accepts with the same ABI. -/
theorem trapFreeRcF_A {record : ByteArray} {thm : Ixon.Address} {inp : Recheck.Input}
    {c : Recheck.RcReplay.Cert} {f : Recheck.RcReplay.Front} {sc : SrcShape.Cert}
    {target : Ixon.Address} {abi : Abi} (h : trapFreeRcF record thm inp c f sc target = .ok abi) :
    groundShapeCheckRcFrontA inp c f sc target = .ok abi := by
  unfold trapFreeRcF at h
  cases hk : trapFreeKernel inp.env inp.program record with
  | error e => rw [hk] at h; cases h
  | ok k' =>
    rw [hk] at h
    have h' : groundShapeCheckSrcATB inp.kernel k' f.src f.checked c.base.relevance (f.view 0) sc
        thm target = .ok abi := h
    exact groundShapeCheckSrcATB_A h'

/-- What `trapFreeStdin` accepts, `groundShapeCheckStdinA` accepts with the same ABI. -/
theorem trapFreeStdin_A {record : ByteArray} {thm : Ixon.Address} {inp : Recheck.Input}
    {src : Src.Program} {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann}
    {view : View} {ids : Exe.ByteArrayIds} {sc : SrcShape.Cert} {target : Ixon.Address}
    {abi : Abi} (h : trapFreeStdin record thm inp src checked ann view ids sc target = .ok abi) :
    groundShapeCheckStdinA inp.kernel src checked ann view ids sc target = .ok abi := by
  unfold trapFreeStdin at h
  cases hk : trapFreeKernel inp.env inp.program record with
  | error e => rw [hk] at h; cases h
  | ok k' =>
    rw [hk] at h
    have h' : groundShapeCheckStdinATB inp.kernel k' src checked ann view ids sc thm target =
        .ok abi := h
    exact groundShapeCheckStdinATB_A h'

/-- What `trapFreeAExt` accepts, `groundCheckAExtResR` accepts with the same result type. -/
theorem trapFreeAExt_R {record : ByteArray} {thm : Ixon.Address} {inp : Recheck.Input}
    {src : Src.Program} {ann : Src.Relevance.Ann} {n : Nat} {target : Ixon.Address}
    {I : Lam.Erase.Input} {T : List Lam.CtorInfo} {ty0 : Option (Rt.Sig × Rt.FoTy)}
    {res : FoTyExtP} (h : trapFreeAExt record thm inp src ann n target I T ty0 = .ok res) :
    groundCheckAExtResR inp.kernel src ann n target I T ty0 = .ok res := by
  unfold trapFreeAExt at h
  cases hk : trapFreeKernel inp.env inp.program record with
  | error e => rw [hk] at h; cases h
  | ok k' =>
    rw [hk] at h
    change groundCheckAExtResRTB inp.kernel k' src ann n target I T ty0 thm = .ok res at h
    unfold groundCheckAExtResRTB at h
    cases hR : groundCheckAExtResR inp.kernel src ann n target I T ty0 with
    | error e => rw [hR] at h; cases h
    | ok res' =>
      rw [hR] at h
      dsimp only at h
      split at h
      · cases h; rfl
      · cases h

/-- What `trapFreeAStr` accepts, `groundCheckAStrResR` accepts. -/
theorem trapFreeAStr_R {record : ByteArray} {thm : Ixon.Address} {inp : Recheck.Input}
    {src : Src.Program} {ann : Src.Relevance.Ann} {n : Nat} {target : Ixon.Address}
    {I : Lam.Erase.Input} {T : List Lam.CtorInfo} {ty0 : Option (Rt.Sig × Rt.FoTy)}
    (h : trapFreeAStr record thm inp src ann n target I T ty0 = .ok ()) :
    groundCheckAStrResR inp.kernel src ann n target I T ty0 = .ok () := by
  unfold trapFreeAStr at h
  cases hk : trapFreeKernel inp.env inp.program record with
  | error e => rw [hk] at h; cases h
  | ok k' =>
    rw [hk] at h
    change groundCheckAStrResRTB inp.kernel k' src ann n target I T ty0 thm = .ok () at h
    unfold groundCheckAStrResRTB at h
    cases hR : groundCheckAStrResR inp.kernel src ann n target I T ty0 with
    | error e => rw [hR] at h; cases h
    | ok u => rfl

/-- What `trapFreeAStr` accepts, `groundCheckAStrResT` accepts on the second kernel. -/
theorem trapFreeAStr_T {record : ByteArray} {thm : Ixon.Address} {inp : Recheck.Input}
    {src : Src.Program} {ann : Src.Relevance.Ann} {n : Nat} {target : Ixon.Address}
    {I : Lam.Erase.Input} {T : List Lam.CtorInfo} {ty0 : Option (Rt.Sig × Rt.FoTy)}
    (h : trapFreeAStr record thm inp src ann n target I T ty0 = .ok ()) :
    ∃ k', groundCheckAStrResT k' src ann n target (ltKeysOf src thm) = .ok () := by
  unfold trapFreeAStr at h
  cases hk : trapFreeKernel inp.env inp.program record with
  | error e => rw [hk] at h; cases h
  | ok k' =>
    rw [hk] at h
    change groundCheckAStrResRTB inp.kernel k' src ann n target I T ty0 thm = .ok () at h
    unfold groundCheckAStrResRTB at h
    cases hR : groundCheckAStrResR inp.kernel src ann n target I T ty0 with
    | error e => rw [hR] at h; cases h
    | ok u =>
      cases u
      rw [hR] at h
      exact ⟨k', h⟩

/-- **The `Nat` library entries' grounding on `k`, trap-free on `k'`**: runs `groundNatEntries`
on `k`, then `groundNatEntriesT` on `k'` with `ltKeysOf src thm`. -/
def groundNatEntriesTB (k k' : Src.KernelFront.Kernel) (src : Src.Program)
    (ann : Src.Relevance.Ann) (E : List (Lam.Prim × Src.CId × Src.CId))
    (thm : Ixon.Address) : Except String Unit :=
  match groundNatEntries k src ann E with
  | .error e => .error e
  | .ok () => groundNatEntriesT k' src ann E (ltKeysOf src thm)

theorem groundNatEntriesTB_natEntries {k k' : Src.KernelFront.Kernel} {src : Src.Program}
    {ann : Src.Relevance.Ann} {E : List (Lam.Prim × Src.CId × Src.CId)} {thm : Ixon.Address}
    (h : groundNatEntriesTB k k' src ann E thm = .ok ()) :
    groundNatEntries k src ann E = .ok () ∧
    groundNatEntriesT k' src ann E (ltKeysOf src thm) = .ok () := by
  unfold groundNatEntriesTB at h
  cases h1 : groundNatEntries k src ann E with
  | error e => rw [h1] at h; cases h
  | ok u =>
    cases u
    rw [h1] at h
    exact ⟨rfl, h⟩

end IxCC.Correct
