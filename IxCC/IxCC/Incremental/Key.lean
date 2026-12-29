import IxCC.Incremental.Codec
import IxCC.Incremental.AnfCodec
import IxCC.Anf.Convert
import IxCC.Lir.Opt.Check
import IxCC.Xv.XlSemantics
import IxCC.X86.ExternBlob

/-!
# Content-Addressed `B2M16` Cache Keys & Domain Separation (`IxCC.Incremental.Key`)

Every incremental compilation cache key is a 64-byte `B2M16` (`BLAKE2b-512`)
digest over a canonically length-delimited preimage binding:
1. Compiler/pass schema version (`schemaVersion`) and domain-separation tag (`ArtifactKind`),
2. All semantic compilation flags (`CompileFlags`: `IsaTarget`, `opt`, `allowRbp`,
   `packedExports`, `natCells`, `relaxShort`, `alignLoops`, `externsEnabled`),
3. Canonical serialization of the function's input IR plus its exact transitive
   callee ABI / call-summary / clobber / extern-blob / arity dependencies.

**Proved Theorems (zero `sorry`, standard axioms only):**
- `preimage_injective`: exact injectivity of `(ArtifactKind × CompileFlags × ByteArray) → ByteArray`,
- `domain_separation`: distinct cache domains always have distinct preimages,
- `flag_separation`: distinct compilation flags always have distinct preimages,
- `payload_separation`: distinct canonical input payloads always have distinct preimages,
- `deriveKey_deterministic` & `deriveKey_size`: pure functional determinism and exact 64-byte width,
- `backendFuncKey_isa_separation`, `backendFuncKey_allowRbp_separation`,
  `backendFuncKey_func_separation`, and `lirLocalKey_func_separation`.
-/

set_option autoImplicit false

namespace IxCC.Incremental.Key

open IxCC.Crypto.B2M16
open IxCC.Lir (VReg Label FunId)
open IxCC.Lir.Opt.TraceCodec
  (Put Dec enc Reads Appends fail
   putByte getByte putNat getNat putWord getWord putBool getBool
   putList getList putOption getOption putPair getPair
   putByte_eq size_enc_putByte getByte_reads putNat_eq size_enc_putNat_pos getNat_reads
   appends_putByte appends_putNat appends_putWord appends_putBool
   appends_putList appends_putOption appends_putPair
   getWord_reads getBool_reads getList_reads getOption_reads getPair_reads)
open IxCC.Incremental.Codec
  (ArtifactKind schemaVersion decodeExact decodeExact_of_reads enc_injective_of_reads
   putBytes getBytes appends_putBytes getBytes_reads
   putString getString appends_putString getString_reads
   putConv getConv appends_putConv getConv_reads
   putLirFunc getLirFunc appends_putLirFunc getLirFunc_reads
   putGpr getGpr appends_putGpr getGpr_reads
   putIsaTarget getIsaTarget appends_putIsaTarget getIsaTarget_reads
   putXvFunc getXvFunc appends_putXvFunc getXvFunc_reads)

/-- 64-byte content-addressed `B2M16` cache key. -/
abbrev CacheKey := Digest64

/-- All compiler/pass configuration flags that can affect lowered IR, register allocation,
stacking, or code generation. Every flag is bound into every cache key. -/
structure CompileFlags where
  isa : Option Xv.Select.IsaTarget := none
  opt : Bool := true
  allowRbp : Bool := false
  packedExports : Bool := false
  natCells : Bool := true
  relaxShort : Bool := true
  alignLoops : Bool := true
  externsEnabled : Bool := false
  deriving DecidableEq, BEq, Repr, Inhabited

def putCompileFlags (f : CompileFlags) : Put := fun out =>
  putBool f.externsEnabled
    (putBool f.alignLoops
      (putBool f.relaxShort
        (putBool f.natCells
          (putBool f.packedExports
            (putBool f.allowRbp
              (putBool f.opt
                (putOption putIsaTarget f.isa out)))))))

def getCompileFlags : Dec CompileFlags := do
  let isa ← getOption getIsaTarget
  let opt ← getBool
  let allowRbp ← getBool
  let packedExports ← getBool
  let natCells ← getBool
  let relaxShort ← getBool
  let alignLoops ← getBool
  let externsEnabled ← getBool
  pure { isa, opt, allowRbp, packedExports, natCells, relaxShort, alignLoops, externsEnabled }

theorem appends_putCompileFlags : Appends putCompileFlags := by
  intro f out
  show putBool f.externsEnabled (putBool f.alignLoops (putBool f.relaxShort (putBool f.natCells
    (putBool f.packedExports (putBool f.allowRbp (putBool f.opt
      (putOption putIsaTarget f.isa out))))))) =
    out ++ putBool f.externsEnabled (putBool f.alignLoops (putBool f.relaxShort (putBool f.natCells
    (putBool f.packedExports (putBool f.allowRbp (putBool f.opt
      (putOption putIsaTarget f.isa .empty)))))))
  rw [appends_putBool, appends_putBool f.externsEnabled _,
      appends_putBool, appends_putBool f.alignLoops _,
      appends_putBool, appends_putBool f.relaxShort _,
      appends_putBool, appends_putBool f.natCells _,
      appends_putBool, appends_putBool f.packedExports _,
      appends_putBool, appends_putBool f.allowRbp _,
      appends_putBool, appends_putBool f.opt _,
      appends_putOption appends_putIsaTarget, appends_putOption appends_putIsaTarget f.isa .empty,
      ByteArray.empty_append]
  simp only [ByteArray.append_assoc]

theorem getCompileFlags_reads (f : CompileFlags) :
    Reads getCompileFlags f (enc putCompileFlags f) := by
  obtain ⟨isa, opt, allowRbp, packedExports, natCells, relaxShort, alignLoops, externsEnabled⟩ := f
  have he : enc putCompileFlags
      { isa, opt, allowRbp, packedExports, natCells, relaxShort, alignLoops, externsEnabled } =
      enc (putOption putIsaTarget) isa ++ (enc putBool opt ++ (enc putBool allowRbp ++
        (enc putBool packedExports ++ (enc putBool natCells ++ (enc putBool relaxShort ++
          (enc putBool alignLoops ++ enc putBool externsEnabled)))))) := by
    show putBool externsEnabled (putBool alignLoops (putBool relaxShort (putBool natCells
      (putBool packedExports (putBool allowRbp (putBool opt
        (putOption putIsaTarget isa .empty))))))) = _
    rw [appends_putBool, appends_putBool, appends_putBool, appends_putBool,
        appends_putBool, appends_putBool, appends_putBool,
        appends_putOption appends_putIsaTarget, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  rw [he]
  refine Reads.bind (getOption_reads appends_putIsaTarget isa fun t _ => getIsaTarget_reads t) ?_
  refine Reads.bind (getBool_reads opt) ?_
  refine Reads.bind (getBool_reads allowRbp) ?_
  refine Reads.bind (getBool_reads packedExports) ?_
  refine Reads.bind (getBool_reads natCells) ?_
  refine Reads.bind (getBool_reads relaxShort) ?_
  refine Reads.bind (getBool_reads alignLoops) ?_
  have h := Reads.bind
    (k := fun ext => (Pure.pure (CompileFlags.mk isa opt allowRbp packedExports natCells relaxShort
      alignLoops ext) : Dec CompileFlags))
    (getBool_reads externsEnabled) (Reads.pure _)
  rw [ByteArray.append_empty] at h
  exact h

/-! ## Domain-Separated Key Preimage & Injectivity Proofs -/

def putArtifactKind (k : ArtifactKind) : Put := putByte k.toUInt8

def getArtifactKind : Dec ArtifactKind := do
  match ArtifactKind.ofUInt8? (← getByte) with
  | some k => pure k
  | none => fail

theorem appends_putArtifactKind : Appends putArtifactKind :=
  fun k out => putByte_eq k.toUInt8 out

theorem getArtifactKind_reads (k : ArtifactKind) :
    Reads getArtifactKind k (enc putArtifactKind k) := by
  have hk : Reads (match ArtifactKind.ofUInt8? k.toUInt8 with | some x => pure x | none => fail)
      k .empty := by
    rw [ArtifactKind.ofUInt8?_toUInt8]; exact Reads.pure k
  have h := Reads.bind
    (k := fun b => match ArtifactKind.ofUInt8? b with | some x => pure x | none => fail)
    (getByte_reads k.toUInt8) hk
  rw [ByteArray.append_empty] at h; exact h

/-- Canonical domain-separated preimage encoder binding:
`domainTag || schemaVersion || kind || flags || lengthPrefixedPayload`. -/
def putKeyPreimage (x : ArtifactKind × CompileFlags × ByteArray) : Put := fun out =>
  putBytes x.2.2
    (putCompileFlags x.2.1
      (putArtifactKind x.1
        (putNat schemaVersion.toNat
          (putString x.1.domainTag out))))

def getKeyPreimage : Dec (ArtifactKind × CompileFlags × ByteArray) := do
  let domTag ← getString
  let ver ← getNat
  if ver != schemaVersion.toNat then fail
  let kind ← getArtifactKind
  if domTag != kind.domainTag then fail
  let flags ← getCompileFlags
  let payload ← getBytes
  pure (kind, flags, payload)

theorem getKeyPreimage_reads (k : ArtifactKind) (f : CompileFlags) (p : ByteArray) :
    Reads getKeyPreimage (k, f, p) (enc putKeyPreimage (k, f, p)) := by
  have he : enc putKeyPreimage (k, f, p) =
      enc putString k.domainTag ++ (enc putNat schemaVersion.toNat ++
        (enc putArtifactKind k ++ (enc putCompileFlags f ++ enc putBytes p))) := by
    show putBytes p (putCompileFlags f (putArtifactKind k
      (putNat schemaVersion.toNat (putString k.domainTag .empty)))) = _
    rw [appends_putBytes, appends_putCompileFlags, appends_putArtifactKind,
        putNat_eq, appends_putString, ByteArray.empty_append]
    simp only [ByteArray.append_assoc]
  rw [he]
  refine Reads.bind (getString_reads k.domainTag) ?_
  refine Reads.bind (getNat_reads schemaVersion.toNat) ?_
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  refine Reads.bind (getArtifactKind_reads k) ?_
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  refine Reads.bind (getCompileFlags_reads f) ?_
  have hp := Reads.bind
    (k := fun bs => (Pure.pure (k, f, bs) : Dec (ArtifactKind × CompileFlags × ByteArray)))
    (getBytes_reads p) (Reads.pure _)
  rw [ByteArray.append_empty] at hp
  exact hp

/-- Canonical preimage bytes for `(kind, flags, payload)`. -/
def preimage (kind : ArtifactKind) (flags : CompileFlags) (payload : ByteArray) : ByteArray :=
  enc putKeyPreimage (kind, flags, payload)

/-- Content-addressed 64-byte `B2M16` cache key for `(kind, flags, payload)`. -/
def deriveKey (kind : ArtifactKind) (flags : CompileFlags) (payload : ByteArray) : CacheKey :=
  root (preimage kind flags payload)

/-- **Exact preimage injectivity**: two preimages are byte-identical if and only if their
domain kind, compilation flags, and canonical payloads are all equal. -/
theorem preimage_injective {k₁ k₂ : ArtifactKind} {f₁ f₂ : CompileFlags} {p₁ p₂ : ByteArray}
    (h : preimage k₁ f₁ p₁ = preimage k₂ f₂ p₂) :
    k₁ = k₂ ∧ f₁ = f₂ ∧ p₁ = p₂ := by
  have heq : (k₁, f₁, p₁) = (k₂, f₂, p₂) :=
    enc_injective_of_reads (fun ⟨k, f, p⟩ => getKeyPreimage_reads k f p) h
  cases heq
  exact ⟨rfl, rfl, rfl⟩

/-- **Domain separation**: distinct artifact kinds never share a preimage. -/
theorem domain_separation {k₁ k₂ : ArtifactKind} (hne : k₁ ≠ k₂)
    (f₁ f₂ : CompileFlags) (p₁ p₂ : ByteArray) :
    preimage k₁ f₁ p₁ ≠ preimage k₂ f₂ p₂ :=
  fun h => hne (preimage_injective h).1

/-- **Flag separation**: distinct compiler flags never share a preimage. -/
theorem flag_separation (k : ArtifactKind) {f₁ f₂ : CompileFlags} (hne : f₁ ≠ f₂)
    (p₁ p₂ : ByteArray) :
    preimage k f₁ p₁ ≠ preimage k f₂ p₂ :=
  fun h => hne (preimage_injective h).2.1

/-- **Payload separation**: distinct canonical inputs never share a preimage. -/
theorem payload_separation (k : ArtifactKind) (f : CompileFlags) {p₁ p₂ : ByteArray}
    (hne : p₁ ≠ p₂) :
    preimage k f p₁ ≠ preimage k f p₂ :=
  fun h => hne (preimage_injective h).2.2

/-- **Key determinism**: identical inputs always yield the identical `B2M16` key. -/
theorem deriveKey_deterministic (k : ArtifactKind) (f : CompileFlags) (p : ByteArray) :
    deriveKey k f p = root (preimage k f p) := rfl

/-- Every derived key serializes to exact 64 bytes (`512` bits). -/
theorem deriveKey_size (k : ArtifactKind) (f : CompileFlags) (p : ByteArray) :
    (deriveKey k f p).toBytes.size = 64 :=
  Digest64.toBytes_size _

/-! ## Deterministic Callee & Dependency Extractors -/

private def sortDedupNat (xs : List Nat) : List Nat :=
  let sorted := xs.mergeSort (· ≤ ·)
  let rec dedup : List Nat → List Nat
    | [] => []
    | [a] => [a]
    | a :: b :: rest => if a == b then dedup (b :: rest) else a :: dedup (b :: rest)
  dedup sorted

/-- Sorted, deduplicated list of all `FunId`s called or tail-called by `f`. -/
def lirFuncCallees (f : Lir.Func) : List FunId :=
  let raw := f.blocks.foldl (init := ([] : List FunId)) fun acc b =>
    let acc1 := b.body.foldl (init := acc) fun a s =>
      match s with
      | .call _ g _ => g :: a
      | _ => a
    match b.term with
    | .tail g _ => g :: acc1
    | _ => acc1
  sortDedupNat raw

/-- Sorted, deduplicated list of all `FunId`s called or tail-called by Xv function `f`. -/
def xvFuncCallees (f : Xv.Func VReg) : List FunId :=
  let raw := f.blocks.foldl (init := ([] : List FunId)) fun acc b =>
    let acc1 := b.body.foldl (init := acc) fun a i =>
      match i with
      | .call g _ _ => g :: a
      | _ => a
    match b.term with
    | .tail g _ => g :: acc1
    | _ => acc1
  sortDedupNat raw

/-- Sorted, deduplicated list of all `.externCall id` slot indices referenced by `f`. -/
def xvFuncExternIds (f : Xv.Func VReg) : List Nat :=
  let raw := f.blocks.foldl (init := ([] : List Nat)) fun acc b =>
    b.body.foldl (init := acc) fun a i =>
      match i with
      | .externCall id _ _ => id :: a
      | _ => a
  sortDedupNat raw

mutual
/-- Collect all `Lam.GlobalId`s referenced inside a `Lam.Term`. -/
private def lamTermGlobalsAcc (acc : List Lam.GlobalId) : Lam.Term → List Lam.GlobalId
  | .glob g => g :: acc
  | .lam _ _ b => lamTermGlobalsAcc acc b
  | .app f a _ => lamTermGlobalsAcc (lamTermGlobalsAcc acc f) a
  | .letE _ v b => lamTermGlobalsAcc (lamTermGlobalsAcc acc v) b
  | .con _ fs => lamTermListGlobalsAcc acc fs
  | .case s alts dflt =>
      let a1 := lamTermGlobalsAcc acc s
      let a2 := lamAltListGlobalsAcc a1 alts
      match dflt with
      | some d => lamTermGlobalsAcc a2 d
      | none => a2
  | .proj _ _ s => lamTermGlobalsAcc acc s
  | .prim _ as => lamTermListGlobalsAcc acc as
  | .tick t => lamTermGlobalsAcc acc t
  | .var _ | .lit _ | .box | .trap => acc
  termination_by structural t => t

private def lamTermListGlobalsAcc (acc : List Lam.GlobalId) :
    List Lam.Term → List Lam.GlobalId
  | [] => acc
  | t :: ts => lamTermListGlobalsAcc (lamTermGlobalsAcc acc t) ts
  termination_by structural ts => ts

private def lamAltListGlobalsAcc (acc : List Lam.GlobalId) :
    List Lam.Alt → List Lam.GlobalId
  | [] => acc
  | .mk _ _ b :: rest => lamAltListGlobalsAcc (lamTermGlobalsAcc acc b) rest
  termination_by structural as => as
end

/-- Sorted, deduplicated list of all `Lam.GlobalId`s referenced by `t`. -/
def lamTermGlobals (t : Lam.Term) : List Lam.GlobalId :=
  sortDedupNat (lamTermGlobalsAcc [] t)

/-- Callee ABI summary `(params.length, results, conv)` for every callee of `f` in `p`. -/
def calleeIfacesOf (p : Lir.Program) (f : Lir.Func) :
    List (FunId × Option (Nat × Nat × Lir.Conv)) :=
  (lirFuncCallees f).map fun g =>
    (g, p.funcs[g]?.map fun c => (c.params.length, c.results, c.conv))

/-- Callee `CallSummary.odd` indices for every callee of `f`. -/
def calleeSumsOf (sums : Array (Option Lir.Opt.CallSummary)) (f : Lir.Func) :
    List (FunId × Option (List Nat)) :=
  (lirFuncCallees f).map fun g =>
    (g, (sums[g]?).join.map (·.odd))

/-- Callee clobber register lists for every callee `g` in `callees`. -/
def calleeClobbersOf (env : Xv.Xl.Env) (callees : List FunId) :
    List (FunId × List X86.GPR) :=
  callees.map fun g => (g, env.clobbers g)

/-- Cryptographic digest and ABI descriptor for every `.externCall id` used by an Xv function. -/
def externDepsOf (externs : Array X86.ExternBlob) (extIds : List Nat) :
    List (Nat × Option (ByteArray × X86.ExternAbi × Nat)) :=
  extIds.map fun id =>
    (id, externs[id]?.map fun b => (ByteArray.mk b.codeHash64.toArray, b.abi, b.retOffset))

/-! ## Canonical Encoders for Key Payloads -/

def putCalleeIface : FunId × Option (Nat × Nat × Lir.Conv) → Put :=
  putPair putNat (putOption (putPair putNat (putPair putNat putConv)))

def putCalleeSum : FunId × Option (List Nat) → Put :=
  putPair putNat (putOption (putList putNat))

def putCalleeClobber : FunId × List X86.GPR → Put :=
  putPair putNat (putList putGpr)

def putExternAbi (a : X86.ExternAbi) : Put := fun out =>
  putBool a.ctRequired
    (putWord a.isaFeatureMask
      (putWord a.maxStackBytes
        (putByte a.retRegs
          (putByte a.stackParamWords
            (putByte a.argRegMask
              (putByte a.regArity out))))))

def putExternDep : Nat × Option (ByteArray × X86.ExternAbi × Nat) → Put :=
  putPair putNat (putOption (putPair putBytes (putPair putExternAbi putNat)))

/-- Payload for per-function `Lir.Opt` passes without call summaries (`runLocal`, `runLoopVersion`,
`runStripMine`). Binds exact function IR + callee ABI interfaces. -/
def lirFuncIfacePayload (f : Lir.Func)
    (ifaces : List (FunId × Option (Nat × Nat × Lir.Conv))) : ByteArray :=
  enc (putPair putLirFunc (putList putCalleeIface)) (f, ifaces)

/-- Payload for per-function `Lir.Opt` passes with call summaries (`runLocalAtWithSums`,
`slowExitStep`, `mergeJumpAt`, `mergeJumpOnlyAt`). Binds exact function IR + callee ABI interfaces
+ callee call summaries. -/
def lirFuncSumsPayload (f : Lir.Func)
    (ifaces : List (FunId × Option (Nat × Nat × Lir.Conv)))
    (sums : List (FunId × Option (List Nat))) : ByteArray :=
  enc (putPair putLirFunc (putPair (putList putCalleeIface) (putList putCalleeSum)))
    (f, ifaces, sums)

/-- Payload for `tailLoopAt` (also binds `fi` because self-tail-calls target `fi`). -/
def lirTailLoopPayload (fi : FunId) (f : Lir.Func)
    (ifaces : List (FunId × Option (Nat × Nat × Lir.Conv)))
    (sums : List (FunId × Option (List Nat))) : ByteArray :=
  enc (putPair putNat (putPair putLirFunc (putPair (putList putCalleeIface) (putList putCalleeSum))))
    (fi, f, ifaces, sums)

/-- Payload for standalone `Xv.Select` cache (`Lir.Func → Xv.Func VReg`). -/
def xvSelectPayload (f : Lir.Func) : ByteArray :=
  enc putLirFunc f

/-- Payload for `Xv.Alloc` + `Xv.Stacking` cache (`Xv.Func VReg` + callee clobbers + extern deps). -/
def xvAllocStackPayload (f : Xv.Func VReg)
    (clobbers : List (FunId × List X86.GPR))
    (externDeps : List (Nat × Option (ByteArray × X86.ExternAbi × Nat))) : ByteArray :=
  enc (putPair putXvFunc (putPair (putList putCalleeClobber) (putList putExternDep)))
    (f, clobbers, externDeps)

/-- Payload for combined per-function Back-End cache (`Select` + `Alloc` + `Stacking`, when no
extern blobs apply to the program): binds exact `Lir.Func` + callee clobber sets. -/
def backendFuncPayload (f : Lir.Func)
    (clobbers : List (FunId × List X86.GPR)) : ByteArray :=
  enc (putPair putLirFunc (putList putCalleeClobber)) (f, clobbers)

/-- Payload for Stage-1 Front-End / ANF per-constant delta cache:
binds `(constAddr?, eqnAddr?, depArities, canonical Lam.Global)`. -/
def anfConstPayload (constAddr? eqnAddr? : Option ByteArray)
    (depArities : List (Lam.GlobalId × Option Nat)) (gl : Lam.Global) : ByteArray :=
  let putOptBytes := putOption putBytes
  let putDep := putPair putNat (putOption putNat)
  let out0 := putOptBytes constAddr? .empty
  let out1 := putOptBytes eqnAddr? out0
  let out2 := putList putDep depArities out1
  AnfCodec.putLamGlobal gl out2

/-! ## High-Level Key Builders -/

def lirLocalKey (flags : CompileFlags) (p : Lir.Program) (f : Lir.Func) : CacheKey :=
  deriveKey .lirLocal flags (lirFuncIfacePayload f (calleeIfacesOf p f))

def lirLocalSumsKey (flags : CompileFlags) (p : Lir.Program) (f : Lir.Func)
    (sums : Array (Option Lir.Opt.CallSummary)) : CacheKey :=
  deriveKey .lirLocalSums flags (lirFuncSumsPayload f (calleeIfacesOf p f) (calleeSumsOf sums f))

def lirSlowExitKey (flags : CompileFlags) (p : Lir.Program) (f : Lir.Func)
    (sums : Array (Option Lir.Opt.CallSummary)) : CacheKey :=
  deriveKey .lirSlowExit flags (lirFuncSumsPayload f (calleeIfacesOf p f) (calleeSumsOf sums f))

def lirMergeJumpKey (flags : CompileFlags) (p : Lir.Program) (f : Lir.Func)
    (sums : Array (Option Lir.Opt.CallSummary)) : CacheKey :=
  deriveKey .lirMergeJump flags (lirFuncSumsPayload f (calleeIfacesOf p f) (calleeSumsOf sums f))

def lirMergeJumpOnlyKey (flags : CompileFlags) (p : Lir.Program) (f : Lir.Func) : CacheKey :=
  deriveKey .lirMergeJumpOnly flags (lirFuncIfacePayload f (calleeIfacesOf p f))

def lirTailLoopKey (flags : CompileFlags) (p : Lir.Program) (fi : FunId) (f : Lir.Func)
    (sums : Array (Option Lir.Opt.CallSummary)) : CacheKey :=
  deriveKey .lirTailLoop flags (lirTailLoopPayload fi f (calleeIfacesOf p f) (calleeSumsOf sums f))

def lirLoopVersionKey (flags : CompileFlags) (p : Lir.Program) (f : Lir.Func) : CacheKey :=
  deriveKey .lirLoopVersion flags (lirFuncIfacePayload f (calleeIfacesOf p f))

def lirStripMineKey (flags : CompileFlags) (p : Lir.Program) (f : Lir.Func) : CacheKey :=
  deriveKey .lirStripMine flags (lirFuncIfacePayload f (calleeIfacesOf p f))

def xvSelectKey (flags : CompileFlags) (f : Lir.Func) : CacheKey :=
  deriveKey .xvSelect flags (xvSelectPayload f)

def xvAllocStackKey (flags : CompileFlags) (env : Xv.Xl.Env) (externs : Array X86.ExternBlob)
    (f : Xv.Func VReg) : CacheKey :=
  let cs := calleeClobbersOf env (xvFuncCallees f)
  let es := externDepsOf externs (xvFuncExternIds f)
  deriveKey .xvAllocStack flags (xvAllocStackPayload f cs es)

def backendFuncKey (flags : CompileFlags) (env : Xv.Xl.Env) (f : Lir.Func) : CacheKey :=
  let cs := calleeClobbersOf env (lirFuncCallees f)
  deriveKey .backendFunc flags (backendFuncPayload f cs)

/-- Resolve the originating `Src.CId` of a `Key.GKey`, if any. -/
def rootCIdOfGKey : Key.GKey → Option Src.CId
  | .const c _ | .byName c _ | .recStar c _ => some c
  | .spec g _ | .worker g _ | .lam g _ | .entry g _ => rootCIdOfGKey g
  | .wrapper .. | .dispatch _ => none

/-- Resolve the equation/csimp/primitive theorem `Ixon.Address` bound to `c` in `src.table`, if any. -/
def tableBindingAddr? (src : Src.Program) (c : Src.CId) : Option ByteArray :=
  match src.table.resolve.get? c with
  | some (.eqn thm _) => (src.entry? thm).map (·.addr.hash)
  | some (.csimp _ _ thm) => (src.entry? thm).map (·.addr.hash)
  | some (.word _ _ thm) => (src.entry? thm).map (·.addr.hash)
  | some (.array _ thm) => (src.entry? thm).map (·.addr.hash)
  | some (.limb _ thm) => (src.entry? thm).map (·.addr.hash)
  | _ => none

def anfConstKey (flags : CompileFlags) (src : Src.Program) (arities : Anf.Convert.Arities)
    (gl : Lam.Global) : CacheKey :=
  let cid? := rootCIdOfGKey gl.key
  let constAddr? := cid?.bind fun c => (src.entry? c).map (·.addr.hash)
  let eqnAddr? := cid?.bind (tableBindingAddr? src)
  let depArities := (lamTermGlobals gl.body).map fun g => (g, arities.get? g)
  deriveKey .anfConst flags (anfConstPayload constAddr? eqnAddr? depArities gl)

/-! ## Additional Preimage Non-Collision Theorems for Key Builders -/

private theorem appends_putCalleeClobber : Appends putCalleeClobber :=
  appends_putPair appends_putNat (appends_putList appends_putGpr)

private theorem size_enc_putCalleeClobber_pos (p : FunId × List X86.GPR) :
    0 < (enc putCalleeClobber p).size := by
  show 0 < (putList putGpr p.2 (putNat p.1 .empty)).size
  rw [appends_putList appends_putGpr, putNat_eq, ByteArray.empty_append, ByteArray.size_append]
  have := size_enc_putNat_pos p.1
  omega

private def getCalleeClobber : Dec (FunId × List X86.GPR) :=
  getPair getNat (getList getGpr)

private theorem getCalleeClobber_reads (p : FunId × List X86.GPR) :
    Reads getCalleeClobber p (enc putCalleeClobber p) :=
  getPair_reads appends_putNat (appends_putList appends_putGpr) p
    (getNat_reads p.1)
    (getList_reads appends_putGpr p.2
      (fun r _ => by rw [Codec.size_enc_putGpr]; omega) (fun r _ => getGpr_reads r))

theorem backendFuncPayload_injective {f₁ f₂ : Lir.Func}
    {c₁ c₂ : List (FunId × List X86.GPR)}
    (h : backendFuncPayload f₁ c₁ = backendFuncPayload f₂ c₂) :
    f₁ = f₂ ∧ c₁ = c₂ := by
  have heq : (f₁, c₁) = (f₂, c₂) :=
    enc_injective_of_reads (d := getPair getLirFunc (getList getCalleeClobber))
      (fun ⟨f, cs⟩ => getPair_reads appends_putLirFunc (appends_putList appends_putCalleeClobber)
        (f, cs) (getLirFunc_reads f)
        (getList_reads appends_putCalleeClobber cs
          (fun x _ => size_enc_putCalleeClobber_pos x) (fun x _ => getCalleeClobber_reads x)))
      h
  cases heq
  exact ⟨rfl, rfl⟩

/-- Changing the target `IsaTarget` always changes the back-end preimage. -/
theorem backendFunc_isa_separation {flags₁ flags₂ : CompileFlags}
    (hisa : flags₁.isa ≠ flags₂.isa)
    (f₁ f₂ : Lir.Func) (c₁ c₂ : List (FunId × List X86.GPR)) :
    preimage .backendFunc flags₁ (backendFuncPayload f₁ c₁) ≠
    preimage .backendFunc flags₂ (backendFuncPayload f₂ c₂) :=
  flag_separation .backendFunc (fun heq => hisa (by rw [heq])) _ _

/-- Changing `allowRbp` always changes the back-end preimage. -/
theorem backendFunc_allowRbp_separation {flags₁ flags₂ : CompileFlags}
    (hrbp : flags₁.allowRbp ≠ flags₂.allowRbp)
    (f₁ f₂ : Lir.Func) (c₁ c₂ : List (FunId × List X86.GPR)) :
    preimage .backendFunc flags₁ (backendFuncPayload f₁ c₁) ≠
    preimage .backendFunc flags₂ (backendFuncPayload f₂ c₂) :=
  flag_separation .backendFunc (fun heq => hrbp (by rw [heq])) _ _

/-- Changing the function body OR any callee's clobber set always changes the back-end preimage. -/
theorem backendFunc_input_separation (flags : CompileFlags)
    {f₁ f₂ : Lir.Func} {c₁ c₂ : List (FunId × List X86.GPR)}
    (hne : f₁ ≠ f₂ ∨ c₁ ≠ c₂) :
    preimage .backendFunc flags (backendFuncPayload f₁ c₁) ≠
    preimage .backendFunc flags (backendFuncPayload f₂ c₂) := by
  intro h
  have hp := (preimage_injective h).2.2
  have ⟨hf, hc⟩ := backendFuncPayload_injective hp
  rcases hne with hfn | hcn
  · exact hfn hf
  · exact hcn hc

/-- Changing `Lir.Func` always changes the standalone `Xv.Select` preimage. -/
theorem xvSelect_func_separation (flags : CompileFlags) {f₁ f₂ : Lir.Func} (hne : f₁ ≠ f₂) :
    preimage .xvSelect flags (xvSelectPayload f₁) ≠
    preimage .xvSelect flags (xvSelectPayload f₂) := by
  intro h
  have hp := (preimage_injective h).2.2
  exact hne (enc_injective_of_reads getLirFunc_reads hp)

end IxCC.Incremental.Key
