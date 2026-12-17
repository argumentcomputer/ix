# R6-gadgets: gadget/primitive substitutions, BigNat, ptr_eq, params entry and link gate of `ixvm-c`

Tree: `/home/sam/repos/ix.audit-694` @ `3772dda3b`. Static, read-only review: no builds and no runs. Round-2 deep dive following A6/A7/A1.

Summary. I found no Critical, High or Medium issue in my scope. Each of the 31 substitutions in the shipped build is covered by a kernel-checked contract. The contract runs in the soundness direction (Aiur evaluation ⇒ FIR evaluation). The executable checker `checkLinked` checks the substitution by structure, never by name, and the gadget body is additionally pinned through the package digest.
- Nat arithmetic over limbs and over the field is proved with exactly Lean's `Nat` semantics, and I found no Goldilocks wraparound.
- `ptr_eq` is used only in the reflexive-equality fast path, and only in the sound direction.
- All private input enters as the existentially quantified `VerifyParams`.

The residuals sit at boundaries already flagged in round 1: the native-evaluation trust base and documentation. Below are three Info/Low items, the full inventory, and the evidence.

## Findings

### R6-gadgets-1: Only the FIR side of the 31 bindings is re-checked by the kernel; the Aiur-side gadget checks and every pin/package check rest on native evaluation alone
- Severity: Info (refines A6-ixccaiur-3; partly DOC-MISMATCH against the TCB table). Confidence: confirmed.
- Locations:
  - `/home/sam/repos/ix.audit-694/Scripts/CheckIxvmFir.sh:2-6,76-84`
  - `/home/sam/repos/ix.audit-694/Scripts/CheckIxvmFir.lean:156-185`
  - `/home/sam/repos/ix.audit-694/Scripts/CheckIxvmFir.lean.in` (all of it)
  - `/home/sam/repos/ix.audit-694/IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd/ShippedLinkGate.lean:139-243`
  - `/home/sam/repos/ix.audit-694/docs/security.md:140-148` (TCB table)
- What holds:
  - `ShippedLinkGateSound.shipped_link_gate_single_run` derives the headline from `ShippedLinkGate.ok … = true`.
  - The CI program evaluates `ok` natively: it compiles `CheckIxvmFir.lean` with `lean -c` and `leanc -O1`.
  - It then emits `def f<id> := <reprStr body>` for each bound FunId and kernel-checks `example : f<id> = <template> := by rfl` (plus one `decide` for the ScalarGuard of FunId 770).
- What the kernel re-check covers: only the FIR bodies of the 31 bound functions and their helpers.
- What it does not cover; for each of these the only evidence is the natively compiled verdict:
  - The Aiur wrapper bodies (`ScalarEncoder.checkFn` in `IntCheck.checkCall`, `BitVecCheck`, `ByteCheck`, `HashCallerCheck`).
  - The `KernelPrim::*`, `Bytes`, `Codec` and BLAKE3 library-world checks inside `hStrict` (`checkKernelPrimWorld`, `checkBytesPrimWorld`, `checkCodecPrimWorld`, `checkBlake3World`).
  - `StreamHashWords.check`, `CodecCheck.checkAll`, `ScalarGuard.checkProgram` on the full FIR program, `checkRunSub[Stream]`, and all of `hStrict`.
  - The package byte equality and the key/pin digest checks.
  - The equations `hFront`, `hLink`, `hb`, `hex` and `hk`, which the run "exhibits".
- A further caveat: the `rfl` check is on the `reprStr` re-parse of the body, not on the in-memory value. It is a defence-in-depth cross-check, not a replacement for the native verdict.
- Hypotheses of the headline established only by native execution:
  - `hOk`, and with it `hStrict`, `hLinked`, `hsys`, `hdec`, `hkey`, `hbase`, `hplain`, `hfixed`, `hroot`, `hpin`, `hT`, `hCount`, `hExpand`, `hPtrSlope`, `hPtrSlack`, `hRom`, `hbl`, `hqn`, `hqpow`.
  - `hFront`, `hLink`, `hb`, `hex`, `hk`.
  - `hBind` and the `Facts` of `hRunTrans` (native `VerifyIxvmTranslateClosure.sh`).
  - `hFuel` and `hFold` follow by `decide`/`rfl` from the definition of `ShippedLinkGate.link`.
- The TCB table names "Lean 4 kernel & runtime". It does not say that the compiled-IxVM theorem's hypotheses are discharged by natively compiled Lean gate programs (the Lean compiler, `leanc`, the C toolchain), nor that the `ixvm-c` VK pin is trusted because those gates passed in CI.
- Scenario: a miscompilation of any of the functions above, in the Lean→C pipeline or in a `@[csimp]`/`@[implemented_by]` in the gate's closure, makes the gate print `ok = true` for a link where the Boolean is actually false. The theorem would then be applied to the pinned key without a valid hypothesis.
- Refutation attempts:
  - The gate is wired: `ci.yml:2025`, with `set -euo pipefail` and `main` returning 1 if any check fails.
  - It has negative controls (`CheckIxvmFir.lean:95-102`).
  - There is no `IO`-dependent check in `ok`. `resolveCertifiedGroupsIO` only picks `groups`, which the theorem quantifies over.
- Fix direction:
  - Add "native-compiled CI gate programs (Lean compiler + C toolchain) discharging the `ixvm-c` theorem hypotheses" as a TCB row.
  - Optionally extend the `.lean.in` kernel re-check to the Aiur wrapper and library-world bodies, which are small fixed `Expr` terms.

### R6-gadgets-2: Inventory language is inconsistent: "23 audited certified bindings" in the gate's docstrings and error text vs 32 kinds / 31 pinned; the "Rust/AIR chip" story in the docs does not describe these substitutions
- Severity: Low (DOC-MISMATCH; extends A7-1 with the exact inventory). Confidence: confirmed.
- Locations:
  - `/home/sam/repos/ix.audit-694/IxCCAiur/IxCCAiur/CertifiedBuild.lean:2539-2544,2768,2777,2886,3152,4426,5208` ("23")
  - `/home/sam/repos/ix.audit-694/IxCCAiur/IxCCAiur/CertifiedBindings23.lean:96-138` (32 kinds; the docstring says "32 certified bindings")
  - `/home/sam/repos/ix.audit-694/tools/ixvm-c.certified-bindings.json` (31 entries; `blake3.hash` is unpinned)
  - `/home/sam/repos/ix.audit-694/docs/claims.md:321` and `/home/sam/repos/ix.audit-694/docs/security.md:131` ("31 hand-bound Rust/AIR chip specifications … covered by CI differential and mirror-parity tests")
  - `/home/sam/repos/ix.audit-694/README.md:27` ("the proof connecting every hand-bound operation to IxCK remains open")
- What is wrong:
  - The 31 substitutions are not Rust/AIR chips. Each one replaces a FIR function (the IxCC compilation of a Lean function in the closure) by a Lean-defined Aiur wrapper that calls Lean-defined Aiur library functions.
  - Each is covered by a kernel-checked backward contract (see the inventory below), discharged from `checkLinked` (`StreamLinkedSound.guardedLinked_of_check`).
  - So the docs understate the coverage in one place (README:27) and attribute it to the wrong mechanism in another (claims/security).
  - The "23" strings in the gate are stale. The check itself (`CertifiedBindingKind.ofSymbol?` plus canonical address pins) admits the 31 kinds.
- Soundness impact: none. This is documentation and diagnostic text only.
- Fix direction: replace the sentence with: "31 FIR-level substitutions, each structurally checked by `StreamBindings.checkLinked` and proved by `KernelPrimSpec`/`BytesPrimSpec`/`CodecPrimSpec`/`Blake3Spec` contracts". Fix the "23" strings and README:27.

### R6-gadgets-3: Stale scope note in `BigNatProof.lean` says the non-empty BigNat plan has no whole-program backward theorem
- Severity: Info (DOC-MISMATCH, conservative direction). Confidence: confirmed.
- Location: `/home/sam/repos/ix.audit-694/IxCCAiur/IxCCAiur/BigNatProof.lean:754-756`
- What is wrong:
  - The note says: "The slow path (a non-empty plan …) has no whole-program backward theorem yet".
  - The shipped link has a non-empty plan: `StreamBindings.Linked` and `GuardedLinked.sound` take `l.bigNatPlan.isEmpty = false`.
  - The theorem the note says is missing exists: `BigNatWholeProof` (`typed_backward_sound_big_nonempty`, `typed_entry_backward_sound_big`, header at `BigNatWholeProof.lean:8-50`).
- A reader auditing from this file would wrongly conclude that the shipped path is unproved.
- Fix direction: update the note to point at `BigNatWholeProof`.

## Inventory: every substitution in the shipped `ixvm-c` link (task 1)

Mechanism, common to all rows:
- The shipped link binds exactly `StreamBindings.pinnedIds` (31 FIR FunIds; `StreamLinkedCheck.lean:19-21`). `checkLinked` starts with `l.boundFunIds == pinnedIds`.
- No other substitution exists:
  - `LinkPasses.checkRunSub` / `checkRunSubStream` (`LinkPasses.lean:691,714`; inside `hStrict`) require every unbound function of the raw lowering to appear unchanged, or with only the proved byte-list rewrite, in the run program.
  - `checkTypedLinkedBindingsAllowlist` (`CertifiedBuild.lean:2549`) rejects any scheduled or linked intrinsic outside the canonical content-address pins.
  - `GoldilocksLimbMul`, `FieldLower` and `PartialEval` run only with `fieldLower`/`partialEval` = true (`Driver.lean:4748-4765`). `ShippedLinkGate.link` sets both to false.
  - Guesses: `guessesCompleteOk`, plus the CLI refusal reported by A6.
  - `ContainerPrimLink` binds nothing outside `boundFunIds`.
- Is the gadget body pinned? Yes, two ways:
  - (a) Structurally. Each FIR body is compared to a fixed template (`Driver.firCodeEq`). Each Aiur wrapper is compared to a fixed `Expr` (`ScalarEncoder.checkFn`). Each library function body is compared to the expected body list (`KernelPrimSpec.expectedKernelPrimFns`, and similarly for Bytes/Codec/BLAKE3) by `checkKernelPrimWorld` etc. in `hStrict`.
  - (b) By digest. The gate requires the package bytes to equal the encoding of this link's certificate, and their BLAKE3 to equal both `tools/ixvm-c.pin.json` and the `ixvm-c` line of `tools/formal-aiur.keys` (`ShippedLinkGate.lean:203-205,228-232`).
  - Changing a gadget body therefore changes the package digest, and it fails `checkLinked` unless the new body is the checked one.
- Contract direction (what the substitution needs): `StreamGuarded.ScalarHook` (`StreamGuarded.lean:102-109`) says that if the linked Aiur function evaluates on represented arguments to `r`, then the FIR function evaluates (within the relative clock bound) to a `v` represented by `r`. That is the soundness direction.
- Side conditions of every row and where they are discharged:

| Side condition | Discharged by |
|---|---|
| (i) Arguments are representations (`BTVRs`: `RepLimbs`, i.e. limbs of range-checked bytes; canonical `RepInt`; `ByteStreamRel`) and shape-valid (`ValsOk`) | Inductively, by the whole-program backward theorem (`BigNatWholeProof`) from the callers. At the root, by the params readers (`ParamsEntrySound`) |
| (ii) `FieldCompatible64 Goldilocks` | Theorem `fieldCompatible64_goldilocks` |
| (iii) `63 ≤ bindSlope`, `139 ≤ bindSlack`, `cap ≤ natLimit = 2^56` | Headline `hClock`; pin `bind_slope` 63, `bind_slack` 256 |
| (iv) World contracts `KernelPrimWorld`, `BytesPrimContracts`, `Blake3LibraryWorld`, codec world facts | `cut.*`, i.e. `hStrict` (`checkKernelPrimWorld`, `checkBytesPrimWorld`, `checkBlake3World`, `checkCodecPrimWorld`) |
| (v) FunId 911 only: the Unicode-scalar precondition `ScalarGuard.Allowed` | Per call site by `ScalarGuard.checkProgram` over every FIR function (`ScalarGuard.lean:70-71`; proof `StreamScalarGuard.guard`, `StreamScalarGuard.lean:154`). Also in `checkLinked` |

The table (side conditions (i)–(iv) apply to every row; all rows are covered by `checkLinked`):

| FunId | Lean function replaced | Aiur implementation | `checkLinked` part → soundness lemma | Library contract (statement) |
|---|---|---|---|---|
| 12 | `IxCCAiur.IxVM.Wire.digestWordsEq` | `Prog::f12` wrapper → Bytes lib | `ByteCheck.check 12` → `ByteCheck.of_check` (`StreamByteSound.lean`) | BytesPrimSpec |
| 13 | `IxCCAiur.IxVM.blake3PureWords` | stream BLAKE3 wrapper → `Blake3` lib | `StreamHashWords.check … 13 pinned` (FIR layout of FunIds 13/76/220/221/398/399/607 pinned) → `StreamHashWords.Binding.sound` via `guardedImplementations_of_checkedHash` | Blake3Spec (`checkBlake3World`) |
| 131, 132 | `hashLeaf33Pure`, `hashNode65Pure` | caller wrappers → 13 | `HashCallerCheck.check 131/132` → `HashCallerCheck.of_check` | via 13 and the codecs |
| 217 | `Ix.Kernel.byteCrumbs4` | Bytes lib | `ByteCheck.check 217` → `ByteCheck.of_check` | BytesPrimSpec |
| 17, 50, 115, 128, 280, 283, 284, 485, 486 | `parseAddrWords`, `parseTagN4`, `parseTagN0`, `parseBytesN`, `skipBytesN`, `digestWordsToByteList`, `prependDigestWords`, `parseTagN2`, `prependWordLE` | Codec / Bytes stream libs | `CodecCheck.checkAll` with `specs = CodecCheck.specs P` (fixed specs, not self-witnessed: `StreamLinkedSound.lean:39`) → `Codec.sound` | CodecPrimSpec / BytesPrimSpec |
| 775 | `Ix.Kernel.primBitVecToNat` | `KernelPrim::bitvec_to_nat` | `BitVecCheck.check774` → `core774` | `eval_bitvec_to_nat`: `RepLimbsC (n % 2^w)` (`KernelPrimSpec.lean:6181`) |
| 776 | `primBitVecUlt` | `KernelPrim::bitvec_ult` | `check775` → `core775` | `eval_bitvec_ult` |
| 850, 851, 854–861 | `primIntNeg`, `NatAbs`, `Add`, `Sub`, `Mul`, `Ediv`, `Emod`, `Pow`, `Bmod`, `Bdiv` | `KernelPrim::int_*` | `IntCheck.check` (FIR template + wrapper + `RepInt` layout) → `IntCheck.of_check` | `eval_int_*`: `RepInt h' (za op zb)` with Lean `Int.ediv`/`emod`/`bdiv`/`bmod`/`^` |
| 852, 853, 862, 913 | `primBytesLen`, `primUtf8LastChar`, `primBytesEq`, `primBytesAppend` | `KernelPrim::bytestream_*`, `utf8_last_*` | `StringCheck.checkSource` → `size`/`last`/`eq`/`append` (`StreamStringSound.lean`) | `eval_bytestream_eq`, `eval_utf8_last_codepoint`, … |
| 911 | `primUtf8EncodePrepend` | `KernelPrim::utf8_encode_prepend` (takes a plain field) | `ScalarGuard.checkProgram P 911` + `StringCheck` → `ScalarEncoder.sound` (`StreamGuarded.lean:59`) | `eval_utf8_encode_prepend` needs the argument to be `.field ch.toNat` for a `Char` (`KernelPrimSpec.lean:6702`); see side condition (v) |

Flags requested by the task:
- No binding lacks a theorem.
- No side condition is assumed.
- No binding in the JSON goes unchecked by the gate.
- No binding is checked by name only. The JSON's `address` is only a schedule-authentication pin; soundness comes from the body checks.

## BigNat (task 2)

Two representations, both with exact Lean `Nat` semantics in the backward contracts.

1. Field-`Nat`: values below `natLimit = 2^56` (`Lower.lean:45`), in `TypedLower.tPrimE` (`TypedLower.lean:1090-1230`).
   - `add` uses interval tracking. If the bounds cannot be shown to stay below 2^56, it emits a `check_u56` (or the inverse check `1/(x+1-2^56)` for `+1`). Overflow fails closed.
   - `sub` uses `sub_borrow_56`: `z = x - y + 2^56`, 7 range-checked bytes plus a boolean borrow, result `b7·lo`. That gives truncation to 0.
   - `mul` uses `mul_56`: both operands are split 32/24 with byte checks; `xhi·yhi = 0`; `mid < 2^24`; `lo = xlo·ylo ≤ (2^32−1)^2 < p`; `check_u56(lo)` and `check_u56(prod)`. I re-derived that no step can wrap mod p (Goldilocks).
   - `div`/`mod` use `divmod_56`: hinted `(q, r)`; `q < 2^56` and `q·y < 2^56` via `mul_56`; `r < 2^56`; `q·y + r = x` (the integer sum is below 2^57 < p, so field equality implies integer equality); `r < y` via the borrow. Division by zero is handled by an explicit `match y = 0` giving `x/0 = 0` and `x%0 = x` (`TypedLower.lean:1045-1048`).
   - `pow`, `gcd`, `shl` and `shr` call checked helpers whose results are `check_u56`-ed. Results ≥ 2^56 fail closed, i.e. they reject rather than truncate.
   - `beq` is `x − y` matched against 0. This is sound because both operands are below 2^56 < p.
   - Literals ≥ 2^56 cannot enter the field path at all: `tArgRaw` throws at `TypedLower.lean:901-903`.
   - The `foldOversizedNatCmp` constant fold (x < 2^56 compared with M ≥ 2^56) gives `blt`/`ble` → true and `beq` → false, and reversed `blt`/`ble` → false. I checked each case. It is proved in `ConstFoldOversizedProof`.
2. Limbs (`KernelPrim::klimbs_*`): little-endian lists of `UInt64` limbs, each limb an 8-byte U64 with byte range checks (`LRep`/`RepLimbs`, `KernelPrimSpec.lean:~250`).
   - The contracts take possibly non-canonical inputs (`RepLimbs`) and state the exact Nat result: `eval_klimbs_add/sub/mul/div_mod/div/mod/gcd/pow/land/lor/xor/shl/shr/le/lt/beq` (`KernelPrimSpec.lean:4183` `sub` = `na - nb`; `4722` `div_mod` = `(na / nb, na % nb)` canonical, so `/0 = 0`; `4913` `pow`; `5038` `shl`; `4357` `beq` on non-canonical inputs).
   - `eq_canon` requires `RepLimbsC` on both sides. That is a type-level side condition, so a caller passing non-canonical limbs would not typecheck in the whole-program proof.
   - `klimbs_to_field` asserts `n < natLimit` (`5146`). `klimbs_of_field` yields `n < natLimit`.
   - Canonical uniqueness: `canonLimbs_inj`.
   - Every contract is proved for any field with `p ≥ 2^57` (`FieldCompatible`). It therefore cannot rely on Goldilocks-specific wraparound.
   - Exponents and shift amounts are unbounded BigNats. Huge values cost execution rows, which is a completeness issue only; the contract states `na ^ nb` and `na <<< nb` exactly.
3. The `BigNatGlMulProof`, `BigNatGlAddProof`, `GoldilocksLimbMul*` and `GlMulChainAdapter` machinery is not on the shipped link (`fieldLower := false`). I did not audit those statements further.
   - `GoldilocksLimbMul.lowerProgram` itself looks right: it uses the native Goldilocks product only when both operands are single canonical limbs below p, and falls back otherwise (`GoldilocksLimbMul.lean:60-110`).

## PtrEqReflect and the memory model (task 3)

- In-circuit semantics:
  - `ptr_eq` lowers to `equalIndicator(a₁ − a₂)` (`Aiur/Aiur/Circuit/Compile.lean:76-82,269-273`): boolean `e`, `d·e = 0`, `d·inv = 1 − e`. So the result is exact address equality, with typed pointers (`t₁ ≠ t₂` is rejected).
  - The ROM is functional (A7). Equal addresses therefore hold equal contents.
  - Stores are not hash-consed in the circuit. The prover may place equal values at different addresses.
- Source semantics (`Aiur/Aiur/Semantics.lean:111-117`): `store` always allocates fresh. `ptrEq` may return `equal = false` arbitrarily, and `equal = true` requires `HeapValueEq`. This is the one-way semantics disclosed at `docs/claims.md:174-177`.
- Uses in `ixvm-c`:
  - The only emitter is `TypedLower.ptrEqWrapperBody` (`TypedLower.lean:2370`): `match ptrEq(p0,p1) {1 => trueCtor, _ => slow(args)}`.
  - Soundness: `BigNatProof.eval_bigPtrEq_wrapper_sound` (`BigNatProof.lean:660`).
    - The `1` branch uses `equal = true → HeapValueEq` and the injectivity of the representation up to `HeapValueEq` (`RepLimbs_heapValueEq_inj` etc.) to get `FirValKeyEq`.
    - It then applies `PtrEqReflect.evalCall_refl_of_checkReflEq` (`PtrEqReflect.lean:5033`): the certified function returns true on key-equal arguments.
    - Every other result takes the slow path.
  - So the wrapper uses only the sound direction (equal pointers ⇒ equal values ⇒ the equality function returns true). It never relies on unequal pointers ⇒ unequal values.
  - `ContainerPrimLink` and `StreamElim` reject `.ptrEq` in their fragments (`ContainerPrimLink.lean:1519`, `StreamElimStageB.lean:654,1105`).
  - IxCK's `withPtrEq`/`withPtrEqDecEq` are compiled from their logical body `k ()` (`IxCK/Kernel/Name.lean:59`, `Key.lean:992`). They are runtime-audited as primitives (`IxCCAiur/IxVM/RuntimeAudit.lean:86`) and contain no pointer decision in FIR.
  - `withExclusive` is the one `implemented_by` admitted. It carries the obligation `k true = k false`.
- Conclusion: A6's open boundary is closed. `ptr_eq = 1` implies equal addresses, and the functional ROM plus the `HeapValueEq` abstraction then imply equal values. The converse is never used.

## Memoisation and caches (task 4)

- Kernel-level caches (IxCK memo tables, the `CState` maps, the walk memo) are pure Lean data structures. They are compiled with the rest of the closure under the IxCC proofs. None is filled from advice.
- The only prover-supplied inputs are the `VerifyParams` fields:
  - `consts`, `blobs` and `roles` are read through `readAuth`, i.e. the BLAKE3 of the bytes must equal the key.
  - The claim is read through `readClaim`.
  - `trees` is raw, but the caller recomputes the Merkle root.
  - `advice` (model payloads) is raw and is checked by `verifyModelWitnessesStore` and the collector.
  - `hints` (reducibility-height tags) are raw and clamped below 2^56 (`PureVerify.lean:112-153`).
  - All of these are universally quantified in the verify semantics; whether that semantics covers adversarial advice and hints is A2/A6's question.
- Aiur-level memoisation (lookup-based) is A7's.
- Circuit hints (`bytes_le`, `ixcc.divmod`, `ixcc.divmod64`, u32 helpers) are re-checked by constraints. In the source semantics a hint is any well-typed constant (`Hints.lean:14-21`).

## Params entry, WitnessIO, public vs private (task 5)

| Input | Visibility | Binding |
|---|---|---|
| `d0..d7` | Public (claim words, via `RootFacts`; A6) | `paramsEntryBody` checks each word < 2^32 (`ParamsEntrySound.lean:31-34`). `verify` requires `blake3PureWords p.claim = d` |
| `VerifyParams` (claim, consts, blobs, roles, trees, hints, advice) | Private, read from the witness stream by generated readers | Byte values range-checked < 256, digests < 2^32, hints < 2^56 (`read_params_sound`, `paramsEntry_backward`). Conclusion `∃ p, verify p … = 1` |
| Fuel, depth bounds, check mode | Neither public nor private | Literals in the Lean source of `verify` (fuel `2^62−1` after FuelErase, A6). `VerifyParams` has no fuel, limit or mode field (`PureVerify.lean:71-79`). `CheckMode`/`.trusted` does not occur anywhere under `IxCCAiur/IxCCAiur/IxVM/` |

- `.trusted` is therefore unreachable through the params entry.
- The prover does choose `preAnnotated` for `runCertifiedKernelTrie` (`ClaimVerify.lean:10910`). The `VerifySemantics`/`EvalSound` lemmas are stated for any `pre` (`VerifySemantics.lean:3484`), and `IxCK/Kernel/Audit/SilentAudit.lean:33-62` covers `preAnnotated = true` at `.verified`. This is listed under Boundary assumptions for A2.

## `checkLinked`, the gate and `CompiledPackageChecks` (task 6)

- `ok = true` implies, via `hyps_of_ok` (`ShippedLinkGateSound.lean:158`), every Boolean hypothesis of the pinned headlines, plus `pinned_package_and_key_of_ok`:
  - The package bytes are exactly `encodeCompiledIxVMPackagePerChip pc ex`.
  - Their pure-Lean BLAKE3 equals both pin `package_blake3` and keys `ixvm-c` field 1.
  - The keys `ixvm-c` field 2 equals BLAKE3 of `encodeKey key`, where `key = formalKeyOfCertPerChip pc ex 0` is recomputed by Lean.
  - `checkCompiledIxVMKeyPinPerChip` (`CompiledPackageChecks.lean:65-75`) plus `checkCompiledIxVMKeyPinPerChip_spec` (`CompiledPackage.lean:279`) add the fixed-source decoding and `consumerKeyCheck` at claim length 10.
- Equality with the pinned bytes is established inside the gate, by digest comparison against the committed `tools/formal-aiur.keys` and `tools/ixvm-c.pin.json`, together with a byte-for-byte re-encoding.
  - It does not depend on CI construction. A malformed keys field becomes an empty digest and fails.
- CI runs the gate on the CI-built package, then runs `VerifyIxvmTranslateClosure.sh`, then `cmp`s the closure and equations between the two (`ci.yml:2025-2031`).
- `guardedLinked_of_check` (`StreamLinkedSound.lean:19-75`) is a complete case split over the 31 pinned ids. Each case is backed by a sound sub-check. The 9 codec ids are covered by the fixed `CodecCheck.specs`.
- Native-only hypotheses: see R6-gadgets-1.

## Optimisation passes (task 7)

How each pass on the shipped link is justified. "Re-run and compared" means the gate recomputes the pass output and checks equality, inside `hStrict` / `CertifiedChecksReport` (`CertifiedBuild.lean:1594-1640`).

| Pass | Justification |
|---|---|
| FuelErase | Re-run and compared (`eraseProgram?`), floor ≥ 2^55, no ext-rejects; static `hfuel` at 2^62−1; FirChain proofs |
| DeadFieldErase | Re-run and compared |
| PolyFunSpecialize | `checkCloneProgram` |
| SplitFastpath | `checkSplitProgram`, with `evalCall_splitFastpath` exact equivalence |
| DeadJpErase | Re-run and compared (`deadJpEraseEnabled = true`); `DeadJpEraseProof` |
| ConstFold | `constFold = true`: `constFoldProg` is re-run and compared, plus `checkConstFold`; `ConstFoldStep.run_backward` with +1024 fuel slack (`ConstFoldProof.lean:1588-1607`) |
| InlineFuse | `inlineFuseSideCondOk`, `helpersSelfContainedOk`; `InlineFuseProof` |
| StreamElim (byte-list) | `checkRunSubStream` + `checkStreamElimStageAGate`; StreamElim bridges |
| Peephole | Stripped by the proved `evalFnN_rewritten_clean_inv` |
| BigNatLower / TypedLower | Whole-program backward theorems |
| GuessLower | Guesses are not lowered on the certified path. `foldOversizedNatCmp` is proved |
| PartialEval, FieldLower | Off (`ShippedLinkGate.link`) |

- The gate evaluates exactly these settings: `inlineFuse` true, `constFold` true, `deadJpErase` true, `streamElim` true, `fuelEraseMin` 2^62−1. They are the shipped `--preset ixvm --certified-build --stream-elim` settings.
- The docs' "2^61 / unfused / constFold = false" is stale (A6-ixccaiur-2).

## Boundary assumptions
- Kernel-checked Lean proofs plus axiom fences (A1). I did not re-read the proof bodies of the KernelPrim, BigNatWhole, codec or BLAKE3 contracts; I relied on their statements.
- Faithful native compilation of the gate programs (R6-gadgets-1, A6-3).
- The Aiur source semantics and the circuit (A7): `HeapValueEq` abstraction of a functional ROM, hints as arbitrary well-typed constants, address range below p.
- IxCK/verify semantics for adversarial `VerifyParams` (hints, advice, `preAnnotated`, absent assumed constants via `Store.absent`) (A2/A6).
- `hRunTrans` via the translator closure (A6).
- The CLI uses the key whose digest is the keys-file `ixvm-c` VK digest (A6/A13).

## Verified sound
- All 31 bindings: structural checks on the FIR template, the wrapper and the library body; backward contracts with Lean-exact statements; no name-only checks; package digest pinning.
- The ScalarGuard dataflow, the Unicode ranges (0xD800, 0xE000, 0x110000), and its proof wiring (`guard` handles call, tail call, join and branch).
- Field-Nat helpers `mul_56`, `divmod_56`, `sub_borrow_56`, `check_u56` and the `+1` check: no wrap, correct /0 handling, fail-closed overflow.
- Limb contract statements for all Nat and Int primitives.
- `ptr_eq` use (sound direction only) and the in-circuit `equalIndicator`.
- Every substitution is confined to `boundFunIds` (`checkRunSub`).
- The gate's digest binding to the committed keys and pin, and its CI wiring.
- The pass settings match the gate.
- The const-fold oversized case table.
- `VerifyParams` has no mode or fuel fields.

## Coverage
- Read in depth:
  - `StreamBindings`, `StreamLinkedCheck`, `StreamLinkedSound`, `StreamGuarded`, `StreamIntCheck`, `StreamBitVecCheck`, `ScalarGuard`, `StreamScalarGuard` (guard part)
  - `ShippedLinkGate`, `ShippedLinkGateSound`, `CheckIxvmFir.{sh,lean,lean.in}`, `CompiledPackageChecks`, the `IxVMKeyPinFactsPerChip` spec
  - The `CertifiedBuild` report/strict/mandatory parts, `LinkPasses.checkRunSub*`
  - KernelPrimSpec definitions and contract statements
  - TypedLower Nat lowering and the 56-bit helpers
  - `GoldilocksLimbMul`
  - `PtrEqReflect` (header and theorem), `eval_bigPtrEq_wrapper_sound`, Aiur `Semantics` (`ptrEq`/`store`), the `Compile` `equalIndicator`
  - The `PureVerify` `VerifyParams`/`Store` readers, the `ParamsEntrySound` header, `Hints.lean`, the ConstFold oversized fold
- Skimmed: `WitnessIO` header, `BigNatWholeProof` header, `RuntimeAudit`, the `ConstFoldStep` statement, `SplitFastpath` header, the ci.yml gate step.
- Not reviewed:
  - Proof bodies of the contracts.
  - Codec spec statements (`StreamCodec*`, `CodecPrimSpec`) beyond the wiring.
  - `StreamHashWords`/`Blake3Spec` internals.
  - `BytesPrimSpec` statements.
  - `FuelErase`, `InlineFuse` and `StreamElim` proof statements.
  - `RecursiveEntry*`, `EvalAbi`, `StructuredEntry*` (aggregation path, not `ixvm-c` direct).
  - The `BigNatGl*` and `BigNatWord32Shift` statements (not on the shipped link).
  - `PolyContainer`/`PolySpec`, `CompressionIntrinsics*`, `Gadgets`/`TypedGadgets` statements.
