# Host artifact admission statements

`ixck check complete.ixe` (the standalone certified kernel checker; `ix check-lean`
is a one-release deprecated alias) derives an `Ix.HostAdmission.Statement` for each
successful bound whole-artifact admission and reports its content address.
The statement commits to the actual admitted binding, current host
specification, complete record set, optional main, and admission kind.
Selected, capped, `--allow-declined` and legacy unbound checks issue no host statement.
The host reads the artifact prelude and checks it against the committed
addresses and records (`Ix.RoleBinding.Artifact.checkPreludePinned`).
This check remains in force with `--allow-custom-literal-support`.

Both `ixck check` and `ixck verify-host` (deprecated alias `ix verify-host`) print
the binding's address and compare each bound role with the default role table. A
literal means its unfolding through the bound literal-support constants (a string
literal through the bound `String.ofList`, which the kernel checks by type only),
so a binding that puts a literal-support role elsewhere than the default table's
record is refused unless `--allow-custom-literal-support` is given, which prints
a warning. A binding that moves `True` or `True.intro` — whose bound records give
the tolerated `Lean.trustCompiler`'s statement — is always refused (exit 3),
even with `--allow-custom-literal-support`. The flag runs the kernel's strict
admission with `RolePins.trustAnchors`, which releases only the string-literal
support (`Role.literalSupportPinned`) while keeping `True` and `True.intro`
(`Role.trustAnchorsPinned`) pinned to the default role table; the warning names
the unpinned roles. A relying party that accepts custom literal support must pin
the binding.

To persist and replay a statement:

```sh
ixck check complete.ixe --host-out result.ixhc
ixck verify-host <reported-address> complete.ixe --statement-file result.ixhc
```

`--host-store` instead writes the checked statement to the ordinary content
store. Without `--statement-file`, `verify-host` reads that store. Both read
paths rehash the bytes at the requested address. Successful replay requires
exactly one canonical statement, fresh admission of the complete supplied
artifact and exact statement equality. Persisted bytes contain no trusted success marker.

Version 1 omits the checker build, limits and pin settings. A verifier must
replay with its own trusted build and policy. In particular, the binding
digest commits to the table but does not say whether the issuer allowed
custom literal support. Names-kept `ixck check` compares published role names
against the binding. Replay checks anonymous records and skips that comparison.

To bind the checker executable and local admission policy, opt in on both commands.

```sh
ixck check complete.ixe --workers 2 --host-v2 --host-out result-v2.ixhc
ixck verify-host <reported-address> complete.ixe --workers 2 --v2 --statement-file result-v2.ixhc
```

Use the same executable bytes and resolved limits, including the worker limit.
For example, a v2 receipt issued by `ix` ordinarily cannot be replayed by the
separately linked `ixck`. Replay compares the checker digest with the local
executable and the policy with local settings before repeating admission.
It never adopts limits or custom literal support from the receipt. A mismatched
policy, build or version fails with exit 3. Resource exhaustion while loading
can still give exit 6. Neither version attests who ran the checker or authenticates
dynamic libraries. The verifier must choose a trusted installation.

The logical kind supplies the existing standard-three logical model. The
tiered kind additionally supplies typing over the opaque tier scope; permitted
unsafe tier axioms have no logical model. Both commands print the addresses
of tier axioms and of a main in the tier. Either condition gives exit 9 on
successful admission. The receipt can still be written and replayed.
`Checked.tierTyped_readTier` ties the typing judgment to the declarations
read from the tier partition. External artifact assumptions are
unsupported in both kinds. An unresolved thin bundle is refused rather than
completed from a store or assigned a closed statement.

The content root covers every actual prepared record address. The tiered
roots cover the two partitions of that same input, including projections.
Roots use the existing canonical Merkle grammar: byte-lexical sort and dedup,
BLAKE3 leaf domain `00`, node domain `01`, and 32 zero bytes for odd padding.
The host implementation is total, with a proved decreasing level reducer.
An empty partition is `none`; a zero-valued root remains a present address.
The complete bound input must have a content root.

The statement commits to `artifact.main` exactly. A present main must be an
actual input record. Version 1 claims whole-artifact admission, not that main
has a specified value or theorem type. Names and display metadata are outside
this identity. Referenced blob identities are committed by their record
bytes, and admission authenticates all provided blobs.

Both versions bind the kernel reading of the exact records. V1 does not
check binder completeness. V2 also requires complete, locally canonical
binder data and canonical mode bytes. These checks concern data layout.
They do not establish the truth of an annotation.

V2 recomputes sharing from the decoded expression roots with the compiler's
frozen K16 rule. It compares the whole record, including slot order and each
inline or referenced occurrence. This permits unused slots only where the
compiler produces them. It refuses an altered layout on issuance and replay
(exit 3).

The closed-proof writer uses its own layout for role evidence. When the
authenticated role table designates a record as evidence, V2 looks up its
normalized body in the local committed evidence set. A match requires the
exact committed bytes, including the binder section. Ordinary declarations
with the same roots still require K16. The remaining evidence records also
use K16. The check does not establish compiler provenance or a unique address
for every kernel reading. See [Ixon](Ixon.md).

The [runtime audit](../Ix/HostAdmission/Audit.lean) checks V1 separately.
For V2 it checks the K16 optimization theorems and the exact implementation
of the sharing cache's pointer hint. The hint selects a bucket. The cache
requires structural equality with the stored expression before using a hit.

The default host envelope is `IXHC` version 1. It does not change shared
Claim/Proof format 4, the `.ixe` envelope, or IxVM public inputs.

| Field | Encoding |
| --- | --- |
| Magic, version, checked object format | ASCII `IXHC`, byte `01`, byte `04` |
| Kind | `00` logical; `01` tiered |
| Policy | `00` no external artifact assumptions |
| Host specification, binding, content root | Three fixed 32-byte addresses |
| Main | `00` absent; `01` followed by a 32-byte address |
| Logical and tier roots | Tiered kind only; two options in the same encoding |

The optional v2 format adds the following fields in order. The checker
reconstructs all bytes on replay. There is no fallback between versions.

| Field | Encoding |
| --- | --- |
| Magic and version | ASCII `IXHC` and byte `02` |
| Pin mode | `00` committed pins or `01` trust anchors only (`--allow-custom-literal-support`) |
| Checker and pin reference | BLAKE3 of executable bytes, then the committed default role table address, each 32 bytes |
| Limits | Seven unsigned 64-bit little-endian integers in order of records, blobs, total bytes, record bytes, record universe nodes, depth and level budget |
| Worker limit | `00` unset or `01` followed by an unsigned 64-bit little-endian count |
| Main partition | `00` absent, `01` in the logical partition, `02` in the typing tier |
| Statement | Complete canonical v1 statement above, including its magic and version |

The main marker records membership only. A logical partition can contain
inert records that are never installed. The CLI obtains the executable
identity from `IO.appPath`. The pure `Ix.HostAdmission.V2.verifyAddressed`
entry requires an independently trusted checker digest and returns the same
`Checked` evidence as v1. Pin mode `asBound` and out-of-range integers are
unrepresentable and refused by the encoder.

Unknown tags, versions, object formats, truncations and trailing bytes refuse.
The statement address is BLAKE3 of all canonical envelope bytes. Verification
derives the current `Ix.SpecDigest.specDigest`; a stale proposed digest cannot
change the checker's specification. Its frozen value (18,338 bytes, digest
`7c894b82b6b983c8119be4fa70f256df2c76ca8bcbd00fd32756c524618ddea2`;
specification version 4, encoding version 4) is guarded in
`Ix.SpecDigest.Audit`, imported by both certificate and host audits. IxVM holds
the same digest beside its rendered role specifications
(`KernelRoleSpec.lean`), which `ix codegen` rebuilds from the digest's bytes
alone and `ix codegen --check` compares on every PR (`docs/kernel.md`).

The Rust module mirrors only the host codec and checks independent shared
vectors. Rust decoding alone provides no semantic admission. These target
receipts also provide no Source-value or `CompileCorrect` claim: that requires
the complete source/target relation and coherent Source value model for the
whole accounted-for closure. No such constructor is enabled by this envelope.
