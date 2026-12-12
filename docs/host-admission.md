# Host artifact admission statements

`ixck check complete.ixe` (the standalone certified kernel checker; `ix check-lean`
is a one-release deprecated alias) derives an `Ix.HostAdmission.Statement` for each
successful bound whole-artifact admission and reports its content address.
The statement commits to the actual admitted binding, current host
specification, complete record set, optional main, and admission kind.
Selected, capped and legacy unbound checks issue no host statement.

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
paths rehash the bytes at the requested address, decode exactly one canonical
statement, admit the complete supplied artifact again, and require exact
statement equality. Persisted bytes contain no trusted success marker.

The logical kind supplies the existing standard-three logical model. The
tiered kind additionally supplies typing over the opaque tier scope; permitted
unsafe tier axioms have no logical model. External artifact assumptions are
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

The separate host envelope is `IXHC`, version 1. It does not change shared
Claim/Proof format 4, the `.ixe` envelope, or IxVM public inputs.

| Field | Encoding |
| --- | --- |
| Magic, version, checked object format | ASCII `IXHC`, byte `01`, byte `04` |
| Kind | `00` logical; `01` tiered |
| Policy | `00` no external artifact assumptions |
| Host specification, binding, content root | Three fixed 32-byte addresses |
| Main | `00` absent; `01` followed by a 32-byte address |
| Logical and tier roots | Tiered kind only; two options in the same encoding |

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
