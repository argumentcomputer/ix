# Ix: a succinct proof-carrying code platform

> We have just folded space from Ix. Many machines on Ix. New machines.

![Planet IX](https://upload.wikimedia.org/wikipedia/commons/5/5a/Planet_nine_artistic_plain.png)

-----------

The Ix platform enables the compilation of [Lean
4](https://github.com/leanprover/lean4) programs into succinct
non-interactive cryptographic proofs (transparent multi-STARKs by default, with
optional blinded STARK and KZG/PLONK compression targeting zk-SNARKs). This allows the execution
and typechecking of any Lean program to be verified by performing a
sub-100-millisecond operation against an approximately 1 kilobyte certificate,
regardless of the size of the original Lean program. In fact, the correctness of
the entire [mathlib](https://github.com/leanprover-community/mathlib4) library
of formal mathematics, containing around 2 million lines of code, may be
compiled in this way into a single kilobyte sized cryptographic certificate.

We call this technique zero-knowledge proof-carrying code or **zkPCC**, as an
extension of the well-known [proof-carrying
code](https://en.wikipedia.org/wiki/Proof-carrying_code) paradigm. Instead
of a host system verifying formal proofs carried by an application as in
proof-carrying code, in **zkPCC** the host or user verifies a cryptographic
zero-knowledge proof generated from the typechecking of that formal proof. This
greatly improves the runtime cost of this verification operation (potentially
even up to O(1) depending on the specific zk-SNARK protocol used) and minimizes
the complexity of locally dependent tooling (e.g. build systems for the formal
proof language).

Additionally, while in proof-carrying code an application must reveal the proof
artifact that demonstrates some formal property to the user, in **zkPCC** this
proof artifact may be kept private, which opens up new possibilities for economic
transactions over proofs. Today this is a goal, not a property of the default
proofs: the proofs `ix prove` writes are transparent (not zero-knowledge),
hiding is designed only for `ix compress --stark-128-zk` and final
PLONK proofs; `CertiFRI` (`e815d47`) proves an honest-verifier zero-knowledge
(HVZK) theorem in the random-oracle model for a Lean model of `v6-zk` (bound
$N_{\text{RO}} \cdot L_{\text{unopened}} / |\text{Salt}|$), while no hiding
property is proved for the shipped Rust provers.

> :warning: **This repository is a pre-alpha work in progress and should not be used for any purpose.**

The formal Aiur compiler, certified compilers, and runtime live in separate
Lean and Rust packages (`Aiur/`, `IxCK/`, `IxCC/`, `IxCCAiur/`, `IxVM/`,
`MultiStark/`, and `crates/`). See
[the migration guide](docs/formal-aiur-migration.md) for formal Aiur build
commands and trust boundaries,
[the controller design](docs/formal-aiur-unified-controller.md) for how claims
and their aggregation are proven,
[IxCC/README.md](IxCC/README.md) for the certified native x86-64 compiler, and
[IxCCAiur/README.md](IxCCAiur/README.md) /
[docs/ixcc-aiur-compiler.md](docs/ixcc-aiur-compiler.md) for the certified
Lean-to-Formal-Aiur circuit compiler and multi-endpoint compression pipeline.

## Use Cases

Our expectation is that Ix, and **zkPCC** in general, will allow applications to frictionlessly ship
security guarantees to their users. Some possible use cases could be:

- Software written in compiled languages like Rust can attach to their binaries
  proofs of type signatures or other formal properties verified by tools such as
  [Aeneas](https://github.com/AeneasVerif/aeneas). Given mature
  certified compilation infrastructure (e.g. a future
  [CompCert](https://en.wikipedia.org/wiki/CompCert) equivalent in Lean4),
  proofs that the compilation occurred correctly can also be attached, which
  would mitigate supply-chain attacks, such as those famously described by Ken
  Thompson in [Reflections on Trusting
  Trust](https://www.cs.cmu.edu/~rdriley/487/papers/Thompson_1984_ReflectionsonTrustingTrust.pdf).
  This would also enable secure decentralized binary caching, saving on the need
  for duplicative local recompilation or expensive continuous integration
  software.
- In operating systems, hardware based process isolation costs [25%-33% overhead
  in terms of processor
  cycles](https://research.cs.wisc.edu/areas/os/Seminar/schedules/papers/Deconstructing_Process_Isolation_final.pdf).
  This means everytime you buy a laptop, cell phone, web server, you have to pay
  for a third more computing power, because we don't know how to safely run
  applications in protection ring 0. By reducing verification overhead and
  improving portability over proof-carrying code, **zkPCC** potentially enables more
  sophisticated software-based process isolation.
- Decentralized platforms like the [Ethereum blockchain](https://ethereum.org/)
  could publish [formal specifications of their protocol](https://github.com/ConsenSys/eth2.0-dafny)
  and then require clients, layer-2s, zkVMs, etc. to publish **zkPCC** proofs
  that their current specific version satisfies such specifications. Such proofs
  could be verified on-chain, and even programmatically gate certain protocol updates
  (e.g. version X validates that version X+1 is a correct update).
- Individual smart contracts can publish on-chain proofs of their [formal
  models](https://ethereum.org/en/developers/docs/smart-contracts/formal-verification/)
  or proofs showing that their bytecode was generated from particular sources
  (currently a trusted block explorer feature).
- Cryptographic projects like the [risc0 zkVM](https://risczero.com/)
  could include a proof of the correctness of their [Lean 4 formal
  model](https://github.com/risc0/risc0-lean4) alongside (or aggregated within)
  every proof produced by their zkVM.

-----------

### Example: Embedding Fermat's Last Theorem in Fermat's Margin Note

In or around 1637, the mathematician Pierre Fermat conjectured the following:

> 1. It is impossible to separate a cube into two cubes, or a fourth power into two
> fourth powers, or in general, any power higher than the second, into two like
> powers.
> 2. I have discovered a truly marvelous proof of this
> 3. which this margin is too narrow to contain.

The first part of this statement famously evaded proof for over 350 years before
finally being demonstrated by Andrew Wiles in 1994. Mathematicians and
historians of mathematics have also long debated the second part, whether
Fermat's claim that he possessed a proof of the first part is credible, which
seems unlikely given the complexity and modern mathematical infrastructure used
by the Wiles proof of the first part. Rarely discussed, however, is the third
part, which is in fact a statement of proof theory, specifically one which
proposes an information theoretic lower bound to the size of the proof of a
particular proposition.

The specific margin in question is [page 85 in the 1621 edition of Diophantus'
Arithmetica](https://en.wikipedia.org/wiki/Fermat's_Last_Theorem#/media/File:Diophantus-II-8.jpg),
which is a folio volume with dimensions [353mm tall by 225mm wide by 40mm deep](https://www.sophiararebooks.com/pages/books/6237/diophantus-of-alexandria/arithmeticorum-libri-sex-et-de-numeris-multangulis-liber-unus-nunc-primum-graece-latine-editi). Leaving the precise dimensions of the margins as an exercise to the reader,
it is trivial to show the proposition is false regardless of margin size, or
the size of the proof (up to very large bounds) if one permits the proof to
printed in the margin using arbitrarily small text, using microfilm,
photolithography, etc. It is more interesting to assume that what Fermat meant
was that the margin is too narrow to contain a proof written in Fermat's own
handwriting.

Happily, we have an example of text we know would satisfy this constraint,
Fermat's margin note itself! In Latin, the note reads:

> Cubum autem in duos cubos, aut quadratoquadratum in duos quadratoquadratos & generaliter nullam in infinitum ultra quadratum potestatem in duos eiusdem nominis fas est dividere cuius rei demonstrationem mirabilem sane detexi. Hanc marginis exiguitas non caperet.

At 262 characters, and 8-bits per character, this is 2096 bits, or 262 bytes.
This is quite small, but fortunately not quite as small as a [Groth16 proof over
BN254](https://2π.com/23/bn254-compression/):

> A Groth16 proof has two G1 points and one G2. In the BN254 pairing curve these take 64 and 128 bytes respectively uncompressed totaling 256 bytes for a proof.

So if we can show that a Groth16 proof of *a* proof of the first part of
Fermat's Last Theorem is constructible, we will have clearly - though
non-constructively- disproven the third part.

[A Lean 4 formalization of Fermat's Last
Theorem](https://github.com/ImperialCollegeLondon/FLT) is in progress, and gives
the statement as:

```lean4
theorem PNat.pow_add_pow_ne_pow
    (x y z : ℕ+)
    (n : ℕ) (hn : n > 2) :
    x^n + y^n ≠ z^n :=
  PNat.pow_add_pow_ne_pow_of_FermatLastTheorem FLT.Wiles_Taylor_Wiles x y z n hn
```

Currently, as the dependencies of this theorem contain `sorry` holes, we cannot
feed it through `ix` (which only works over complete program graphs). Once the
formalization is complete, however, you will be able to do

```
> ix store FLT.lean PNat.pow_add_pow_ne_pow
e53c3d4bad8538e152a89d8bf75be178a3876252744961b9a087fe3973545c20
> ix prove --check e53c3d4bad8538e152a89d8bf75be178a3876252744961b9a087fe3973545c20
b44236ba17ad7445ae3eac48a8ba86ba00f08c069237b08451e311b688146e7e
```

to generate a [multi-STARK](https://github.com/argumentcomputer/CertiFRI/tree/main/multi-stark)
proof of IxVM's typing claim for the theorem (what an accepted claim
establishes, a model of the checked closure rather than Lean typing, is stated
in [docs/Ixon.md](docs/Ixon.md)). With a Groth16 circuit that recursively proves
verification of such proofs, i.e. a Groth16 final SNARK, the construction is complete,
and we can embed a proof of Fermat's Last Theorem in Fermat's Margin Note.

![Fits in the Margin](docs/fitsinthemargin.png "alternatively, we could use a QR code")

-----------

## Architecture

Ix consists of the following core components:

- [The Ix compiler](https://github.com/argumentcomputer/ix/blob/main/Ix/CompileM.lean),
  which transforms Lean 4 programs into a format called `ixon`, [the ix object
  notation](https://github.com/argumentcomputer/ix/blob/main/docs/Ixon.md),
  which is an alpha-invariant content-addressable serialization or wire format.
  The compiler also includes a decompiler to convert `ixon` objects back into
  Lean programs (by preserving the alpha-relevant metadata in a separate ixon
  object and re-merging the computationally relevant and irrelevant parts).
- The [Aiur zkDSL](https://github.com/argumentcomputer/ix/tree/main/Aiur)
  which is a first-order functional programming language that generates
  multi-STARK, single-circuit STARK, and KZG/PLONK circuits.
- The [IxCC certified native compiler](IxCC/README.md), which compiles `ixon`
  closures to standalone static x86-64 ELF executables via rechecked
  intermediate certificates (including pure-Lean BN254 Groth16 proving &
  verification in `IxCCAiur/Compression/Groth16X86.lean`), and
  [IxCCAiur](IxCCAiur/README.md), which compiles annotated Lean 4 programs
  (`open scoped Ix.Circuit`) from `IxCC` FIR directly to Formal Aiur circuits
  across Goldilocks, BN254 `Fr`, and BLS12-381 `Fr` — including single-source
  `IxCK` → `IxVM::verify_claim` compilation (`IxCCAiur/IxCCAiur/IxVM/`) over
  the unmodified `IxCK` admission pipeline plus additive certified fast-checker
  audits (`IxCK/Kernel/Audit/`) — on a 100% pure-Ix Rust/CUDA/Solidity proving
  stack ([compiler & compression guide](docs/ixcc-aiur-compiler.md)).
- The IxVM (not yet released), which implements reduction and typechecking
  of `ixon` (including ingress and egress from and to binary data).
- Integration with the [iroh p2p network](https://www.iroh.computer/) so that
  different ix users can easily share `ixon` data between themselves.

### Certified Ixon checker

`IxCK/Kernel` is a type checker for `ixon` whose acceptance is proved to imply
consistency relative to a set theory. It is Ix's own kernel, derived from the
verified checker of [con-leche](https://github.com/leanprover/con-leche). Its
entry, `Ix.Kernel.Admission.checkBytes`, takes canonical `ixon` bytes, and for
every environment it accepts, `Ix.Kernel.Admission.checkBytes_has_model` gives
a model in every set theory with an ω-chain of Grothendieck universes
(`Ix.Kernel.SetTheory`), hence no constant of type `False`
(`checkBytes_no_proof_of_False`). The proofs use the standard axioms only; the
set theory is a hypothesis that nothing in the repository discharges
unconditionally (`Models/SetTheory` derives one from ω inaccessible
cardinals). This theorem does not by itself certify
the compiler or IxVM: the compiler has its own theorem,
`Ix.Cert.CompileCorrect` (see [Compiling Lean to Ixon](#compiling-lean-to-ixon)),
and IxVM is outside both. [docs/kernel.md](docs/kernel.md) states what is
proved, what is trusted and what the gate checks; `--with-model` also builds
the Mathlib-based model package `Models/SetTheory`:

```sh
lake run check-kernel --with-model
```

## Benchmarks

Benchmarks (compiler, kernel, and zk-prover backends) are tracked at
https://bencher.dev/console/projects/ix/plots. `ix bench` runs the same
cells locally, and `!benchmark` runs them on a PR — see
[docs/benchmarking.md](docs/benchmarking.md).

### CUDA-accelerated Aiur proving

Aiur can use multi-stark's first-party CUDA backend. CUDA is opt-in: ordinary
Cargo and Lake builds remain CPU-only and do not require a CUDA toolkit or
runtime. Build `ix` with `IX_CUDA=1` (also accepts `true` or `yes`), then
select a device for the proving command:

```sh
IX_CUDA=1 lake build ix
lake exe ix compile Benchmarks/Compile/CompileInitStd.lean --out InitStd.ixe
lake exe ix prove --gpu-device 0 --ixe InitStd.ixe Vector.extract_append
```

CUDA is a build-time selection. At run time `--gpu-device N`, `--lanes` or
`IX_CUDA=1` requests it (without `--gpu-device`, the device comes from
`MULTI_STARK_CUDA_DEVICE`, otherwise zero). Rust consumers can instead
enable the `cuda` feature on `aiur` or `ix-ffi`. The backend requires an NVIDIA
GPU and a CUDA toolkit with `nvcc`; build and architecture controls are
documented in the multi-stark repository. It keeps the Goldilocks/BLAKE3
protocol and proof format unchanged, and GPU proofs remain verifiable by the CPU
implementation. Proving and aggregating a whole environment across several
GPUs (`ix prove --lanes N --gpu-device 0 --ixe E --ixes M`) is covered in
[the orchestration guide](docs/formal-aiur-orchestration.md). Dated hardware
measurements belong in [BENCHMARKS.md](BENCHMARKS.md) and
[docs/benchmarking.md](docs/benchmarking.md), not this stable overview.

## Usage

### Prerequisites

- Linux (x86-64 or aarch64). macOS is not currently supported.
- Install Clang to enable Bindgen, then set `LIBCLANG_PATH` per https://rust-lang.github.io/rust-bindgen/requirements.html

### Build

- Build and test the Ix library with `lake build` and `lake test`
- Install the `ix` binary with `lake run install`, or run with `lake exe ix`.
  The prover runs inside `ix`; the proving commands export Aiur artifacts in
  the checkout `ix` was built in. An installed copy finds that checkout through
  `IX_ROOT` (or by running inside it), or takes prebuilt artifacts:
  `--aiur-artifact`/`IX_AIUR_ARTIFACT`, `--aggr-artifact`/`IX_AGGR_ARTIFACT` and
  `--verifier-artifact`/`IX_VERIFIER_ARTIFACT`.

### Compiling Lean to Ixon

`ix compile <file>.lean --out <file>.ixe` (and `ix compile-lean`) runs the
certified compiler, `Ix.Cert.compileReport`, which is proved correct
(`Ix.Cert.CompileCorrect`), at the default sharing limits. `ix prove`, `ix check`
and `ix addr-of` given a name and no `--ixe` compile its closure through the
same certified compiler (`Ix.CompileM.compileCertified`). The uncertified
streamed and Rust compilers have been retired. See
[docs/kernel.md](docs/kernel.md) for what the theorem covers on these paths.

### Testing

**Lean tests:** `lake test`

Every test entry is registered once, with its tier, in `Tests/Main.lean`
(the typed registry, `Tests/Registry.lean`). The tiers: `primary` (run by a
bare `lake test`), `ci:<job>` (a CI partition: `cli` in the CI job, and
`compiler-closures`, `misc` and `landing-initstd-cli` in the merge queue) and
`manual` (with a reason, e.g. a Mathlib-sized input). The landing partition
holds the end-to-end checks on Init+Std; `--tier landing` selects it.
- `lake test` runs every primary entry. Every selected entry runs, even after
  a failure, with a result line each; the exit code is the first non-zero one.
- `lake test -- <name>...` runs exactly the named entries, whatever their tier
  (names match exactly; an unknown name is an error)
- `lake test -- --tier <tier>` runs every entry of a tier (`primary`,
  `manual`, `ci:<job>`, or `landing`); CI's partitions run this way
- `lake test -- --list` prints every entry with its tier; `lake test --
  --list-gate <tier>` prints the names of one tier
- `lake test -- --ignored` runs every entry that is not primary; `--ignored
  <name>...` is the same as naming them
- `lake test -- --include-ignored [<name>...]` runs the primary entries, then
  the named ones (or every other entry)
- `--exclude=<name,...>` drops entries from a selection
- `lake run check-modules` builds every module under `Ix/`, `Tests/`,
  `Benchmarks/`, `Apps/` and `MultiStark/` except a typed exclusion list
  (`lakefile.lean`, `moduleExclusions`); `lake lint` runs it too
- Most expensive entries require at least 32 GB RAM; `compile` and
  `decompile` require 128 GB. `ixvm` checks typing and
  [evaluation claims](docs/eval-claims.md) through Aiur execution and
  generated-backend parity, without proving
- `lake exe ixon-tests` runs the Ixon format suite (golden bytes, FFI, text grammar, resource contracts, claims, and the fixtures in `Tests/Fixtures/ixon/`); `lake exe ixon-primitives` regenerates the primitive closure and checks `primitives.tsv` against it; both keep their scratch files in `$IX_IXON_TEST_DIR` (default `/tmp`)
- `lake build --wfail IxSharingVerify` builds the proofs of the canonical sharing construction (`IxSharingVerify`) and their audits; `lake lint` builds it too. The Ixon codec proofs, including TagN's, build with `lake -d IxCK build --wfail`

**Rust tests:** `cargo test` or `cargo nextest run`

### Nix

#### Prerequisites

- The flake builds for `x86_64-linux` and `aarch64-linux` only; macOS is not
  currently supported.
- Install [Nix](https://nixos.org/download/)

- Enable [Flakes](https://zero-to-nix.com/concepts/flakes/)
  - Add `experimental-features = nix-command flakes` to `~/.config/nix/nix.conf`
    or `/etc/nix/nix.conf`
  - Add `trusted-users = root MYUSER` to `/etc/nix/nix.conf`
  - Then restart the Nix daemon with `sudo pkill nix-daemon`

#### Build

Build and run the Ix CLI with `nix build .#ix` and `nix run .#ix`.

This will prompt you to optionally enable the Cachix binary cache, which can also be done by passing `--accept-flake-config` to the Nix command. Then when building, you should see `copying path '/nix/store/<...>' from https://argumentcomputer.cachix.org`

The tests are not part of the Nix build; run them with `lake test` inside
`nix develop`.

Nix builds are portable rather than tuned to your machine: their Rust code
is compiled for `x86-64-v3` (AVX2) on x86-64, so the cached binaries run on
any recent x86-64 machine. For native performance, build with `cargo` and
`lake` inside `nix develop`, where `.cargo/config.toml` selects
`-Ctarget-cpu=native`.
