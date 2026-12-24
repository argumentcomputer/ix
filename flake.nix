{
  description = "Ix Nix flake (Lean4 + C + Rust)";

  nixConfig = {
    extra-substituters = [
      "https://argumentcomputer.cachix.org"
    ];
    extra-trusted-public-keys = [
      "argumentcomputer.cachix.org-1:ovhbTx1V56BYDerOWInQvXKXl68LlhNwEA+n7EWk1m4="
    ];
  };

  inputs = {
    # System packages, follows lean4-nix so we stay in sync
    nixpkgs.follows = "lean4-nix/nixpkgs";

    # Lean 4 & Lake
    lean4-nix.url = "github:argumentcomputer/lean4-nix";

    # Helper: flake-parts for easier outputs
    flake-parts.url = "github:hercules-ci/flake-parts";

    # Rust-related inputs
    fenix = {
      url = "github:nix-community/fenix";
      # Follow lean4-nix nixpkgs so we stay in sync
      inputs.nixpkgs.follows = "lean4-nix/nixpkgs";
    };

    crane.url = "github:ipetkov/crane";

    # Blake3 Rust bindings for Lean
    blake3-lean = {
      url = "github:argumentcomputer/Blake3.lean/3f8b805614a0bae1c033469ff893a8f0ee85f601";
      # System packages, follows lean4-nix so we stay in sync
      inputs.lean4-nix.follows = "lean4-nix";
    };

  };

  outputs =
    inputs@{
      flake-parts,
      lean4-nix,
      fenix,
      crane,
      blake3-lean,
      ...
    }:
    flake-parts.lib.mkFlake { inherit inputs; } {
      # Linux only: macOS is not supported. The `isDarwin` conditionals below
      # are kept for when it is added back.
      systems = [
        "aarch64-linux"
        "x86_64-linux"
      ];

      perSystem =
        {
          system,
          pkgs,
          ...
        }:
        let
          # Pins the Lean toolchain; a plain derivation, no overlay involved
          lean = lean4-nix.lib.${system}.fromToolchainFile ./lean-toolchain;

          # Pins the Rust toolchain
          rustToolchain = fenix.packages.${system}.fromToolchainFile {
            file = ./rust-toolchain.toml;
            sha256 = "sha256-p8h3Sl/YRByZfZTAKXdsvF6xEenXKrXSVvpphmZENH4=";
          };

          # IxCC/ and IxCCAiur/ are standalone nested packages not imported by
          # the root Lake or Cargo workspace (`IxCC/` selects its own sources in
          # `ixcc` below). Excluding them keeps host Nix builds decoupled from
          # edits to those trees.
          withoutIxcc =
            fileset:
            pkgs.lib.fileset.difference (pkgs.lib.fileset.difference fileset ./IxCC) ./IxCCAiur;
          # Rust package
          craneLib = (crane.mkLib pkgs).overrideToolchain rustToolchain;
          # The Cargo files the workspace builds from.
          cargoSource = withoutIxcc (pkgs.lib.fileset.fromSource (craneLib.cleanCargoSource ./.));
          # Profiles and PLONK Solidity verifier templates are embedded in the
          # verifier/exporter via `include_bytes!` / `include_str!`; compression
          # tests also read binary fixtures that Cargo's source filter does not retain.
          compressionData = pkgs.lib.fileset.unions [
            ./crates/proof-compression/tests/fixtures
            ./contracts/groth16/src/IxGroth16Verifier.sol
            ./contracts/plonk/src/PlonkVerifier.sol
            ./contracts/plonk/testdata/bls12-381/Bls12381PlonkVerifier.sol
            ./tools/formal-aiur.keys
            ./tools/ixvm-c.pin.json
            ./tools/frontend.certified-bindings.json
          ];
          # Rust format, host-admission and kernel-boundary tests include
          # immutable fixtures that cleanCargoSource does not retain by extension.
          src = pkgs.lib.fileset.toSource {
            root = ./.;
            fileset = pkgs.lib.fileset.unions [
              cargoSource
              compressionData
              ./Tests/Fixtures/ixon
              ./Tests/Fixtures/host-admission-v1
              ./Tests/Fixtures/role-binding-v2
              ./crates/ixon/tests/fixtures
            ];
          };
          # bindgen's libclang, shared by the Rust package build and the dev
          # shell so the package build also verifies the shell's setting.
          libclangPath = "${pkgs.llvmPackages.libclang.lib}/lib";
          # Rust code generation for the sandboxed builds. Nix builds are a
          # portable compatibility check, never a performance build: native
          # builds go through cargo and Lake in the dev shell, where
          # `.cargo/config.toml` selects `-Ctarget-cpu=native`.
          #
          # crane keeps that config file in the source, so the sandboxed build
          # overrides it with one fixed baseline: `x86_64-modern` (Broadwell
          # 2014+ / Zen 1 2017+, adding ADX, AES-NI, and PCLMULQDQ to AVX2/BMI2
          # without requiring AVX-512, which most Intel client CPUs lack). Every
          # machine builds the same store path, so local builds can substitute
          # CI's from Cachix.
          craneArgs =
            pkgs.lib.optionalAttrs pkgs.stdenv.hostPlatform.isx86_64 {
              # Environment form of the `build.rustflags` key the config file sets (`x86_64-modern`)
              CARGO_BUILD_RUSTFLAGS = "-Ctarget-cpu=x86-64-v3 -Ctarget-feature=+adx,+aes,+pclmulqdq";
            }
            // {
              inherit src;
              pname = "ix";
              version = "0.5.0";
              strictDeps = true;

              # build.rs uses LEAN_SYSROOT to locate lean/lean.h for bindgen
              LEAN_SYSROOT = "${lean}";
              # bindgen needs libclang to parse C headers
              LIBCLANG_PATH = libclangPath;
              # Same C standard the lakefile gives Cargo: Lean's bundled
              # link-time glibc predates the C23 `__isoc23_*` redirects.
              CFLAGS = "-std=gnu17";

              buildInputs =
                [ ]
                ++ pkgs.lib.optionals pkgs.stdenv.isDarwin [
                  # Additional darwin specific inputs can be set here
                  pkgs.libiconv
                ];
            };
          # Build dependencies once with every host feature enabled so the
          # `net` stack (tokio/iroh) is compiled and cached here, then shared
          # by the package builds. CUDA remains opt-in and is compiled
          # separately in CI with the CUDA toolkit available.
          cargoArtifacts = craneLib.buildDepsOnly (
            craneArgs
            // {
              cargoExtraArgs = "--locked -p ix-ffi --features parallel,net";
              doCheck = false;
            }
          );

          # The archive the `ix` CLI links: the lakefile's `ix_rs_net` target,
          # with the iroh stack for `ix serve` / `ix connect`, which it skips
          # on macOS. The library build links nothing, so it uses the same one.
          # doCheck = false: package builds only compile. Clippy and the
          # cargo tests run in CI Jobs' rust-test job, not in the flake.
          rustPkg = craneLib.buildPackage (
            craneArgs
            // {
              inherit cargoArtifacts;
              cargoExtraArgs =
                "--locked -p ix-ffi --features parallel" + pkgs.lib.optionalString (!pkgs.stdenv.isDarwin) ",net";
              doCheck = false;
            }
          );

          # Lake package
          lake2nix = pkgs.callPackage lean4-nix.lake { inherit lean; };
          # Restrict the Lake build inputs to the files Lake reads. Crane builds
          # the Rust archive, and Lake's archive targets only hash the prebuilt
          # file, so no Rust sources are needed here.
          leanSrc = pkgs.lib.fileset.toSource {
            root = ./.;
            fileset = pkgs.lib.fileset.unions [
              # What `lake build` reads: Lean sources, manifests, FFI shims,
              # excluding standalone test/benchmark/model/refinement trees not
              # imported by the packaged `Ix`, `ix`, or `ixck` targets.
              (pkgs.lib.fileset.difference
                (withoutIxcc (pkgs.lib.fileset.fromSource (lake2nix.cleanLakeSource ./.)))
                (pkgs.lib.fileset.unions (
                  map pkgs.lib.fileset.maybeMissing [
                    ./Apps
                    ./Benchmarks
                    ./IxCCArgument
                    ./IxSharingVerify
                    ./IxSpec
                    ./IxVM_A_Refinement
                    ./ModeRepairTests
                    ./Models
                    ./Tests
                    ./docs
                    ./contracts
                  ]
                )))
              ./Tests/Fixtures/check-bytes-closure-manifest.txt
              ./IxCK/lake-manifest.json
              ./IxCK/lean-toolchain
              # The pinned verifying keys, compiled-IxVM pin, and frontend allowlist `FormalAiurKeys` embeds.
              ./tools/formal-aiur.keys
              ./tools/ixvm-c.pin.json
              ./tools/frontend.certified-bindings.json
              # The multi-hop outer-key digest manifest `FormalTiling2Keys` embeds.
              ./tools/ep1-tiling2/manifest.json
            ];
          };
          # The pinned `lean-tiling2-v1` outer verifying keys and metadata. The
          # packaged `ix` reads them from here (`IX_TILING2_OUTER_DIR`, set by
          # its wrapper) and checks each against the digest `FormalTiling2Keys`
          # embeds, exactly as a checkout's `ix` does with `tools/ep1-tiling2`.
          ep1Tiling2 = pkgs.lib.fileset.toSource {
            root = ./tools/ep1-tiling2;
            fileset = ./tools/ep1-tiling2;
          };
          # Blake3.lean's `rust` package builds only its `Blake3Rust` library
          # (`Blake3.Rust` and the `Blake3` root). Ix also imports `Blake3.Pure`
          # (`Ix.Address.Pure`), and binaries that import their closure at run
          # time (`get_env!`) look for it under this package's path in
          # `LEAN_PATH`, so build it here as well. IxCC uses the same build.
          blake3Lake = blake3-lean.packages.${system}.rust.overrideAttrs (old: {
            postBuild = (old.postBuild or "") + ''
              lake build +Blake3.Pure
            '';
          });
          lakeManifest = builtins.fromJSON (builtins.readFile ./lake-manifest.json);
          # Local packages build in the workspace; buildDeps only supports Git sources.
          lakeDeps = builtins.removeAttrs (lake2nix.buildDeps {
            src = leanSrc;
            # Formal Aiur's proofs require mathlib, which brings these packages
            # into the workspace. Nothing the flake builds (the Ix library and
            # its executables) imports them (`Scripts/CheckNixExeClosure.lean`
            # checks it in `preBuild`), so Lake needs only their
            # sources to resolve the workspace. Building them would compile all
            # of Mathlib and its shared library, and lean4-nix's library target
            # guess (`Proofwidgets`) does not exist.
            depOverride =
              pkgs.lib.genAttrs
                [
                  "mathlib"
                  "plausible"
                  "proofwidgets"
                  "LeanSearchClient"
                  "importGraph"
                  "aesop"
                  "Qq"
                  "certifri-proofs"
                  "«certifri-proofs»"
                ]
                (_: {
                  buildPhase = ''
                    runHook preBuild
                    runHook postBuild
                  '';
                })
              // {
                # CertiFRI's `certifri` package is Mathlib-free and exposes
                # `CertiFri` and `CertiFriP3` (lean4-nix would guess `Certifri`).
                certifri = {
                  buildLibrary = false;
                  buildPhase = ''
                    runHook preBuild
                    lake build CertiFri CertiFriP3
                    runHook postBuild
                  '';
                };
              };
            depOverrideDeriv.Blake3 = blake3Lake;
          }) (map (p: p.name) (builtins.filter (p: p.type == "path") lakeManifest.packages));
          lakePackageOverrides = pkgs.writers.writeJSON "lake-package-overrides.json" (
            lakeManifest
            // {
              packages = map (
                p:
                if p.type == "path" then
                  p
                else
                  {
                    inherit (p) name inherited;
                    type = "path";
                    dir = ".lake/packages/${p.name}";
                  }
              ) lakeManifest.packages;
            }
          );
          # Shared Lake build args: patches out the Cargo build (Crane handles it)
          lakeBuildArgs = {
            inherit lakeDeps;
            src = leanSrc;
            # Don't build the `ix_rs` static lib with Lake, since we build it with Crane
            # The Crane-built archive has no native executors: those are
            # generated from the certified programs, which compiling here
            # would need a writable artifact cache for. Formal jobs run on
            # the interpreter, with identical results.
            postPatch = ''
              substituteInPlace lakefile.lean --replace-fail 'cmd := "cargo"' 'cmd := "true"'
              substituteInPlace lakefile.lean \
                --replace-fail 'def nativeExecutors : Bool := true' 'def nativeExecutors : Bool := false'
              substituteInPlace Main.lean \
                --replace-fail 'import Ix.Prover.Compiler' '-- omitted in Mathlib-free Nix build (falls back to standalone exporters)'
              substituteInPlace Ix/Cli/LegacyCmd.lean \
                --replace-fail 'import Ix.Cli.AiurStages' 'import Ix.Cli.CompressCmd' \
                --replace-fail 'Ix.Cli.AiurStages.legacyCompressCmd' 'Ix.Cli.CompressCmd.legacyCompressBaseCmd' \
                --replace-fail 'Ix.Cli.AiurStages.runStagesCmd,' ""
            '';
            # The packaged targets must not import Mathlib or CertiFriProofs,
            # whose builds `lakeDeps` stubs: Lake would compile them here, for
            # hours. Fail in seconds with the import chain instead.
            preBuild = ''
              lean --run Scripts/CheckNixExeClosure.lean
            '';
            # Preserve workspace-relative paths instead of shadowing local packages.
            preConfigure = ''
              mkdir -p .lake
              ln -sf ${lakePackageOverrides} .lake/package-overrides.json
            '';
            # lean4-nix's installPhase excludes nested `.lake` directories,
            # leaving out local path packages (`Aiur`, `IxVM`, `MultiStark`)
            # whose `.olean`s live under `<pkg>/.lake/build/lib/lean` rather
            # than top-level `.lake`. Preserve their `.lake` outputs so wrapped
            # binaries can resolve them on `LEAN_PATH` at runtime.
            postInstall = ''
              if [ -d .lake/build/bin ]; then
                cp -R .lake/build/bin $out
              fi
              for pkg in Aiur IxVM_A MultiStark; do
                if [ -d "$pkg/.lake" ]; then
                  mkdir -p "$out/$pkg"
                  cp -rP "$pkg/.lake" "$out/$pkg/.lake"
                fi
              done
            '';
            buildInputs = [
              pkgs.gmp
              lean
              pkgs.rsync
            ];
          };

          ixLib = lake2nix.mkPackage (
            lakeBuildArgs
            // {
              name = "Ix";
              # `Ix:shared` would fetch the kernel package's shared facets, which
              # import each other and cover the whole theory; executables compile
              # the native objects of their own import closures instead.
              buildLibrary = false;
            }
          );
          localPkgLeanPaths = drv: [
            "${drv}/Aiur/.lake/build/lib/lean"
            "${drv}/IxVM_A/.lake/build/lib/lean"
            "${drv}/MultiStark/.lake/build/lib/lean"
          ];
          leanPath = pkgs.lib.concatStringsSep ":" (
            [ "${ixLib}/.lake/kernel/lib/lean" ]
            ++ localPkgLeanPaths ixLib
            ++ map (d: "${d}/.lake/build/lib/lean") ([ ixLib ] ++ builtins.attrValues lakeDeps)
          );
          wrapBin =
            drv: extraWrapperArgs:
            pkgs.runCommand drv.name { nativeBuildInputs = [ pkgs.makeWrapper ]; } ''
              mkdir -p $out/bin
              for f in ${drv}/bin/*; do
                [ -x "$f" ] || continue
                makeWrapper "$f" "$out/bin/$(basename "$f")" \
                  --set LEAN_SYSROOT "${lean}" \
                  --suffix LEAN_PATH : "${
                    pkgs.lib.concatStringsSep ":" (
                      [
                        "${drv}/.lake/build/lib/lean"
                        "${drv}/.lake/kernel/lib/lean"
                      ]
                      ++ localPkgLeanPaths drv
                    )
                  }:${leanPath}" ${pkgs.lib.escapeShellArgs extraWrapperArgs}
              done
            '';
          # Symlink the Crane-built static lib to where Lake expects Cargo to
          # have left it. Kept off `ixLib` (`buildLibrary = false`) so pure Lean
          # compilation runs in parallel with `rustPkg` and is not invalidated by
          # Rust edits.
          rustPostConfigure = ''
            mkdir -p target/release
            ln -s ${rustPkg}/lib/libix_ffi.a target/release/
          '';
          # The CLI reuses ixLib's oleans. It imports Ix modules at run time, so
          # it installs its workspace for `wrapBin`'s LEAN_PATH.
          ixExecutable = lake2nix.mkPackage (
            lakeBuildArgs
            // {
              lakeArtifacts = ixLib;
              installArtifacts = true;
              postConfigure = rustPostConfigure;
              name = "ix";
            }
          );
          # Outside a checkout `ix verify` finds the multi-hop outer keys here.
          ixCLI = wrapBin ixExecutable [
            "--set-default"
            "IX_TILING2_OUTER_DIR"
            "${ep1Tiling2}"
          ];
          ixckExecutable = lake2nix.mkPackage (
            lakeBuildArgs
            // {
              lakeArtifacts = ixLib;
              installArtifacts = true;
              postConfigure = rustPostConfigure;
              name = "ixck";
            }
          );
          ixckCLI = wrapBin ixckExecutable [ ];

          # Lean + Rust shell for host development (`cargo build`, `lake build`).
          devShell = pkgs.mkShell {
            LIBCLANG_PATH = libclangPath;
            hardeningDisable = [
              "zerocallusedregs"
              "strictoverflow"
              "stackclashprotection"
            ];
            packages = with pkgs; [
              pkg-config
              openssl
              clang
              lld
              rustToolchain
              rust-analyzer
              lean
              cargo-deny
              valgrind
            ];
          };
          # Runs the shell's tools with the shell's own inputs and environment:
          # building the shell only proves its packages exist, not that the
          # commands developers run are on PATH and start.
          devShellTools =
            pkgs.runCommand "dev-shell-tools"
              {
                inherit (devShell) nativeBuildInputs buildInputs LIBCLANG_PATH;
              }
              ''
                lean --version
                lake --version
                rustc --version
                cargo --version
                cargo deny --version
                rust-analyzer --version
                clang --version
                pkg-config --exists openssl
                test -e "$LIBCLANG_PATH/libclang${pkgs.stdenv.hostPlatform.extensions.sharedLibrary}"
                touch $out
              '';

          # IxCC certified compiler (`IxCC/`, its own Lake package `«ix-cc»`),
          # built with the repo's Lean toolchain, Blake3, and `IxCK` package.
          # `IxCK/lakefile.lean` uses `srcDir := ".."` and `buildDir := "../.lake/kernel"`,
          # so package its Lean sources under a standard Lake layout here.
          ixckSrc = pkgs.runCommand "ix-ck-src" { } ''
            mkdir -p $out/IxCK
            cp -r ${
              pkgs.lib.fileset.toSource {
                root = ./IxCK;
                fileset = pkgs.lib.fileset.unions [
                  ./IxCK/Address
                  ./IxCK/Ixon
                  ./IxCK/Kernel
                  ./IxCK/Kernel.lean
                  ./IxCK/Host
                  ./IxCK/Resource
                  ./IxCK/Resource.lean
                  ./IxCK/Source
                ];
              }
            }/. $out/IxCK/
            chmod -R u+w $out
            mkdir -p $out/Tests/Fixtures
            cp ${./Tests/Fixtures/check-bytes-closure-manifest.txt} $out/Tests/Fixtures/check-bytes-closure-manifest.txt
            cp ${./IxCK/lean-toolchain} $out/lean-toolchain
            cp ${./IxCK/lake-manifest.json} $out/lake-manifest.json
            cat > $out/lakefile.lean <<'LAKEFILE'
            import Lake
            open Lake DSL

            package «ix-ck» where
              version := v!"0.5.0"

            @[default_target]
            lean_lib IxCK.Kernel where
              roots := #[`IxCK.Kernel]
              globs := #[.andSubmodules `IxCK.Kernel]
              leanOptions := #[⟨`linter.deprecated, false⟩]

            @[default_target]
            lean_lib IxCK.Kernel.Audit.ClosureManifest where
              roots := #[`IxCK.Kernel.Audit.ClosureManifest]
              precompileModules := true

            @[default_target]
            lean_lib IxCK.Kernel.Audit.AxiomsCache where
              roots := #[`IxCK.Kernel.Audit.AxiomsCache]
              precompileModules := true

            @[default_target]
            lean_lib IxCK.Kernel.Audit.Axioms where
              roots := #[`IxCK.Kernel.Audit.Axioms]
              precompileModules := true

            @[default_target]
            lean_lib IxCK.Kernel.Audit.Imports where
              roots := #[`IxCK.Kernel.Audit.Imports]
              precompileModules := true

            @[default_target]
            lean_lib IxCK.Kernel.Audit.Runtime where
              roots := #[`IxCK.Kernel.Audit.Runtime]
              precompileModules := true

            @[default_target]
            lean_lib IxCK.Ixon where
              roots := #[`IxCK.Address.Core, `IxCK.Ixon]
              globs := #[.one `IxCK.Address.Core, .submodules `IxCK.Ixon]

            @[default_target]
            lean_lib IxCK.Host where
              roots := #[`IxCK.Host.Limits]
              globs := #[.submodules `IxCK.Host]

            @[default_target]
            lean_lib IxCK.Resource where
              roots := #[`IxCK.Resource]
              globs := #[.andSubmodules `IxCK.Resource]

            @[default_target]
            lean_lib IxCK.Source where
              roots := #[`IxCK.Source.Asserts, `IxCK.Source.AssertsAttr]
              globs := #[.submodules `IxCK.Source]
            LAKEFILE
          '';
          ixckPkg = lake2nix.mkLakeDerivation {
            name = "IxCK";
            src = ixckSrc;
            buildLibrary = false;
            buildPhase = ''
              runHook preBuild
              lake build IxCK.Kernel IxCK.Ixon IxCK.Host IxCK.Resource IxCK.Source \
                IxCK.Kernel:static IxCK.Ixon:static IxCK.Host:static IxCK.Resource:static IxCK.Source:static
              runHook postBuild
            '';
          };
          ixccSrc = pkgs.lib.fileset.toSource {
            root = ./IxCC;
            fileset = pkgs.lib.fileset.unions [
              (pkgs.lib.fileset.fromSource (lake2nix.cleanLakeSource ./IxCC))
              # `IxCCTests.X86.ReferenceModelTests` (imported by `IxCCTests.Checks`)
              # reads `docs/x86-reference-model.json` at elaboration time.
              ./IxCC/docs/x86-reference-model.json
            ];
          };
          ixccManifest = builtins.fromJSON (builtins.readFile ./IxCC/lake-manifest.json);
          ixccLakeDeps = lake2nix.buildDeps {
            src = pkgs.lib.fileset.toSource {
              root = ./IxCC;
              fileset = pkgs.lib.fileset.unions [
                ./IxCC/lakefile.lean
                ./IxCC/lake-manifest.json
                ./IxCC/lean-toolchain
              ];
            };
            depOverrideDeriv = {
              Blake3 = blake3Lake;
              "«ix-ck»" = ixckPkg;
            };
          };
          # lean4-nix shadows `«ix-ck»` under `.lake/packages/«ix-ck»`, whose
          # non-ASCII guillemets Lake mangles in linker args. Move it to `ix-ck`.
          ixccPackageOverrides = pkgs.writers.writeJSON "ixcc-package-overrides.json" (
            ixccManifest
            // {
              packages = map (p: {
                inherit (p) name;
                inherited = p.inherited or false;
                type = "path";
                dir = ".lake/packages/${if p.name == "«ix-ck»" then "ix-ck" else p.name}";
              }) ixccManifest.packages;
            }
          );
          ixccBuildArgs = {
            lakeDeps = ixccLakeDeps;
            src = ixccSrc;
            buildInputs = [
              pkgs.gmp
              lean
              pkgs.rsync
            ];
            postConfigure = ''
              mv ".lake/packages/«ix-ck»" .lake/packages/ix-ck
              rm -f .lake/package-overrides.json
              cp ${ixccPackageOverrides} .lake/package-overrides.json
            '';
          };
          ixccLib = lake2nix.mkPackage (
            ixccBuildArgs
            // {
              name = "IxCC";
              buildLibrary = false;
              meta.description = "IxCC certified Lean-to-x86-64 compiler library";
            }
          );
          ixccCLI = lake2nix.mkPackage (
            ixccBuildArgs
            // {
              name = "ixcc";
              lakeArtifacts = ixccLib;
              postConfigure = ''
                if [ ! -e .lake/packages/ix-ck ]; then
                  mv ".lake/packages/«ix-ck»" .lake/packages/ix-ck
                fi
                rm -f .lake/package-overrides.json
                cp ${ixccPackageOverrides} .lake/package-overrides.json
              '';
              postInstall = ''
                if [ -d .lake/build/bin ]; then
                  cp -R .lake/build/bin $out
                fi
              '';
              meta.description = "IxCC certified Lean-to-x86-64 compiler CLI";
            }
          );
          # IxCC's required checks (IxCC/nix/checks.nix): the library, the CLI, the
          # shared program and proof build (whose target list the file holds), and
          # the trust-ledger audit. The ledger records their names
          # (`required_checks`) and ixcc.yml requires the `ixcc-*` checks below to be
          # exactly those.
          ixccChecks = import ./IxCC/nix/checks.nix {
            inherit pkgs lean blake3-lean ixccLib ixccCLI;
            workspace = ./.;
            mkPrograms = mkIxccPrograms;
          };
          ixccPrograms = ixccChecks.proofs;
          mkIxccPrograms = targets: lake2nix.mkPackage (
            ixccBuildArgs
            // {
              name = "ixcc-programs";
              prePatch = ''
                mkdir -p .lake
                cp -R ${ixccLib}/.lake/build .lake/build
                chmod -R +w .lake/build
              '';
              buildPhase = ''
                runHook preBuild
                lake -KciLeanLibDir=${lean}/lib/lean build ${pkgs.lib.escapeShellArgs targets}
                runHook postBuild
              '';
              installPhase = ''
                mkdir -p "$out"
                cp -R .lake/build/bin "$out/bin"
              '';
              postInstall = "";
              meta.description = "IxCC proof/grounding libraries and test/verification binaries";
            }
          );
        in
        {
          packages = {
            default = ixLib;
            ix = ixCLI;
            ixck = ixckCLI;
            ixcc = ixccLib;
            ixcc-cli = ixccCLI;
            ixcc-programs = ixccPrograms;
          };

          # The compiler's command line (`IxCC.Cli`): `nix run .#ixcc -- compile ...`.
          apps.ixcc = {
            type = "app";
            program = "${ixccCLI}/bin/ixcc";
            meta.description = "Compile an Ixon closure to an x86-64 ELF object";
          };

          # The Nix build is a compatibility check: the libraries, CLIs, proof/test
          # binaries, and dev shell build, and the dev shell tools run. The test
          # suites themselves run in CI (`.github/workflows/ci.yml` and `ixcc.yml`),
          # not inside the flake. IxCC's required checks are exposed as `ixcc-*`
          # (IxCC/nix/checks.nix); one of them runs IxCC's trust-ledger audit.
          checks = {
            ix-lib = ixLib;
            ix-cli = ixCLI;
            ixck-cli = ixckCLI;
            dev-shell = devShell;
            dev-shell-tools = devShellTools;
          }
          // pkgs.lib.mapAttrs' (name: check: pkgs.lib.nameValuePair "ixcc-${name}" check) ixccChecks;

          devShells.default = devShell;

          # The treefmt wrapper around `nixfmt`, so `nix fmt .` can take a
          # directory; bare `nixfmt` only accepts individual files.
          formatter = pkgs.nixfmt-tree;
        };
    };
}
