# IxCC's required Nix checks. ix's flake (`../flake.nix`) builds IxCC's
# packages (`ixccLib`, `ixccCLI`, and `mkPrograms`, which builds the ledger
# audit tools) and exposes each attribute of the body below as the flake check
# `ixcc-<name>`. The trust ledger's `required_checks` lists exactly these
# attribute names (`check-trusted-externs` compares the two), and
# `.github/workflows/nix.yml` requires the flake's evaluated `ixcc-*` set to
# equal it and builds every one. The ledger pins `.github/workflows/nix.yml`
# by hash (`integrity.repository_files`), and this file is under the ledger's
# integrity rule (`nix/**`).
{
  pkgs,
  lean,
  blake3-lean,
  # The ix workspace (the repository root, as a path).
  workspace,
  ixccLib,
  ixccCLI,
  # `targets: drv`: builds `targets` on `ixccLib`'s artifacts and installs
  # their executables.
  mkPrograms,
}: let
  root = workspace + "/IxCC";
  # Ledger audit and regression executables built on `ixccLib`'s artifacts.
  ledgerTools = mkPrograms [
    "check-trusted-externs"
    "check-tools-tests"
  ];
  # The trust ledger is the one record of what IxCC takes from the workspace:
  # the pure Lean dependency «ix-ck» (its directory and the import closure
  # whose every file it hashes), its proof-only closure, and the repository
  # files it audits.
  ledger = builtins.fromJSON (builtins.readFile (root + "/docs/trusted-externs.json"));
  ixCEntry = let
    entries = builtins.filter (entry: entry.lake_package == "«ix-ck»") ledger.lean_dependencies;
  in
    assert builtins.length entries == 1; builtins.head entries;
  ixCRoot = root + "/${ixCEntry.pins.workspace_path}";
  ixCSourceRoot = ixCRoot + "/${ixCEntry.source_dir}";
  ixCFiles = map (path: ixCSourceRoot + "/${path}") (builtins.attrNames ixCEntry.closure);
  ixCProofEntry = let
    entries = builtins.filter (entry: entry.lake_package == "«ix-ck»") (ledger.proof_only_dependencies or []);
  in
    assert builtins.length entries == 1; builtins.head entries;
  ixCProofFiles = map (path: ixCSourceRoot + "/${path}") ixCProofEntry.closure_files;
  repository = root + "/${ledger.policy.repository.root}";
  # The complete tracked IxCC tree, which the checks run against.
  auditSrc = pkgs.lib.fileset.toSource {
    inherit root;
    fileset = root;
  };
  # The workspace as the trust ledger audits it, with IxCC at its path: the
  # IxCC tree, «ix-ck»'s lakefile, recorded closure and proof-only closure, the
  # repository's flake.lock and lean-toolchain, the workflows the ledger scopes,
  # the repository files it pins and the repository-local actions they may use.
  ledgerWorkspace = pkgs.lib.fileset.toSource {
    root = workspace;
    fileset = pkgs.lib.fileset.unions ([
        root
        (ixCRoot + "/lakefile.lean")
        (repository + "/flake.lock")
        (repository + "/lean-toolchain")
        (pkgs.lib.fileset.maybeMissing (repository + "/.github/actions"))
      ]
      ++ ixCFiles
      ++ ixCProofFiles
      ++ map (path: repository + "/${path}") (ledger.policy.repository.workflows or [])
      ++ map (path: repository + "/${path}")
      (builtins.attrNames (ledger.integrity.repository_files or {})));
  };
  mkCheck = name: inputs: command:
    pkgs.runCommand "ixcc-${name}-check" {
      nativeBuildInputs = [pkgs.coreutils] ++ inputs;
      LEAN_SYSROOT = "${lean}";
    } ''
      set -euo pipefail
      cp -rs ${auditSrc} source
      chmod u+w source
      cd source
      mkdir -p .lake/build
      ln -s ${ledgerTools}/bin .lake/build/bin
      ${command}
      touch $out
    '';
in
  {
    # The production library and the command line.
    lib = ixccLib;
    cli = ixccCLI;

    # The ledger audits IxCC in its workspace: «ix-ck» at its recorded path
    # (`../IxCK`), the repository's flake.lock and the workflows it scopes.
    # The link audit reads the symbol tables of the shipped `ixcc` binary and
    # the ledger tool binaries and refuses the Blake3 package's native
    # backends. The tool tests run the audits' rejection paths on temporary
    # copies.
    trusted-extern-ledger = mkCheck "trusted-extern-ledger" [pkgs.binutils] ''
      ./.lake/build/bin/check-trusted-externs \
        --root ${ledgerWorkspace}/IxCC \
        --dependency-root Blake3=${blake3-lean.outPath} \
        --gmp-version ${pkgs.gmp.version}
      ./.lake/build/bin/check-trusted-externs --linked --nm ${pkgs.binutils}/bin/nm \
        ${ixccCLI}/bin/ixcc ./.lake/build/bin
      ./.lake/build/bin/check-tools-tests \
        --root ${ledgerWorkspace}/IxCC --blake3 ${blake3-lean.outPath}
    '';
  }
