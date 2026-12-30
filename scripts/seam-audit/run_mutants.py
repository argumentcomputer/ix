#!/usr/bin/env python3
"""Non-destructive planted seam-mutant runner for Rust/C verification seams.

Copies the minimal Rust workspace (Cargo.toml, Cargo.lock, .cargo/, crates/,
vendor/) and scripts/fp-oracles/verify_x86_silicon_fp.c into a temporary
directory, applies the local offline multi-stark patch ONLY inside the temp
copy, runs baseline tests, then applies each planted seam mutant one at a
time (restoring the single file in `finally:`) and requires a 100% behavioral
kill rate (compile errors do NOT count as kills).

Leaves the live repository tree, Cargo.toml, and Cargo.lock completely
untouched at all times.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time


@dataclass(frozen=True)
class Mutant:
    mutant_id: str
    target: str  # relative path inside workspace
    description: str
    find: str
    replace: str
    kind: str  # "cargo" or "c_fp"
    cmd: tuple[str, ...]


MUTANTS: tuple[Mutant, ...] = (
    Mutant(
        mutant_id="common.version.minor_byte_06_to_05",
        target="crates/common/src/version.rs",
        description="Flip IxVersion::MINOR_CURRENT from 0x06 to 0x05",
        find="pub const MINOR_CURRENT: u8 = 0x06;",
        replace="pub const MINOR_CURRENT: u8 = 0x05;",
        kind="cargo",
        cmd=("cargo", "test", "--offline", "-p", "ix-common", "--lib", "--", "--test-threads=4"),
    ),
    Mutant(
        mutant_id="common.version.disable_dev_reject",
        target="crates/common/src/version.rs",
        description="Disable 0xFF.* dev-version rejection in validate_production",
        find="pub const fn validate_production(self) -> Result<Self, VersionError> {\n    if self.major == Self::MAJOR_DEV {\n      Err(VersionError::DevVersionRejected(self))\n    } else if self.major != Self::MAJOR_CURRENT {",
        replace="pub const fn validate_production(self) -> Result<Self, VersionError> {\n    if false && self.major == Self::MAJOR_DEV {\n      Err(VersionError::DevVersionRejected(self))\n    } else if self.major != Self::MAJOR_CURRENT {",
        kind="cargo",
        cmd=("cargo", "test", "--offline", "-p", "ix-common", "--lib", "--", "--test-threads=4"),
    ),
    Mutant(
        mutant_id="common.domain.skip_personal_tag",
        target="crates/common/src/domain.rs",
        description="Skip RFC 7693 personal domain tag in DomainTag::hash_bytes_with_salt",
        find="hash_with_salt_personal(salt, &self.personal(), input)",
        replace="hash_with_salt_personal(salt, &[0u8; 16], input)",
        kind="cargo",
        cmd=("cargo", "test", "--offline", "-p", "ixon", "--test", "v10_parity", "--", "--test-threads=4"),
    ),
    Mutant(
        mutant_id="common.b2m16.skip_leaf_digest_check",
        target="crates/common/src/b2m16.rs",
        description="Skip B2M16 leaf 64-byte digest comparison in verify_stream",
        find="if hash_leaf(&chunk_buf[..expected_len], start_chunk, is_root) != expected_cv {",
        replace="if false && hash_leaf(&chunk_buf[..expected_len], start_chunk, is_root) != expected_cv {",
        kind="cargo",
        cmd=("cargo", "test", "--offline", "-p", "ix-common", "--lib", "--", "--test-threads=4"),
    ),
    Mutant(
        mutant_id="common.b2m16.skip_node_digest_check",
        target="crates/common/src/b2m16.rs",
        description="Skip B2M16 internal node 64-byte digest comparison in verify_stream",
        find="if hash_node(&left_cv, &right_cv, is_root) != expected_cv {",
        replace="if false && hash_node(&left_cv, &right_cv, is_root) != expected_cv {",
        kind="cargo",
        cmd=("cargo", "test", "--offline", "-p", "ix-common", "--lib", "--", "--test-threads=4"),
    ),
    Mutant(
        mutant_id="common.b2m16.skip_outboard_header_trunc_check",
        target="crates/common/src/b2m16.rs",
        description="Disable E9 08 12-byte outboard header truncation check in parse_outboard_header",
        find="if outboard.len() < OUTBOARD_HEADER_SIZE {\n    return Err(B2m16Error::OutboardTruncated {",
        replace="if false && outboard.len() < OUTBOARD_HEADER_SIZE {\n    return Err(B2m16Error::OutboardTruncated {",
        kind="cargo",
        cmd=("cargo", "test", "--offline", "-p", "ixon", "--test", "v10_parity", "--", "--test-threads=4"),
    ),
    Mutant(
        mutant_id="ixon.tag_registry.disable_test_only_reject",
        target="crates/ixon/src/tag_registry.rs",
        description="Disable test-only F9 11 tag rejection in peek_header",
        find="if tag.is_test_only() && !allow_test_only {",
        replace="if false && tag.is_test_only() && !allow_test_only {",
        kind="cargo",
        cmd=("cargo", "test", "--offline", "-p", "ixon", "--test", "v10_parity", "--", "--test-threads=4"),
    ),
    Mutant(
        mutant_id="ixon.tag_registry.allow_deprecated_role_table",
        target="crates/ixon/src/tag_registry.rs",
        description="Disable deprecated migration-only E8 03 rejection in peek_header_production",
        find="if hdr.tag.is_deprecated_migration_only() {\n    return Err(HeaderError::DeprecatedMigrationOnlyTag(hdr.tag));\n  }",
        replace="if false && hdr.tag.is_deprecated_migration_only() {\n    return Err(HeaderError::DeprecatedMigrationOnlyTag(hdr.tag));\n  }",
        kind="cargo",
        cmd=("cargo", "test", "--offline", "-p", "ixon", "--test", "v10_parity", "--", "--test-threads=4"),
    ),
    Mutant(
        mutant_id="ixon.claim_v1.skip_retired_validator_check",
        target="crates/ixon/src/claim_v1.rs",
        description="Accept retired erased-lean-v1 validator ID in ClaimV1::get_scope_v1",
        find="if found == VALIDATOR_ERASED_LEAN_RETIRED {\n    return Err(\"ClaimV1: validator erased-lean-v1 is retired\".into());\n  }",
        replace="if found == VALIDATOR_ERASED_LEAN_RETIRED {\n    return Ok((ver, found));\n  }",
        kind="cargo",
        cmd=("cargo", "test", "--offline", "-p", "ixon", "--lib", "claim_v1", "--", "--test-threads=4"),
    ),
    Mutant(
        mutant_id="ixon.claim_v1.skip_trailing_byte_check",
        target="crates/ixon/src/claim_v1.rs",
        description="Disable trailing-byte rejection in ClaimV1::from_bytes_v1",
        find="let claim = Self::get_v1(&mut cursor, max_minor)?;\n    if !cursor.is_empty() {",
        replace="let claim = Self::get_v1(&mut cursor, max_minor)?;\n    if false && !cursor.is_empty() {",
        kind="cargo",
        cmd=("cargo", "test", "--offline", "-p", "ixon", "--lib", "claim_v1", "--", "--test-threads=4"),
    ),
    Mutant(
        mutant_id="ixon.tensor_blob.skip_canonical_qnan_flag",
        target="crates/ixon/src/tensor_blob.rs",
        description="Disable mandatory FLAG_CANONICAL_QNAN_ONLY check in TensorBlobV1::decode",
        find="if (flags & FLAG_CANONICAL_QNAN_ONLY) == 0 {\n      return Err(TensorBlobError::MissingCanonicalQNaNFlag);\n    }",
        replace="if false && (flags & FLAG_CANONICAL_QNAN_ONLY) == 0 {\n      return Err(TensorBlobError::MissingCanonicalQNaNFlag);\n    }",
        kind="cargo",
        cmd=("cargo", "test", "--offline", "-p", "ixon", "--lib", "tensor_blob", "--", "--test-threads=4"),
    ),
    Mutant(
        mutant_id="aiur.ixon.skip_trailing_bytes_check",
        target="crates/aiur/src/ixon.rs",
        description="Disable trailing-byte rejection in aiur::ixon::Reader::finish",
        find="pub fn finish(self) -> Result<(), String> {\n    if self.remaining() == 0 {",
        replace="pub fn finish(self) -> Result<(), String> {\n    if true || self.remaining() == 0 {",
        kind="cargo",
        cmd=("cargo", "test", "--offline", "-p", "aiur", "--lib", "ixon::tests", "--", "--test-threads=4"),
    ),
    Mutant(
        mutant_id="aiur.ffi.flip_error_response_tag",
        target="crates/aiur/src/ffi.rs",
        description="Flip FFI error response framing tag from 0 (Err) to 1 (Ok)",
        find="Ok(Err(error)) => {\n      w.u8(0);\n      w.str(&error);\n    },",
        replace="Ok(Err(error)) => {\n      w.u8(1);\n      w.str(&error);\n    },",
        kind="cargo",
        cmd=("cargo", "test", "--offline", "-p", "aiur", "--lib", "ffi::tests", "--", "--test-threads=4"),
    ),
    Mutant(
        mutant_id="stark_key.admission.bypass_pinning_gate",
        target="crates/stark-key/src/admission.rs",
        description="Bypass pinning_ok && main_width_ok in Admission::accepted",
        find="if self.pinned {\n        self.pinning_ok && self.main_width_ok\n      } else {",
        replace="if self.pinned {\n        true\n      } else {",
        kind="cargo",
        cmd=("cargo", "test", "--offline", "-p", "stark-key", "--lib", "--", "--test-threads=4"),
    ),
    Mutant(
        mutant_id="fp.silicon.break_mxcsr_0x1f80_to_0x9fc0",
        target="scripts/fp-oracles/verify_x86_silicon_fp.c",
        description="Break MXCSR constant from 0x1F80 to 0x9FC0 (enables FTZ+DAZ)",
        find="#define MXCSR_CANONICAL 0x1F80u",
        replace="#define MXCSR_CANONICAL 0x9FC0u",
        kind="c_fp",
        cmd=(),
    ),
)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def detect_multi_stark(repo: Path, override: str | None) -> Path:
    if override:
        p = Path(override)
        if not p.is_dir():
            raise FileNotFoundError(f"multi-stark path does not exist: {p}")
        return p.resolve()
    candidates = [
        repo.parent / "certifri-0.6-whir" / "multi-stark",
        repo.parent / "CertiFRI" / "multi-stark",
    ]
    for c in candidates:
        if c.is_dir():
            return c.resolve()
    raise FileNotFoundError(
        "could not locate offline multi-stark checkout; pass --multi-stark-path"
    )


def patch_temp_cargo_toml(cargo_toml: Path, multi_stark_path: Path) -> None:
    text = cargo_toml.read_text(encoding="utf-8")
    target = f'multi-stark = {{ path = "{multi_stark_path}" }}'
    pat_dep = re.compile(
        r'^multi-stark\s*=\s*\{\s*git\s*=\s*"https://github\.com/argumentcomputer/CertiFRI\.git"[^}]*\}$',
        re.MULTILINE,
    )
    new_text, n_dep = pat_dep.subn(target, text)
    if n_dep != 1:
        raise RuntimeError(f"expected 1 CertiFRI git dep line in Cargo.toml, replaced {n_dep}")
    pat_patch = re.compile(
        r'^multi-stark\s*=\s*\{\s*path\s*=\s*"\.\./CertiFRI/multi-stark"\s*\}$',
        re.MULTILINE,
    )
    new_text, _ = pat_patch.subn(target, new_text)
    cargo_toml.write_text(new_text, encoding="utf-8")


def write_text_fresh(path: Path, text: str) -> None:
    """Write text and advance mtime strictly past prior value so Cargo never reuses a stale artifact."""
    prev_ns = path.stat().st_mtime_ns if path.exists() else 0
    path.write_text(text, encoding="utf-8")
    now_ns = time.time_ns()
    target_ns = max(now_ns, prev_ns + 10_000_000)  # +10ms guarantees coarse-FS inequality
    os.utime(path, ns=(target_ns, target_ns))


def touch_fresh(path: Path) -> None:
    if path.exists():
        prev_ns = path.stat().st_mtime_ns
        target_ns = max(time.time_ns(), prev_ns + 10_000_000)
        os.utime(path, ns=(target_ns, target_ns))


def copy_workspace(repo: Path, dst: Path) -> None:
    for item in ("Cargo.toml", "Cargo.lock", ".cargo", "crates", "vendor", "Tests/Fixtures", "Ix/Aiur/Parameters.lean"):
        src = repo / item
        if not src.exists():
            continue
        out = dst / item
        out.parent.mkdir(parents=True, exist_ok=True)
        if src.is_dir():
            shutil.copytree(
                src,
                out,
                ignore=shutil.ignore_patterns("target", ".git"),
            )
        else:
            shutil.copy2(src, out)
    fp_dst = dst / "scripts" / "fp-oracles"
    fp_dst.mkdir(parents=True, exist_ok=True)
    shutil.copy2(
        repo / "scripts" / "fp-oracles" / "verify_x86_silicon_fp.c",
        fp_dst / "verify_x86_silicon_fp.c",
    )
    # Ensure reused --target-dir never keeps a previously mutated binary.
    for rel in {m.target for m in MUTANTS}:
        touch_fresh(dst / rel)


def run_c_fp(work: Path, cc: str, bin_path: Path, timeout: int) -> subprocess.CompletedProcess[str]:
    src = work / "scripts" / "fp-oracles" / "verify_x86_silicon_fp.c"
    comp = subprocess.run(
        [
            cc, "-O2", "-std=c11", "-mfma", "-mavx2", "-mavx512f",
            "-fno-fast-math", "-ffp-contract=off", "-Wall", "-Wextra", "-Werror",
            str(src), "-o", str(bin_path),
        ],
        cwd=work,
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    if comp.returncode != 0:
        return comp
    return subprocess.run(
        [str(bin_path)],
        cwd=work,
        capture_output=True,
        text=True,
        timeout=timeout,
    )


def classify_kill(kind: str, proc: subprocess.CompletedProcess[str]) -> str:
    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    if proc.returncode == 0:
        return "SURVIVED"
    if kind == "cargo":
        if "test result: FAILED" in combined or "panicked at" in combined:
            return "KILLED"
        if "error[E" in combined or "could not compile" in combined:
            return "COMPILE_ERROR"
        return "KILLED_OTHER"
    if "FAIL " in combined and "silicon_fp_summary" in combined:
        return "KILLED"
    return "COMPILE_ERROR"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument("--multi-stark-path", default=os.environ.get("MULTI_STARK_PATH"))
    parser.add_argument("--cc", default=os.environ.get("CC", "gcc"))
    parser.add_argument("--target-dir", type=Path, default=None)
    parser.add_argument("--timeout", type=int, default=300)
    parser.add_argument("--json", type=Path, default=None)
    parser.add_argument("--keep-tmp", action="store_true")
    args = parser.parse_args(argv)

    repo = args.repo.resolve()
    cargo_sha_before = sha256_file(repo / "Cargo.toml")
    lock_sha_before = sha256_file(repo / "Cargo.lock")
    multi_stark = detect_multi_stark(repo, args.multi_stark_path)

    tmp_root = Path(tempfile.mkdtemp(prefix="ix-seam-mutants-"))
    work = tmp_root / "ws"
    work.mkdir()
    target_dir = args.target_dir or (tmp_root / "target")
    env = os.environ.copy()
    env["CARGO_TARGET_DIR"] = str(target_dir)
    env["PATH"] = f"{Path.home() / '.cargo' / 'bin'}:{env.get('PATH', '')}"

    results: list[dict] = []
    try:
        print(f"INFO: copying minimal workspace to {work} (multi-stark={multi_stark})")
        copy_workspace(repo, work)
        patch_temp_cargo_toml(work / "Cargo.toml", multi_stark)

        # Baseline verification on unmutated temp copy.
        baseline_cmds = [
            ("cargo", ("cargo", "test", "--offline", "-p", "ix-common", "--lib", "--", "--test-threads=4")),
            ("cargo", ("cargo", "test", "--offline", "-p", "ixon", "--lib", "claim_v1", "--", "--test-threads=4")),
            ("cargo", ("cargo", "test", "--offline", "-p", "ixon", "--lib", "tensor_blob", "--", "--test-threads=4")),
            ("cargo", ("cargo", "test", "--offline", "-p", "ixon", "--test", "v10_parity", "--", "--test-threads=4")),
            ("cargo", ("cargo", "test", "--offline", "-p", "aiur", "--lib", "ixon::tests", "--", "--test-threads=4")),
            ("cargo", ("cargo", "test", "--offline", "-p", "aiur", "--lib", "ffi::tests", "--", "--test-threads=4")),
            ("cargo", ("cargo", "test", "--offline", "-p", "stark-key", "--lib", "--", "--test-threads=4")),
        ]
        for _, cmd in baseline_cmds:
            p = subprocess.run(cmd, cwd=work, env=env, capture_output=True, text=True, timeout=args.timeout)
            if p.returncode != 0:
                sys.stderr.write(f"BASELINE FAILED: {' '.join(cmd)}\n{p.stdout}\n{p.stderr}\n")
                return 1
        c_bin = tmp_root / "verify_x86_silicon_fp"
        p_c = run_c_fp(work, args.cc, c_bin, args.timeout)
        if p_c.returncode != 0:
            sys.stderr.write(f"BASELINE C FP FAILED:\n{p_c.stdout}\n{p_c.stderr}\n")
            return 1
        print("INFO: all baseline suites PASSED")

        for m in MUTANTS:
            t0 = time.monotonic()
            fpath = work / m.target
            orig = fpath.read_text(encoding="utf-8")
            count = orig.count(m.find)
            if count != 1:
                raise RuntimeError(
                    f"mutant {m.mutant_id}: expected exactly 1 match in {m.target}, found {count}"
                )
            try:
                write_text_fresh(fpath, orig.replace(m.find, m.replace, 1))
                if m.kind == "cargo":
                    proc = subprocess.run(
                        m.cmd, cwd=work, env=env, capture_output=True, text=True, timeout=args.timeout
                    )
                else:
                    proc = run_c_fp(work, args.cc, c_bin, args.timeout)
                status = classify_kill(m.kind, proc)
            finally:
                write_text_fresh(fpath, orig)
            elapsed = round(time.monotonic() - t0, 3)
            print(f"[{status:13s}] {m.mutant_id} ({elapsed:.2f}s) - {m.description}")
            results.append({
                "id": m.mutant_id,
                "target": m.target,
                "description": m.description,
                "status": status,
                "returncode": proc.returncode,
                "elapsed_sec": elapsed,
            })
            if status == "COMPILE_ERROR":
                sys.stderr.write(f"  compile error stderr:\n{proc.stderr[-1000:]}\n")
    finally:
        if not args.keep_tmp:
            shutil.rmtree(tmp_root, ignore_errors=True)

    # Confirm live workspace Cargo files were never touched.
    assert sha256_file(repo / "Cargo.toml") == cargo_sha_before, "Cargo.toml changed!"
    assert sha256_file(repo / "Cargo.lock") == lock_sha_before, "Cargo.lock changed!"

    killed = sum(1 for r in results if r["status"] == "KILLED")
    total = len(results)
    summary = {
        "total": total,
        "killed": killed,
        "survived": sum(1 for r in results if r["status"] == "SURVIVED"),
        "compile_errors": sum(1 for r in results if r["status"] == "COMPILE_ERROR"),
        "kill_rate_pct": round(100.0 * killed / total, 2) if total else 0.0,
        "mutants": results,
    }
    print(f"MUTANT_SUMMARY killed={killed}/{total} ({summary['kill_rate_pct']}%) "
          f"survived={summary['survived']} compile_errors={summary['compile_errors']}")
    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return 0 if (killed == total and total > 0) else 1


if __name__ == "__main__":
    sys.exit(main())
