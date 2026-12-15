"""Run from the root with lake env python3 Scripts/CheckIxckDifferential.py."""

import json
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

BIN = Path(".lake/build/bin")
# Each source is accepted by Lean. The expected IxCK status and distinguishing
# diagnostic are part of the corpus. A change in either direction requires review.
CASES = [
    ("Conversion", """
theorem sharedProof (p : Prop) (h k : p) : h = k := rfl
theorem unitLike (x y : Unit) : x = y := rfl
theorem headProof (p q : Prop) (x y : And p q) : x = y := rfl
theorem addNat : Nat.add 3 4 = 7 := rfl
""", 0, "ok", "host admission statement"),
    ("UserAxiom", "axiom extraNatural : Nat", 8, "unsupported",
     "HostCompatibility.extraNatural: decline non-standard axiom"),
    ("UnsafeData", "unsafe inductive NativeToken where\n  | make", 8, "unsupported",
     "HostCompatibility.NativeToken: decline reader: unsafe inductive"),
    ("Tier", "unsafe axiom token : Nat", 9, "tier-warning", "WARNING tier axiom"),
]


def run(*args, code=0, marker=""):
    result = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, timeout=120, check=False)
    if result.returncode != code or marker not in result.stdout:
        raise SystemExit(f"{args} expected exit {code} with {marker!r}, "
                         f"got {result.returncode}\n{result.stdout}")
    return result.stdout


def check(directory, name, body, expected, status, marker):
    source = directory / f"{name}.lean"
    artifact = source.with_suffix(".ixe")
    receipt = source.with_suffix(".ixhc")
    timings = source.with_suffix(".json")
    source.write_text(f"namespace HostCompatibility\n{body}\nend HostCompatibility\n")
    run("lean", "-DwarningAsError=true", source)
    run(BIN / "ix-compile", source, "--local", "--no-build", "--workers", "2",
        "--out", artifact)
    checker = (BIN / "ixck", "check", artifact, "--workers", "2")
    # The quiet path admits first. JSON requests declaration diagnostics first.
    run(*checker, code=expected, marker=marker)
    output = run(*checker, "--bench-out", timings, "--host-out", receipt,
                 code=expected, marker=marker)
    row = json.loads(timings.read_text())["env"]
    if (row["status"] != status or
            row["check-time"] + 0.002 < row["input-time"] + row["run-time"] or
            row["run-time"] + 0.002 < row["prepare-time"]):
        raise SystemExit(f"{name} inconsistent verdict or timing row {row}")
    if expected == 8:
        if receipt.exists():
            raise SystemExit(f"{name} issued a receipt for an unsupported input")
        run(*checker, "--allow-declined", code=8, marker="uncertified per-record verdict")
    else:
        match = re.search(r"host admission statement: ([a-f0-9]{64})\b", output)
        if not match:
            raise SystemExit(f"{name} missing receipt address")
        replay = run(BIN / "ixck", "verify-host", match[1], artifact,
                     "--statement-file", receipt, code=expected,
                     marker="published names not compared")
        if expected == 9:
            warning = re.search(r"WARNING tier axiom [a-f0-9]{64}\b", output)
            if not warning or warning[0] not in replay:
                raise SystemExit(f"{name} inconsistent tier warning on replay")
        # V2 always replays under independently supplied policy and limits.
        v2 = source.with_suffix(".v2.ixhc")
        issued = run(*checker, "--host-v2", "--host-out", v2,
                     code=expected, marker="IXHC v2, checker build")
        address = re.search(r"host admission statement: ([a-f0-9]{64})\b", issued)
        if not address or not v2.read_bytes().endswith(receipt.read_bytes()):
            raise SystemExit(f"{name} v2 omitted or changed the canonical v1 statement")
        verify = (BIN / "ixck", "verify-host", address[1], artifact, "--statement-file", v2)
        run(*verify, "--v2", "--workers", "2", code=expected, marker="admission replayed")
        run(*verify, code=3, marker="unsupported version")
        run(*verify, "--v2", "--workers", "3", code=3, marker="limits or pin policy differs")
    if name == "Conversion":
        run(*checker, "--allow-declined", code=4, marker="uncertified per-record verdict")
        run(*checker, "--max", "1", marker="uncertified per-record verdict")
    print(f"{name} passed Lean and gave the expected IxCK verdict {status}")


if __name__ == "__main__":
    with TemporaryDirectory(dir=".lake") as tmp:
        for case in CASES:
            check(Path(tmp), *case)
