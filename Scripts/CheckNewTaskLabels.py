"""Prevent additions of private task references while older comments are reviewed."""

import re
import subprocess
import sys


LABEL = re.compile(r"\btasks?\s+#\d+", re.IGNORECASE)

# Paths whose task references may not be reworded yet. The source text of
# IxCK/Kernel/PropWhen.lean, comments included, is part of the pinned IxVM-C
# closure: its olean carries the text, and closure_blake3 in
# tools/ixvm-c.pin.json binds it. Its labels are to be reworded at the next pin
# cascade, together with the new pin.
EXEMPT = frozenset({"IxCK/Kernel/PropWhen.lean"})


def additions(diff, exempt=EXEMPT):
    path = ""
    in_hunk = False
    number = 0
    for line in diff:
        if line.startswith("diff --git "):
            in_hunk = False
        elif line.startswith("+++ ") and not in_hunk:
            path = line[4:].removeprefix("b/")
        elif line.startswith("@@ "):
            number = int(line.split()[2].split(",")[0])
            in_hunk = True
        elif in_hunk and line.startswith("+"):
            if path not in exempt and LABEL.search(line[1:]):
                yield path, number
            number += 1
        elif in_hunk and line.startswith(" "):
            number += 1


def self_test():
    diff = """diff --git a/A.lean b/A.lean
--- a/A.lean
+++ b/A.lean
@@ -4 +4,4 @@
--- task #11
+-- Task #50
+-- tasks #1 and #2
+-- subtasks #2
+-- rank #1
@@ -21,0 +25 @@
+-- task #3
"""
    if list(additions(diff.splitlines())) != [("A.lean", n) for n in [4, 5, 25]]:
        raise SystemExit("Task reference scanner control failed")
    exempt_diff = """diff --git a/Ex/Pinned.lean b/Ex/Pinned.lean
--- a/Ex/Pinned.lean
+++ b/Ex/Pinned.lean
@@ -0,0 +1,2 @@
+-- task #7
+-- tasks #8 and #9
diff --git a/Ex/Other.lean b/Ex/Other.lean
--- a/Ex/Other.lean
+++ b/Ex/Other.lean
@@ -0,0 +1,2 @@
+-- plain line
+-- task #7
"""
    found = list(additions(exempt_diff.splitlines(), frozenset({"Ex/Pinned.lean"})))
    if found != [("Ex/Other.lean", 2)]:
        raise SystemExit("Task reference exemption control failed")


def main(base):
    self_test()
    if not re.fullmatch("[0-9a-f]{40}", base):
        raise SystemExit("Expected a full base commit SHA")
    diff = subprocess.check_output(
        ["git", "-c", "diff.renameLimit=0", "diff", "--no-color", "--no-ext-diff", "--no-textconv",
         "--unified=0", base, "HEAD", "--", "*.lean", "*.rs", "*.md"],
        text=True, errors="replace")
    failures = list(additions(diff.splitlines()))
    for path, line in failures:
        print(f"{path}:{line} explain the reason instead of citing a private task", file=sys.stderr)
    return int(bool(failures))


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
