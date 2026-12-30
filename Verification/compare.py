"""Compare the public proofs with the specifications in Axioms.lean."""

import json
import os
from pathlib import Path
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
CONFIG = HERE / "comparator.json"

# Kernel primitives and quotient constants required by the pinned Lake comparator.
BUILTINS = """
Quot Quot.mk Quot.lift Quot.ind
Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
String.ofList Char.ofNat List eagerReduce Nat String String.mk Char
optParam autoParam semiOutParam outParam
""".split()

HEADER = """import QG.Canonical.Gate
import QG.Canonical.RadialAssignment
import QG.Canonical.Returns
import QG.Canonical.Stations
import QG.Canonical.Timing

set_option autoImplicit false

open QG QG.ScalarModel
"""


def challenge(names):
    source = (HERE / "Axioms.lean").read_text(encoding="utf-8")
    _, statements = source.split("\nverify_theorems\n")
    first, *checks = statements.split("#verify ")
    if first.strip() or [check.split()[0] for check in checks] != names:
        raise SystemExit("The specifications and comparator targets disagree.")
    return HEADER + "".join(f"\ntheorem {check.strip()} := by sorry\n" for check in checks)


def main():
    config = json.loads(CONFIG.read_text(encoding="utf-8"))
    names = config["theorem_names"]
    axioms = config["permitted_axioms"]
    if len(names) != 11 or axioms != ["propext", "Classical.choice", "Quot.sound"]:
        raise SystemExit("Expected eleven targets and the standard three axioms.")

    build = HERE.parent / "build"
    build.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=build) as temporary:
        root = Path(temporary)
        module = config["challenge_module"]
        reference = root / f"{module}.lean"
        reference.write_text(challenge(names), encoding="utf-8")
        subprocess.run(["lean", "-R", root, "-o", reference.with_suffix(".olean"), reference],
                       check=True)

        # Only the reference exporter can import the temporary declarations.
        env = dict(os.environ, LEAN_ABORT_ON_PANIC="1")
        env["LEAN_PATH"] = temporary + os.pathsep + env["LEAN_PATH"]
        export = root / "statements.ndjson"
        with export.open("wb") as target:
            subprocess.run(["leanexport", module, "--", *BUILTINS, *names, *axioms],
                           env=env, stdout=target, check=True)
        result = subprocess.run(["lake", "comparator", "--config", CONFIG,
                                 "--challenge-from-export", export])
        raise SystemExit(result.returncode)


if __name__ == "__main__":
    main()
