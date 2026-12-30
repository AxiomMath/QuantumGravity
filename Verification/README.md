# Verifying the theorems

From the repository root with [Elan](https://github.com/leanprover/elan) installed, use the toolchain and dependency revisions in this checkout.

```sh
lake exe cache get
lake build
lake env lean Verification/Axioms.lean
```

The last command requires all ten numbered theorems and `QG.Theorems.threeToTen`. It checks their full types against the specifications in [Axioms.lean](Axioms.lean), including the five shared witnesses in the joint conclusion.

For each theorem the check follows the types and bodies of its dependencies in the kernel environment, including inductive families, constructors and recursor rules. It prints the axioms it finds and fails on any axiom outside `propext`, `Classical.choice` and `Quot.sound`.

## Comparing statements and replaying proofs

After the build, run the following on Linux with Python 3 and working [bubblewrap](https://github.com/containers/bubblewrap) namespaces.

```sh
lake env python3 Verification/compare.py
```

The script elaborates the same specifications in a separate module that imports the mathematical definitions. Expect eleven `sorry` warnings from the temporary reference theorems. Only the reference exporter sees their directory on its import path. The library and its proofs build independently.

Lake’s comparator exports the proofs from `Theorems`, compares the named statements and their defining dependencies, checks the axiom list and replays the exported proof dependencies with Lean’s kernel. The [configuration](comparator.json) lists all eleven targets. They share many dependencies, so the script checks them together. Allow additional memory, temporary disk space and time for the export and replay.

Both checks use the mathematical definitions in this checkout. Assessing how those definitions represent the written statements requires reading the definitions and their hypotheses.
