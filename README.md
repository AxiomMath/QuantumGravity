[![Axiom Math](logo.svg)](https://axiommath.ai/)

# Mathematical construction of quantum theories of gravity with matter in four dimensions

This repository presents a research project by Promit Ghosal and Guillaume Remy, comprising an exposition manuscript, seven volumes of proofs and a Lean formalization of Theorems 1–10.

The results were obtained through a human–AI collaboration: the investigators, Promit Ghosal and Guillaume Remy, directed the research and made the mathematical judgments. AxiomProver generated the Lean formalization. The work was developed at Axiom Math.

## Reading Guide

Start with the [exposition manuscript](Exposition/main.pdf).

The following seven volumes contain the informal proofs.

* [Volume I · Foundations and continuum construction](Proofs/Volume-I/main.pdf) — Theorems 1–2, 2A and 2B
* [Volume II · Einstein dynamics and quantum scattering](Proofs/Volume-II/main.pdf) — Theorems 3–5, 5A and 5B
* [Volume III · Measurements, entanglement and holography](Proofs/Volume-III/main.pdf) — Theorems 6–10
* [Volume IV · Gravitational collapse and Hawking radiation](Proofs/Volume-IV/main.pdf) — Theorems 11–13
* [Volume V · Black-hole microstates and the return of information](Proofs/Volume-V/main.pdf) — Theorems 14–16
* [Volume VI · Quantum gravity and holography in an expanding universe](Proofs/Volume-VI/main.pdf) — Theorems 17–21
* [Volume VII · Quantum gravity and the Standard Model](Proofs/Volume-VII/main.pdf) — Theorems 22–26

## Dependencies

The Lean formalization depends on [Mathlib](https://github.com/leanprover-community/mathlib4).
The repository is licensed under the [Apache License 2.0](LICENSE). See [NOTICE](NOTICE) for attribution.

## Formal Challenge

[Theorems.lean](Theorems.lean) imports the ten proofs and a [joint construction](Theorems/JointConstruction.lean)
that realizes Theorems 3–10 in one system. The [Lean guide](Theorems/README.md) explains the statements
and their assumptions.

With [Elan](https://github.com/leanprover/elan) installed, build the library and check the statements and axioms.

```sh
lake exe cache get
lake build
lake env lean Verification/Axioms.lean
```

On Linux with Python 3 and bubblewrap, run the [comparator](Verification/README.md).

```sh
lake env python3 Verification/compare.py
```

Lean’s kernel replayed all eleven proofs. They use only `propext`, `Classical.choice` and `Quot.sound`.
