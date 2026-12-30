# Theorems 1–10 in Lean

The library contains eleven formal proofs. The ten numbered statements correspond to results in Volumes I–III. The eleventh, [threeToTen](JointConstruction.lean#L10), shows that one system satisfies the conclusions of Theorems 3–10 simultaneously.

Use `import Theorems` to bring all eleven declarations into scope under `QG.Theorems`. Theorem 1 holds for every $\hbar>0$. The other ten declarations take arbitrary $G,\hbar>0$. [Constants](../QG/ScalarModel/ClassicalChart.lean#L10) · [Verification](../Verification/README.md) · [Exact types and axioms](../Verification/Axioms.lean)

The tables pair each Lean statement with its defining predicate and the local theorem number in the proof volume.

## Volume I · Continuum limits

| Lean statement | Book | What the definition says |
| --- | --- | --- |
| [1 · Recognition](VolumeI/Theorem1.lean#L8) | 2.2 | [Criterion](../QG/ScalarModel/Recognition.lean#L148) characterizes when a continuum limit exists with freely chosen identifications and consistent global normal instruments. The four tests concern vacuum correlations, the vacuum and fields, the energy form and translations with joint energy and momentum in the future cone. |
| [2 · Existence](VolumeI/Theorem2.lean#L8) | 7.10 | [Elementary](../QG/ScalarModel/Realization.lean#L154) constructs an Einstein–scalar example with free spectral data, identity particle comparisons and an inequivalent representation of the labelled Weyl operators. |

In Theorem 1, equality of the vacuum correlations for all sequences of field displacements and waits determines a unique unitary matching those operations and the vacuum. Matching translations also requires equality of the extended kernels. [Four tests](../QG/ScalarModel/KernelTests.lean#L99) · [Uniqueness](../QG/ScalarModel/Recognition.lean#L143)

Theorem 2 uses the same identifications in two limits. At fixed mode counts and shapes, one may first take the Taylor degree to infinity. The scalar and gravitational mode counts can then grow independently. The construction also allows sufficiently large finite degrees as the counts grow, uniformly over the specified ranges of mode shapes and confinement strengths. [Fixed counts](../QG/ScalarModel/WordFit.lean#L103) · [Simultaneous limit](../QG/ScalarModel/WordFit.lean#L129)

## Volume II · Dynamics and scattering

| Lean statement | Book | What the definition says |
| --- | --- | --- |
| [3 · Einstein limit](VolumeII/Theorem3.lean#L10) | II.3.2 | [EinsteinLimit](../QG/Canonical/Evolution.lean#L321) tracks nonlinear motion and quantum fluctuations along regular histories, including signed waits and restarts. The fluctuations are centred at the actual mean at each scale. |
| [4 · Radiation](VolumeII/Theorem4.lean#L10) | II.4.2 | [Radiation](../QG/Canonical/Returns.lean#L34) describes what remains after subtracting free propagation. The scale $Lb^2$, with dilation $L$ and incident amplitude $b$, separates the many-quantum and finite-count regimes. |
| [5 · Scattering](VolumeII/Theorem5.lean#L10) | II.7.2 | [Scattering](../QG/Canonical/Scattering.lean#L93) includes unitary scattering, clustering, amplitudes in both directions between two scalars and three gravitons, and the forward production probability. |

For **both normalized probabilities on the same packets**, use `ScatteringWith true` in `threeToTen`. For the specified matched packets, both probabilities have leading term $a^6 C_5^2$ with $C_5>0$ as the momentum scale $a$ tends to zero. This holds at stationarity and at independent preparation and detection times satisfying $a\min(-t_-,t_+)\to\infty$. The auxiliary pair interaction has its own realization. [ScatteringWith](../QG/Canonical/Scattering.lean#L85) · [BothProbabilities](../QG/Canonical/Scattering.lean#L35) · [Pair comparison](../QG/Canonical/PairFit.lean#L31)

## Volume III · Measurements

| Lean statement | Book | What the definition says |
| --- | --- | --- |
| [6 · Communication](VolumeIII/Theorem6.lean#L9) | 12.1 | [Laboratory](../QG/Canonical/Timing.lean#L169) tests communication in a gravitating apparatus. With acceptance and writing enabled, both programmes transmit at the late windows. At the early windows the through programme transmits, while the primary receiver’s specified readings become independent of the input in the limit. A disabled inlet returns the input coherently. |
| [7 · Entanglement](VolumeIII/Theorem7.lean#L10) | 16.2 | [Entanglement](../QG/Canonical/Gate.lean#L173) describes a gravitational phase gate on two path qubits. The Bell witness tends to $-1$ when failures score zero. |
| [8 · Entropy and area](VolumeIII/Theorem8.lean#L10) | 37.1 | [AreaSlope](../QG/Canonical/Faces.lean#L160) gives the sharp limiting coefficient $1/(4G\hbar)$ for entropy gain per mean area loss in the specified rare-use experiment in a thinning outer layer. |
| [9 · Boundary recovery](VolumeIII/Theorem9.lean#L10) | 55.1 | [Boundary](../QG/Canonical/Stations.lean#L979) gives a five-station network. Any three shares recover the quantum message with vanishing error. Information leakage to any two stations tends to zero. |
| [10 · Geometric survey](VolumeIII/Theorem10.lean#L10) | 57.1 | [Pilot](../QG/Canonical/Stations.lean#L1035) estimates two geometric parameters on the occupied network with root mean square error $O(N^{-4})$ and controls the reconstructed fields on compact regular interiors. |

**Access to the apparatus.** The formal tests assume the specified equipment and access. The joint Lean statement permits an empty set of grants. Volume III gives the separate operating rule that determines which requests the apparatus grants on the histories it reaches. [Volume III, §63](../Proofs/Volume-III/main.pdf#page=281)

**Calibration.** Theorem 10 allows a prescribed $G'\ge G/2$ within $N^{-4}$ of $G$. For independent measurements of $G$ on fresh copies, apply `measuredSurveyOnRegistration` with `pilotOnRegistration` on the same schedule. The proof of `Pilot.boundary` uses the surveyed network and prior for recovery. [pilotOnRegistration](../QG/Scalar/Measurements/Stations/Theorem10.lean#L20) · [measuredSurveyOnRegistration](../QG/Scalar/Measurements/Stations/Theorem10.lean#L34) · [Pilot.boundary](../QG/Canonical/Stations.lean#L1040)

## One realization for Theorems 3–10 · III 62.1

Theorems 3–10 individually assert existence. Applying the corresponding written arguments to a prescribed system requires checking the hypotheses for that system. To combine experiments, use [threeToTen](JointConstruction.lean#L10) once. It fixes one realization, field, factor assignment, solved background and tangent map before stating all 17 conclusions. For the signed derivative of the motion on the surveyed network, use the trajectory result for that same choice. [Joint proof](../QG/Scalar/Measurements/Stations/Theorem10.lean#L46) · [Registered dynamics](../QG/Scalar/Measurements/Stations/Theorem9.lean#L51) · [Linearization](../QG/Canonical/Evolution.lean#L90)

Theorems 11–26 and supplements 2A, 2B, 5A and 5B have written proofs. Each supplement has its own construction. Theorem 16 fixes an enlarged realization for Theorems 1–15, including collapse and information recovery. [Volume V, Theorem 13.1](../Proofs/Volume-V/main.pdf#page=365)
