import QG.ScalarModel.LabGeometry
import QG.Geometry.Constraints.Sphere

/-! Volume III · The frame estimates are local. The equations, including on the changed
slice, and the asymptotic charges concern an actual smooth one-ended development. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Canonical
open ScalarModel

structure SmoothSlab (c : Constants) (Z : Development) (I : Set ℝ) : Prop where
  metric : ∀ p : Four, p.1 ∈ I → ∀ i j (k : ℕ), ContDiffAt ℝ k (fun y => Z.1 y i j) p
  scalar : ∀ p : Four, p.1 ∈ I → ∀ k : ℕ, ContDiffAt ℝ k Z.2 p
  signature : ∀ p : Four, p.1 ∈ I → (Z.1 p).IsSymm ∧
    (spatialBlock (Z.1 p)).PosDef ∧ (Z.1 p).det < 0
  equations : ∀ p : Four, p.1 ∈ I → fieldEq c Z.1 Z.2 p = 0

namespace Lab

/-- Spatial derivatives on a fixed slice. The constants can depend on
the slice, the profile and the scale. -/
def decays (k : ℕ) (u : Function3) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, ∀ r, bracket r ^ (n+k) * ‖iteratedFDeriv ℝ n u r‖ ≤ C

def sliceMetric (Z : Development) (t : ℝ) : Metric3 :=
  fun r => spatialBlock (Z.1 (t,r))

def sliceMomentum (c : Constants) (Z : Development) (t : ℝ) : Metric3 :=
  fun r => densitized c Z.1 (t,r)

/-- ADM energy and covariant translation fluxes with the sign convention of the Einstein
chart. -/
def EndCharge (c : Constants) (Z : Development) (t : ℝ) (p : Four) : Prop :=
  let h := sliceMetric Z t
  let P := sliceMomentum c Z t
  Tendsto (fun r => Geometry.surfaceFlux (Geometry.admVector h) r / c.gamma) atTop (𝓝 p.1) ∧
  ∀ i, Tendsto (fun r => -2 * Geometry.surfaceFlux (Geometry.momentumVector h P i) r)
    atTop (𝓝 (p.2 i))

theorem EndCharge.unique {c : Constants} {Z : Development} {t : ℝ} {p q : Four}
    (h : EndCharge c Z t p) (g : EndCharge c Z t q) : p = q := by
  refine Prod.ext (tendsto_nhds_unique h.1 g.1) ?_
  ext i
  exact tendsto_nhds_unique (h.2 i) (g.2 i)

/-- On each wait use one conserved four-vector. Wave compatibility
and the equations hold at both endpoints as well as in the interior. -/
structure Flight (c : Constants) (Z : Development) (I : Set ℝ) (p : Four) : Prop
    extends SmoothSlab c Z I where
  harmonic : ∀ y : Four, y.1 ∈ I → waveGauge Z.1 y
  endMetric : ∀ t ∈ I, ∀ i j, decays 1 (fun r => Z.1 (t,r) i j - flat4 i j)
  endMomentum : ∀ t ∈ I, ∀ i j, decays 2 (fun r => sliceMomentum c Z t r i j)
  matter : ∀ t ∈ I, decays 1 (fun r => Z.2 (t,r)) ∧ decays 2 (fun r => scalarPi Z (t,r))
  conserved : ∀ t ∈ I, EndCharge c Z t p

def flights (c : Constants) (S B δ t : ℝ) (Z Z' : Development) : Prop :=
  let b := weakScale S
  ∃ p q, Flight c Z (Set.Icc (-2) 5) p ∧ Flight c Z' (Set.Icc t 5) q ∧
    ‖p‖ ≤ B * b^2 ∧ ‖q‖ ≤ B * b^2 ∧ |q.1 - p.1| ≤ B * b^3 * S^δ

end Lab
end QG.Canonical
