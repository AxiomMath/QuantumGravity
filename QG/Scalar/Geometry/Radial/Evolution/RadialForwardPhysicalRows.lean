import QG.Scalar.Geometry.Radial.Evolution.RadialForwardPhysicalEnergy
import QG.Scalar.Geometry.Radial.Evolution.RadialForwardNorm
import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedRatePairAtOrder

/-! The principal coefficients and norm comparison in the actual radial
background at each signed date and at each order through six. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH
open private symmetricPrincipal symmetricPrincipal_isSymm symmetricPrincipal_coefficients
  from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedRatePairAtOrder

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private abbrev SpatialL2 := Lp ℝ 2 (volume : Measure Space3)

/-- The original frozen principal matrix on the ordered spatial rows. -/
def radialForwardPrincipal (A : QG.Canonical.BH.Continuation g J) (t : ℝ)
    {o : ℕ} (_hOrder : o ≤ 6) (k : Axis) (x : Space3) :
    Matrix (RadialEnergySlot o) (RadialEnergySlot o) ℝ :=
  symmetricPrincipal A t k x

/-- Actual projected, commuted ADM rows. The nonlinear remainder may
include the Taylor forcing. Its bound is common on the accepted slab. -/
structure RadialForwardRowsOn
    (A : QG.Canonical.BH.Continuation g J) (a T L : ℝ) {o : ℕ} (hOrder : o ≤ 6)
    (u : ℝ → Amp) (source : ℝ → ℝ) where
  state : ℝ → RadialEnergySlot o → SpatialL2
  rate : ℝ → RadialEnergySlot o → SpatialL2
  remainder : ℝ → RadialEnergySlot o → SpatialL2
  path : ∀ s ∈ Icc (-T) T, ∀ i,
    RadialForwardWeakSlope (fun t => state t i) (rate s i) s ∧
      ⇑(state s i) =ᵐ[volume] radialForwardProfile A (a+s) (u s) i
  spatial : ∀ s ∈ Icc (-T) T, ∀ i : RadialEnergySlot o,
    ContDiff ℝ 1 (radialForwardProfile A (a+s) (u s) i) ∧
      ∀ k, MemLp (partialD (radialForwardProfile A (a+s) (u s) i) k) 2 volume
  equation : ∀ s ∈ Icc (-T) T, ∀ i, ⇑(rate s i) =ᵐ[volume] fun x =>
    remainder s i x + ∑ k, ∑ j, radialForwardPrincipal A (a+s) hOrder k x i j *
      partialD (radialForwardProfile A (a+s) (u s) j) k x
  remainderBound : ∀ s ∈ Icc (-T) T,
    (∑ i, ‖remainder s i‖ ^ 2) ≤ L * (∑ i, ‖state s i‖ ^ 2) + L * source s

set_option maxHeartbeats 1500000 in
/-- The same constants apply on all signed subslabs of the actual launch,
at the physical order of the supplied remainder. -/
theorem radial_forward_energy_on_actual_background
    (A : QG.Canonical.BH.Continuation g J) (a T : ℝ) {o : ℕ} (hOrder : o ≤ 6)
    {L : ℝ} (hL : 0 ≤ L) :
    ∃ K ≥ (0 : ℝ), ∀ t ≤ T, ∀ u source,
      (∀ s ∈ Icc (-t) t, SmoothEnergy (u s)) →
      (∀ s ∈ Icc (-t) t, 0 ≤ source s) →
      ∀ R : RadialForwardRowsOn A a t L hOrder u source,
        RadialForwardEnergyOn o t K u (fun s => ∑ i, ‖R.state s i‖ ^ 2) source := by
  let I := Icc (a-T) (a+T)
  obtain ⟨μ, hμ, M, hM, hWeights⟩ := radial_principal_weight_margins_on_compact A (K := I) isCompact_Icc
  obtain ⟨B, _, N, hN, hCoefficients⟩ := symmetricPrincipal_coefficients A (K := I) isCompact_Icc o
  let m := μ * (2 / (2 : ℝ)^o)
  have hm : 0 < m := by dsimp only [m]; positivity
  let K := 1 + m⁻¹ + (M * 2) + 3 * (N * (Fintype.card (RadialEnergySlot o) : ℝ) ^ 2) + L
  refine ⟨K, by dsimp only [K]; positivity, fun t ht u source hSmooth hSource R => ?_⟩
  have hIn (s : ℝ) (hs : s ∈ Icc (-t) t) : a+s ∈ I :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  apply radial_forward_energy_of_symmetric_rows hm (mul_nonneg hM zero_le_two) hN hL
    u source (fun s => radialForwardPrincipal A (a+s) hOrder)
    (fun s => radialForwardProfile A (a+s) (u s)) R.state R.rate R.remainder hSource
  · intro s _ k x
    exact symmetricPrincipal_isSymm A (a+s) k x
  · intro s hs k i j
    exact hCoefficients (a+s) (hIn s hs) k i j
  · exact R.path
  · exact R.spatial
  · exact R.equation
  · exact R.remainderBound
  · intro s hs
    exact radial_forward_symmetrized_norm_comparison A (a+s) o (hSmooth s hs) hμ.le
      (hWeights (a+s) (hIn s hs)) (R.state s) (fun i => (R.path s hs i).2)

end QG.Scalar.Geometry.Dirichlet
