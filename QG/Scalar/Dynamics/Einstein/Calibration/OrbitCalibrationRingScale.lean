import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationRings

/-! Almost-everywhere invariance and real homogeneity of the restricted
calibration ring masses. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering.ParticleCalibration
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

private theorem orbit_ring_indicator_congr {S : Set Space3} {x y : Amp} (h : x =ᵐ[volume] y) :
    normAmp (S.indicator x) = normAmp (S.indicator y) := by
  have hCut : S.indicator x =ᵐ[volume] S.indicator y := by
    filter_upwards [h] with p hp
    by_cases hS : p ∈ S <;> simp [hS, hp]
  simp only [normAmp, realFrame_pair_congr hCut hCut]

theorem orbit_anchor_mass_congr (j : ℕ) {x y : Amp} (h : x =ᵐ[volume] y) :
    orbitAnchorMass j x = orbitAnchorMass j y := by
  unfold orbitAnchorMass
  exact Finset.sum_congr rfl fun t _ => by rw [orbit_ring_indicator_congr h]

theorem orbit_third_mass_congr (j : ℕ) {x y : Amp} (h : x =ᵐ[volume] y) :
    orbitThirdMass j x = orbitThirdMass j y := by
  unfold orbitThirdMass
  exact Finset.sum_congr rfl fun t _ => by rw [orbit_ring_indicator_congr h]

private theorem orbit_ring_indicator_smul {S : Set Space3} (hS : MeasurableSet S)
    (a : ℝ) {x : Amp} (hx : Amplitude x) :
    normAmp (S.indicator (a • x)) = |a| * normAmp (S.indicator x) := by
  change normAmp (S.indicator (fun p => a • x p)) = _
  rw [Set.indicator_const_smul S a x]
  exact normAmp_real_smul a (amplitude_indicator hx hS)

theorem orbit_anchor_mass_smul (j : ℕ) (a : ℝ) {x : Amp} (hx : Amplitude x) :
    orbitAnchorMass j (a • x) = |a| * orbitAnchorMass j x := by
  unfold orbitAnchorMass
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : responseCalibrationRingIndex t ∈ responseCalibrationAnchorRings
  · simp only [ite_eq_left ht, orbit_ring_indicator_smul (annulus_measurable t) a hx]
  · simp only [ite_eq_right ht, mul_zero]

theorem orbit_third_mass_smul (j : ℕ) (a : ℝ) {x : Amp} (hx : Amplitude x) :
    orbitThirdMass j (a • x) = |a| * orbitThirdMass j x := by
  unfold orbitThirdMass
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : responseCalibrationRingIndex t ∈ responseCalibrationThirdRings j
  · simp only [ite_eq_left ht, orbit_ring_indicator_smul (annulus_measurable t) a hx]
    exact mul_left_comm _ _ _
  · simp only [ite_eq_right ht, mul_zero]

end QG.Scalar.Dynamics.Einstein
