import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationOverlap
import QG.Scalar.Geometry.Flow.ScaleLimit

/-! Order-`k` high-frequency multipliers on the calibration rings. -/

noncomputable section

open Set
open scoped BigOperators Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering.ParticleCalibration
open private physicalAnchorAnnulus physical_anchor_annulus_measurable orbit_anchor_annulus_transport
  from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationOverlap
open private orbit_calibration_radius_le_one from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationRings
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem weighted_ring_indicator_le {S : Set Space3} (hS : MeasurableSet S)
    {z w : Amp} (hz : Amplitude z) (hw : Amplitude w) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hPoint : ∀ p ∈ S, ∀ i : Component, a * ‖z p i‖ ≤ b * ‖w p i‖) :
    a * normAmp (S.indicator z) ≤ b * normAmp (S.indicator w) := by
  have hZ := amplitude_indicator hz hS
  have hW := amplitude_indicator hw hS
  have hA := normAmp_real_smul a hZ
  have hB := normAmp_real_smul b hW
  rw [abs_of_nonneg ha] at hA
  rw [abs_of_nonneg hb] at hB
  rw [← hA, ← hB]
  refine normAmp_le_of_component_le (Fields.line_valid hZ a) (Fields.line_valid hW b) fun p i => ?_
  by_cases hp : p ∈ S
  · simpa only [Pi.smul_apply, Set.indicator_of_mem hp, Complex.real_smul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] using hPoint p hp i
  · simp only [Pi.smul_apply, Set.indicator_of_notMem hp, Pi.zero_apply, smul_zero, norm_zero, le_refl]

private theorem weighted_ring_multiplier_le (k : ℕ) {j : ℕ} (t : Index j) (ht : radius t ≤ 1)
    {B : ℝ} (hB : 0 < B) {m : Space3 → ℝ} {z : Amp}
    (hz : Amplitude z) (hmz : Amplitude (weightAmp m z))
    (hm : ∀ p, |m p| ≤ ‖p‖ * bracket (B • p)^k) :
    normAmp ((annulus t).indicator (weightAmp m z)) ≤
      (2 * (2 : ℝ)^k * (1 + B)^k) * normAmp ((annulus t).indicator z) := by
  rw [← one_mul (normAmp ((annulus t).indicator (weightAmp m z)))]
  refine weighted_ring_indicator_le (annulus_measurable t) hmz hz zero_le_one (by positivity) ?_
  intro p hp i
  have hp₂ : ‖p‖ ≤ 2 := hp.2.le.trans (by linarith)
  have hBp : ‖B • p‖ ≤ B * 2 := by
    rw [norm_smul, Real.norm_of_nonneg hB.le]
    exact mul_le_mul_of_nonneg_left hp₂ hB.le
  have hBracket : bracket (B • p) ≤ 2 * (1 + B) := by
    unfold bracket
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hSquare := pow_le_pow_left₀ (norm_nonneg _) hBp 2
    nlinarith only [hSquare, sq_nonneg B, hB.le]
  have hScale : |m p| ≤ 2 * (2 : ℝ)^k * (1+B)^k := by
    calc
      _ ≤ ‖p‖ * bracket (B • p)^k := hm p
      _ ≤ 2 * (2 * (1+B))^k := mul_le_mul hp₂
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hBracket _) (pow_nonneg (Real.sqrt_nonneg _) _) (by norm_num)
      _ = _ := by rw [mul_pow]; ring
  simp only [one_mul, weightAmp, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hScale (norm_nonneg _)

/-- The order-`k` multiplier costs `2^(k+1) * (1+B)^k` on each restricted ring sum. -/
theorem orbit_weighted_ring_multiplier (k j : ℕ) {B : ℝ} (hB : 0 < B) {z : Amp}
    {m : Space3 → ℝ} (hz : Amplitude z) (hmz : Amplitude (weightAmp m z))
    (hm : ∀ p, |m p| ≤ ‖p‖ * bracket (B • p)^k) :
    orbitAnchorMass j (weightAmp m z) ≤ (2 * (2 : ℝ)^k * (1+B)^k) * orbitAnchorMass j z ∧
    orbitThirdMass j (weightAmp m z) ≤ (2 * (2 : ℝ)^k * (1+B)^k) * orbitThirdMass j z := by
  let K := (2 : ℝ) * (2 : ℝ)^k * (1+B)^k
  have hAnchor (t : Index j) (ht : responseCalibrationRingIndex t ∈ responseCalibrationAnchorRings) :
      radius t ≤ 1 := by
    have ht' := (Finset.mem_Ico.mp ht).2
    exact orbit_calibration_radius_le_one t (by omega)
  have hThird (t : Index j) (ht : responseCalibrationRingIndex t ∈ responseCalibrationThirdRings j) :
      radius t ≤ 1 := by
    have ht' := (Finset.mem_filter.mp ht).2
    exact orbit_calibration_radius_le_one t (by omega)
  change orbitAnchorMass j (weightAmp m z) ≤ K * orbitAnchorMass j z ∧
    orbitThirdMass j (weightAmp m z) ≤ K * orbitThirdMass j z
  constructor
  · unfold orbitAnchorMass
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    by_cases ht : responseCalibrationRingIndex t ∈ responseCalibrationAnchorRings
    · simp only [ite_eq_left ht]
      exact weighted_ring_multiplier_le k t (hAnchor t ht) hB hz hmz hm
    · simp only [ite_eq_right ht, mul_zero, le_refl]
  · unfold orbitThirdMass
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    by_cases ht : responseCalibrationRingIndex t ∈ responseCalibrationThirdRings j
    · simp only [ite_eq_left ht]
      calc
        _ ≤ Real.sqrt (radius t) * (K * normAmp ((annulus t).indicator z)) :=
          mul_le_mul_of_nonneg_left (weighted_ring_multiplier_le k t (hThird t ht) hB hz hmz hm)
            (Real.sqrt_nonneg _)
        _ = _ := mul_left_comm _ _ _
    · simp only [ite_eq_right ht, mul_zero, le_refl]

private theorem orbit_anchor_xweight_annulus (k : ℕ) {j : ℕ} (t : Index j)
    (ht : responseCalibrationRingIndex t ∈ responseCalibrationAnchorRings)
    {B : ℝ} (hB : 0 < B) {x : Amp} (hx : X k x) :
    (1+B)^k * normAmp ((annulus t).indicator (dilate B x)) ≤
      (17 : ℝ)^k * normAmp ((annulus t).indicator (dilate B (xWeight k x))) := by
  have hLeft := orbit_anchor_annulus_transport hB 0 t x
  have hRight := orbit_anchor_annulus_transport hB 0 t (xWeight k x)
  rw [pow_zero, div_one] at hLeft hRight
  rw [hLeft, hRight]
  refine weighted_ring_indicator_le (physical_anchor_annulus_measurable _ _ _)
    (Geometry.Dirichlet.amplitude_norm_of_order hx).1 hx (by positivity) (by positivity) ?_
  intro p hp i
  have hR : (1/16 : ℝ) ≤ (2 : ℝ)^responseCalibrationRingIndex t := by
    rw [← show (2 : ℝ)^(-4 : ℤ) = 1/16 by norm_num]
    exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (Finset.mem_Ico.mp ht).1
  have hp₀ : B * (2 : ℝ)^responseCalibrationRingIndex t / (2 : ℝ)^(0 : ℕ) ≤ ‖p‖ := hp.1
  rw [pow_zero, div_one] at hp₀
  have hpLow : B * (1/16 : ℝ) ≤ ‖p‖ := (mul_le_mul_of_nonneg_left hR hB.le).trans hp₀
  have hBracket₁ : 1 ≤ bracket p := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖p‖])
  have hBracket₂ : ‖p‖ ≤ bracket p := Real.le_sqrt_of_sq_le (by linarith)
  have hScale : 1+B ≤ 17 * bracket p := by linarith
  have hPow := pow_le_pow_left₀ (show 0 ≤ 1+B by positivity) hScale k
  rw [mul_pow] at hPow
  simp only [xWeight, weightedAmp, Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hBracket₁) _)]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hPow (norm_nonneg _)

/-- The factor `(1+B)^k` can be placed into the order-`k` weight on the anchor rings. -/
theorem orbit_anchor_mass_xweight (k j : ℕ) {B : ℝ} (hB : 0 < B) {x : Amp} (hx : X k x) :
    (1+B)^k * orbitAnchorMass j (dilate B x) ≤
      (17 : ℝ)^k * orbitAnchorMass j (dilate B (xWeight k x)) := by
  unfold orbitAnchorMass
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  by_cases ht : responseCalibrationRingIndex t ∈ responseCalibrationAnchorRings
  · simp only [ite_eq_left ht]
    exact orbit_anchor_xweight_annulus k t ht hB hx
  · simp only [ite_eq_right ht, mul_zero, le_refl]

private theorem orbit_third_mass_plain_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) {z : Amp}, Amplitude z → orbitThirdMass j z ≤ C * normAmp z := by
  obtain ⟨C, hC, hRings⟩ := orbit_calibration_ring_bounds
  refine ⟨C, hC, ?_⟩
  intro j z hz
  refine (hRings j z hz).2.trans (mul_le_mul_of_nonneg_left ?_ hC)
  have hNorm (v : Amp) : 0 ≤ normAmp v := Real.sqrt_nonneg _
  apply (sq_le_sq₀ (hNorm _) (hNorm _)).mp
  rw [← orbit_calibration_pair_mass hz]
  exact orbit_calibration_pair_mass_le hz

/-- A common order-`k` constant for the weighted test and centre estimates. -/
theorem orbit_calibration_weighted_ring_bounds (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) {B : ℝ}, 0 < B →
      (∀ {z : Amp} {m : Space3 → ℝ}, Amplitude z → Amplitude (weightAmp m z) →
        (∀ p, |m p| ≤ ‖p‖ * bracket (B • p)^k) →
        orbitAnchorMass j (weightAmp m z) ≤ C * (1+B)^k * orbitAnchorMass j z ∧
          orbitThirdMass j (weightAmp m z) ≤ C * (1+B)^k * normAmp z) ∧
      (∀ {x : Amp}, X k x → (1+B)^k * orbitAnchorMass j (dilate B x) ≤
        C * orbitAnchorMass j (dilate B (xWeight k x))) := by
  obtain ⟨D, hD, hThird⟩ := orbit_third_mass_plain_bound
  let c := (2 : ℝ) * (2 : ℝ)^k
  let C := max c (max (c * D) ((17 : ℝ)^k))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hC : 0 ≤ C := hc.trans (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro j B hB
  constructor
  · intro z m hz hmz hm
    have hScale : 0 ≤ (1+B)^k := by positivity
    obtain ⟨hA, hU⟩ := orbit_weighted_ring_multiplier k j hB hz hmz hm
    constructor
    · exact hA.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hScale) (orbit_anchor_mass_nonneg _ _))
    · calc
        _ ≤ (c * (1+B)^k) * orbitThirdMass j z := hU
        _ ≤ (c * (1+B)^k) * (D * normAmp z) :=
          mul_le_mul_of_nonneg_left (hThird j hz) (mul_nonneg hc hScale)
        _ = (c*D) * (1+B)^k * normAmp z := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hScale)
          (Real.sqrt_nonneg _)
  · intro x hx
    exact (orbit_anchor_mass_xweight k j hB hx).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (orbit_anchor_mass_nonneg _ _))

end QG.Scalar.Dynamics.Einstein
