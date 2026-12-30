import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationGeometric
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationOverlap
import QG.Scalar.Geometry.Normalization.WeakSlope

/-! Weighted anchor and third-ring prices at a physical dyadic scale. -/

noncomputable section

open Set
open scoped BigOperators Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering.ParticleCalibration
open private physicalAnchorAnnulus physical_anchor_annulus_measurable orbit_anchor_annulus_transport
  anchor_ring_card from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationOverlap
open private orbit_calibration_ring_injective from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationRings
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem sqrt_mul_le_geometric_price {p n N : ℝ} (hp : 0 < p) (hN : 0 ≤ N)
    (hLow : n ≤ N) (hHigh : p * n ≤ N) :
    Real.sqrt p * n ≤ orbitGeometricPrice p * N := by
  rw [orbitGeometricPrice, min_mul_of_nonneg _ _ hN]
  refine le_min (mul_le_mul_of_nonneg_left hLow (Real.sqrt_nonneg _)) ?_
  have hRoot : (Real.sqrt p)⁻¹ * p = Real.sqrt p := by
    calc
      _ = (Real.sqrt p)⁻¹ * (Real.sqrt p * Real.sqrt p) :=
        congrArg (fun x : ℝ => (Real.sqrt p)⁻¹ * x) (Real.mul_self_sqrt hp.le).symm
      _ = _ := inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hp).ne' _
  calc
    _ = (Real.sqrt p)⁻¹ * (p * n) := by rw [← mul_assoc, hRoot]
    _ ≤ _ := mul_le_mul_of_nonneg_left hHigh (inv_nonneg.mpr (Real.sqrt_nonneg _))

private theorem orbit_ring_xnorm {j : ℕ} (t : Index j) {B : ℝ} (hB : 0 < B) {z : Amp}
    (hz : X 2 z) :
    max 1 (B * radius t) * normAmp ((annulus t).indicator (dilate B z)) ≤ xNorm 2 z := by
  let S := physicalAnchorAnnulus B 0 (responseCalibrationRingIndex t)
  let a := max 1 (B * radius t)
  have ha : 0 ≤ a := zero_le_one.trans (le_max_left _ _)
  have hCut : Amplitude (S.indicator z) := amplitude_indicator
    (Geometry.Dirichlet.amplitude_norm_of_X hz).1 (physical_anchor_annulus_measurable _ _ _)
  have hTransport := orbit_anchor_annulus_transport hB 0 t z
  rw [pow_zero, div_one] at hTransport
  change a * normAmp ((annulus t).indicator (dilate B z)) ≤ xNorm 2 z
  rw [hTransport, ← abs_of_nonneg ha, ← normAmp_real_smul a hCut]
  apply normAmp_le_of_component_le (Fields.line_valid hCut a) hz
  intro k i
  by_cases hk : k ∈ S
  · have hkLow : B * radius t ≤ ‖k‖ := by
      have hLo : B * (2 : ℝ)^responseCalibrationRingIndex t / (2 : ℝ)^(0 : ℕ) ≤ ‖k‖ := hk.1
      simpa only [pow_zero, div_one,
        ← show radius t = (2 : ℝ)^responseCalibrationRingIndex t from (Fields.responseCalibration_assignedRing t).2]
        using hLo
    have hBracket : bracket k ^ 2 = 1 + ‖k‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hCoeff : a ≤ bracket k ^ 2 := by
      rw [hBracket]
      exact max_le (by linarith [sq_nonneg ‖k‖])
        (hkLow.trans (by nlinarith [sq_nonneg (‖k‖ - 1 / 2)]))
    simp only [xWeight, weightedAmp, Pi.smul_apply, Set.indicator_of_mem hk,
      Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg (sq_nonneg (bracket k))]
    exact mul_le_mul_of_nonneg_right hCoeff (norm_nonneg _)
  · simp only [Pi.smul_apply, Set.indicator_of_notMem hk, Pi.zero_apply, smul_zero, norm_zero]
    exact norm_nonneg _

/-- The square root of the physical scale is absorbed by the third-ring weights and the order-two norm. -/
theorem orbit_third_mass_scaled :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) {B : ℝ}, 0 < B → ∀ {z : Amp}, X 2 z →
      Real.sqrt B * orbitThirdMass j (dilate B z) ≤ C * xNorm 2 z := by
  obtain ⟨C, hC, hGeo⟩ := orbit_geometric_price_int_sum
  refine ⟨C, hC, ?_⟩
  intro j B hB z hz
  let U := (Finset.univ : Finset (Index j)).filter
    (fun t => responseCalibrationRingIndex t ∈ responseCalibrationThirdRings j)
  let a (t : Index j) := normAmp ((annulus t).indicator (dilate B z))
  have hTerm (t : Index j) :
      Real.sqrt B * (Real.sqrt (radius t) * a t) ≤
        orbitGeometricPrice (B * (2 : ℝ)^responseCalibrationRingIndex t) * xNorm 2 z := by
    have hM : max 1 (B * radius t) * a t ≤ xNorm 2 z := orbit_ring_xnorm t hB hz
    have hA : 0 ≤ a t := Real.sqrt_nonneg _
    have hLow : a t ≤ xNorm 2 z := (le_mul_of_one_le_left hA (le_max_left _ _)).trans hM
    have hHigh : (B * radius t) * a t ≤ xNorm 2 z :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hA).trans hM
    calc
      _ = Real.sqrt (B * radius t) * a t := by rw [Real.sqrt_mul hB.le, mul_assoc]
      _ ≤ orbitGeometricPrice (B * radius t) * xNorm 2 z :=
        sqrt_mul_le_geometric_price (mul_pos hB (radius_pos t)) (Real.sqrt_nonneg _) hLow hHigh
      _ = _ := by
        rw [show radius t = (2 : ℝ)^responseCalibrationRingIndex t from (Fields.responseCalibration_assignedRing t).2]
  calc
    _ = ∑ t ∈ U, Real.sqrt B * (Real.sqrt (radius t) * a t) := by
      rw [orbitThirdMass, ← Finset.sum_filter, Finset.mul_sum]
    _ ≤ ∑ t ∈ U, orbitGeometricPrice (B * (2 : ℝ)^responseCalibrationRingIndex t) * xNorm 2 z :=
      Finset.sum_le_sum fun t _ => hTerm t
    _ = (∑ e ∈ U.image responseCalibrationRingIndex, orbitGeometricPrice (B * (2 : ℝ)^e)) * xNorm 2 z := by
      rw [Finset.sum_image orbit_calibration_ring_injective.injOn, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hGeo hB _) (Real.sqrt_nonneg _)

/-- The scaled anchor mass is bounded by the geometric price times the order-two norm. -/
theorem orbit_anchor_mass_scaled (j : ℕ) {B : ℝ} (hB : 0 < B) {z : Amp} (hz : X 2 z) :
    Real.sqrt B * orbitAnchorMass j (dilate B z) ≤ 80 * orbitGeometricPrice B * xNorm 2 z := by
  let A := (Finset.univ : Finset (Index j)).filter
    (fun t => responseCalibrationRingIndex t ∈ responseCalibrationAnchorRings)
  let a (t : Index j) := normAmp ((annulus t).indicator (dilate B z))
  have hCard : A.card ≤ 5 := by
    rw [← Finset.card_image_of_injOn orbit_calibration_ring_injective.injOn, ← anchor_ring_card]
    apply Finset.card_le_card
    intro e he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
    exact (Finset.mem_filter.mp ht).2
  have hX : 0 ≤ xNorm 2 z := Real.sqrt_nonneg _
  have hTerm (t : Index j) (ht : t ∈ A) :
      Real.sqrt B * a t ≤ orbitGeometricPrice B * (16 * xNorm 2 z) := by
    have hRadius : 1/16 ≤ radius t := by
      rw [show radius t = (2 : ℝ)^responseCalibrationRingIndex t from (Fields.responseCalibration_assignedRing t).2,
        ← show (2 : ℝ)^(-4 : ℤ) = 1/16 by norm_num]
      exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr
        (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).2).1
    have hM : max 1 (B * radius t) * a t ≤ xNorm 2 z := orbit_ring_xnorm t hB hz
    have hA : 0 ≤ a t := Real.sqrt_nonneg _
    have hBMax : B ≤ 16 * max 1 (B * radius t) := by
      calc
        B = 16 * (B * (1/16 : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hRadius hB.le).trans (le_max_right _ _)) (by norm_num)
    have hLow : a t ≤ 16 * xNorm 2 z :=
      ((le_mul_of_one_le_left hA (le_max_left _ _)).trans hM).trans
        (le_mul_of_one_le_left hX (by norm_num))
    have hHigh : B * a t ≤ 16 * xNorm 2 z := by
      calc
        _ ≤ (16 * max 1 (B * radius t)) * a t := mul_le_mul_of_nonneg_right hBMax hA
        _ = 16 * (max 1 (B * radius t) * a t) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hM (by norm_num)
    exact sqrt_mul_le_geometric_price hB (mul_nonneg (by norm_num) hX) hLow hHigh
  calc
    _ = ∑ t ∈ A, Real.sqrt B * a t := by
      rw [orbitAnchorMass, ← Finset.sum_filter, Finset.mul_sum]
    _ ≤ ∑ _t ∈ A, orbitGeometricPrice B * (16 * xNorm 2 z) :=
      Finset.sum_le_sum hTerm
    _ = (A.card : ℝ) * (orbitGeometricPrice B * (16 * xNorm 2 z)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 5 * (orbitGeometricPrice B * (16 * xNorm 2 z)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hCard)
        (mul_nonneg (orbit_geometric_price_nonneg B) (mul_nonneg (by norm_num) hX))
    _ = _ := by ring

/-- The weighted anchor masses are summable over every finite physical dyadic schedule. -/
theorem orbit_anchor_mass_dyadic_sum :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ}, 0 < L → ∀ (D : Finset ℕ) (j : ℕ → ℕ) {z : Amp}, X 2 z →
      (∑ d ∈ D, Real.sqrt (L / (2 : ℝ)^d) *
        orbitAnchorMass (j d) (dilate (L / (2 : ℝ)^d) z)) ≤ C * xNorm 2 z := by
  obtain ⟨C, hC, hGeo⟩ := orbit_geometric_price_nat_sum
  refine ⟨80 * C, mul_nonneg (by norm_num) hC, ?_⟩
  intro L hL D j z hz
  calc
    _ ≤ ∑ d ∈ D, 80 * orbitGeometricPrice (L / (2 : ℝ)^d) * xNorm 2 z :=
      Finset.sum_le_sum fun d _ => orbit_anchor_mass_scaled (j d) (by positivity) hz
    _ = (80 * ∑ d ∈ D, orbitGeometricPrice (L / (2 : ℝ)^d)) * xNorm 2 z := by
      rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hGeo hL D) (by norm_num)) (Real.sqrt_nonneg _)

end QG.Scalar.Dynamics.Einstein
