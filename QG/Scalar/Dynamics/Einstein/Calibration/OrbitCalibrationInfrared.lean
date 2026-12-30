import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationRings
import QG.Scalar.Fields.Operators.MarkedAmplitudeLimit

/-! Uniform infrared bounds on the two annular masses used by the cubic. -/

noncomputable section

open Set
open scoped BigOperators Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering.ParticleCalibration
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
open private orbit_calibration_ring_injective orbit_calibration_radius_le_one from
  QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationRings

set_option autoImplicit false

private theorem infrared_annulus_norm_le {j : ℕ} (t : Index j)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ p ∈ annulus t, ∀ a, ‖f p a‖ ≤ M * ‖g p a‖) :
    normAmp ((annulus t).indicator f) ≤ M * normAmp g := by
  rw [← abs_of_nonneg hM, ← normAmp_real_smul M hg]
  refine normAmp_le_of_component_le (amplitude_indicator hf (annulus_measurable t))
    (Fields.line_valid hg M) fun p a => ?_
  by_cases hp : p ∈ annulus t
  · rw [Set.indicator_of_mem hp]
    change ‖f p a‖ ≤ ‖(M : ℂ) * g p a‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hM]
    exact h p hp a
  · simp only [Set.indicator_of_notMem hp, Pi.zero_apply, norm_zero]
    exact norm_nonneg _

private theorem infrared_anchor_sum_le {j : ℕ} (z : Amp) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ t : Index j, responseCalibrationRingIndex t ∈ responseCalibrationAnchorRings →
      normAmp ((annulus t).indicator z) ≤ M) :
    orbitAnchorMass j z ≤ 5 * M := by
  let A := (Finset.univ : Finset (Index j)).filter
    (fun t => responseCalibrationRingIndex t ∈ responseCalibrationAnchorRings)
  have hCard : A.card ≤ 5 := by
    rw [← Finset.card_image_of_injOn orbit_calibration_ring_injective.injOn]
    have hSub : A.image responseCalibrationRingIndex ⊆ responseCalibrationAnchorRings := by
      intro e he
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp ht).2
    exact (Finset.card_le_card hSub).trans
      (by norm_num [responseCalibrationAnchorRings, Int.card_Ico])
  rw [orbitAnchorMass, ← Finset.sum_filter]
  calc
    _ ≤ ∑ _t ∈ A, M := Finset.sum_le_sum fun t ht => h t (Finset.mem_filter.mp ht).2
    _ = (A.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 5 * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) hM

private theorem infrared_weighted_annulus {j : ℕ} (t : Index j)
    {z : Amp} {m : Space3 → ℝ} (hz : Amplitude z) (hmz : Amplitude (weightAmp m z))
    (hm : ∀ p ≠ 0, |m p| ≤ ‖p‖ ^ (-1/4 : ℝ)) :
    normAmp ((annulus t).indicator (weightAmp m z)) ≤
      (radius t)^(-1/4 : ℝ) * normAmp z := by
  refine infrared_annulus_norm_le t hmz hz (Real.rpow_nonneg (radius_pos t).le _) ?_
  intro p hp a
  have hlo : radius t ≤ ‖p‖ := (Set.mem_Ico.mp hp).1
  have hp₀ : p ≠ 0 := norm_pos_iff.mp ((radius_pos t).trans_le hlo)
  simp only [weightAmp, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    ((hm p hp₀).trans (Real.rpow_le_rpow_of_nonpos (radius_pos t) hlo (by norm_num)))
    (norm_nonneg _)

private theorem infrared_anchor_weight_le {j : ℕ} {z : Amp} {m : Space3 → ℝ}
    (hz : Amplitude z) (hmz : Amplitude (weightAmp m z))
    (hm : ∀ p ≠ 0, |m p| ≤ ‖p‖ ^ (-1/4 : ℝ)) :
    orbitAnchorMass j (weightAmp m z) ≤
      (5 * ((2 : ℝ)^(-4 : ℤ))^(-1/4 : ℝ)) * normAmp z := by
  rw [mul_assoc]
  refine infrared_anchor_sum_le _ (mul_nonneg (Real.rpow_nonneg
    (by positivity : 0 ≤ (2 : ℝ)^(-4 : ℤ)) (-1/4 : ℝ)) (Real.sqrt_nonneg _)) fun t ht => ?_
  have hIndex : (-4 : ℤ) ≤ responseCalibrationRingIndex t := (Finset.mem_Ico.mp ht).1
  have hR : (2 : ℝ)^(-4 : ℤ) ≤ radius t := by
    rw [show radius t = (2 : ℝ)^responseCalibrationRingIndex t from
      (Fields.responseCalibration_assignedRing t).2]
    exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr hIndex
  exact (infrared_weighted_annulus t hz hmz hm).trans <|
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity) hR (by norm_num))
      (Real.sqrt_nonneg _)

private theorem infrared_third_weight_le {j : ℕ} {z : Amp} {m : Space3 → ℝ}
    (hz : Amplitude z) (hmz : Amplitude (weightAmp m z))
    (hm : ∀ p ≠ 0, |m p| ≤ ‖p‖ ^ (-1/4 : ℝ)) :
    orbitThirdMass j (weightAmp m z) ≤
      (1 - (1/2 : ℝ)^(1/4 : ℝ))⁻¹ * normAmp z := by
  let U := (Finset.univ : Finset (Index j)).filter
    (fun t => responseCalibrationRingIndex t ∈ responseCalibrationThirdRings j)
  let k (t : Index j) := (-responseCalibrationRingIndex t).toNat
  have hk (t : Index j) (ht : t ∈ U) : (k t : ℤ) = -responseCalibrationRingIndex t := by
    have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).2).2
    exact Int.toNat_of_nonneg (by omega)
  have hInj : Set.InjOn k ↑U := by
    intro a ha b hb he
    apply orbit_calibration_ring_injective
    have he' := congrArg (fun n : ℕ => (n : ℤ)) he
    rw [hk a ha, hk b hb] at he'
    exact neg_injective he'
  let q := (1/2 : ℝ)^(1/4 : ℝ)
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq' : q < 1 := calc
    q < (1 : ℝ)^(1/4 : ℝ) := Real.rpow_lt_rpow
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1/4)
    _ = 1 := Real.one_rpow _
  have hR (t : Index j) (ht : t ∈ U) : (radius t)^(1/4 : ℝ) = q ^ k t := by
    have hr : radius t = (1/2 : ℝ)^k t := calc
      _ = (2 : ℝ)^responseCalibrationRingIndex t := (Fields.responseCalibration_assignedRing t).2
      _ = (2 : ℝ)^(-(k t : ℤ)) := by rw [hk t ht, neg_neg]
      _ = _ := by rw [zpow_neg, zpow_natCast, ← inv_pow, show (2 : ℝ)⁻¹ = 1/2 by norm_num]
    rw [hr, ← Real.rpow_natCast_mul (by norm_num), mul_comm (k t : ℝ),
      Real.rpow_mul_natCast (by norm_num)]
  have hGeom : (∑ t ∈ U, (radius t)^(1/4 : ℝ)) ≤ (1-q)⁻¹ := calc
    _ = ∑ t ∈ U, q ^ k t := Finset.sum_congr rfl hR
    _ = ∑ n ∈ U.image k, q ^ n := (Finset.sum_image hInj).symm
    _ ≤ ∑' n : ℕ, q ^ n := (summable_geometric_of_norm_lt_one
      (by simpa only [Real.norm_of_nonneg hq] using hq')).sum_le_tsum _ fun _ _ => pow_nonneg hq _
    _ = _ := tsum_geometric_of_norm_lt_one (by simpa only [Real.norm_of_nonneg hq] using hq')
  rw [orbitThirdMass, ← Finset.sum_filter]
  calc
    _ ≤ ∑ t ∈ U, (radius t)^(1/4 : ℝ) * normAmp z := by
      apply Finset.sum_le_sum
      intro t _
      calc
        _ ≤ Real.sqrt (radius t) * ((radius t)^(-1/4 : ℝ) * normAmp z) :=
          mul_le_mul_of_nonneg_left (infrared_weighted_annulus t hz hmz hm) (Real.sqrt_nonneg _)
        _ = _ := by
          rw [Real.sqrt_eq_rpow, ← mul_assoc, ← Real.rpow_add (radius_pos t)]
          congr 1
          norm_num
    _ = (∑ t ∈ U, (radius t)^(1/4 : ℝ)) * normAmp z := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hGeom (Real.sqrt_nonneg _)

private theorem infrared_anchor_dilate_le {j : ℕ} {B : ℝ} (hB : 0 < B)
    {x : Amp} (hx : Amplitude x) (hW : Amplitude (weightAmp (fun k => ‖k‖^(-5/4 : ℝ)) x)) :
    orbitAnchorMass j (dilate B x) ≤
      (5 * (2 : ℝ)^(5/4 : ℝ)) * B^(5/4 : ℝ) * normAmp (weightAmp (fun k => ‖k‖^(-5/4 : ℝ)) x) := by
  let y := weightAmp (fun k => ‖k‖^(-5/4 : ℝ)) x
  have hConst : (5 * (2 : ℝ)^(5/4 : ℝ)) * B^(5/4 : ℝ) = 5 * (2*B)^(5/4 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hB.le, mul_assoc]
  rw [hConst, mul_assoc]
  refine infrared_anchor_sum_le _ (mul_nonneg (Real.rpow_nonneg
    (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hB.le) (5/4 : ℝ))
    (Real.sqrt_nonneg _)) fun t ht => ?_
  rw [← normAmp_dilate hB y]
  refine infrared_annulus_norm_le t (dilate_valid hB hx) (dilate_valid hB hW) (by positivity) ?_
  intro p hp a
  have hReg : ‖p‖ ∈ Ico (radius t) (2*radius t) := hp
  have hR : radius t ≤ 1 := orbit_calibration_radius_le_one t
    (by have hi := (Finset.mem_Ico.mp ht).2; omega)
  have hTop : ‖B • p‖ ≤ 2*B := by
    rw [norm_smul, Real.norm_of_nonneg hB.le, mul_comm (2 : ℝ) B]
    exact mul_le_mul_of_nonneg_left (hReg.2.le.trans (by linarith only [hR])) hB.le
  have hP : 0 < ‖B • p‖ := by
    rw [norm_smul, Real.norm_of_nonneg hB.le]
    exact mul_pos hB ((radius_pos t).trans_le hReg.1)
  have hWeight : ‖dilate B y p a‖ =
      ‖B • p‖^(-5/4 : ℝ) * ‖dilate B x p a‖ := by
    simp only [dilate, y, weightAmp, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg (B • p)) _)]
    ring
  have hPower : ‖B • p‖^(5/4 : ℝ) * ‖B • p‖^(-5/4 : ℝ) = 1 := by
    rw [← Real.rpow_add hP]
    norm_num
  calc
    _ = ‖B • p‖^(5/4 : ℝ) * ‖dilate B y p a‖ := by rw [hWeight, ← mul_assoc, hPower, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hP.le hTop (by norm_num)) (norm_nonneg _)

/-- One constant bounds the two infrared multipliers at every stage, and transfers
the small dilation scale in the anchor mass to the original inverse moment. -/
theorem orbit_calibration_infrared_bounds :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ (j : ℕ) (z : Amp) (m : Space3 → ℝ), Amplitude z → Amplitude (weightAmp m z) →
        (∀ p ≠ 0, |m p| ≤ ‖p‖^(-1/4 : ℝ)) →
        orbitAnchorMass j (weightAmp m z) ≤ C * normAmp z ∧
        orbitThirdMass j (weightAmp m z) ≤ C * normAmp z) ∧
      (∀ (j : ℕ) (B : ℝ) (x : Amp), 0 < B → Amplitude x →
        Amplitude (weightAmp (fun k => ‖k‖^(-5/4 : ℝ)) x) →
        orbitAnchorMass j (dilate B x) ≤
          C * B^(5/4 : ℝ) * normAmp (weightAmp (fun k => ‖k‖^(-5/4 : ℝ)) x)) := by
  let A := 5 * ((2 : ℝ)^(-4 : ℤ))^(-1/4 : ℝ)
  let U := (1 - (1/2 : ℝ)^(1/4 : ℝ))⁻¹
  let D := 5 * (2 : ℝ)^(5/4 : ℝ)
  let C := max (max A U) D
  refine ⟨C, (by positivity : 0 ≤ D).trans (le_max_right _ _), ?_, ?_⟩
  · intro j z m hz hmz hm
    exact ⟨(infrared_anchor_weight_le hz hmz hm).trans
        (mul_le_mul_of_nonneg_right ((le_max_left A U).trans (le_max_left _ D)) (Real.sqrt_nonneg _)),
      (infrared_third_weight_le hz hmz hm).trans
        (mul_le_mul_of_nonneg_right ((le_max_right A U).trans (le_max_left _ D)) (Real.sqrt_nonneg _))⟩
  · intro j B x hB hx hX
    exact (infrared_anchor_dilate_le hB hx hX).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ D)
        (Real.rpow_nonneg hB.le _)) (Real.sqrt_nonneg _))

end QG.Scalar.Dynamics.Einstein
