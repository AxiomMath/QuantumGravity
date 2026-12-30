import QG.Scalar.Integration.Propagation.RegisteredComovingTest
import QG.Scalar.Fields.Probes.Moments.ResponseWeightedKernel
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

/-! Uniform comoving costs of the two free legs after a cubic contraction. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel Boson Boson.Removal Fields
open private firstLeg_apply from QG.Boson.Removal.Spin
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

private theorem removalWeight_le_radial (k : Space3) (hk : 0 < ‖k‖) :
    removalWeight k ≤ 2 * (1 + ‖k‖) * ‖k‖ ^ (-23 / 30 : ℝ) := by
  unfold removalWeight
  rcases le_total ‖k‖ 1 with hs | hs
  · have hp : 1 ≤ ‖k‖ ^ (-23 / 30 : ℝ) := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_ge hk hs (by norm_num : (-23 / 30 : ℝ) ≤ 0)
    have hq := Real.rpow_le_rpow_of_exponent_ge hk hs
      (by norm_num : (-23 / 30 : ℝ) ≤ -1 / 2)
    calc
      _ ≤ 2 * ‖k‖ ^ (-23 / 30 : ℝ) := by linarith
      _ ≤ _ := by
        gcongr
        linarith [norm_nonneg k]
  · have hp : 1 ≤ ‖k‖ * ‖k‖ ^ (-23 / 30 : ℝ) := by
      rw [show ‖k‖ * ‖k‖ ^ (-23 / 30 : ℝ) = ‖k‖ ^ (1 + -23 / 30 : ℝ) by
        rw [Real.rpow_add hk, Real.rpow_one]]
      exact Real.one_le_rpow hs (by norm_num)
    have hq := Real.rpow_le_one_of_one_le_of_nonpos hs (by norm_num : (-1 / 2 : ℝ) ≤ 0)
    calc
      _ ≤ 2 := by linarith
      _ ≤ 2 * ‖k‖ * ‖k‖ ^ (-23 / 30 : ℝ) := by linarith
      _ ≤ _ := by
        gcongr
        linarith

private theorem costPlane_norm (m : ℕ) (F : MomentumPair → ℂ) (p : MomentumPair) :
    ‖costPlane m F p‖ =
      ‖F p‖ * ((1 + ‖p.1‖)^m * removalWeight p.1) *
        ((1 + ‖p.2‖)^m * removalWeight p.2) := by
  simp only [costPlane, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ (1 + ‖p.1‖)^m by positivity),
    Real.norm_of_nonneg (show 0 ≤ (1 + ‖p.2‖)^m by positivity),
    Real.norm_of_nonneg (removalWeight_nonneg p.1),
    Real.norm_of_nonneg (removalWeight_nonneg p.2)]

private theorem costPlane_norm_le_response (m : ℕ) {H : ℝ} {K : Shell 3 → ℂ} {g : Amp}
    (hScale : ∀ k, K k ≠ 0 → ∃ t, AtScale k H t) (a : Component) (p : MomentumPair) :
    ‖costPlane m (firstLeg a K g) p‖ ≤
      4 * (3 * H) ^ (2 * (m+1)) *
        ‖responseWeightedPlane (firstLeg a K (weightAmp (poly (2 * (m+1))) g)) p‖ := by
  let k : Shell 3 := ![-p.1 - p.2, p.1, p.2]
  by_cases hZero : K k = 0
  · simp [costPlane, responseWeightedPlane, firstLeg_apply, hZero, k]
  obtain ⟨t, hs⟩ := hScale k hZero
  let u := (3 * H) ^ (m+1) * (1 + ‖k 0‖) ^ (m+1)
  let r (v : Space3) := ‖v‖ ^ (-23 / 30 : ℝ)
  have hr (v : Space3) : 0 ≤ r v := Real.rpow_nonneg (norm_nonneg _) _
  have hu : 0 ≤ u := by
    dsimp only [u]
    exact mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hs.one)) _)
      (by positivity)
  have hLeg (i : Fin 3) : (1 + ‖k i‖)^m * removalWeight (k i) ≤ 2 * u * r (k i) := by
    calc
      _ ≤ (1 + ‖k i‖)^m * (2 * (1 + ‖k i‖) * r (k i)) :=
        mul_le_mul_of_nonneg_left (removalWeight_le_radial (k i) (hs.norm_pos i)) (by positivity)
      _ = 2 * (1 + ‖k i‖)^(m+1) * r (k i) := by rw [pow_succ]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (hr _)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        dsimp only [u]
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (hs.transfer i) _
  have hPrice : ‖responseWeightedPlane (firstLeg a K (weightAmp (poly (2 * (m+1))) g)) p‖ =
      ‖K k‖ * ‖g (k 0) a‖ * (1 + ‖k 0‖) ^ (2*(m+1)) * r p.1 * r p.2 := by
    rw [responseWeightedPlane, firstLeg_apply]
    simp only [k, weightAmp, poly, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ (1 + ‖-p.1 - p.2‖) ^ (2*(m+1)) by positivity),
      Real.norm_of_nonneg (hr p.1), Real.norm_of_nonneg (hr p.2), r, show k 0 = -p.1 - p.2 from rfl]
    ring
  rw [costPlane_norm, firstLeg_apply, norm_mul, hPrice]
  change ‖K k‖ * ‖g (k 0) a‖ * _ * _ ≤ _
  calc
    _ ≤ ‖K k‖ * ‖g (k 0) a‖ * (2 * u * r p.1) * (2 * u * r p.2) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hLeg 1) (by positivity)) (hLeg 2)
        (mul_nonneg (by positivity) (removalWeight_nonneg p.2))
        (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num) hu) (hr p.1)))
    _ = _ := by
      simp only [u, two_mul, pow_add, mul_pow]
      ring

/-- A min-radius bound and surviving-scale support give both free-leg
costs on Lebesgue momentum pairs, with one label weight on the contracted leg. -/
theorem weighted_plane (m : ℕ) :
    ∃ C > (0:ℝ), ∀ {H B : ℝ} {K : Shell 3 → ℂ}, 1 ≤ H → 0 ≤ B → Measurable K →
      (∀ k, (∑ j, k j = 0) → ‖K k‖ ≤ B / Real.sqrt (responseMinRadius k)) →
      (∀ k, K k ≠ 0 → ∃ t, AtScale k H t) →
      ∀ {g : Amp}, Amplitude g → Amplitude (weightAmp (labelWeight (2*(m+1))) g) →
      ∀ a : Component, let F := firstLeg a K g
      MemLp F 2 volume ∧ MemLp (costPlane m F) 2 volume ∧
        (∫ p, ‖costPlane m F p‖^2) ≤
          (C * B * H^(2*(m+1)) * normAmp (weightAmp (labelWeight (2*(m+1))) g))^2 := by
  obtain ⟨D, hD, hResponse⟩ := response_firstLeg_weighted
  refine ⟨4 * (3 : ℝ)^(2*(m+1)) * Real.sqrt D, by positivity, ?_⟩
  intro H B K hH hB hKm hK hScale g hg hw a F
  let n := 2 * (m+1)
  let g' := weightAmp (poly n) g
  have hSplit : weightAmp (labelWeight 0) g' = weightAmp (labelWeight n) g := by
    funext k j
    simp only [weightAmp, g', poly, labelWeight, pow_zero, one_mul, Pi.smul_apply,
      smul_eq_mul, Complex.ofReal_mul]
    ring
  have hg' : Amplitude g' := by
    refine (weightAmp_budget (w := poly n) (W := labelWeight n)
      hg (by unfold poly; fun_prop) hw zero_le_one ?_).1
    intro k
    simp only [poly, labelWeight, one_mul, abs_of_nonneg (show 0 ≤ (1 + ‖k‖)^n by positivity),
      abs_of_nonneg (show 0 ≤ (1 + ‖k‖)^n * (1 + ‖k‖ ^ (-3 / 4 : ℝ)) by positivity)]
    exact le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg k) _))
  have hw' : Amplitude (weightAmp (labelWeight 0) g') := hSplit.symm ▸ hw
  let G := responseWeightedPlane (firstLeg a K g')
  let A := 4 * (3 * H) ^ n
  have hA : 0 ≤ A := by
    dsimp only [A]
    exact mul_nonneg (by norm_num) (pow_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hH)) _)
  obtain ⟨hG, hBound⟩ := hResponse hB hKm hK hg' hw' a
  have hFm := firstLeg_meas a hKm hg
  have hDom (p : MomentumPair) : ‖costPlane m F p‖ ≤ A * ‖G p‖ :=
    costPlane_norm_le_response m hScale a p
  have hCost : MemLp (costPlane m F) 2 volume := by
    apply (hG.norm.const_mul A).mono'
    · unfold costPlane
      refine (hFm.mul ?_).mul ?_
      · exact (((measurable_const.add measurable_fst.norm).pow_const m).mul
          (measurable_removalWeight.comp measurable_fst)).complex_ofReal.aestronglyMeasurable
      · exact (((measurable_const.add measurable_snd.norm).pow_const m).mul
          (measurable_removalWeight.comp measurable_snd)).complex_ofReal.aestronglyMeasurable
    · exact ae_of_all _ (fun p => by
        simpa only [Real.norm_of_nonneg (mul_nonneg hA (norm_nonneg _))] using hDom p)
  have hF : MemLp F 2 volume := by
    apply hCost.norm.mono' hFm
    apply ae_of_all
    intro p
    have hOne (k : Space3) : 1 ≤ (1 + ‖k‖)^m * removalWeight k := by
      apply one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp))
      exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
    change ‖F p‖ ≤ ‖costPlane m F p‖
    rw [costPlane_norm]
    exact (le_mul_of_one_le_right (norm_nonneg _) (hOne p.1)).trans
      (le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (zero_le_one.trans (hOne p.1))) (hOne p.2))
  refine ⟨hF, hCost, ?_⟩
  rw [hSplit] at hBound
  calc
    _ ≤ ∫ p, A^2 * ‖G p‖^2 := by
      apply integral_mono (hCost.integrable_norm_pow (by decide))
        ((hG.integrable_norm_pow (by decide)).const_mul _)
      intro p
      change ‖costPlane m F p‖^2 ≤ A^2 * ‖G p‖^2
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hDom p) _
    _ = A^2 * (∫ p, ‖G p‖^2) := integral_const_mul _ _
    _ ≤ A^2 * ((D * B^2) * normAmp (weightAmp (labelWeight n) g)^2) :=
      mul_le_mul_of_nonneg_left hBound (sq_nonneg _)
    _ = _ := by
      conv_lhs => rw [← Real.sq_sqrt hD.le]
      simp only [A, n, mul_pow]
      ring

end QG.Scalar.Integration.RegisteredQuiet
