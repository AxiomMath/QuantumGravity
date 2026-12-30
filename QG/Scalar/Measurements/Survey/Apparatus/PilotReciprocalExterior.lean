import QG.Scalar.Measurements.Survey.Apparatus.PilotSelectedReciprocalFrame

/-! Exterior Fourier estimate for the two signed grazing envelopes. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel Boson Boson.Labels
open private phase_norm from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredEnvelope

set_option autoImplicit false
set_option maxHeartbeats 1800000

private def exteriorDensity (k : Space3) : ℝ := (1 + ‖k‖ ^ 2)⁻¹

private theorem exteriorDensity_nonneg (k : Space3) : 0 ≤ exteriorDensity k := by
  unfold exteriorDensity
  positivity

private theorem exteriorDensity_sq_integrable : Integrable (fun k : Space3 => exteriorDensity k ^ 2) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := Space3) (μ := volume) (r := 4)
    (by norm_num [Space3])
  refine h.congr (.of_forall fun k => ?_)
  simp only [show -(4 : ℝ) / 2 = -(2 : ℝ) by norm_num,
    Real.rpow_neg (by positivity : 0 ≤ 1 + ‖k‖ ^ 2), Real.rpow_two, exteriorDensity, inv_pow]

private theorem exteriorDensity_sq_shift_integrable (ξ : Space3) {d : ℝ} (hd : 0 < d) :
    Integrable (fun k : Space3 => exteriorDensity (d • (k - ξ)) ^ 2) := by
  have h := exteriorDensity_sq_integrable.comp_smul hd.ne'
  simpa only [Function.comp_apply, sub_eq_add_neg] using h.comp_add_right (-ξ)

private theorem exteriorDensity_sq_integral (ξ : Space3) {d : ℝ} (hd : 0 < d) :
    (∫ k, exteriorDensity (d • (k - ξ)) ^ 2) =
      (d ^ 3)⁻¹ * ∫ k, exteriorDensity k ^ 2 := by
  simp_rw [sub_eq_add_neg]
  rw [integral_add_right_eq_self (fun k : Space3 => exteriorDensity (d • k) ^ 2),
    Measure.integral_comp_smul_of_nonneg volume (fun k : Space3 => exteriorDensity k ^ 2)
      d (hR := hd.le), finrank_euclideanSpace_fin, smul_eq_mul]

/-- Weighted Lebesgue L² leakage of one real compact test on any
measurable region separated from both of its reciprocal carriers.
The separation is measured in the rescaled Fourier coordinate. -/
theorem grazingProfile_exterior_sq (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q)
    {V : ℝ} (hV : 0 ≤ V) (j m : ℕ) :
    ∃ A ≥ 0, ∀ {d K P : ℝ}, 0 < d → 0 < K → 1 ≤ K * d → 0 < P →
      ∀ (f : Test) (ePlus eMinus : 𝓢(Space3, ℂ)) (z ξ : Space3),
      ‖ξ‖ ≤ V * K →
      (∀ q, schwartzSeminormFamily ℝ Space3 ℂ q ePlus ≤ S q / d) →
      (∀ q, schwartzSeminormFamily ℝ Space3 ℂ q eMinus ≤ S q / d) →
      (∀ x : Space3, (f (z + d • x) : ℂ) =
        ((d * Real.sqrt d)⁻¹ : ℝ) *
          (grazingCarrierPhase ξ (d • x) * ePlus x + grazingCarrierPhase (-ξ) (d • x) * eMinus x)) →
      ∀ (U : Set Space3), MeasurableSet U →
      (∀ k ∈ U, P ≤ d * ‖k - ξ‖ ∧ P ≤ d * ‖k + ξ‖) →
      IntegrableOn (fun k => ((1 + ‖k‖ / K) ^ j * ‖transformSchwartz f k‖) ^ 2) U ∧
      (∫ k in U, ((1 + ‖k‖ / K) ^ j * ‖transformSchwartz f k‖) ^ 2) ≤
        (A / (d * P^m)) ^ 2 := by
  obtain ⟨B, hB, decay⟩ := grazingEnvelope_fourier_decay S hS (j + m + 2)
  let M := ∫ k, exteriorDensity k ^ 2
  have hM : 0 ≤ M := integral_nonneg (fun _ => sq_nonneg _)
  let C := (V + 2)^j * B
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨2 * C * Real.sqrt M, by positivity, ?_⟩
  intro d K P hd hK hKd hP f ePlus eMinus z ξ hξ hPlus hMinus profile U hU separation
  have hMode (e : 𝓢(Space3, ℂ)) (he : ∀ q, schwartzSeminormFamily ℝ Space3 ℂ q e ≤ S q / d)
      {ν k : Space3} (hν : ‖ν‖ ≤ V * K) (hk : P ≤ d * ‖k - ν‖) :
      (1 + ‖k‖ / K)^j * ‖faceFlatComplexFourier e (d • (k - ν))‖ ≤
        (C / (d * P^m)) * exteriorDensity (d • (k - ν)) := by
    let u := d • (k - ν)
    let t := 1 + ‖u‖
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hu : ‖u‖ = d * ‖k - ν‖ := by
      rw [norm_smul, Real.norm_of_nonneg hd.le]
    have hNorm : ‖k‖ ≤ ‖k - ν‖ + V * K := by
      calc
        _ = ‖k - ν + ν‖ := by rw [sub_add_cancel]
        _ ≤ ‖k - ν‖ + ‖ν‖ := norm_add_le _ _
        _ ≤ _ := add_le_add_right hν _
    have hFraction : ‖k‖ / K ≤ ‖u‖ + V := by
      apply (div_le_iff₀ hK).2
      rw [hu]
      nlinarith only [hNorm, mul_le_mul_of_nonneg_right hKd (norm_nonneg (k - ν))]
    have hWeight : 1 + ‖k‖ / K ≤ (V + 2) * t := by
      dsimp only [t]
      nlinarith only [hFraction, hV, norm_nonneg u, mul_nonneg hV (norm_nonneg u)]
    have hPt : P ≤ t := by
      dsimp only [t]
      rw [hu]
      linarith only [hk]
    have hD : 1 + ‖u‖^2 ≤ t^2 := by
      dsimp only [t]
      nlinarith only [norm_nonneg u]
    have hPden : 0 < P^m * (1 + ‖u‖^2) := by positivity
    have hProd :
        ((1 + ‖k‖ / K)^j * ‖faceFlatComplexFourier e u‖) * (P^m * (1 + ‖u‖^2))
          ≤ C / d := by
      calc
        _ ≤ (((V + 2) * t)^j * ‖faceFlatComplexFourier e u‖) * (t^m * t^2) := by
          gcongr
        _ = (V + 2)^j * (t^(j + m + 2) * ‖faceFlatComplexFourier e u‖) := by
          rw [mul_pow, pow_add, pow_add]
          ring
        _ ≤ _ := by
          dsimp only [C]
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (decay hd e he u) (by positivity)
    have hBound := (le_div_iff₀ hPden).2 hProd
    refine hBound.trans_eq ?_
    change C / d / (P ^ m * (1 + ‖u‖ ^ 2)) =
      (C / (d * P ^ m)) * exteriorDensity u
    unfold exteriorDensity
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  let major (k : Space3) := 2 * (C * Real.sqrt d / P^m)^2 *
    (exteriorDensity (d • (k - ξ))^2 + exteriorDensity (d • (k - -ξ))^2)
  have hMaj : Integrable major :=
    ((exteriorDensity_sq_shift_integrable ξ hd).add
      (exteriorDensity_sq_shift_integrable (-ξ) hd)).const_mul _
  have hPoint (k : Space3) (hk : k ∈ U) :
      ((1 + ‖k‖ / K)^j * ‖transformSchwartz f k‖)^2 ≤ major k := by
    have hp := hMode ePlus hPlus hξ (separation k hk).1
    have hm := hMode eMinus hMinus (by rwa [norm_neg]) (by
      simpa only [sub_neg_eq_add] using (separation k hk).2)
    have ht0 : 0 ≤ (1 + ‖k‖ / K)^j := by positivity
    have hBound : (1 + ‖k‖ / K)^j * ‖transformSchwartz f k‖ ≤
        (C * Real.sqrt d / P^m) *
          (exteriorDensity (d • (k - ξ)) + exteriorDensity (d • (k - -ξ))) := by
      rw [grazingProfile_fourier_modulations f ePlus eMinus z ξ hd profile, norm_mul,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), phase_norm, mul_one,
        show k + ξ = k - -ξ by abel]
      calc
        _ ≤ (1 + ‖k‖ / K)^j * ((d * Real.sqrt d) *
            (‖faceFlatComplexFourier ePlus (d • (k - ξ))‖ +
              ‖faceFlatComplexFourier eMinus (d • (k - -ξ))‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)) ht0
        _ = (d * Real.sqrt d) * ((1 + ‖k‖ / K)^j * ‖faceFlatComplexFourier ePlus (d • (k - ξ))‖ +
            (1 + ‖k‖ / K)^j * ‖faceFlatComplexFourier eMinus (d • (k - -ξ))‖) := by ring
        _ ≤ (d * Real.sqrt d) * (C / (d * P^m) * exteriorDensity (d • (k - ξ)) +
            C / (d * P^m) * exteriorDensity (d • (k - -ξ))) :=
          mul_le_mul_of_nonneg_left (add_le_add hp hm) (by positivity)
        _ = _ := by field_simp
    let a := exteriorDensity (d • (k - ξ))
    let b := exteriorDensity (d • (k - -ξ))
    calc
      _ ≤ ((C * Real.sqrt d / P^m) * (a + b))^2 :=
        pow_le_pow_left₀ (mul_nonneg ht0 (norm_nonneg _)) hBound _
      _ = (C * Real.sqrt d / P^m)^2 * (a + b)^2 := mul_pow _ _ _
      _ ≤ major k := by
        have hs : (a + b)^2 ≤ 2 * (a^2 + b^2) := by nlinarith only [sq_nonneg (a - b)]
        calc
          _ ≤ (C * Real.sqrt d / P^m)^2 * (2 * (a^2 + b^2)) :=
            mul_le_mul_of_nonneg_left hs (sq_nonneg (C * Real.sqrt d / P^m))
          _ = major k := by
            change _ = 2 * (C * Real.sqrt d / P^m)^2 * (a^2 + b^2)
            ring
  refine ⟨?_, ?_⟩
  · apply hMaj.integrableOn.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem hU] with k hk
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hPoint k hk
  rw [← integral_indicator hU]
  calc
    _ ≤ ∫ k, major k := by
      refine integral_mono_of_nonneg (.of_forall fun k => ?_) hMaj (.of_forall fun k => ?_)
      · exact indicator_nonneg (fun _ _ => sq_nonneg _) _
      · by_cases hk : k ∈ U
        · simpa only [indicator_of_mem hk] using hPoint k hk
        · rw [indicator_of_notMem hk]
          dsimp [major]
          positivity
    _ = _ := by
      change (∫ k, 2 * (C * Real.sqrt d / P^m)^2 *
          (exteriorDensity (d • (k - ξ))^2 + exteriorDensity (d • (k - -ξ))^2)) =
        (2 * C * Real.sqrt M / (d * P^m))^2
      rw [integral_const_mul, integral_add (exteriorDensity_sq_shift_integrable ξ hd)
        (exteriorDensity_sq_shift_integrable (-ξ) hd),
        exteriorDensity_sq_integral ξ hd, exteriorDensity_sq_integral (-ξ) hd]
      change 2 * (C * Real.sqrt d / P^m)^2 * ((d^3)⁻¹ * M + (d^3)⁻¹ * M) = _
      simp only [div_pow, mul_pow, Real.sq_sqrt hd.le, Real.sq_sqrt hM]
      field_simp
      ring

end QG.Scalar.Laboratory.NativePilotAdmission
