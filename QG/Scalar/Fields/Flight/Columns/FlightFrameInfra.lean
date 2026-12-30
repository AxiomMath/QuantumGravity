import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesMoments
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchPhysical

noncomputable section

open MeasureTheory Set
open scoped Matrix SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations

set_option autoImplicit false

set_option maxHeartbeats 1000000 in
theorem flight_frame_infra (n : ℕ) (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q)
    {b : ℝ} (hb : 0 < b) :
    ∃ C ≥ (1:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ (y p : Space3)
      (Z : Matrix (Fin 3) (Fin 3) ℂ) (q : ℕ → Component → MvPolynomial (Fin 3) ℂ)
      (g : ℕ → Component → 𝓢(Space3, ℂ)), 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    (∀ i ≤ n, ∀ a, (∀ x : Space3, g i a x = pilotGrazingEval Z (q i a) (fun j => x j)) ∧
      ∀ j, schwartzSeminormFamily ℝ Space3 ℂ j (g i a) ≤ S j) →
    ∀ a, ∀ f : 𝓢(Space3, ℂ), (∀ x, f x = pilotGrazingSeries l y p Z q n a x) →
      let F := faceFlatComplexFourier f
      (∫ k, (((1+b*‖k‖)^8)⁻¹ * ‖F k‖)^2) ≤ (C*(l⁻¹)^16)^2 := by

  have hV : (0 : ℝ) ≤ 2 := by norm_num
  have hd : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨_, _, hExterior⟩ := pilotGrazingSeries_exterior (τ := Component) n S hS hV 0 0
  obtain ⟨K₀, hK₀, hMoment₀⟩ := pilotGrazingSeries_moments n S hS hV hd 0 0
  obtain ⟨K₁₆, hK₁₆, hMoment₁₆⟩ := pilotGrazingSeries_moments n S hS hV hd 0 16
  let B := (4 / b)^8
  let D := (4 : ℝ)^16
  let C := max 1 (B * K₀ + D * K₁₆)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hX : 0 ≤ B * K₀ := mul_nonneg hB (zero_le_one.trans hK₀)
  have hY : 0 ≤ D * K₁₆ := mul_nonneg hD (zero_le_one.trans hK₁₆)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro l hl y p Z q g hp₀ hp₁ hg a f hf F
  obtain ⟨f', hf', hFourier, _⟩ := hExterior hl y p Z q g hp₁ hg a
  have he : f' = f := SchwartzMap.ext fun x => (hf' x).trans (hf x).symm
  subst f'
  have hSem (i : ℕ) (hi : i ≤ n) := (hg i hi a).2
  let ρ := l⁻¹
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  let L := (l⁻¹)^16
  let G (k : Space3) := (‖k - l ^ 2 • p‖ / l ^ 2)^16 * ‖F k‖
  let R (k : Space3) := ((1 + b * ‖k‖)^8)⁻¹
  let P (k : Space3) := (R k * ‖F k‖)^2
  have hMom₀ := hMoment₀ hl y p (fun i => g i a) hp₀ hp₁ hSem f hFourier
  have hMom₁₆ := hMoment₁₆ hl y p (fun i => g i a) hp₀ hp₁ hSem f hFourier
  have hFI : Integrable (fun k => ‖F k‖^2) := by
    simpa only [F, pow_zero, one_mul] using hMom₀.1
  have hMass : (∫ k, ‖F k‖^2) ≤ K₀^2 := by
    simpa only [F, pow_zero, one_mul, mul_one] using hMom₀.2.1
  have hGI : Integrable (fun k => (G k)^2) := by
    simpa only [F, G, pow_zero, mul_one] using hMom₁₆.1
  have hGB : (∫ k, (G k)^2) ≤ (K₁₆ * L)^2 := by
    simpa only [F, G, L, pow_zero, mul_one] using hMom₁₆.2.1
  have hR₁ (k : Space3) : 1 ≤ 1 + b * ‖k‖ :=
    le_add_of_nonneg_right (mul_nonneg hb.le (norm_nonneg _))
  have hR₀ (k : Space3) : 0 ≤ R k :=
    inv_nonneg.mpr (pow_nonneg (zero_le_one.trans (hR₁ k)) _)
  have hM₁ : Integrable (fun k => (B * L)^2 * ‖F k‖^2) := hFI.const_mul _
  have hM₂ : Integrable (fun k => D^2 * (G k)^2) := hGI.const_mul _
  have hMaj : Integrable (fun k => (B * L)^2 * ‖F k‖^2 + D^2 * (G k)^2) := hM₁.add hM₂
  have hPoint (k : Space3) : P k ≤ (B * L)^2 * ‖F k‖^2 + D^2 * (G k)^2 := by
    by_cases hk : l^2 / 4 ≤ ‖k‖
    · have hBase : (1 + b * ‖k‖)⁻¹ ≤ (4 / b) * ρ^2 := by
        calc
          _ ≤ (b / 4 * l ^ 2)⁻¹ := inv_anti₀ (by positivity) (by
            have h := mul_le_mul_of_nonneg_left hk hb.le
            linarith only [h])
          _ = _ := by simp only [ρ, mul_inv, inv_div, ← inv_pow]
      have hBound : R k ≤ B * L := by
        calc
          R k ≤ ((4 / b) * ρ^2)^8 := by
            dsimp only [R]
            rw [← inv_pow]
            exact pow_le_pow_left₀ (inv_nonneg.mpr (zero_le_one.trans (hR₁ k))) hBase 8
          _ = B * L := by simp only [B, L, ρ, mul_pow, ← pow_mul]
      have hPow := pow_le_pow_left₀ (mul_nonneg (hR₀ k) (norm_nonneg (F k)))
        (mul_le_mul_of_nonneg_right hBound (norm_nonneg _)) 2
      have hle : P k ≤ (B * L)^2 * ‖F k‖^2 := by simpa only [P, mul_pow] using hPow
      exact hle.trans (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    · have hCarrier : (1 / 2 : ℝ) * l^2 ≤ ‖l^2 • p‖ := by
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg l)]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left hp₀ (sq_nonneg l)
      have hTriangle : ‖l^2 • p‖ - ‖k‖ ≤ ‖k - l^2 • p‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le _ _
      have hDist : (1 / 4 : ℝ) ≤ ‖k - l^2 • p‖ / l^2 := by
        apply (le_div_iff₀ (sq_pos_of_pos hl₀)).2
        linarith only [lt_of_not_ge hk, hTriangle, hCarrier]
      have hFactor : 1 ≤ D * (‖k - l^2 • p‖ / l^2)^16 := by
        calc
          1 = D * (1 / 4 : ℝ)^16 := by norm_num [D]
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hDist 16) hD
      have hle : R k * ‖F k‖ ≤ D * G k := by
        calc
          _ ≤ ‖F k‖ := mul_le_of_le_one_left (norm_nonneg _)
            (inv_le_one_of_one_le₀ (one_le_pow₀ (hR₁ k)))
          _ ≤ _ := by
            dsimp only [G]
            rw [← mul_assoc]
            exact le_mul_of_one_le_left (norm_nonneg _) hFactor
      have hPow := pow_le_pow_left₀ (mul_nonneg (hR₀ k) (norm_nonneg (F k))) hle 2
      have hle : P k ≤ D^2 * (G k)^2 := by simpa only [P, mul_pow] using hPow
      exact hle.trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hPI : Integrable P := by
    refine hMaj.mono' (by dsimp only [P, R, F]; fun_prop) (.of_forall fun k => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hPoint k
  change (∫ k, P k) ≤ (C * L)^2
  calc
    _ ≤ ∫ k, (B * L)^2 * ‖F k‖^2 + D^2 * (G k)^2 := integral_mono hPI hMaj hPoint
    _ = (B * L)^2 * (∫ k, ‖F k‖^2) + D^2 * (∫ k, (G k)^2) := by
      rw [integral_add hM₁ hM₂]
      simp only [integral_const_mul]
    _ ≤ (B * L)^2 * K₀^2 + D^2 * (K₁₆ * L)^2 :=
      add_le_add (mul_le_mul_of_nonneg_left hMass (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hGB (sq_nonneg _))
    _ = L^2 * ((B * K₀)^2 + (D * K₁₆)^2) := by ring
    _ ≤ L^2 * C^2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hSum : (B * K₀)^2 + (D * K₁₆)^2 ≤ (B * K₀ + D * K₁₆)^2 := by
        nlinarith only [mul_nonneg hX hY]
      exact hSum.trans (pow_le_pow_left₀ (add_nonneg hX hY) (le_max_right _ _) 2)
    _ = _ := by ring

end QG.Scalar.Fields
