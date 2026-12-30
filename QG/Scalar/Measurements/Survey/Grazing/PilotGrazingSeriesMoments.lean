import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesExterior

/-! Full Fourier moments and low-frequency bounds for the physical grazing series. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission MeasureTheory
open scoped SchwartzMap

open private phase_norm from QG.Scalar.Measurements.Survey.Apparatus.PilotInfraredEnvelope
open private exteriorDensity exteriorDensity_sq_shift_integrable exteriorDensity_sq_integral
  from QG.Scalar.Measurements.Survey.Apparatus.PilotReciprocalExterior

set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem pilotGrazingSeries_moments (k : ℕ) (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q)
    {V d : ℝ} (hV : 0 ≤ V) (hd : 0 < d) (j m : ℕ) :
    ∃ K ≥ (1:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ (y p : Space3) (g : ℕ → 𝓢(Space3, ℂ)),
      d ≤ ‖p‖ → ‖p‖ ≤ V →
      (∀ i ≤ k, ∀ q, schwartzSeminormFamily ℝ Space3 ℂ q (g i) ≤ S q) →
      ∀ f : 𝓢(Space3, ℂ), (∀ u, faceFlatComplexFourier f u =
        (((l * Real.sqrt l)⁻¹ : ℝ) : ℂ) * grazingCarrierPhase (-u) y *
          ∑ i ∈ Finset.range (k+1), ((l⁻¹:ℝ):ℂ)^i * faceFlatComplexFourier (g i) (l⁻¹ • (u-l^2 • p))) →
      let A := fun u => (‖u - l^2 • p‖ / l^2)^m * (1+‖u‖/l^2)^j * ‖faceFlatComplexFourier f u‖
      Integrable (fun u => (A u)^2) volume ∧
      (∫ u, (A u)^2) ≤ (K*(l⁻¹)^m)^2 ∧
      ∀ u, ‖u‖ ≤ d*l^2/2 → ‖faceFlatComplexFourier f u‖ ≤ K*(l⁻¹)^m := by
  obtain ⟨B, hB, decay⟩ := grazingEnvelope_fourier_decay S hS (j+m+2)
  let D := ((k : ℝ)+1) * B
  have hD : 0 ≤ D := mul_nonneg (by positivity) hB
  let C := (V+2)^j * D
  have hC : 0 ≤ C := mul_nonneg (pow_nonneg (by positivity) _) hD
  let J := ∫ x, exteriorDensity x ^ 2
  have hJ : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  let K := max 1 (max (C * Real.sqrt J) (D / (d/2)^m))
  have hMomK : C * Real.sqrt J ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hLowK : D / (d/2)^m ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, le_max_left _ _, ?_⟩
  intro l hl y p g hpLow hpHigh hg f hf A
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  let ρ := l⁻¹
  have hρ : 0 < ρ := inv_pos.mpr hl₀
  have hρ₁ : ρ ≤ 1 := inv_le_one_of_one_le₀ hl
  let amp := ρ * Real.sqrt ρ
  have hAmp₀ : 0 ≤ amp := mul_nonneg hρ.le (Real.sqrt_nonneg _)
  have hAmp₁ : amp ≤ 1 := by
    have hSqrt : Real.sqrt ρ ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hρ₁
    exact (mul_le_of_le_one_right hρ.le hSqrt).trans hρ₁
  have hAmpEq : (l * Real.sqrt l)⁻¹ = amp := by
    dsimp only [ρ, amp]
    rw [Real.sqrt_inv, mul_inv_rev, mul_comm]
  have hAmpSq : amp^2 = ρ^3 := by
    dsimp only [amp]
    rw [mul_pow, Real.sq_sqrt hρ.le, ← pow_succ]
  let ξ := l^2 • p
  let X (u : Space3) := ρ • (u-ξ)
  have hX (u : Space3) : ‖X u‖ = ρ * ‖u-ξ‖ := by
    change ‖ρ • (u-ξ)‖ = _
    rw [norm_smul, Real.norm_of_nonneg hρ.le]
  have hξ (h₀ : ℝ) (hh : ‖p‖ ≤ h₀) : ‖ξ‖ ≤ h₀ * l^2 := by
    change ‖l^2 • p‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg l), mul_comm (l^2)]
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  have hWeight (u : Space3) : 1+‖u‖/l^2 ≤ (V+2) * (1+‖X u‖) := by
    have hTri : ‖u‖ ≤ ‖u-ξ‖ + V*l^2 := by
      calc
        _ = ‖u-ξ+ξ‖ := by rw [sub_add_cancel]
        _ ≤ ‖u-ξ‖ + ‖ξ‖ := norm_add_le _ _
        _ ≤ _ := add_le_add (le_refl _) (hξ V hpHigh)
    have hInvScale : 1 ≤ l^2 * ρ := by
      dsimp only [ρ]
      rw [pow_two, mul_assoc, mul_inv_cancel₀ hl₀.ne', mul_one]
      exact hl
    have hRatio : ‖u‖/l^2 ≤ ‖X u‖ + V := by
      apply (div_le_iff₀ (sq_pos_of_pos hl₀)).mpr
      rw [hX]
      nlinarith only [hTri, mul_le_mul_of_nonneg_right hInvScale (norm_nonneg (u-ξ))]
    nlinarith only [hRatio, hV, norm_nonneg (X u), mul_nonneg hV (norm_nonneg (X u))]
  have hDiff (u : Space3) : ‖u-ξ‖/l^2 = ρ * ‖X u‖ := by
    rw [hX]
    dsimp only [ρ]
    rw [div_eq_mul_inv, ← inv_pow, pow_two]
    ring
  have hFourier (u : Space3) :
      (1+‖X u‖)^(j+m+2) * ‖faceFlatComplexFourier f u‖ ≤ amp * D := by
    let v (i : ℕ) := ((ρ : ℝ) : ℂ)^i * faceFlatComplexFourier (g i) (X u)
    let W := (1+‖X u‖)^(j+m+2)
    have hW : 0 ≤ W := by dsimp only [W]; positivity
    have hTerm (i : ℕ) (hi : i ∈ Finset.range (k+1)) : W * ‖v i‖ ≤ B := by
      have hDecay : W * ‖faceFlatComplexFourier (g i) (X u)‖ ≤ B := by
        simpa only [W, div_one] using decay (d := 1) zero_lt_one (g i)
          (fun q => by simpa only [div_one] using hg i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) q) (X u)
      have hSmall : ‖v i‖ ≤ ‖faceFlatComplexFourier (g i) (X u)‖ := by
        dsimp only [v]
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hρ.le hρ₁)
      exact (mul_le_mul_of_nonneg_left hSmall hW).trans hDecay
    have hNorm : ‖faceFlatComplexFourier f u‖ = amp * ‖∑ i ∈ Finset.range (k+1), v i‖ := by
      rw [hf u, hAmpEq]
      change ‖(amp : ℂ) * grazingCarrierPhase (-u) y * ∑ i ∈ Finset.range (k+1), v i‖ = _
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hAmp₀, phase_norm, mul_one]
    change W * ‖faceFlatComplexFourier f u‖ ≤ _
    rw [hNorm, mul_left_comm W amp]
    apply mul_le_mul_of_nonneg_left _ hAmp₀
    calc
      _ ≤ W * ∑ i ∈ Finset.range (k+1), ‖v i‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) hW
      _ = ∑ i ∈ Finset.range (k+1), W * ‖v i‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ Finset.range (k+1), B := Finset.sum_le_sum hTerm
      _ = _ := by simp [D]
  let major (u : Space3) := (amp * (C * ρ^m))^2 * exteriorDensity (X u)^2
  have hMajor : Integrable major volume :=
    (exteriorDensity_sq_shift_integrable ξ hρ).const_mul _
  have hPoint (u : Space3) : (A u)^2 ≤ major u := by
    let t := 1+‖X u‖
    have hDist : ‖u-ξ‖/l^2 ≤ ρ*t := by
      rw [hDiff]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hρ.le
    have hSquare : 1+‖X u‖^2 ≤ t^2 := by dsimp only [t]; nlinarith only [norm_nonneg (X u)]
    have hProd : A u * (1+‖X u‖^2) ≤ amp * (C * ρ^m) := by
      calc
        _ ≤ (ρ*t)^m * ((V+2)*t)^j * ‖faceFlatComplexFourier f u‖ * t^2 := by
          have hWu : 1+‖u‖/l^2 ≤ (V+2)*t := hWeight u
          change ((‖u-ξ‖/l^2)^m * (1+‖u‖/l^2)^j * ‖faceFlatComplexFourier f u‖) *
            (1+‖X u‖^2) ≤ _
          gcongr
        _ = ((V+2)^j * ρ^m) * (t^(j+m+2) * ‖faceFlatComplexFourier f u‖) := by
          rw [mul_pow, mul_pow, pow_add, pow_add]
          ring
        _ ≤ ((V+2)^j * ρ^m) * (amp * D) := mul_le_mul_of_nonneg_left (hFourier u) (by positivity)
        _ = _ := by dsimp only [C]; ring
    have hBound : A u ≤ amp * (C * ρ^m) * exteriorDensity (X u) := by
      rw [exteriorDensity, ← div_eq_mul_inv]
      exact (le_div_iff₀ (by positivity : 0 < 1+‖X u‖^2)).mpr hProd
    have hAu : 0 ≤ A u := by dsimp only [A]; positivity
    simpa only [major, mul_pow] using pow_le_pow_left₀ hAu hBound 2
  have hInt : Integrable (fun u => (A u)^2) volume := by
    apply hMajor.mono' (by dsimp only [A]; fun_prop)
    exact ae_of_all _ fun u => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hPoint u
  refine ⟨hInt, ?_, ?_⟩
  · calc
      _ ≤ ∫ u, major u := integral_mono hInt hMajor hPoint
      _ = (amp * (C * ρ^m))^2 * ((ρ^3)⁻¹ * J) := by
        dsimp only [major, X, J]
        rw [integral_const_mul, exteriorDensity_sq_integral ξ hρ]
      _ = (C * Real.sqrt J * ρ^m)^2 := by
        simp only [mul_pow, hAmpSq, Real.sq_sqrt hJ]
        field_simp [hρ.ne']
      _ ≤ (K * (l⁻¹)^m)^2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hMomK (pow_nonneg hρ.le _)) _
  · intro u hu
    have hξLow : d*l^2 ≤ ‖ξ‖ := by
      change d*l^2 ≤ ‖l^2 • p‖
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg l), mul_comm d]
      exact mul_le_mul_of_nonneg_left hpLow (sq_nonneg _)
    have hTri : ‖ξ‖ ≤ ‖u-ξ‖ + ‖u‖ := by
      calc
        _ = ‖-(u-ξ)+u‖ := by rw [show -(u-ξ)+u = ξ by abel]
        _ ≤ _ := by simpa only [norm_neg] using norm_add_le (-(u-ξ)) u
    have hSep : (d/2)*l ≤ ‖X u‖ := by
      have hSep' : d*l^2/2 ≤ ‖u-ξ‖ := by linarith only [hu, hξLow, hTri]
      rw [hX]
      calc
        _ = ρ * (d*l^2/2) := by dsimp only [ρ]; field_simp [hl₀.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hSep' hρ.le
    have hPow : ((d/2)*l)^m ≤ (1+‖X u‖)^(j+m+2) :=
      (pow_le_pow_left₀ (by positivity) (hSep.trans (le_add_of_nonneg_left zero_le_one)) _).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by omega))
    have hLow : ‖faceFlatComplexFourier f u‖ * ((d/2)*l)^m ≤ D := by
      calc
        _ ≤ ‖faceFlatComplexFourier f u‖ * (1+‖X u‖)^(j+m+2) :=
          mul_le_mul_of_nonneg_left hPow (norm_nonneg _)
        _ ≤ amp * D := by rw [mul_comm]; exact hFourier u
        _ ≤ _ := mul_le_of_le_one_left hD hAmp₁
    calc
      _ ≤ D / ((d/2)*l)^m := (le_div_iff₀ (by positivity)).mpr hLow
      _ = (D / (d/2)^m) * ρ^m := by
        dsimp only [ρ]
        rw [mul_pow, div_eq_mul_inv D, mul_inv_rev, inv_pow, div_eq_mul_inv D]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hLowK (pow_nonneg hρ.le _)

end QG.Scalar.Measurements.Stations
