import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesMoments
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchPhysical

noncomputable section

open MeasureTheory Set
open scoped Matrix SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem flight_frame_cone (n : ℕ) (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q) :
    ∃ C ≥ (1:ℝ), ∀ {l : ℝ}, 16 ≤ l → ∀ (y p : Space3)
      (Z : Matrix (Fin 3) (Fin 3) ℂ) (q : ℕ → Component → MvPolynomial (Fin 3) ℂ)
      (g : ℕ → Component → 𝓢(Space3, ℂ)), 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    (∀ i ≤ n, ∀ a, (∀ x : Space3, g i a x = pilotGrazingEval Z (q i a) (fun j => x j)) ∧
      ∀ j, schwartzSeminormFamily ℝ Space3 ℂ j (g i a) ≤ S j) →
    let r := l * Real.sqrt l
    0 < r ∧ 2*r ≤ ‖l^2 • p‖ ∧ r/l^2 ≤ (Real.sqrt l)⁻¹ ∧
    ∀ a, ∀ f : 𝓢(Space3, ℂ), (∀ x, f x = pilotGrazingSeries l y p Z q n a x) →
      let U := {k : Space3 | r ≤ ‖k-l^2 • p‖}
      (∫ k in U, ‖faceFlatComplexFourier f k‖^2) ≤ (C*l⁻¹)^2 ∧
      (∫ k in U, ((1+‖k‖/l^2)*‖faceFlatComplexFourier f k‖)^2) ≤ (C*l⁻¹)^2 := by

  have hV : (0 : ℝ) ≤ 2 := by norm_num
  obtain ⟨A₀, hA₀, hExt₀⟩ := pilotGrazingSeries_exterior (τ := Component) n S hS hV 0 2
  obtain ⟨A₁, hA₁, hExt₁⟩ := pilotGrazingSeries_exterior (τ := Component) n S hS hV 1 2
  let C := max 1 (max A₀ A₁)
  have hC₀ : A₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₁ : A₁ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro l hl y p Z q g hp₀ hp₁ hg r
  have hl₁ : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 16).trans hl
  have hl₀ : 0 < l := zero_lt_one.trans_le hl₁
  have hs₀ : 0 < Real.sqrt l := Real.sqrt_pos.2 hl₀
  have hs₄ : 4 ≤ Real.sqrt l := by
    calc
      (4 : ℝ) = Real.sqrt ((4 : ℝ)^2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt l := Real.sqrt_le_sqrt (by norm_num; exact hl)
  have hsBound : 4 * Real.sqrt l ≤ l := by
    simpa only [Real.mul_self_sqrt hl₀.le] using mul_le_mul_of_nonneg_right hs₄ hs₀.le
  refine ⟨mul_pos hl₀ hs₀, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (sq_nonneg l)]
    calc
      2 * r ≤ (1 / 2 : ℝ) * l^2 := by
        change 2 * (l * Real.sqrt l) ≤ _
        nlinarith only [mul_le_mul_of_nonneg_left hsBound hl₀.le]
      _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hp₀ (sq_nonneg l)
  · apply le_of_eq
    calc
      r / l^2 = Real.sqrt l / l := by dsimp only [r]; field_simp [hl₀.ne']
      _ = Real.sqrt l / (Real.sqrt l)^2 := by rw [Real.sq_sqrt hl₀.le]
      _ = _ := by field_simp [hs₀.ne']
  · intro a f hf U
    have hU : MeasurableSet U := by
      dsimp only [U]
      exact measurableSet_le measurable_const (by fun_prop)
    have hFar (k : Space3) (hk : k ∈ U) : Real.sqrt l ≤ l⁻¹ * ‖k - l^2 • p‖ := by
      change r ≤ ‖k - l^2 • p‖ at hk
      calc
        Real.sqrt l = l⁻¹ * r := by
          dsimp only [r]
          rw [← mul_assoc, inv_mul_cancel₀ hl₀.ne', one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr hl₀.le)
    have hScale {A : ℝ} (hA : 0 ≤ A) (hAC : A ≤ C) :
        (A / (Real.sqrt l)^2)^2 ≤ (C * l⁻¹)^2 := by
      rw [Real.sq_sqrt hl₀.le, div_eq_mul_inv]
      have hi : 0 ≤ l⁻¹ := inv_nonneg.mpr hl₀.le
      exact pow_le_pow_left₀ (mul_nonneg hA hi) (mul_le_mul_of_nonneg_right hAC hi) 2
    obtain ⟨f₀, hf₀, _, hTail₀⟩ := hExt₀ hl₁ y p Z q g hp₁ hg a
    obtain ⟨f₁, hf₁, _, hTail₁⟩ := hExt₁ hl₁ y p Z q g hp₁ hg a
    have he₀ : f₀ = f := SchwartzMap.ext fun x => (hf₀ x).trans (hf x).symm
    have he₁ : f₁ = f := SchwartzMap.ext fun x => (hf₁ x).trans (hf x).symm
    subst f₀
    subst f₁
    exact ⟨by simpa only [pow_zero, one_mul] using
      (((hTail₀ (Real.sqrt l) hs₀ U hU).2 hFar).2).trans (hScale hA₀ hC₀),
      by simpa only [pow_one] using
        (((hTail₁ (Real.sqrt l) hs₀ U hU).2 hFar).2).trans (hScale hA₁ hC₁)⟩

end QG.Scalar.Fields
