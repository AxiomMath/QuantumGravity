import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesMoments
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchPhysical

noncomputable section

open MeasureTheory Set
open scoped Matrix SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private physical_complex_parseval_sq
  from QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchPhysical

set_option maxHeartbeats 1000000 in
theorem flight_frame_scalar (n : ℕ) (S : ℕ × ℕ → ℝ) (hS : ∀ q, 0 ≤ S q) :
    ∃ C ≥ (1:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ (y p : Space3)
      (Z : Matrix (Fin 3) (Fin 3) ℂ) (q : ℕ → Component → MvPolynomial (Fin 3) ℂ)
      (g : ℕ → Component → 𝓢(Space3, ℂ)), 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    (∀ i ≤ n, ∀ a, (∀ x : Space3, g i a x = pilotGrazingEval Z (q i a) (fun j => x j)) ∧
      ∀ j, schwartzSeminormFamily ℝ Space3 ℂ j (g i a) ≤ S j) →
    q 0 sc = 0 →
    ∀ f : 𝓢(Space3, ℂ), (∀ x, f x = pilotGrazingSeries l y p Z q n sc x) →
      (∫ k, ‖faceFlatComplexFourier f k‖^2) ≤ (C*l⁻¹)^2 := by

  have hV : (0 : ℝ) ≤ 2 := by norm_num
  have hd : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨_, _, hExterior⟩ := pilotGrazingSeries_exterior (τ := Component) n S hS hV 0 0
  obtain ⟨K, hK, hMoment⟩ := pilotGrazingSeries_moments n S hS hV hd 0 0
  refine ⟨K, hK, ?_⟩
  intro l hl y p Z q g hp₀ hp₁ hg hq₀ f hf
  -- Shift the coefficients by one place and append a zero to retain order n.
  let q' (i : ℕ) (a : Component) := if i < n then q (i+1) a else 0
  let g' (i : ℕ) (a : Component) := if i < n then g (i+1) a else 0
  have hg' (i : ℕ) (_hi : i ≤ n) (a : Component) :
      (∀ x : Space3, g' i a x = pilotGrazingEval Z (q' i a) (fun j => x j)) ∧
      ∀ j, schwartzSeminormFamily ℝ Space3 ℂ j (g' i a) ≤ S j := by
    by_cases h : i < n
    · simpa only [q', g', ite_eq_left h] using hg (i+1) (Nat.succ_le_of_lt h) a
    · constructor
      · intro x
        simp [q', g', h, pilotGrazingEval]
      · intro j
        simpa [g', h] using hS j
  obtain ⟨f', hf', hFourier, _⟩ := hExterior hl y p Z q' g' hp₁ hg' sc
  have hEq : f = l⁻¹ • f' := by
    apply SchwartzMap.ext
    intro x
    rw [hf x, smul_apply, hf' x, Complex.real_smul]
    let w (i : ℕ) := pilotGrazingWave l y (l^2 • p) (pilotGrazingEval Z (q i sc)) x
    let w' (i : ℕ) := pilotGrazingWave l y (l^2 • p) (pilotGrazingEval Z (q' i sc)) x
    let ρ : ℂ := (l⁻¹ : ℝ)
    change (∑ i ∈ Finset.range (n+1), ρ^i * w i) =
      ρ * (∑ i ∈ Finset.range (n+1), ρ^i * w' i)
    have hw₀ : w 0 = 0 := by simp [w, hq₀, pilotGrazingWave, pilotGrazingEval]
    have hw'ₙ : w' n = 0 := by simp [w', q', pilotGrazingWave, pilotGrazingEval]
    rw [Finset.sum_range_succ', hw₀, mul_zero, add_zero,
      Finset.sum_range_succ, hw'ₙ, mul_zero, add_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hw : w' i = w (i+1) := by simp [w', w, q', Finset.mem_range.mp hi]
    rw [hw, pow_succ', mul_assoc]
  have hMass : (∫ k, ‖faceFlatComplexFourier f' k‖^2) ≤ K^2 := by
    simpa only [pow_zero, one_mul, mul_one] using
      (hMoment hl y p (fun i => g' i sc) hp₀ hp₁ (fun i hi => (hg' i hi sc).2) f' hFourier).2.1
  have hρ : 0 ≤ l⁻¹ := inv_nonneg.mpr (zero_le_one.trans hl)
  rw [physical_complex_parseval_sq f, hEq]
  simp_rw [smul_apply, norm_smul, Real.norm_of_nonneg hρ, mul_pow]
  rw [integral_const_mul, ← physical_complex_parseval_sq f']
  simpa only [mul_pow, mul_comm (K^2)] using mul_le_mul_of_nonneg_left hMass (sq_nonneg (l⁻¹))

end QG.Scalar.Fields
