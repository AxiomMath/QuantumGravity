import QG.Scalar.Dynamics.Einstein.MarkedWords.ClippedCaps

/-! The physical energy and clipped square projections on propagated shells. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Scalar.Fields
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

open private energyProjection_of_shell freeTotal_eq_mass_mul mass_pos
  from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph

set_option autoImplicit false

/-- At the original dyadic price, the propagated shell bounds fix both
the physical energy projection and the clipped square projection. -/
theorem propagated_clipped_caps {c : Constants} {K : ℝ} (hK : 1 ≤ K) :
    ∃ D ≥ (1 : ℝ), ∀ (j : ℕ) (v : completedHilbert.E),
      (∀ n, ∀ᵐ k ∂volume, completedSectors.wave n v k ≠ 0 → ResponsePropagationShell c K (r j) k) →
      ClippedCaps c D (r j) v := by
  obtain ⟨B, hB, hShell⟩ := response_clipped_square_shell (c := c) hK
  let energyCoeff := (c.mass * B) * B^(5/3 : ℝ)
  let squareCoeff := B * B^(17/12 : ℝ)
  let D := max 1 (max energyCoeff squareCoeff)
  have hEnergyD : energyCoeff ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hSquareD : squareCoeff ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hB₀ := zero_le_one.trans hB
  have hMass : 0 < c.mass := mass_pos
  refine ⟨D, le_max_left _ _, fun j v hv => ?_⟩
  have hj₀ := zero_le_one.trans (r_one_le j)
  have hCaps (n : ℕ) : ∀ᵐ k ∂volume, completedSectors.wave n v k ≠ 0 →
      (freeTotal c.hbar k).1 ≤ D*(r j)^(5/3 : ℝ) ∧
      (clippedSquare c.hbar).value n k ≤ D*(r j)^(17/12 : ℝ) := by
    filter_upwards [hv n] with k hk hw
    obtain ⟨d, hd, hPrice, hEnergy, hSquare⟩ := hShell (hk hw)
    have hd₀ := zero_le_one.trans hd
    have hScale (p : ℝ) (hp : 0 ≤ p) : d^((3/5 : ℝ)*p) ≤ B^p * (r j)^p := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hd₀ _) hPrice hp
      rwa [← Real.rpow_mul hd₀, Real.mul_rpow hB₀ hj₀] at h
    constructor
    · have hDyad : d ≤ B^(5/3 : ℝ) * (r j)^(5/3 : ℝ) := by
        simpa only [show (3/5 : ℝ)*(5/3) = 1 by norm_num, Real.rpow_one] using hScale (5/3) (by norm_num)
      rw [freeTotal_eq_mass_mul]
      calc
        _ ≤ c.mass * (B*d) := mul_le_mul_of_nonneg_left hEnergy hMass.le
        _ = (c.mass * B)*d := (mul_assoc ..).symm
        _ ≤ (c.mass * B) * (B^(5/3 : ℝ) * (r j)^(5/3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hDyad (mul_nonneg hMass.le hB₀)
        _ = energyCoeff * (r j)^(5/3 : ℝ) := (mul_assoc ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hEnergyD (Real.rpow_nonneg hj₀ _)
    · have hPow : d^(17/20 : ℝ) ≤ B^(17/12 : ℝ) * (r j)^(17/12 : ℝ) := by
        simpa only [show (3/5 : ℝ)*(17/12) = 17/20 by norm_num] using hScale (17/12) (by norm_num)
      calc
        _ ≤ B*d^(17/20 : ℝ) := hSquare
        _ ≤ B * (B^(17/12 : ℝ) * (r j)^(17/12 : ℝ)) := mul_le_mul_of_nonneg_left hPow hB₀
        _ = squareCoeff * (r j)^(17/12 : ℝ) := (mul_assoc ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hSquareD (Real.rpow_nonneg hj₀ _)
  constructor
  · unfold ShiftCap
    apply energyProjection_of_shell (base c) measurableSet_Iic v
    intro n
    filter_upwards [hCaps n] with k hk σ hσ
    exact (hk (fun hZero => hσ (congrFun hZero σ))).1
  · unfold SquareCap clippedSquareSpectrum
    apply completedSectors.ext
    intro n
    filter_upwards [hCaps n,
      (clippedSquare c.hbar).spectral_event completedSectors _ measurableSet_Iic n v] with k hk hWave
    rw [hWave]
    by_cases hZero : completedSectors.wave n v k = 0
    · simp only [hZero, ite_self]
    · exact ite_eq_left (mem_Iic.mpr (hk hZero).2)

/-- An `Under` column satisfies both clipped caps uniformly at the
original dyadic price. -/
theorem ShiftRows.under_clipped_caps {c : Constants} (R : ShiftRows c) {K : ℝ} (hK : 1 ≤ K) :
    ∃ D ≥ (1 : ℝ), ∀ j v, R.Under (K * r j) v → ClippedCaps c D (r j) v := by
  obtain ⟨B, hB, hShell⟩ := R.under_propagated_shell hK
  obtain ⟨D, hD, hCaps⟩ := propagated_clipped_caps (c := c) hB
  exact ⟨D, hD, fun j v hv => hCaps j v (hShell j v hv)⟩

end QG.Scalar.Dynamics.Radiation
