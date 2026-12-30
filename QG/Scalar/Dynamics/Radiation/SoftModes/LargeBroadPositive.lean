import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel

/-! Positive polynomial weights of the physical amplitude. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open private softLabel_unscaled from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private amp_indicator_norm_le from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut
open private response_normAmp_add from QG.Scalar.Fields.Probes.Moments.ResponseSquareLargeCenter

set_option autoImplicit false

/-- The unweighted amplitude controls low momenta, and the order-`m`
energy amplitude controls the positive polynomial weight at high momenta. -/
theorem broad_positive_price (c : Constants) (m : ℕ) (M : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {y : Amp}, SmoothEnergy y → xNorm m y ≤ M →
      Amplitude (toAmp c y) → normAmp (toAmp c y) ≤ L^(1/20000 : ℝ) →
      let g := weightAmp (fun k => (1+‖k‖)^m) (toAmp c y)
      Amplitude g ∧ normAmp g ≤ L^(1/10000 : ℝ) := by
  let H := (Real.sqrt c.hbar)⁻¹ * (2^m * max M 0)
  have hsqrt : 0 < Real.sqrt c.hbar := Real.sqrt_pos.mpr c.quantum
  have hinv : 0 ≤ (Real.sqrt c.hbar)⁻¹ := (inv_pos.mpr hsqrt).le
  have hH : 0 ≤ H := mul_nonneg hinv (mul_nonneg (by positivity) (le_max_right _ _))
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (show (0 : ℝ) < 1/20000 by norm_num)).eventually_ge_atTop (2^m+H)]
    with L hL hLarge
  intro y hy hM hf hSize g
  let f := toAmp c y
  let W (k : Space3) : ℝ := (1+‖k‖)^m
  let A : Set Space3 := {k | ‖k‖ ≤ 1}
  let low := A.indicator f
  have hA : MeasurableSet A := measurableSet_le measurable_norm measurable_const
  have hW : Measurable W := by unfold W; fun_prop
  have hW₀ (k : Space3) : 0 ≤ W k := by unfold W; positivity
  have hLowAmp : Amplitude low := amplitude_indicator hf hA
  have hOne : weightAmp (fun _ : Space3 => (1 : ℝ)) low = low := by
    funext k
    simp [weightAmp]
  have hLowDom (k : Space3) : |A.indicator W k| ≤ (2 : ℝ)^m * |(1 : ℝ)| := by
    rw [abs_one, mul_one]
    by_cases hk : k ∈ A
    · rw [indicator_of_mem hk, abs_of_nonneg (hW₀ k)]
      exact pow_le_pow_left₀ (by positivity) (by linarith [show ‖k‖ ≤ 1 from hk]) m
    · rw [indicator_of_notMem hk, abs_zero]
      positivity
  obtain ⟨hLow, hLowNorm⟩ := weightAmp_budget hLowAmp (hW.indicator hA)
    (show Amplitude (weightAmp (fun _ : Space3 => (1 : ℝ)) low) from hOne.symm ▸ hLowAmp)
    (by positivity : 0 ≤ (2 : ℝ)^m) hLowDom
  have hLowEq : weightAmp (A.indicator W) low = weightAmp W low := by
    funext k
    by_cases hk : k ∈ A <;> simp [weightAmp, low, hk]
  rw [hLowEq] at hLow hLowNorm
  rw [hOne] at hLowNorm
  have hLowPrice : normAmp (weightAmp W low) ≤ 2^m * L^(1/20000 : ℝ) :=
    hLowNorm.trans (mul_le_mul_of_nonneg_left ((amp_indicator_norm_le hf hA).trans hSize) (by positivity))
  obtain ⟨hSoft, hSoftNorm⟩ := softLabel_unscaled c hy m
  have hHighDom (k : Space3) :
      |Aᶜ.indicator W k| ≤ (Real.sqrt c.hbar)⁻¹ * |softConcentrationWeight c m k| := by
    by_cases hk : k ∈ A
    · rw [indicator_of_notMem (show k ∉ Aᶜ from fun h => h hk), abs_zero]
      exact mul_nonneg hinv (abs_nonneg _)
    · have hk' : 1 ≤ ‖k‖ := le_of_lt (lt_of_not_ge hk)
      have hRoot : Real.sqrt c.hbar ≤ Real.sqrt (c.hbar * ‖k‖) :=
        Real.sqrt_le_sqrt (le_mul_of_one_le_right c.quantum.le hk')
      rw [indicator_of_mem (show k ∈ Aᶜ from hk), abs_of_nonneg (hW₀ k),
        abs_of_nonneg (show 0 ≤ softConcentrationWeight c m k by unfold softConcentrationWeight; positivity)]
      calc
        _ = (Real.sqrt c.hbar)⁻¹ * (W k * Real.sqrt c.hbar) := by
          rw [mul_left_comm, inv_mul_cancel₀ hsqrt.ne', mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRoot (hW₀ k)) hinv
  obtain ⟨hHigh, hHighNorm⟩ := weightAmp_budget hf (hW.indicator hA.compl) hSoft hinv hHighDom
  have hHighPrice : normAmp (weightAmp (Aᶜ.indicator W) f) ≤ H :=
    hHighNorm.trans (mul_le_mul_of_nonneg_left
      (hSoftNorm.trans (mul_le_mul_of_nonneg_left (hM.trans (le_max_left _ _)) (by positivity))) hinv)
  have hSplit : g = weightAmp W low + weightAmp (Aᶜ.indicator W) f := by
    funext k
    by_cases hk : k ∈ A <;> simp [g, f, W, low, weightAmp, hk]
  rw [hSplit]
  refine ⟨amplitude_add hLow hHigh, (response_normAmp_add hLow hHigh).trans ?_⟩
  calc
    _ ≤ 2^m * L^(1/20000 : ℝ) + H := add_le_add hLowPrice hHighPrice
    _ ≤ (2^m+H) * L^(1/20000 : ℝ) := by
      rw [add_mul]
      exact add_le_add le_rfl (le_mul_of_one_le_right hH (Real.one_le_rpow hL (by norm_num)))
    _ ≤ L^(1/20000 : ℝ)*L^(1/20000 : ℝ) :=
      mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg (zero_le_one.trans hL) _)
    _ = _ := by
      rw [← Real.rpow_add (zero_lt_one.trans_le hL)]
      norm_num

end QG.Scalar.Dynamics.Radiation
