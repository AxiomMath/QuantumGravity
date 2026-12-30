import QG.Scalar.Dynamics.Einstein.MarkedWords.BlockMotion
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

/-! The clipped-square tail of a capped motion in the retained dyad scale. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields

namespace QG.Scalar.Dynamics.Radiation

open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false

/-- On each sufficiently large retained dyad the upper square projection
annihilates the capped comparison column, leaving only the rapid norm error. -/
theorem CappedMotion.dyad_tail {c : Constants}
    {V : ProbeFamily} (h : CappedMotion c V)
    {K N : ℝ} (hK : 1 ≤ K) (hN : 0 ≤ N) :
    ∃ D ≥ (1 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ a : ProbePoint, ∀ v,
      ClippedCaps c K (r j) v →
        ‖(clippedSquareSpectrum completedSectors c.hbar).P
          (Ioi (D * (r j)^(17/12 : ℝ))) (V a v)‖ ≤ (r j)^(-N) * ‖v‖ := by
  obtain ⟨D, hD, hOut⟩ := h K hK
  refine ⟨D, hK.trans hD, ?_⟩
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hScale := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5/3)).comp hr
  filter_upwards [hScale.eventually (hOut N hN)] with j hj
  simp only [Function.comp_apply] at hj
  intro a v hv
  have hr₁ : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have hr₀ : 0 ≤ r j := zero_le_one.trans hr₁
  have hPower : ((r j)^(5/3 : ℝ))^(17/20 : ℝ) = (r j)^(17/12 : ℝ) := by
    rw [← Real.rpow_mul hr₀]
    norm_num
  have hInput : SquareCap c (K * ((r j)^(5/3 : ℝ))^(17/20 : ℝ)) v := by
    rw [hPower]
    exact hv.2
  obtain ⟨z, _, hz, _, hErr⟩ := hj a v hv.1 hInput
  let E := clippedSquareSpectrum completedSectors c.hbar
  let b := D * (r j)^(17/12 : ℝ)
  let Q := E.P (Ioi b)
  rw [hPower] at hz
  have hZero : Q z = 0 := by
    change E.P (Iic b) z = z at hz
    have hComp := outer_projection_compl E (measurableSet_Iic (a := b)) z
    rw [compl_Iic, hz] at hComp
    exact add_left_cancel (hComp.trans (add_zero z).symm)
  have hContract : ‖Q (V a v - z)‖ ≤ ‖V a v - z‖ :=
    (fromSpectral E).contract measurableSet_Ioi _
  rw [map_sub, hZero, sub_zero] at hContract
  have hRate : ((r j)^(5/3 : ℝ))^(-N) ≤ (r j)^(-N) := by
    rw [← Real.rpow_mul hr₀]
    exact Real.rpow_le_rpow_of_exponent_le hr₁ (by linarith only [hN])
  exact hContract.trans (hErr.trans (mul_le_mul_of_nonneg_right hRate (norm_nonneg _)))

end QG.Scalar.Dynamics.Radiation
