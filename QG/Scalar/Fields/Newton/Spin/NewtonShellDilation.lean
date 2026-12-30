import QG.Boson.Motion
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs
import QG.Scalar.Laboratory.Paths.PathExportInverse

/-! The incident displaced column in the physical shell frame. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private pathExport_label_energy pathExport_norm_scaled from QG.Scalar.Laboratory.Paths.PathExportInverse

set_option autoImplicit false

/-- The displacement label expressed at the physical shell radius. -/
def newtonShellLabel (f : Amp) (L r : ℝ) : Amp := (L/r) • dilate (L/r) f

/-- The energy centre of the shell label acquires one factor of the dilation ratio. -/
theorem newton_shell_label_spec {c : Constants} {f : Amp} {L r : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hf : Amplitude f) (hfE : Amplitude (toEnergy c f)) :
    Amplitude (newtonShellLabel f L r) ∧ Amplitude (toEnergy c (newtonShellLabel f L r)) ∧
      normAmp (toEnergy c (newtonShellLabel f L r))^2 = (L/r) * normAmp (toEnergy c f)^2 := by
  have hRatio := div_pos hL hr
  have hEnergy : toEnergy c (newtonShellLabel f L r) =
      Real.sqrt (L/r) • dilate (L/r) (toEnergy c f) := by
    simpa only [newtonShellLabel, one_mul] using pathExport_label_energy c f hRatio 1
  refine ⟨line_valid (dilate_valid hRatio hf) _, ?_, ?_⟩
  · rw [hEnergy]
    exact line_valid (dilate_valid hRatio hfE) _
  · rw [hEnergy, pathExport_norm_scaled hfE hRatio (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hRatio.le]

/-- Undoing the shell dilation leaves the corresponding displacement on
the incident vector scaled by the radius ratio. -/
theorem newton_shell_dilation {H : Hilbert} (S : Sectors H) {f : Amp} {L r : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hf : Amplitude f) (v : H.E) :
    (S.scaling r).symm (S.scaling L (S.displacement (L • f) v)) =
      S.displacement (r • newtonShellLabel f L r) (S.scaling (L/r) v) := by
  have hRatio := div_pos hL hr
  have hMul : r * (L/r) = L := by rw [mul_comm, div_mul_cancel₀ _ hr.ne']
  have hScale (w : H.E) : (S.scaling r).symm (S.scaling L w) = S.scaling (L/r) w := by
    apply (S.scaling r).injective
    rw [LinearIsometryEquiv.apply_symm_apply, S.scaling_compose hr hRatio, hMul]
  have hLabel : dilate (L/r) (L • f) = r • newtonShellLabel f L r := by
    rw [show dilate (L/r) (L • f) = L • dilate (L/r) f from dilate_smul_amp (L/r) L f,
      newtonShellLabel, smul_smul, hMul]
  rw [hScale, S.scaling_displacement hRatio (line_valid hf L), hLabel]

/-- A uniform upper bound on the reciprocal dilation ratio bounds the
order-sixteen free-energy graph in the shell frame. -/
theorem newton_shell_dilation_graph {c : Constants} {H : Hilbert} (S : Sectors H)
    {L r B : ℝ} (hL : 0 < L) (hr : 0 < r) (hB : 1 ≤ B) (hrB : r ≤ B * L)
    {v y : H.E} (hy : Graph ((S.fock c.hbar).energy.power 16) v y) :
    (S.fock c.hbar).energy.graphBound 16 (S.scaling (L/r) v) (B^16 * ‖y‖) := by
  obtain ⟨w, hw, hwN⟩ := sharpReturn_scaling_power c S (div_pos hL hr)
    (by norm_num : (0 : ℝ) ≤ 16) hy
  have hMax : max 1 (L/r)⁻¹ ≤ B := max_le hB (by
    rw [inv_div]
    exact (div_le_iff₀ hL).mpr hrB)
  have hPower : (max 1 (L/r)⁻¹) ^ (16 : ℝ) ≤ B ^ (16 : ℕ) := by
    change (max 1 (L/r)⁻¹) ^ ((16 : ℕ) : ℝ) ≤ B ^ (16 : ℕ)
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hMax 16
  exact ⟨w, hw, hwN.trans (mul_le_mul_of_nonneg_right hPower (norm_nonneg _))⟩

end QG.Scalar.Fields
