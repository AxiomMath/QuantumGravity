import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadCenter
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadPositive
import QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadLinear

/-! Uniform charge and annular centre inputs for the tangent estimates. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering
open private bare_norm_le_weighted from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private normAmp_dilate from QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- The ordinary and order-two amplitude bounds supply a common input
constant for both charge lines and every annular centre. -/
theorem broad_tangent_inputs (c : Constants) (H : ℝ) :
    ∃ A ≥ (1:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ {y : Amp}, SmoothEnergy y →
      Amplitude (toAmp c y) → xNorm 2 y ≤ H → normAmp (toAmp c y) ≤ H →
      (∀ B t : ℝ, normAmp
        (Complex.I • weightAmp (newtonChargeWeight c l B t) (toAmp c y)) ≤ A) ∧
      ∀ {N : ℕ} (w : SplittingWindows N c) (i : ℕ),
        let s := idealColourCutRadius w i
        let z := wickVertexDyadicStageLength (w.J i)
        let d := normAmp (idealColourLocalCenter w i (dilate l (l • toAmp c y)))
        d/l ≤ A ∧ (1+6*l/s)^2*d ≤ l*(144*z)^2*A := by
  obtain ⟨L₀,hH,hPositive⟩ :=
    (((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/20000)).eventually_ge_atTop H).and
      (broad_positive_price c 2 H)).exists
  let K := c.length^2 * (2/Real.sqrt c.hbar) * (2:ℝ)^2
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let A := max 1 (max (K*H) (max H (L₀^(1/10000:ℝ))))
  have hChargePrice : K*H ≤ A := (le_max_left ..).trans (le_max_right ..)
  have hBarePrice : H ≤ A := ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)
  have hPositivePrice : L₀^(1/10000:ℝ) ≤ A :=
    ((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)
  refine ⟨A,le_max_left ..,?_⟩
  intro l hl y hy hf hEnergy hNorm
  have hl₀ := zero_lt_one.trans_le hl
  constructor
  · intro B t
    obtain ⟨hg,hWeighted,hBound⟩ := broad_charge_label c 0 hy hf l B t
    have hCharge : normAmp (weightAmp (labelWeight 0)
        (Complex.I • weightAmp (newtonChargeWeight c l B t) (toAmp c y))) ≤ K*xNorm 2 y := hBound
    exact (bare_norm_le_weighted hg 0 hWeighted).trans
      (hCharge.trans ((mul_le_mul_of_nonneg_left hEnergy hK).trans hChargePrice))
  · intro N w i s z d
    obtain ⟨hWeighted,hBound⟩ := hPositive hy hEnergy hf (hNorm.trans hH)
    let f := toAmp c y
    let F := dilate l (l • f)
    have hF : Amplitude F := dilate_valid hl₀ (line_valid hf l)
    have hCentre := (idealColourLocalCenter_amplitude w i hF).1
    have hLocal : d ≤ normAmp F := by
      apply normAmp_le_of_component_le hCentre hF
      intro k b
      by_cases hk : k ∈ idealColourLocalRegion w i <;> simp [idealColourLocalCenter,hk]
    have hFN : normAmp F = l * normAmp f := by
      dsimp only [F]
      rw [normAmp_dilate hl₀, normAmp_real_smul l hf, abs_of_pos hl₀]
    constructor
    · apply (div_le_iff₀ hl₀).2
      calc
        d ≤ l * normAmp f := hLocal.trans_eq hFN
        _ ≤ l * A := mul_le_mul_of_nonneg_left (hNorm.trans hBarePrice) hl₀.le
        _ = A * l := mul_comm ..
    · exact (broad_center_cut w i 2 hl₀ hf hWeighted).trans
        (mul_le_mul_of_nonneg_left (hBound.trans hPositivePrice) (mul_nonneg hl₀.le (sq_nonneg _)))

end QG.Scalar.Dynamics.Radiation
