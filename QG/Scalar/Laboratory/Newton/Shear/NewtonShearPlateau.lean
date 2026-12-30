import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptTensorCoreLower
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearCutJets
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearOriginal

/-! Saturation of the physical shear cutoff under inverse dilation. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open QG.Scalar.Binding.ReceiptTensorCoreLower (weight_plateau_log)
open private radius from QG.Boson.Dyadic
open private norm_leg_le_radius radius_smul_of_nonneg from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearCutJets
open private trialPlane_nonzero from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearOriginal

set_option autoImplicit false

private theorem shear_plateau_of_nonzero (cut : ShearCut) (k : Shell 3)
    (hk : ∀ j, k j ≠ 0) : ∀ᶠ L : ℝ in atTop, cut.weight (L⁻¹ • k) = 1 := by
  have hRadius : 0 < radius k := (norm_pos_iff.mpr (hk 0)).trans_le (norm_leg_le_radius k 0)
  have hDiv : Tendsto (fun L : ℝ => L / (2 * radius k)) atTop atTop :=
    tendsto_id.atTop_div_const (mul_pos (by norm_num) hRadius)
  have hArg : Tendsto (fun L : ℝ => 2 + L / (2 * radius k)) atTop atTop := by
    simpa only [add_comm] using tendsto_atTop_add_const_right atTop 2 hDiv
  have hSqrt : Tendsto (fun L : ℝ => Real.sqrt (Real.log (2 + L / (2 * radius k)))) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).comp hArg
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop ((2 : ℝ)^cut.first * radius k),
    eventually_all.mpr (fun i : Fin 3 => hSqrt.eventually_ge_atTop (4 * radius k / ‖k i‖))]
    with L hL hStart hLeg
  have hScale : radius (L⁻¹ • k) = radius k / L := by
    rw [radius_smul_of_nonneg _ (inv_nonneg.mpr hL.le), div_eq_inv_mul]
  have hInv : (2 * radius (L⁻¹ • k))⁻¹ = L / (2 * radius k) := by
    rw [hScale, ← mul_div_assoc, inv_div]
  refine weight_plateau_log cut _ (by rw [hScale]; exact div_pos hRadius hL) ?_ ?_
  · rw [hScale, ← mul_div_assoc]
    exact (div_le_one hL).mpr hStart
  · intro i
    have hAperture := (div_le_iff₀ (norm_pos_iff.mpr (hk i))).mp (hLeg i)
    calc
      4 * radius (L⁻¹ • k) = (4 * radius k) / L := by rw [hScale, mul_div_assoc]
      _ ≤ (Real.sqrt (Real.log (2 + L / (2 * radius k))) * ‖k i‖) / L :=
        div_le_div_of_nonneg_right hAperture hL.le
      _ = _ := by
        rw [hInv]
        simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le),
          div_eq_mul_inv]
        ring

/-- Almost every plane triple eventually lies on the unit plateau of the
physical cutoff after inverse dilation. -/
theorem newton_shear_plateau (cut : ShearCut) :
    ∀ᵐ p : Space3 × Space3 ∂volume, ∀ᶠ L : ℝ in atTop,
      cut.weight (L⁻¹ • planeTriple p) = 1 :=
  trialPlane_nonzero.mono fun p hp => shear_plateau_of_nonzero cut (planeTriple p) hp

end QG.Scalar.Laboratory
