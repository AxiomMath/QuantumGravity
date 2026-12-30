import QG.Scalar.Laboratory.Communication.Controllers.JointOrdinary
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut
import QG.Spectral.PowerLimits

/-! Polynomial joint graph control for ordinary displacement without an infrared weight. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition QG.Spectral
open QG.Scalar.Measurements.Laboratory (jointLabelWeight jointWeyl_power_polynomial)
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private returnLabelCut returnLabelCut_measurable returnLabelCut_tendsto
  weightAmp_indicator amp_indicator_norm_le from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut

set_option autoImplicit false

/-- Ordinary Weyl displacement preserves the joint energy graph with
the polynomial cost in the label's joint weight alone. -/
theorem ordinary_joint_power {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 < h) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {g : Amp}, Amplitude g →
      Amplitude (weightAmp (jointLabelWeight (m + 2)) g) →
      ∀ {v z : H.E}, Graph ((S.jointEnergy h 1).power m) v z →
        (S.jointEnergy h 1).graphBound m (S.displacement g v)
          ((C * (1 + normAmp (weightAmp (jointLabelWeight (m + 2)) g)) ^ 2) ^ m * ‖z‖) := by
  obtain ⟨C, hC, hPower⟩ := jointWeyl_power_polynomial S hh m
  refine ⟨C, hC, ?_⟩
  intro g hg hw v z hz
  let E := S.jointEnergy h 1
  let gCut (n : ℕ) := (returnLabelCut n).indicator g
  have hG (n : ℕ) : Amplitude (gCut n) := amplitude_indicator hg (returnLabelCut_measurable n)
  have hDisplacement : Tendsto (fun n => S.displacement (gCut n) v) atTop
      (𝓝 (S.displacement g v)) := S.displacement_tendsto hG hg (returnLabelCut_tendsto hg) v
  refine powerLimitBound (A := fun _ => E) (fun _ => tendsto_const_nhds)
    (Nat.cast_nonneg m) hDisplacement (Eventually.of_forall fun n => ?_).frequently
  have hMeas := returnLabelCut_measurable n
  let w := (returnLabelCut n).indicator (labelWeight 2)
  have hwMeas : Measurable w := (LabelBounds.measurable_labelWeight 2).indicator hMeas
  have hDom (k : Space3) : |w k| ≤ (1 + (n : ℝ)) * |jointLabelWeight (m + 2) k| := by
    by_cases hk : k ∈ returnLabelCut n
    · have hkBound : ‖k‖ ^ (-3 / 4 : ℝ) ≤ (n : ℝ) := hk
      rw [show w k = labelWeight 2 k from indicator_of_mem hk _,
        abs_of_nonneg (by unfold labelWeight; positivity),
        abs_of_nonneg (by unfold jointLabelWeight; positivity)]
      unfold labelWeight jointLabelWeight
      calc
        _ ≤ (1 + ‖k‖) ^ (m + 2) * (1 + (n : ℝ)) :=
          mul_le_mul (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg k)) (by omega))
            (add_le_add le_rfl hkBound) (by positivity) (by positivity)
        _ = _ := mul_comm _ _
    · rw [show w k = 0 from indicator_of_notMem hk _, abs_zero]
      positivity
  have hInfrared : Amplitude (weightAmp (labelWeight 2) (gCut n)) := by
    have hEq : weightAmp (labelWeight 2) (gCut n) = weightAmp w g := by
      funext k
      by_cases hk : k ∈ returnLabelCut n <;> simp [gCut, w, weightAmp, hk]
    rw [hEq]
    exact (weightAmp_budget hg hwMeas hw (by positivity) hDom).1
  have hWeighted := amplitude_indicator hw hMeas
  have hNorm := amp_indicator_norm_le hw hMeas
  rw [← weightAmp_indicator] at hWeighted hNorm
  obtain ⟨y, hy, hyN⟩ := hPower (hG n) hInfrared hWeighted hz
  refine ⟨y, hy, hyN.trans ?_⟩
  have hBase := pow_le_pow_left₀ (add_nonneg zero_le_one (Real.sqrt_nonneg _))
    (add_le_add (show (1 : ℝ) ≤ 1 from le_rfl) hNorm) 2
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg hC.le (sq_nonneg _))
      (mul_le_mul_of_nonneg_left hBase hC.le) m) (norm_nonneg _)

end QG.Scalar.Dynamics.Einstein
