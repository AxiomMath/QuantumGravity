import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialLocal
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadTrialScalar
import QG.Scalar.Geometry.Dirichlet.StrongBounds

/-! A bound on the local trial gradient controls the scalar along each chord. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open QG.Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Geometry (xNorm_le_coordinates)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order coordinates_sub xNorm_zero_eq_normAmp)
open QG.Scalar.Laboratory (newton_energy_label)
open private weightAmp_real_smul ampLp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false

theorem broad_trial_chord {c : Constants} {H : Amp → ℝ} {f : Amp} {p : ℕ} {ρ : ℝ}
    (h : ∀ z, BroadLabelBall p ρ f z → ∃ g,
      BroadTrialGradient c H (toEnergy c z) g ∧ xNorm 0 g ≤ 1)
    {v w : Amp} (hv : BroadLabelBall p ρ f v) (hw : BroadLabelBall p ρ f w) :
    ‖H (toEnergy c v) - H (toEnergy c w)‖ ≤ 2 * Real.sqrt (Fintype.card Component) *
      ‖coordinates 0 (toEnergy c v) - coordinates 0 (toEnergy c w)‖ := by
  let z (t : ℝ) := (1 - t) • w + t • v
  have hBall (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : BroadLabelBall p ρ f (z t) := by
    refine ⟨amplitude_add (line_valid hw.valid _) (line_valid hv.valid _), ?_, ?_⟩
    · intro m
      simp only [z, weighted_amp_add, weightAmp_real_smul]
      exact amplitude_add (line_valid (hw.weighted m) _) (line_valid (hv.weighted m) _)
    · intro m hm
      have hwBall : ampLp (weightAmp (labelWeight m) w) ∈
          Metric.closedBall (ampLp (weightAmp (labelWeight m) f)) ρ := by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using hw.small m hm
      have hvBall : ampLp (weightAmp (labelWeight m) v) ∈
          Metric.closedBall (ampLp (weightAmp (labelWeight m) f)) ρ := by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using hv.small m hm
      have hzBall := convex_closedBall (ampLp (weightAmp (labelWeight m) f)) ρ
        hwBall hvBall (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      simp only [z, weighted_amp_add, weightAmp_real_smul,
        ampLp_add (line_valid (hw.weighted m) _) (line_valid (hv.weighted m) _),
        ampLp_real_smul (hw.weighted m), ampLp_real_smul (hv.weighted m)]
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hzBall
  let d := v - w
  let D := toEnergy c d
  have hd : Amplitude d := amplitude_sub hv.valid hw.valid
  have hdW (m : ℕ) : Amplitude (weightAmp (labelWeight m) d) := by
    dsimp only [d]
    rw [weightAmp_sub]
    exact amplitude_sub (hv.weighted m) (hw.weighted m)
  have hDX : X 0 D := (newton_energy_label c 0 hd (hdW 1)).1
  have hDA := (amplitude_norm_of_order hDX).1
  have hEnergySub : D = toEnergy c v - toEnergy c w := by
    funext k
    simp only [D, d, toEnergy, weightedAmp, Pi.sub_apply, smul_sub]
  have hCoord : coordinates 0 D = coordinates 0 (toEnergy c v) - coordinates 0 (toEnergy c w) := by
    rw [hEnergySub, coordinates_sub (newton_energy_label c 0 hv.valid (hv.weighted 1)).1
      (newton_energy_label c 0 hw.valid (hw.weighted 1)).1]
  have hNorm := xNorm_le_coordinates hDX
  rw [xNorm_zero_eq_normAmp, hCoord] at hNorm
  have hEnergy (t : ℝ) : toEnergy c (z t) = toEnergy c w + t • D := by
    rw [hEnergySub]
    funext k
    simp only [z, toEnergy, weightedAmp, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    module
  let E (t : ℝ) := H (toEnergy c (z t))
  let M := 2 * Real.sqrt (Fintype.card Component) *
    ‖coordinates 0 (toEnergy c v) - coordinates 0 (toEnergy c w)‖
  have hStep (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∃ a, HasDerivAt E a t ∧ ‖a‖ ≤ M := by
    obtain ⟨g, hg, hBound⟩ := h (z t) (hBall t ht)
    have hLocal := hg.2 d hd hdW
    have hShift : HasDerivAt (fun r : ℝ => r - t) 1 t := (hasDerivAt_id' t).sub_const t
    have hLine (r : ℝ) : toEnergy c (z t) + (r - t) • D = toEnergy c (z r) := by
      rw [hEnergy t, hEnergy r, add_assoc, ← add_smul, show t + (r - t) = r by ring]
    have hGrad := amplitude_norm_of_order (hg.1 0)
    refine ⟨2 * (pairAmp g D).re, ?_, ?_⟩
    · simpa only [E, Function.comp_def, hLine, mul_one, D] using
        hLocal.comp_of_eq t hShift (sub_self t).symm
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        _ ≤ 2 * (normAmp g * normAmp D) :=
          mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (pair_bound hGrad.1 hDA)) (by norm_num)
        _ ≤ M := by
          dsimp only [M]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_of_le_one_left (Real.sqrt_nonneg _) (hGrad.2.trans hBound)).trans hNorm) (by norm_num)
  have hCost := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => by
      obtain ⟨_, hd, _⟩ := hStep t ht
      exact hd.differentiableAt)
    (fun t ht => by
      obtain ⟨_, hd, hBound⟩ := hStep t ht
      rwa [hd.deriv])
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa only [E, M, z, sub_self, sub_zero, one_smul, zero_smul, zero_add, add_zero,
    Real.norm_eq_abs, abs_one, mul_one] using hCost

end QG.Scalar.Dynamics.Radiation
