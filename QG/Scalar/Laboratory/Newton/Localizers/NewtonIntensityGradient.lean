import QG.Scalar.Fields.Newton.Activation.NewtonIntensityLimit
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Weak-norm convergence of the gradient averaged against the center intensity. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet
open private CenterWaveLp intensity_norm_sq from QG.Scalar.Fields.Newton.Activation.NewtonIntensityLimit
open private weakHilbert weakNorm weakNorm_nonneg from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false

private local instance : CompleteSpace freeSpace := freeSpace_closed.completeSpace_coe

/-- A bounded gradient density converging almost everywhere in the weak norm
can be integrated against a moving strongly convergent wave intensity. -/
theorem newton_intensity_gradient (p : ℕ → CenterWaveLp) (p₀ : CenterWaveLp)
    (D : ℕ → Space3 → ↥freeSpace) {C : ℝ} {d₀ : ↥freeSpace}
    (hp : Tendsto p atTop (𝓝 p₀))
    (hMeas : ∀ᶠ n in atTop, AEStronglyMeasurable (D n) volume)
    (hBound : ∀ᶠ n in atTop, ∀ᵐ b ∂volume, weakNorm (D n b) ≤ C)
    (hLim : ∀ᵐ b ∂volume, Tendsto (fun n => weakNorm (D n b - d₀)) atTop (𝓝 0))
    (hInt : ∀ᶠ n in atTop, Integrable (fun b => ‖p n b‖ ^ 2 • D n b) volume) :
    Tendsto (fun n => weakNorm ((∫ b, ‖p n b‖ ^ 2 • D n b) - ‖p₀‖ ^ 2 • d₀)) atTop (𝓝 0) := by
  let e (n : ℕ) (b : Space3) := weakNorm (D n b - d₀)
  have heMeas : ∀ᶠ n in atTop, AEStronglyMeasurable (e n) volume :=
    hMeas.mono fun _ hn =>
      (weakHilbert.continuous.comp_aestronglyMeasurable (hn.sub aestronglyMeasurable_const)).norm
  have heBound : ∀ᶠ n in atTop, ∀ᵐ b ∂volume, |e n b| ≤ C + weakNorm d₀ := by
    filter_upwards [hBound] with n hn
    filter_upwards [hn] with b hb
    rw [abs_of_nonneg (weakNorm_nonneg _)]
    change ‖weakHilbert (D n b - d₀)‖ ≤ _
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add hb (le_refl _))
  have hScalar : Tendsto (fun n => ∫ b, ‖p n b‖ ^ 2 * e n b) atTop (𝓝 0) := by
    simpa only [mul_zero, integral_zero] using
      Fields.newton_weighted_intensity_limit p p₀ e (D := fun _ => 0) hp heMeas heBound hLim
  let I (n : ℕ) : ↥freeSpace := ∫ b, ‖p n b‖ ^ 2 • D n b
  have hError : Tendsto (fun n => weakNorm (I n - ‖p n‖ ^ 2 • d₀)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => weakNorm_nonneg _) ?_ hScalar
    filter_upwards [hInt] with n hn
    have hc : Integrable (fun b => ‖p n b‖ ^ 2 • d₀) volume :=
      ((Lp.memLp (p n)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).smul_const d₀
    have hDiff : Integrable (fun b => ‖p n b‖ ^ 2 • (D n b - d₀)) volume := by
      rw [show (fun b => ‖p n b‖ ^ 2 • (D n b - d₀)) =
        (fun b => ‖p n b‖ ^ 2 • D n b) - (fun b => ‖p n b‖ ^ 2 • d₀) by
          funext b
          exact smul_sub _ _ _]
      exact hn.sub hc
    have hConst : (∫ b, ‖p n b‖ ^ 2 • d₀) = ‖p n‖ ^ 2 • d₀ := by
      rw [integral_smul_const (fun b : Space3 => ‖p n b‖ ^ 2) d₀, ← intensity_norm_sq]
    have hSub : I n - ‖p n‖ ^ 2 • d₀ = ∫ b, ‖p n b‖ ^ 2 • (D n b - d₀) := by
      rw [← hConst]
      calc
        _ = ∫ b, (‖p n b‖ ^ 2 • D n b - ‖p n b‖ ^ 2 • d₀) := (integral_sub hn hc).symm
        _ = _ := by simp only [smul_sub]
    rw [hSub, weakNorm, ← weakHilbert.integral_comp_comm hDiff]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae
    exact Eventually.of_forall fun b => by
      change ‖weakHilbert (‖p n b‖ ^ 2 • (D n b - d₀))‖ = ‖p n b‖ ^ 2 * e n b
      simp only [map_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg _), e, weakNorm]
  have hErrorH : Tendsto (fun n => weakHilbert (I n - ‖p n‖ ^ 2 • d₀)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hError
  have hTerm : Tendsto (fun n => ‖p n‖ ^ 2 • weakHilbert d₀) atTop
      (𝓝 (‖p₀‖ ^ 2 • weakHilbert d₀)) :=
    (hp.norm.pow 2).smul tendsto_const_nhds
  have hTotal : Tendsto (fun n => weakHilbert (I n)) atTop (𝓝 (‖p₀‖ ^ 2 • weakHilbert d₀)) := by
    simpa only [map_sub, map_smul, sub_add_cancel, zero_add] using hErrorH.add hTerm
  simpa only [I, weakNorm, map_sub, map_smul] using tendsto_iff_norm_sub_tendsto_zero.mp hTotal

end QG.Scalar.Laboratory
