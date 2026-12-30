import QG.ScalarModel.Fock
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The center integral with a moving L² wave and a bounded density. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

private abbrev CenterWaveLp :=
  Lp (PiLp 2 (fun _ : Component => ℂ)) 2 (volume : Measure Space3)

private theorem intensity_norm_sq (p : CenterWaveLp) : ‖p‖ ^ 2 = ∫ b, ‖p b‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) p p)]
  exact integral_congr_ae (ae_of_all _ fun b => by
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (p b)).symm)

private theorem intensity_mul_norm_bound (u v : CenterWaveLp) :
    (∫ b, ‖u b‖ * ‖v b‖) ≤ ‖u‖ * ‖v‖ := by
  have hMem (p : CenterWaveLp) : MemLp (⇑p) (ENNReal.ofReal (2 : ℝ)) volume := by
    norm_num
    exact Lp.memLp p
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (hMem u) (hMem v)
  have hLp (p : CenterWaveLp) : (∫ b, ‖p b‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ‖p‖ := by
    rw [Lp.norm_def, toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable p)]
    norm_num
  simpa only [hLp] using h

/-- Strong L² convergence controls the change in the quadratic intensity.
Dominated convergence then applies to the multiplier against the fixed
limiting intensity. The measurability and bounds need only hold eventually. -/
theorem newton_weighted_intensity_limit (p : ℕ → CenterWaveLp) (p₀ : CenterWaveLp)
    (d : ℕ → Space3 → ℝ) {C : ℝ} {D : Space3 → ℝ} (hp : Tendsto p atTop (𝓝 p₀))
    (hdM : ∀ᶠ n in atTop, AEStronglyMeasurable (d n) volume)
    (hdB : ∀ᶠ n in atTop, ∀ᵐ b ∂volume, |d n b| ≤ C)
    (hd : ∀ᵐ b ∂volume, Tendsto (fun n => d n b) atTop (𝓝 (D b))) :
    Tendsto (fun n => ∫ b, ‖p n b‖ ^ 2 * d n b) atTop (𝓝 (∫ b, ‖p₀ b‖ ^ 2 * D b)) := by
  let K := |C|
  have hB : ∀ᶠ n in atTop, ∀ᵐ b ∂volume, |d n b| ≤ K :=
    hdB.mono fun _ h => h.mono fun _ hn => hn.trans (le_abs_self C)
  have hInt (v : CenterWaveLp) (n : ℕ) (hm : AEStronglyMeasurable (d n) volume)
      (hbound : ∀ᵐ b ∂volume, |d n b| ≤ K) :
      Integrable (fun b => ‖v b‖ ^ 2 * d n b) volume := by
    refine (((Lp.memLp v).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).mul_const K).mono'
      (((Lp.aestronglyMeasurable v).norm.pow 2).mul hm) ?_
    filter_upwards [hbound] with b hb
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ‖v b‖), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  let J (v : CenterWaveLp) (n : ℕ) := ∫ b, ‖v b‖ ^ 2 * d n b
  have hFixed : Tendsto (J p₀) atTop (𝓝 (∫ b, ‖p₀ b‖ ^ 2 * D b)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun b => ‖p₀ b‖ ^ 2 * K)
    · exact hdM.mono fun _ hm => ((Lp.aestronglyMeasurable p₀).norm.pow 2).mul hm
    · filter_upwards [hB] with n hn
      filter_upwards [hn] with b hb
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ‖p₀ b‖), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    · exact ((Lp.memLp p₀).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).mul_const K
    · exact hd.mono fun b hb => hb.const_mul (‖p₀ b‖ ^ 2)
  have hError : Tendsto (fun n => J (p n) n - J p₀ n) atTop (𝓝 0) := by
    let v (n : ℕ) := p n - p₀
    have hV : Tendsto (fun n => ‖v n‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hp
    have hRate : Tendsto (fun n => (‖v n‖ * ‖p n‖ + ‖v n‖ * ‖p₀‖) * K) atTop (𝓝 0) := by
      simpa only [zero_mul, add_zero] using
        ((hV.mul hp.norm).add (hV.mul_const ‖p₀‖)).mul_const K
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRate
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [hdM, hB] with n hnM hn
    have hP (z : CenterWaveLp) : Integrable (fun b => ‖v n b‖ * ‖z b‖) volume :=
      (Lp.memLp (v n)).norm.integrable_mul (Lp.memLp z).norm
    change ‖(∫ b, ‖p n b‖ ^ 2 * d n b) - ∫ b, ‖p₀ b‖ ^ 2 * d n b‖ ≤ _
    rw [← integral_sub (hInt (p n) n hnM hn) (hInt p₀ n hnM hn)]
    refine (norm_integral_le_of_norm_le (((hP (p n)).add (hP p₀)).mul_const K) ?_).trans ?_
    · filter_upwards [hn, Lp.coeFn_sub (p n) p₀] with b hb hv
      have hSum : 0 ≤ ‖p n b‖ + ‖p₀ b‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
      have hsq : |‖p n b‖ ^ 2 - ‖p₀ b‖ ^ 2| ≤ ‖v n b‖ * (‖p n b‖ + ‖p₀ b‖) := by
        rw [show ‖p n b‖ ^ 2 - ‖p₀ b‖ ^ 2 =
          (‖p n b‖ - ‖p₀ b‖) * (‖p n b‖ + ‖p₀ b‖) by ring,
          abs_mul, abs_of_nonneg hSum]
        exact mul_le_mul_of_nonneg_right
          (by simpa only [v, hv, Pi.sub_apply] using abs_norm_sub_norm_le (p n b) (p₀ b)) hSum
      rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Pi.add_apply, ← mul_add]
      exact mul_le_mul hsq hb (abs_nonneg _) (mul_nonneg (norm_nonneg _) hSum)
    · simp only [Pi.add_apply]
      rw [integral_mul_const, integral_add (hP (p n)) (hP p₀)]
      exact mul_le_mul_of_nonneg_right
        (add_le_add (intensity_mul_norm_bound (v n) (p n)) (intensity_mul_norm_bound (v n) p₀))
        (abs_nonneg _)
  simpa only [J, sub_add_cancel, zero_add] using hError.add hFixed

/-- Constant limiting density for the localized Einstein mass. -/
theorem newton_intensity_limit (p : ℕ → CenterWaveLp) (p₀ : CenterWaveLp)
    (d : ℕ → Space3 → ℝ) {C D : ℝ} (hp : Tendsto p atTop (𝓝 p₀))
    (hdM : ∀ᶠ n in atTop, AEStronglyMeasurable (d n) volume)
    (hdB : ∀ᶠ n in atTop, ∀ᵐ b ∂volume, |d n b| ≤ C)
    (hd : ∀ᵐ b ∂volume, Tendsto (fun n => d n b) atTop (𝓝 D)) :
    Tendsto (fun n => ∫ b, ‖p n b‖ ^ 2 * d n b) atTop (𝓝 (‖p₀‖ ^ 2 * D)) := by
  simpa only [integral_mul_const, ← intensity_norm_sq] using
    newton_weighted_intensity_limit p p₀ d (D := fun _ => D) hp hdM hdB hd

end QG.Scalar.Fields
