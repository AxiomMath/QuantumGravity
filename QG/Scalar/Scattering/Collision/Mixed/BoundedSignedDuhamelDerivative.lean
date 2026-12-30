import QG.Scalar.Scattering.Collision.Mixed.WeightedSignedDuhamel
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedChartDuhamel

/-! The signed derivative formula for the literal bounded count exponential. -/

noncomputable section
open Filter MeasureTheory NormedSpace Set
open scoped Interval Topology

namespace QG.Scalar.Scattering

open private exponential_intertwining_duhamel continuous_exp_time
  from QG.Scalar.Scattering.Collision.Mixed.MixedDuhamel
open private eventually_norm_le_on_compact_time
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedChartDuhamel
open private signedDuHamel_reverse_mem from QG.Scalar.Scattering.Collision.Mixed.WeightedSignedDuhamel

/-- The derivative of a bounded exponential retains both groups around
the varying generator. The interval is oriented for every real elapsed time. -/
theorem hasDerivAt_bounded_signed_duhamel {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {A : ℝ → B} {A' : B} {x : ℝ} (hA : HasDerivAt A A' x) (t : ℝ) :
    HasDerivAt (fun y => exp (t • A y))
      (∫ s in 0..t, exp ((t-s) • A x) * A' * exp (s • A x)) x := by
  let : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B
  let U (y s : ℝ) := exp (s • A y)
  let F (y s : ℝ) := U x (t-s) * slope A x y * U y s
  let G (s : ℝ) := U x (t-s) * A' * U x s
  have hcont (y : ℝ) : Continuous (F y) :=
    (((continuous_exp_time (A x)).comp (continuous_const.sub continuous_id)).mul
      continuous_const).mul (continuous_exp_time (A y))
  have hslope (y : ℝ) : slope (fun y => U y t) x y = ∫ s in 0..t, F y s := by
    have he := exponential_intertwining_duhamel (A x) (A y) (1 : B) t
    simp only [one_mul, mul_one] at he
    rw [slope_def_module]
    change (y-x)⁻¹ • (exp (t • A y) - exp (t • A x)) = _
    rw [he, ← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [F, U, slope_def_module, mul_smul_comm, smul_mul_assoc]
  have hU (s : ℝ) : ContinuousAt (fun q : ℝ × ℝ => U q.1 q.2) (x,s) := by
    change ContinuousAt (fun q : ℝ × ℝ => exp (q.2 • A q.1)) (x,s)
    exact exp_continuous.continuousAt.comp
      (continuous_snd.continuousAt.smul (hA.continuousAt.comp continuous_fst.continuousAt))
  obtain ⟨C, hC, hUbound⟩ := eventually_norm_le_on_compact_time
    (K := uIcc 0 t) isCompact_uIcc (continuous_exp_time (A x)) (fun s _ => hU s)
  have hUx (s : ℝ) (hs : s ∈ uIcc 0 t) : ‖U x s‖ ≤ C := hUbound.self_of_nhds s hs
  let D := ‖A'‖+1
  have hD : 0 ≤ D := by unfold D; positivity
  have hAs := hA.tendsto_slope
  have hAbound : ∀ᶠ y in 𝓝[≠] x, ‖slope A x y‖ ≤ D := by
    have hlt : ‖A'‖ < D := lt_add_one _
    exact (hAs.norm.eventually (Iio_mem_nhds hlt)).mono fun _ hy => hy.le
  have hlim : Tendsto (fun y => ∫ s in 0..t, F y s) (𝓝[≠] x) (𝓝 (∫ s in 0..t, G s)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (fun _ => C*D*C)
    · exact Eventually.of_forall fun y => (hcont y).aestronglyMeasurable
    · filter_upwards [hUbound.filter_mono nhdsWithin_le_nhds, hAbound] with y hyU hyA
      exact ae_of_all _ fun s hs => by
        let hs' : s ∈ uIcc 0 t := uIoc_subset_uIcc hs
        have hb₁ : ‖U x (t-s)‖ ≤ C := hUx (t-s) (signedDuHamel_reverse_mem hs')
        have hb₂ : ‖U y s‖ ≤ C := hyU s hs'
        exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul hb₁ hyA (norm_nonneg _) hC)) hb₂ (norm_nonneg _) (mul_nonneg hC hD))
    · exact continuous_const.intervalIntegrable 0 t
    · refine ae_of_all _ fun s _ => ?_
      have hu : ContinuousAt (fun y => U y s) x := by
        change ContinuousAt (fun y => exp (s • A y)) x
        exact exp_continuous.continuousAt.comp (continuousAt_const.smul hA.continuousAt)
      exact (tendsto_const_nhds.mul hAs).mul (hu.tendsto.mono_left nhdsWithin_le_nhds)
  rw [hasDerivAt_iff_tendsto_slope]
  exact hlim.congr' (Eventually.of_forall fun y => (hslope y).symm)

end QG.Scalar.Scattering
