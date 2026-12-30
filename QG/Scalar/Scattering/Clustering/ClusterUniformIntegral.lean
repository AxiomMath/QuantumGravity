import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Uniform integrability for bounded families mapped from an inner product space. -/

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering

/-- Bounded almost everywhere null multipliers tend to zero in the weighted
integral even when the input to the bounded additive map varies in a bounded set. -/
theorem clusterUniformIntegral_tendsto
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {μ : Measure X}
    (T : E → X → ℂ)
    (hI : ∀ u, Integrable (T u) μ)
    (ha : ∀ u v, T (u + v) =ᵐ[μ] T u + T v)
    (hs : ∀ u v, T (u - v) =ᵐ[μ] T u - T v)
    {K : ℝ} (hT : ∀ u, (∫ x, ‖T u x‖ ∂μ) ≤ K * ‖u‖)
    (e : ℕ → X → ℝ)
    (he : ∀ m, AEStronglyMeasurable (e m) μ)
    (hb : ∀ m, ∀ᵐ x ∂μ, e m x ∈ Icc 0 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun m => e m x) atTop (𝓝 0))
    (v : ℕ → E) {B : ℝ} (hv : ∀ m, ‖v m‖ ≤ B) :
    Tendsto (fun m => ∫ x, e m x * ‖T (v m) x‖ ∂μ) atTop (𝓝 0) := by
  let I (u : E) : ℝ := ∫ x, ‖T u x‖ ∂μ
  let J (m : ℕ) (u : E) : ℝ := ∫ x, e m x * ‖T u x‖ ∂μ
  have hMeas (m : ℕ) (u : E) : AEStronglyMeasurable (fun x => e m x * ‖T u x‖) μ :=
    (he m).mul (hI u).aestronglyMeasurable.norm
  have hBound (m : ℕ) (u : E) : ∀ᵐ x ∂μ, ‖e m x * ‖T u x‖‖ ≤ ‖T u x‖ := by
    filter_upwards [hb m] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg hx.1 (norm_nonneg _))]
    exact mul_le_of_le_one_left (norm_nonneg _) hx.2
  have hWeighted (m : ℕ) (u : E) : Integrable (fun x => e m x * ‖T u x‖) μ :=
    (hI u).norm.mono' (hMeas m u) (hBound m u)
  have hNonneg (m : ℕ) (u : E) : 0 ≤ J m u := by
    apply integral_nonneg_of_ae
    filter_upwards [hb m] with x hx
    exact mul_nonneg hx.1 (norm_nonneg _)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ : ℝ := (ε / 4) / (1 + B ^ 2)
  have hDenom : 0 < 1 + B ^ 2 := by positivity
  have hδ : 0 < δ := div_pos (by positivity) hDenom
  have hPenalty (m : ℕ) : δ * ‖v m‖ ^ 2 ≤ ε / 4 := by
    calc
      δ * ‖v m‖ ^ 2 ≤ δ * (1 + B ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hδ.le
        exact (pow_le_pow_left₀ (norm_nonneg _) (hv m) 2).trans (by linarith)
      _ = ε / 4 := div_mul_cancel₀ _ hDenom.ne'

  -- A fixed near maximizer controls the average of the two translates.
  let F (u : E) : ℝ := I u - δ * ‖u‖ ^ 2
  have hUpper : BddAbove (range F) := by
    refine ⟨K ^ 2 / (4 * δ), ?_⟩
    rintro _ ⟨w, rfl⟩
    have hFour : 0 < 4 * δ := by positivity
    calc
      F w ≤ K * ‖w‖ - δ * ‖w‖ ^ 2 := sub_le_sub_right (hT w) _
      _ ≤ K ^ 2 / (4 * δ) := by
        apply (le_div_iff₀ hFour).mpr
        nlinarith only [sq_nonneg (2 * δ * ‖w‖ - K)]
  have hApprox : sSup (range F) - ε / 4 < sSup (range F) := by linarith
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := exists_lt_of_lt_csSup (range_nonempty F) hApprox
  have hAverage (w : E) :
      (I (u + w) + I (u - w)) / 2 ≤ I u + ε / 4 + δ * ‖w‖ ^ 2 := by
    have hPlus := le_csSup hUpper (mem_range_self (f := F) (u + w))
    have hMinus := le_csSup hUpper (mem_range_self (f := F) (u - w))
    have hParallelogram := parallelogram_law_with_norm ℂ u w
    dsimp only [F] at hu hPlus hMinus
    nlinarith only [hu, hPlus, hMinus, congrArg (fun t : ℝ => δ * t) hParallelogram]

  have hCompare (m : ℕ) :
      I u - J m u + J m (v m) ≤ (I (u + v m) + I (u - v m)) / 2 := by
    have hPointwise : ∀ᵐ x ∂μ,
        ‖T u x‖ - e m x * ‖T u x‖ + e m x * ‖T (v m) x‖ ≤
          (‖T (u + v m) x‖ + ‖T (u - v m) x‖) / 2 := by
      filter_upwards [ha u (v m), hs u (v m), hb m] with x hAdd hSub hx
      let a := T u x
      let b := T (v m) x
      change T (u + v m) x = a + b at hAdd
      change T (u - v m) x = a - b at hSub
      rw [hAdd, hSub]
      let A := (‖a + b‖ + ‖a - b‖) / 2
      have hA : ‖a‖ ≤ A := by
        have h := norm_add_le (a + b) (a - b)
        rw [show (a + b) + (a - b) = (2 : ℂ) * a by ring, norm_mul] at h
        norm_num at h
        dsimp only [A]
        linarith only [h]
      have hB : ‖b‖ ≤ A := by
        have h := norm_sub_le (a + b) (a - b)
        rw [show (a + b) - (a - b) = (2 : ℂ) * b by ring, norm_mul] at h
        norm_num at h
        dsimp only [A]
        linarith only [h]
      have hFirst := mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hx.2)
      have hSecond := mul_le_mul_of_nonneg_left hB hx.1
      change ‖a‖ - e m x * ‖a‖ + e m x * ‖b‖ ≤ A
      linarith only [hFirst, hSecond]
    have hLeft := ((hI u).norm.sub (hWeighted m u)).add (hWeighted m (v m))
    have hRight := ((hI (u + v m)).norm.add (hI (u - v m)).norm).div_const (2 : ℝ)
    have h := integral_mono_ae hLeft hRight hPointwise
    rw [integral_add' ((hI u).norm.sub (hWeighted m u)) (hWeighted m (v m)),
      integral_sub' (hI u).norm (hWeighted m u), integral_div,
      integral_add' (hI (u + v m)).norm (hI (u - v m)).norm] at h
    exact h

  have hFixed : Tendsto (fun m => J m u) atTop (𝓝 0) := by
    have hPointwise : ∀ᵐ x ∂μ, Tendsto (fun m => e m x * ‖T u x‖) atTop (𝓝 0) := by
      filter_upwards [hlim] with x hx
      simpa only [zero_mul] using hx.mul_const ‖T u x‖
    simpa only [J, integral_zero] using
      tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ))
        (fun x => ‖T u x‖) (fun m => hMeas m u) (hI u).norm (fun m => hBound m u) hPointwise
  filter_upwards [hFixed.eventually_lt_const (show (0 : ℝ) < ε / 4 by positivity)] with m hm
  change dist (J m (v m)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hNonneg m (v m))]
  linarith only [hCompare m, hAverage (v m), hPenalty m, hm, hε]

end QG.Scalar.Scattering
