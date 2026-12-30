import QG.Scalar.Geometry.Normalization.VacuumQuotientBound
import QG.Scalar.Geometry.Normalization.VacuumRootStressLimit

/-! Locally uniform bounds for the root gradient, including convergence
to zero at zeros with vanishing fourth derivative. -/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry

/-- The scalar vacuum polynomial identifies the squared norm of the
extended root gradient with one twelfth of the Laplacian quotient. -/
theorem vacuum_quotient_eq_root_gradient_sq {h : Function3}
    (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    (x : Space3) :
    vacuumLaplacianQuotient h x = 12 * ∑ i, (vacuumRootGradient h i x)^2 := by
  by_cases hx : 0 < h x
  · let a := h x
    have ha : 0 < a := hx
    have hp : (a ^ ((4 : ℝ)⁻¹ - 1)) ^ (2 : ℕ) * a * √a = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, Real.sqrt_eq_rpow]
      nth_rw 2 [← Real.rpow_one a]
      rw [← Real.rpow_add ha, ← Real.rpow_add ha]
      norm_num
    have hG (i : Axis) : vacuumRootGradient h i x =
        ((4 : ℝ)⁻¹ * a ^ ((4 : ℝ)⁻¹ - 1)) * partialD h i x := ite_eq_left hx
    simp only [vacuumLaplacianQuotient, hG, mul_pow, ← Finset.mul_sum]
    have hE : (∑ i, (partialD h i x)^2) = 4 * a * grad2 h x / 3 := by
      have heq := he x
      change 3 * (∑ i, (partialD h i x)^2) - 4 * a * grad2 h x = 0 at heq
      linarith
    rw [hE, div_eq_iff (Real.sqrt_pos_of_pos ha).ne']
    calc
      grad2 h x = 1 * grad2 h x := (one_mul _).symm
      _ = ((a ^ ((4 : ℝ)⁻¹ - 1)) ^ (2 : ℕ) * a * √a) * grad2 h x :=
        congrArg (· * grad2 h x) hp.symm
      _ = _ := by ring
  · have hz := le_antisymm (not_lt.mp hx) (hn x)
    simp [vacuumLaplacianQuotient, vacuumRootGradient, hz]

/-- The root gradient is locally uniformly bounded in every Cartesian
component near every point. -/
theorem vacuum_root_gradient_eventually_bounded {h : Function3} (hs : ContDiff ℝ 4 h)
    (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    (z : Space3) :
    ∃ M : ℝ, ∀ᶠ y in 𝓝 z, ∀ i, ‖vacuumRootGradient h i y‖ ≤ M := by
  have hBound : ∃ M : ℝ, ∀ᶠ y in 𝓝 z, vacuumLaplacianQuotient h y ≤ M := by
    by_cases hz : h z = 0
    · exact vacuum_quotient_eventually_le_at_zero hs hn he hz
    · have hp : 0 < h z := lt_of_le_of_ne (hn z) (Ne.symm hz)
      have hc : ContinuousAt (vacuumLaplacianQuotient h) z := by
        unfold vacuumLaplacianQuotient
        have hD : Continuous (grad2 h) := by
          unfold grad2
          exact continuous_finsetSum _ fun i _ => partialD_continuous
            (partialD_smooth (m := 2) (hs.of_le (by decide)) i |>.of_le (by decide)) i
        exact hD.continuousAt.div (Real.continuous_sqrt.continuousAt.comp hs.continuous.continuousAt)
          (Real.sqrt_pos_of_pos hp).ne'
      exact ⟨vacuumLaplacianQuotient h z + 1, (hc.eventually_lt continuousAt_const (by linarith)).mono
        fun _ hy => hy.le⟩
  obtain ⟨M, hM⟩ := hBound
  refine ⟨√(max 0 (M / 12)), hM.mono fun y hy i => ?_⟩
  have hi := Finset.single_le_sum (f := fun j => (vacuumRootGradient h j y)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [vacuum_quotient_eq_root_gradient_sq hn he] at hy
  have hh := le_max_right 0 (M / 12)
  exact abs_le_of_sq_le_sq (by rw [Real.sq_sqrt (le_max_left ..)]; linarith) (Real.sqrt_nonneg _)

/-- Each Cartesian component of the extended root gradient tends to
zero at a flat zero. -/
theorem vacuum_root_gradient_tendsto_at_flat_zero {h : Function3} (hs : ContDiff ℝ 4 h)
    (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    {z : Space3} (hz : h z = 0) (hFz : iteratedFDeriv ℝ 4 h z = 0) (i : Axis) :
    Tendsto (vacuumRootGradient h i) (𝓝 z) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hNear := Metric.tendsto_nhds.1 (vacuum_quotient_tendsto_zero_of_flat_zero hs hn he hz hFz)
    (12 * δ^2) (by positivity)
  filter_upwards [hNear] with y hy
  rw [Real.dist_eq, sub_zero, vacuum_quotient_eq_root_gradient_sq hn he,
    abs_of_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))] at hy
  rw [Real.dist_eq, sub_zero]
  have hi := Finset.single_le_sum (f := fun j => (vacuumRootGradient h j y)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact abs_lt_of_sq_lt_sq (by linarith only [hi, hy]) hδ.le

end QG.Scalar.Geometry
