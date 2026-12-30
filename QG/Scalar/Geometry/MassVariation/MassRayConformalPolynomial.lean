import QG.Scalar.Geometry.Spacetime.ConformalVacuumRigidity
import QG.Geometry.Constraints.NewtonPotential

/-! The division-free lapse equation and the conformal lower bound for
scalar stationary data in the original spatial coordinates. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

open private conformal_entry from QG.Scalar.Geometry.Radial.Evolution.RadialHamiltonian
open private dot_self_nonneg from QG.Scalar.Geometry.Radial.Evolution.RadialUniqueness

private theorem partialD_fourth {u : Function3} {x : Space3}
    (hu : DifferentiableAt ℝ u x) (i : Axis) :
    partialD (fun z => u z ^ 4) i x = 4 * u x ^ 3 * partialD u i x := by
  simpa only [entryD, Energy.conformalMetric, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, ite_eq_left, mul_one, kr] using
    (show partialD (fun z => Energy.conformalMetric u z i i) i x =
      4 * u x ^ 3 * partialD u i x * kr i i from conformal_entry hu i i i)

private theorem grad2_fourth {u : Function3} (hu : ContDiff ℝ 2 u) (x : Space3) :
    grad2 (fun z => u z ^ 4) x =
      4 * u x ^ 3 * grad2 u x + 12 * u x ^ 2 * ∑ i, (partialD u i x)^2 := by
  have hD (z : Space3) := hu.differentiable (by decide) z
  have hD₁ (i : Axis) := (partialD_smooth (m := 1) hu i).differentiable one_ne_zero x
  have h₁ (i : Axis) : partialD (fun z => u z ^ 4) i =
      fun z => 4 * u z ^ 3 * partialD u i z := funext fun z => partialD_fourth (hD z) i
  have h₂ (i : Axis) : partialD (fun z => u z ^ 3) i x =
      3 * u x ^ 2 * partialD u i x := by
    rw [partialD, ((hD x).hasFDerivAt.pow 3).fderiv]
    norm_num [partialD, smul_eq_mul, nsmul_eq_mul]
  simp only [grad2, h₁]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (fun z => 4 * u z ^ 3 * partialD u i z) =
      (fun z => 4 * (u z ^ 3 * partialD u i z)) from funext fun z => mul_assoc ..,
    partialD_scale]
  change 4 * partialD (fun z => (u ^ 3) z * partialD u i z) i x = _
  rw [partialD_mul ((hD x).pow 3) (hD₁ i) i]
  change 4 * (u x ^ 3 * partialD (partialD u i) i x +
    partialD u i x * partialD (fun z => u z ^ 3) i x) = _
  rw [h₂]
  ring

/-- The apparent inverse conformal power cancels from the lapse
constraint written for the actual metric entry. The identity involves
only its first two derivatives and the physical weighted momentum. -/
theorem conformal_polynomial_lapse {y : Amp} {a : Aux} {u h : Function3}
    (hs : Energy.Stationary units y 0 a) (hy : SmoothEnergy y) (hc : ScalarOnly y)
    (hu : ∀ x, a.1.1 x = u x ^ 4 - 1) (hn : ∀ x, 0 ≤ u x)
    (hh : h = fun x => u x ^ 4) (x : Space3) :
    3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x =
      16 * (Real.pi * (∑ i, (partialD (position y sc) i x)^2) * (h x)^2 +
        Real.pi * (velocity y sc x)^2 + 32 * Real.pi^2 *
          dot3 (h x • spatialMomentum units y a x) (h x • spatialMomentum units y a x)) := by
  obtain ⟨_, hp, hsm, _⟩ := conformal_stationary_geometry hs hc hu hn
  subst h
  simp only [partialD_fourth ((hsm 1).differentiable one_ne_zero x), grad2_fourth (hsm 2) x,
    mul_pow, ← Finset.mul_sum]
  have he := conformal_lapse_equation hs hy hc hu hn x
  rw [show u x ^ (-7 : ℤ) = (u x ^ (7 : ℕ))⁻¹ by rw [zpow_neg]; rfl] at he
  have h₁ : u x ^ 7 * -(grad2 u x) =
      Real.pi * (∑ i, (partialD (position y sc) i x)^2) * u x ^ 8 +
      (Real.pi * (velocity y sc x)^2 + 32 * Real.pi^2 *
        dot3 (u x ^ 4 • spatialMomentum units y a x) (u x ^ 4 • spatialMomentum units y a x)) := by
    calc
      _ = u x ^ 7 * (Real.pi * (∑ i, (partialD (position y sc) i x)^2) * u x +
            (Real.pi * (velocity y sc x)^2 + 32 * Real.pi^2 *
              dot3 (u x ^ 4 • spatialMomentum units y a x) (u x ^ 4 • spatialMomentum units y a x)) *
              (u x ^ 7)⁻¹) := congrArg (fun v : ℝ => u x ^ 7 * v) he
      _ = _ := by field_simp [(hp x).ne']
  linear_combination 16 * h₁

/-- Every smooth scalar stationary solution with unit spatial end has
conformal factor at least one. No spatial symmetry is required. -/
theorem conformal_ge_one_of_scalar_stationary {y : Amp} {a : Aux} {u : Function3}
    (hs : Energy.Stationary units y 0 a) (hy : SmoothEnergy y) (hc : ScalarOnly y)
    (hu : ∀ x, a.1.1 x = u x ^ 4 - 1) (hn : ∀ x, 0 ≤ u x) (x : Space3) :
    1 ≤ u x := by
  obtain ⟨_, hp, hsm, he⟩ := conformal_stationary_geometry hs hc hu hn
  let v : Function3 := fun z => u z - 1
  have hv : ContDiff ℝ 2 v := (hsm 2).sub contDiff_const
  have hend : Tendsto v (Bornology.cobounded Space3) (𝓝 0) := by
    simpa only [sub_self] using he.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hlap : grad2 v = grad2 u := by
    have hf (i : Axis) : partialD v i = partialD u i := by
      funext z
      change (fderiv ℝ (fun z => u z - 1) z) (axis i) = (fderiv ℝ u z) (axis i)
      rw [fderiv_sub_const]
    funext z
    change (∑ i, partialD (partialD v i) i z) = ∑ i, partialD (partialD u i) i z
    simp only [hf]
  have hi : Integrable (fun z => -grad2 u z) := (conformal_laplacian_integrable hs hc hu hn).neg
  have hN := (newton_representation hv hend hi (fun z => by rw [hlap]) x).2
  have hsign : 0 ≤ QG.Geometry.newton (fun z => -grad2 u z) x := by
    unfold QG.Geometry.newton
    apply integral_nonneg
    intro z
    apply div_nonneg _ (by positivity)
    change 0 ≤ -grad2 u z
    rw [conformal_lapse_equation hs hy hc hu hn z]
    exact add_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le
      (Finset.sum_nonneg fun i _ => sq_nonneg _)) (hn z)) (mul_nonneg
      (add_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg _))
        (mul_nonneg (by positivity) (dot_self_nonneg _)))
      (zpow_nonneg (hn z) _))
  rw [← hN] at hsign
  exact sub_nonneg.mp hsign

end QG.Scalar.Geometry
