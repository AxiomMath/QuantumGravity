import QG.Scalar.Geometry.MassVariation.MixedVacuumMomentum
import QG.Scalar.Geometry.MassVariation.MassRayFreeRates
import QG.Scalar.Geometry.MassVariation.MassRayNoEscape

/-! Every ordered free spatial jet vanishes along an escaping translation
of a convergent affine mass ray. The result covers the scalar and tensor
components on the same physical fields. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

open private inverseReal_tendsto_cocompact from QG.Scalar.Geometry.ForwardRates.PositionInput
open private partialD_affine from QG.Scalar.Geometry.MassVariation.MassRayFreeRates

private theorem spatialDerivative_free_affine {f g : Function3}
    (hf : ∀ k : ℕ, ContDiff ℝ k f) (hg : ∀ k : ℕ, ContDiff ℝ k g)
    (l : List Axis) (a : ℝ) :
    spatialDerivative (f + a • g) l = spatialDerivative f l + a • spatialDerivative g l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change partialD (spatialDerivative (f + a • g) l) i =
      partialD (spatialDerivative f l) i + a • partialD (spatialDerivative g l) i
    rw [ih]
    funext x
    exact partialD_affine ((spatial_smooth hf l 1).differentiable one_ne_zero x)
      ((spatial_smooth hg l 1).differentiable one_ne_zero x) a i

/-- The actual free fields of any fixed smooth affine chart ray tend
to zero through every finite spatial derivative after a diverging
spatial translation. The ray parameters may vary with the translations. -/
theorem mixed_affine_free_jets_tendsto_zero {y w : Amp} (hy : SmoothEnergy y) (hw : SmoothEnergy w)
    {t : ℕ → ℝ} {a : ℝ} {shift : ℕ → Space3} (ht : Tendsto t atTop (𝓝 a))
    (hs : Tendsto shift atTop (Bornology.cobounded Space3)) (j : Component)
    (l : List Axis) (x : Space3) :
    Tendsto (fun n => spatialDerivative (position (y + t n • w) j) l (x + shift n))
      atTop (𝓝 0) ∧
    Tendsto (fun n => spatialDerivative (velocity (y + t n • w) j) l (x + shift n))
      atTop (𝓝 0) := by
  have hx : Tendsto (fun n => x + shift n) atTop (Bornology.cobounded Space3) :=
    (tendsto_const_add_cobounded x).comp hs
  have hPosition {z : Amp} (hz : SmoothEnergy z) :
      Tendsto (spatialDerivative (position z j) l) (Bornology.cobounded Space3) (𝓝 0) := by
    rw [(positionDerivative_spectrum (m := l.length + 2) (a := l) le_rfl hz j).2,
      Metric.cobounded_eq_cocompact]
    exact inverseReal_tendsto_cocompact _
  have hVelocity {z : Amp} (hz : SmoothEnergy z) :
      Tendsto (spatialDerivative (velocity z j) l) (Bornology.cobounded Space3) (𝓝 0) := by
    rw [(velocityDerivative_spectrum (m := l.length + 2) (a := l) le_rfl hz j).2,
      Metric.cobounded_eq_cocompact]
    exact inverseReal_tendsto_cocompact _
  have hP (n : ℕ) := (massRay_freeField_affine (hy 2) (hw 2) (t n)).1 j
  have hV (n : ℕ) := (massRay_freeField_affine (hy 2) (hw 2) (t n)).2 j
  constructor
  · simp_rw [hP, spatialDerivative_free_affine (fun k => position_smooth_order hy j k)
      (fun k => position_smooth_order hw j k), Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simpa only [mul_zero, add_zero, Function.comp_apply] using
      ((hPosition hy).comp hx).add (ht.mul ((hPosition hw).comp hx))
  · simp_rw [hV, spatialDerivative_free_affine (fun k => velocity_smooth_order hy j k)
      (fun k => velocity_smooth_order hw j k), Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simpa only [mul_zero, add_zero, Function.comp_apply] using
      ((hVelocity hy).comp hx).add (ht.mul ((hVelocity hw).comp hx))

end QG.Scalar.Geometry.Dirichlet
