import QG.Scalar.Scattering.Collision.Generators.OrdinaryDerivativeSupport
import QG.Scalar.Scattering.Collision.Generators.BlockMeasurable
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Measurable parameter derivatives and their action on a contraction. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel

private theorem measurable_parameter_deriv {Y : Type*} [MeasurableSpace Y]
    (F : ℝ → Y → ℂ) (hM : Measurable (fun z : ℝ × Y => F z.1 z.2))
    (hD : ∀ y, Differentiable ℝ (fun t => F t y)) :
    Measurable (fun z : ℝ × Y => deriv (fun t => F t z.2) z.1) := by
  refine measurable_of_tendsto_metrizable' (𝓝[>] (0 : ℝ))
    (f := fun h z => h⁻¹ • (F (z.1+h) z.2 - F z.1 z.2)) ?_ ?_
  · intro h
    have hh : Measurable (fun _ : ℝ × Y => (h⁻¹ : ℝ)) := measurable_const
    exact hh.smul
      ((hM.comp ((measurable_fst.add_const h).prodMk measurable_snd)).sub hM)
  · rw [tendsto_pi_nhds]
    intro z
    exact ((hD z.2 z.1).hasDerivAt).tendsto_slope_zero_right

theorem measurable_ordinaryScaleDerivative (A : CollisionData) (c : Constants)
    {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (d k : ℕ) (i : Spins r) (j : Spins s) :
    Measurable (fun z : ℝ × Shell r × Shell s =>
      ordinaryScaleDerivative c A d k z.1 r s z.2.1 z.2.2 i j) := by
  induction k with
  | zero => simpa only [ordinaryScaleDerivative, iteratedDeriv_zero] using
      measurable_ordinaryScale c A d i j
  | succ k ih =>
    simp only [ordinaryScaleDerivative, iteratedDeriv_succ]
    refine measurable_parameter_deriv
      (fun t (z : Shell r × Shell s) => ordinaryScaleDerivative c A d k t r s z.1 z.2 i j)
      ih (fun z => ?_)
    exact (contDiff_ordinaryScale_entry A c d (k+1) hr hs z.1 z.2 i j)
      |>.differentiable_iteratedDeriv' k

theorem hasDerivAt_ordinaryScaleDerivative (A : CollisionData) (c : Constants)
    {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (d k : ℕ) (p : Shell r) (q : Shell s)
    (i : Spins r) (j : Spins s) (t : ℝ) :
    HasDerivAt (fun y => ordinaryScaleDerivative c A d k y r s p q i j)
      (ordinaryScaleDerivative c A d (k+1) t r s p q i j) t := by
  simp only [ordinaryScaleDerivative, iteratedDeriv_succ]
  exact ((contDiff_ordinaryScale_entry A c d (k+1) hr hs p q i j)
    |>.differentiable_iteratedDeriv' k t).hasDerivAt

theorem hasDerivAt_contraction_ordinaryScaleDerivative (A : CollisionData) (c : Constants)
    {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (d k : ℕ)
    (u : Sector r) (v : Sector s) (z : Shell r × Shell s) (t : ℝ) :
    HasDerivAt (fun y => contraction (ordinaryScaleDerivative c A d k y r s) u v z)
      (contraction (ordinaryScaleDerivative c A d (k+1) t r s) u v z) t := by
  unfold contraction
  refine HasDerivAt.fun_sum (fun i _ => HasDerivAt.fun_sum (fun j _ => ?_))
  exact (HasDerivAt.const_mul (conj (v z.2 j))
    (hasDerivAt_ordinaryScaleDerivative A c hr hs d k z.1 z.2 i j t)).mul_const (u z.1 i)

end QG.Scalar.Scattering
