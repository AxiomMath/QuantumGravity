import QG.Scalar.Geometry.Radial.Evolution.RadialForwardPhysicalRows
import QG.Scalar.Geometry.Radial.Evolution.RadialForwardTaylorForce

/-! The squared commuted energy consumes the linear remainder and the
Taylor force of the projected velocity in the same physical slots. -/

noncomputable section
open MeasureTheory Metric Set

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BH.RegularFlow

private abbrev SpatialL2 := Lp ℝ 2 (volume : Measure Space3)

set_option maxHeartbeats 1000000 in
/-- On an accepted interval, combine the linear commutator bound and the
quadratic Taylor force of the actual projected velocity. The state may
be the full difference or its error from the linear path, while `input`
is the full difference in the one-higher-order chart. -/
def radialForwardRowsOfTaylorVelocity
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : QG.Canonical.BH.Continuation g J) {a T r L C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    {o : ℕ} (hOrder : o ≤ 6) (input u : ℝ → Amp)
    (state rate linear : ℝ → RadialEnergySlot o → SpatialL2)
    (F : ℝ → Phase → RadialEnergySlot o → SpatialL2)
    (hInput : ∀ s ∈ Icc (-T) T, X (o+1) (input s) ∧
      coordinates (o+1) (input s) ∈ ball (0 : Phase) r)
    (hPath : ∀ s ∈ Icc (-T) T, ∀ i,
      RadialForwardWeakSlope (fun t => state t i) (rate s i) s ∧
        ⇑(state s i) =ᵐ[volume] radialForwardProfile A (a+s) (u s) i)
    (hSpatial : ∀ s ∈ Icc (-T) T, ∀ i : RadialEnergySlot o,
      ContDiff ℝ 1 (radialForwardProfile A (a+s) (u s) i) ∧
        ∀ k, MemLp (partialD (radialForwardProfile A (a+s) (u s) i) k) 2 volume)
    (hLinear : ∀ s ∈ Icc (-T) T, (∑ i, ‖linear s i‖ ^ 2) ≤ L * (∑ i, ‖state s i‖ ^ 2))
    (hVelocity : ∀ s ∈ Icc (-T) T, ∀ p ∈ ball (0 : Phase) r,
      DifferentiableAt ℝ (F s) p ∧ DifferentiableAt ℝ (fderiv ℝ (F s)) p ∧
        ‖fderiv ℝ (fderiv ℝ (F s)) p‖ ≤ C)
    (hEquation : ∀ s ∈ Icc (-T) T, ∀ i,
      let p := coordinates (o+1) (input s)
      let force := F s p - F s 0 - fderiv ℝ (F s) 0 p
      ⇑(rate s i) =ᵐ[volume] fun x => (linear s i + force i) x +
        ∑ k, ∑ j, radialForwardPrincipal A (a+s) hOrder k x i j *
          partialD (radialForwardProfile A (a+s) (u s) j) k x) :
    RadialForwardRowsOn A a T (2 * max L ((Fintype.card (RadialEnergySlot o) : ℝ) * C ^ 2))
      hOrder u (fun s => xNorm (o+1) (input s) ^ 4) := by
  let p (s : ℝ) := coordinates (o+1) (input s)
  let force (s : ℝ) := F s (p s) - F s 0 - fderiv ℝ (F s) 0 (p s)
  let B := (Fintype.card (RadialEnergySlot o) : ℝ) * C ^ 2
  refine ⟨state, rate, fun s i => linear s i + force s i, hPath, hSpatial, hEquation, ?_⟩
  intro s hs
  obtain ⟨hX,hNear⟩ := hInput s hs
  have hForce : (∑ i, ‖force s i‖ ^ 2) ≤ B * xNorm (o+1) (input s) ^ 4 :=
    radial_forward_taylor_force_le hX (convex_ball _ _) (mem_ball_self hr) hNear
      (fun q hq => (hVelocity s hs q hq).1) (fun q hq => (hVelocity s hs q hq).2.1)
      hC (fun q hq => (hVelocity s hs q hq).2.2)
  calc
    _ ≤ ∑ i, 2 * (‖linear s i‖ ^ 2 + ‖force s i‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans add_sq_le
    _ = 2 * ((∑ i, ‖linear s i‖ ^ 2) + ∑ i, ‖force s i‖ ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 * (L * (∑ i, ‖state s i‖ ^ 2) + B * xNorm (o+1) (input s) ^ 4) :=
      mul_le_mul_of_nonneg_left (add_le_add (hLinear s hs) hForce) (by norm_num)
    _ ≤ 2 * (max L B * (∑ i, ‖state s i‖ ^ 2) + max L B * xNorm (o+1) (input s) ^ 4) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) (by norm_num)
    _ = _ := by ring

end QG.Scalar.Geometry.Dirichlet
