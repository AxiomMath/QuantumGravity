import QG.Scalar.Geometry.Dirichlet.MetricTTEquation
import QG.Scalar.Geometry.Dirichlet.TensorConfiguration

/-! Identification of the free momentum speed as the flat TT component. -/

noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry QG.Geometry.Hamiltonian

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1400000

/-- The flat transverse-traceless projection of an L² local momentum rate
is the momentum field of the actual reduced Hamiltonian velocity.
The ambient norm and test pairings use spatial Lebesgue measure. -/
theorem PhaseGradient.momentum_projection {c : Constants} {B : StationaryEnergy c}
    (G : PhaseGradient B) :
    ∃ r > 0, ∀ {y : Amp}, inBall G.radius y → SmoothEnergy y →
      xNorm 2 y + ‖B.w (coordinates 2 y)‖ < r →
      let a := B.lift y
      let X := generator c (Energy.data y) (Energy.potentials a) (1 + a.2.1) a.2.2
      ∀ hX : ∀ i j, MemLp (fun x => (X x).momentum i j) 2 volume,
      ∃ hD : SpatialTT (fun x => Matrix.of fun i j =>
          (c.kappa)⁻¹ * velocity (vectorField (G.grad y)) (tt i j) x),
        spatialTT.starProjection (spatialTensorL2 (fun x => (X x).momentum) hX) =
          spatialTensorL2 _ hD.squareIntegrable := by
  obtain ⟨r, hr, h⟩ := G.tensor_momentum_test
  refine ⟨r, hr, ?_⟩
  intro y hy hs hsmall a X hX
  let v := vectorField (G.grad y)
  let D : Metric3 := fun x => Matrix.of fun i j => c.kappa⁻¹ * velocity v (tt i j) x
  have hv : SmoothEnergy v := fun m => (vectorField_bound_of_spatial m
    (fun j => (spatialAxis_bound m j (G.grad_smoothEnergy hy hs (m + 1))).1)).1
  have hD : SpatialTT D := velocity_spatialTT hv _
  refine ⟨hD, ?_⟩
  have he := projectTT_eq_of_compact_tests
    (u := spatialTensorL2 (fun x => (X x).momentum) hX)
    (v := spatialTensorL2 D hD.squareIntegrable) ?_
  · have hm : spatialTensorL2 D hD.squareIntegrable ∈ spatialTT := spatialTensorL2_weakTT hD
    rw [Submodule.starProjection_eq_self_iff.mpr hm] at he
    exact he
  intro q hq
  rw [spatialTensorL2_inner hX, spatialTensorL2_inner hD.squareIntegrable]
  have hi (i j : Axis) : Integrable (fun x => D x i j * q.val i j x) :=
    (hD.squareIntegrable i j).integrable_mul ((q.val i j).memLp 2 volume)
  simp only [dot3, Matrix.of_apply]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j)]
  have hc := h hy hs hsmall q hq
  change c.kappa * (∫ x, dot3 (X x).momentum (Matrix.of fun i j => q.val i j x)) =
    ∑ i, ∑ j, ∫ x, velocity v (tt i j) x * q.val i j x at hc
  simp only [D, Matrix.of_apply, mul_assoc, integral_const_mul, ← Finset.mul_sum]
  rw [← hc, ← mul_assoc, inv_mul_cancel₀ (kappa_pos c).ne', one_mul]
  rfl

end QG.Scalar.Geometry.Dirichlet
