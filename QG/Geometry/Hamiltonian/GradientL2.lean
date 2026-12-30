import QG.Geometry.Hamiltonian.TensorL2
import QG.Geometry.Hamiltonian.FlatKinetic

/-! Gradients of vector potentials in homogeneous H¹. Closing in the
spatial L² norm of the gradient removes the constant ambiguity. The
trace-free symmetrization has closed range on this completion. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace NNReal
namespace QG.Geometry
open ScalarModel Approximation

set_option synthInstance.maxSize 1024

def vectorGradient : (Axis → Test) →L[ℝ] TensorL2 :=
  tensorL2 ∘L ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.pi fun j => testD i ∘L ContinuousLinearMap.proj j

theorem vectorGradient_apply (Y : Axis → Test) (i j : Axis) :
    vectorGradient Y (i,j) = scalarL2 (testD i (Y j)) := rfl

def gradientSpace : Submodule ℝ TensorL2 :=
  (LinearMap.range vectorGradient.toLinearMap).topologicalClosure

instance gradientSpace_complete : CompleteSpace gradientSpace :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def longitudinalL2 : TensorL2 →L[ℝ] TensorL2 :=
  let P := PiLp.proj 2 (fun _ : Axis × Axis => RealL2) (𝕜 := ℝ)
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis × Axis => RealL2)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun a =>
      P a + P a.swap - (2/3 * kr a.1 a.2) • ∑ k, P (k,k)

theorem longitudinalL2_apply (G : TensorL2) (i j : Axis) :
    longitudinalL2 G (i,j) = G (i,j) + G (j,i) - (2/3 * kr i j) • ∑ k, G (k,k) := by
  let P := PiLp.proj 2 (fun _ : Axis × Axis => RealL2) (𝕜 := ℝ)
  change (P (i,j) + P (j,i) - (2/3 * kr i j) • ∑ k, P (k,k)) G = _
  simp only [add_apply, sub_apply, smul_apply, sum_apply]
  rfl

theorem longitudinalL2_symm (G : TensorL2) (i j : Axis) :
    longitudinalL2 G (i,j) = longitudinalL2 G (j,i) := by
  rw [longitudinalL2_apply, longitudinalL2_apply, add_comm (G (i,j))]
  simp only [kr, eq_comm (a := i) (b := j)]

theorem longitudinalL2_trace (G : TensorL2) :
    ∑ i, longitudinalL2 G (i,i) = 0 := by
  simp [longitudinalL2_apply, kr, Finset.sum_add_distrib, Finset.sum_sub_distrib, Axis]
  module

private def gradientTest (Y : Axis → Test) : TensorTest := fun i j => testD i (Y j)

private def longitudinalTest (Y : Axis → Test) : TensorTest := fun i j =>
  testD i (Y j) + testD j (Y i) - (2/3 * kr i j) • ∑ k, testD k (Y k)

private theorem longitudinalTest_eval (Y : Axis → Test) (i j : Axis) (x : Space3) :
    longitudinalTest Y i j x = longitudinal (fun k => Y k) i j x := by
  simp only [longitudinalTest, longitudinal, divergence, sub_apply, add_apply,
    smul_apply, sum_apply, smul_eq_mul, testD_apply]

private theorem longitudinalL2_test (Y : Axis → Test) :
    longitudinalL2 (vectorGradient Y) = tensorL2 (longitudinalTest Y) := by
  apply PiLp.ext
  rintro ⟨i, j⟩
  simp only [longitudinalL2_apply, vectorGradient_apply, tensorL2_apply, longitudinalTest,
    map_sub, map_add, map_smul, map_sum]

private theorem gradient_le (Y : Axis → Test) :
    ‖vectorGradient Y‖ ≤ ‖longitudinalL2 (vectorGradient Y)‖ := by
  have h (i : Axis) : EndField (Y i) :=
    ⟨(Y i).smooth _, test_falls 0 (Y i), fun j => test_falls 1 (testD j (Y i))⟩
  have hg : Integrable (fun x => ∑ j, gradientSquare (Y j) x) :=
    integrable_finsetSum _ fun j _ => (h j).gradient_decay.integrable (by decide)
  rw [longitudinalL2_test]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  change ⟪tensorL2 (gradientTest Y), tensorL2 (gradientTest Y)⟫_ℝ ≤ _
  rw [tensorL2_inner, tensorL2_inner]
  simp only [longitudinalTest_eval, ← pow_two, (longitudinal_norm_integral h).2]
  have he (x : Space3) : (∑ i, ∑ j, (gradientTest Y i j x)^2) =
      ∑ j, gradientSquare (Y j) x := Finset.sum_comm
  rw [funext he, ← integral_const_mul]
  apply integral_mono hg ((longitudinalSquare_integrable h).const_mul 2)
  intro x
  have hn : 0 ≤ ∑ j, gradientSquare (Y j) x :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  dsimp only [longitudinalSquare]
  linarith only [hn, sq_nonneg (divergence (fun j => Y j) x)]

theorem gradient_bound {G : TensorL2} (hG : G ∈ gradientSpace) :
    ‖G‖ ≤ ‖longitudinalL2 G‖ := by
  have hc := isClosed_le (continuous_norm (E := TensorL2)) longitudinalL2.continuous.norm
  exact closure_minimal (s := Set.range vectorGradient) (by
    rintro _ ⟨Y, rfl⟩
    exact gradient_le Y) hc hG

def longitudinalSpace : Submodule ℝ TensorL2 :=
  LinearMap.range (longitudinalL2.comp gradientSpace.subtypeL).toLinearMap

theorem longitudinalSpace_closed : IsClosed (longitudinalSpace : Set TensorL2) := by
  let L := longitudinalL2.comp gradientSpace.subtypeL
  have ha : AntilipschitzWith 1 L := L.antilipschitz_of_bound (fun G => by
    rw [NNReal.coe_one, one_mul]
    exact gradient_bound G.property)
  exact ha.isClosed_range L.uniformContinuous

instance longitudinalSpace_complete : CompleteSpace longitudinalSpace :=
  longitudinalSpace_closed.completeSpace_coe

end QG.Geometry
