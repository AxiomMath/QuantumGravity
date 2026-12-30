import QG.Geometry.Constraints.FlatDirac
import QG.Scalar.Geometry.Dirichlet.ScalarTransfer

/-! The flat Pauli–Dirichlet norm identity on the unweighted stationary space. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open QG.ScalarModel QG.Geometry QG.Scalar.Geometry.Dirichlet
open private pauli_contract from QG.Geometry.Constraints.FlatDirac
open private transfer_testD from QG.Scalar.Geometry.Dirichlet.EllipticTestPairing
open private scalar_gradient_inner testD_ellipticTest from QG.Scalar.Geometry.Dirichlet.ScalarTransfer

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

private theorem gradient_pair_swap (u v : ScalarCompletion 2) (i j : Axis) :
    ⟪gradientRate i u, gradientRate j v⟫_ℝ = ⟪gradientRate j u, gradientRate i v⟫_ℝ := by
  refine (dense_scalar 2).induction_on₂
    (p := fun a b => ⟪gradientRate i a, gradientRate j b⟫_ℝ =
      ⟪gradientRate j a, gradientRate i b⟫_ℝ)
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_ u v
  intro f g
  simp only [gradientRate_test, ratePair_test, rateDerivativeL2_test, testDerivatives,
    ContinuousLinearMap.id_apply]
  rw [transfer_testD f _ i, transfer_testD f _ j, testD_ellipticTest i (testD j g),
    testD_ellipticTest j (testD i g), testD_comm g i j]

/-- The unweighted flat Pauli gradient preserves the scalar norm on spinors. -/
theorem cone_flat_square (h : SpinIndex → ScalarCompletion 2) :
    (∑ r : SpinIndex, ‖∑ i : Axis, ∑ t : SpinIndex, pauli i r t • gradientRate i (h t)‖^2) =
      ∑ r : SpinIndex, ‖h r‖^2 := by
  let X (s : SpinIndex) (i j : Axis) (t : SpinIndex) : ℝ :=
    ⟪gradientRate i (h s), gradientRate j (h t)⟫_ℝ
  let F (r : SpinIndex) (i : Axis) (s : SpinIndex) (j : Axis) (t : SpinIndex) : ℝ :=
    (pauli i r s * pauli j r t) * X s i j t
  calc
    _ = ∑ r, ∑ i, ∑ s, ∑ j, ∑ t, F r i s j t := by
      refine Finset.sum_congr rfl fun r _ => ?_
      let G (i : Axis) (s : SpinIndex) : Rate := pauli i r s • gradientRate i (h s)
      change ‖∑ i, ∑ s, G i s‖ ^ 2 = _
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_inner]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      let a : ℝ := pauli i r s
      let b : ℝ := pauli j r t
      let u := gradientRate i (h s)
      let v := gradientRate j (h t)
      change ⟪a • u, b • v⟫_ℝ = (a * b) * ⟪u, v⟫_ℝ
      rw [real_inner_smul_left u (b • v) a, real_inner_smul_right u v b, mul_assoc]
    _ = ∑ i, ∑ s, ∑ j, ∑ t, ∑ r, F r i s j t := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ s, ∑ i, ∑ j, ∑ t, ∑ r, F r i s j t := Finset.sum_comm
    _ = ∑ s, ∑ i, ∑ j, ∑ t, (pauli i * pauli j) s t • X s i j t := by
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
      rw [smul_eq_mul, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hsym := congrArg (fun A : EndSpin => A s r) (pauli_transpose i)
      change pauli i r s = pauli i s r at hsym
      simp only [F, hsym]
    _ = ∑ s, ∑ i, X s i i s := by
      refine Finset.sum_congr rfl fun s _ => pauli_contract (X s) (fun i j t => ?_) s
      exact gradient_pair_swap (h s) (h t) i j
    _ = _ := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← real_inner_self_eq_norm_sq, scalar_gradient_inner]

end QG.Scalar.Dynamics.Radiation
