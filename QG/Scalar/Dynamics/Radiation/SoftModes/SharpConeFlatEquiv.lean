import QG.Scalar.Dynamics.Radiation.SoftModes.SharpConeFlatSquare
import QG.Scalar.Dynamics.Radiation.Counting.LargeConeFlatDense

/-! Invertibility of the unweighted flat Pauli operator. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open QG.ScalarModel QG.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 2048

/-- The flat Pauli gradient is a continuous linear equivalence from
the scalar spinors onto the rate spinors. -/
theorem cone_flat_equiv :
    ∃ D : (SpinIndex → ScalarCompletion 2) ≃L[ℝ] (SpinIndex → Rate),
      ∀ h r, D h r = ∑ i : Axis, ∑ t : SpinIndex, pauli i r t • gradientRate i (h t) := by
  let D : (SpinIndex → ScalarCompletion 2) →L[ℝ] (SpinIndex → Rate) :=
    ContinuousLinearMap.pi fun r => ∑ i : Axis, ∑ t : SpinIndex,
      pauli i r t • (gradientRate i ∘L ContinuousLinearMap.proj t)
  have hD (h : SpinIndex → ScalarCompletion 2) (r : SpinIndex) :
      D h r = ∑ i : Axis, ∑ t : SpinIndex, pauli i r t • gradientRate i (h t) := by
    simp only [D, ContinuousLinearMap.pi_apply, sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  have hbound (h : SpinIndex → ScalarCompletion 2) : ‖h‖ ≤ 2 * ‖D h‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro r
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    calc
      ‖h r‖ ^ 2 ≤ ∑ s : SpinIndex, ‖h s‖ ^ 2 :=
        Finset.single_le_sum (fun s _ => sq_nonneg ‖h s‖) (Finset.mem_univ r)
      _ = ∑ s : SpinIndex, ‖D h s‖ ^ 2 := by simpa only [hD] using (cone_flat_square h).symm
      _ ≤ ∑ _ : SpinIndex, ‖D h‖ ^ 2 :=
        Finset.sum_le_sum fun s _ =>
          (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_le_pi_norm (D h) s)
      _ = (2 * ‖D h‖) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]
        ring
  have hAnti : AntilipschitzWith 2 D := D.antilipschitz_of_bound hbound
  have hClosed := hAnti.isClosed_range D.uniformContinuous
  have hFormula : (fun h : SpinIndex → ScalarCompletion 2 => fun r : SpinIndex =>
      ∑ i : Axis, ∑ t : SpinIndex, pauli i r t • gradientRate i (h t)) = ⇑D :=
    funext fun h => funext fun r => (hD h r).symm
  have hDense : DenseRange D := hFormula ▸ cone_flat_dense
  have hSurj : Function.Surjective D := by
    intro y
    have hy := hDense y
    rw [hClosed.closure_eq] at hy
    exact hy
  let E : (SpinIndex → ScalarCompletion 2) ≃ₗ[ℝ] (SpinIndex → Rate) :=
    LinearEquiv.ofBijective D.toLinearMap ⟨hAnti.injective, hSurj⟩
  have hE : Continuous (E : (SpinIndex → ScalarCompletion 2) → (SpinIndex → Rate)) := by
    change Continuous (D : (SpinIndex → ScalarCompletion 2) → (SpinIndex → Rate))
    exact D.continuous
  have hRight : Function.RightInverse (E.symm : (SpinIndex → Rate) → (SpinIndex → ScalarCompletion 2)) D :=
    E.apply_symm_apply
  let T : (SpinIndex → ScalarCompletion 2) ≃L[ℝ] (SpinIndex → Rate) :=
    { toLinearEquiv := E
      continuous_toFun := hE
      continuous_invFun := (hAnti.to_rightInverse hRight).continuous }
  refine ⟨T, fun h r => ?_⟩
  change D h r = _
  exact hD h r

end QG.Scalar.Dynamics.Radiation
