import QG.Geometry.Hamiltonian.TensorL2

/-! The ordered second-order Dirichlet pairing on real Schwartz tests. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry

/-- The real Schwartz operator 1 − Δ + Δ². -/
def ellipticTest (g : Test) : Test := g - testLap g + testLap (testLap g)

private theorem transfer_testD (f g : Test) (i : Axis) :
    ⟪scalarL2 (testD i f), scalarL2 g⟫_ℝ = -⟪scalarL2 f, scalarL2 (testD i g)⟫_ℝ := by
  rw [testL2_ibp, neg_neg]

private theorem sum_testLap (g : Test) : (∑ i, testD i (testD i g)) = testLap g := by
  simp only [testLap, sum_apply, ContinuousLinearMap.comp_apply]

private theorem sum_two_derivatives (g : Test) :
    (∑ i, ∑ j, testD j (testD i (testD i (testD j g)))) = testLap (testLap g) := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, testD j (testLap (testD j g)) := by
      simp_rw [← map_sum, sum_testLap]
    _ = ∑ j, testD j (testD j (testLap g)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (testD j) (testLap_commutes [j] g).symm
    _ = _ := sum_testLap _

private theorem sum_orders_two {M : Type*} [AddCommMonoid M] (G : List Axis → M) :
    (∑ i : Orders 2, G (List.ofFn i.2)) =
      G [] + (∑ i, G [i]) + ∑ i, ∑ j, G [i, j] := by
  rw [Fintype.sum_sigma, Fin.sum_univ_three]
  change (∑ a : Fin 0 → Axis, G (List.ofFn a)) +
    (∑ a : Fin 1 → Axis, G (List.ofFn a)) + (∑ a : Fin 2 → Axis, G (List.ofFn a)) = _
  have h₀ : (∑ a : Fin 0 → Axis, G (List.ofFn a)) = G [] := by simp
  have h₁ : (∑ a : Fin 1 → Axis, G (List.ofFn a)) = ∑ i, G [i] := by
    apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) Axis)
    intro a
    simp [List.ofFn_succ, Equiv.funUnique, Equiv.piUnique]
  have h₂ : (∑ a : Fin 2 → Axis, G (List.ofFn a)) = ∑ i, ∑ j, G [i, j] := by
    calc
      _ = ∑ p : Axis × Axis, G [p.1, p.2] := by
        apply Fintype.sum_equiv (finTwoArrowEquiv Axis)
        intro a
        simp [List.ofFn_succ, finTwoArrowEquiv]
      _ = _ := Fintype.sum_prod_type (fun p : Axis × Axis => G [p.1,p.2])
  rw [h₀, h₁, h₂]

/-- The order-zero, order-one and ordered order-two pairings give the
ordinary L² pairing with 1 − Δ + Δ². -/
theorem ellipticTest_pairing (f g : Test) :
    (∑ i : Orders 2, ⟪scalarL2 (testDerivatives (List.ofFn i.2) f),
      scalarL2 (testDerivatives (List.ofFn i.2) g)⟫_ℝ) =
    ⟪scalarL2 f, scalarL2 (ellipticTest g)⟫_ℝ := by
  rw [sum_orders_two (fun a => ⟪scalarL2 (testDerivatives a f),
    scalarL2 (testDerivatives a g)⟫_ℝ)]
  simp only [testDerivatives, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
  have h₁ : (∑ i, ⟪scalarL2 (testD i f), scalarL2 (testD i g)⟫_ℝ) =
      -⟪scalarL2 f, scalarL2 (testLap g)⟫_ℝ := by
    simp_rw [transfer_testD f (testD _ g), Finset.sum_neg_distrib, ← inner_sum, ← map_sum, sum_testLap]
  have h₂ : (∑ i, ∑ j, ⟪scalarL2 (testD i (testD j f)), scalarL2 (testD i (testD j g))⟫_ℝ) =
      ⟪scalarL2 f, scalarL2 (testLap (testLap g))⟫_ℝ := by
    calc
      _ = ∑ i, ∑ j, ⟪scalarL2 f, scalarL2 (testD j (testD i (testD i (testD j g))))⟫_ℝ := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [transfer_testD, transfer_testD, neg_neg]
      _ = _ := by simp_rw [← inner_sum, ← map_sum, sum_two_derivatives]
  rw [h₁, h₂]
  simp [ellipticTest, inner_add_right, sub_eq_add_neg]

/-- Move the ordered derivatives formally to the test function, including
the sign from integration by parts at each order. -/
theorem ellipticTest_signed (g : Test) :
    (∑ i : Orders 2, (-1 : ℝ) ^ (List.ofFn i.2).length •
      testDerivatives (List.ofFn i.2) (testDerivatives (List.ofFn i.2) g)) = ellipticTest g := by
  rw [sum_orders_two (fun a => (-1 : ℝ) ^ a.length • testDerivatives a (testDerivatives a g))]
  simp only [List.length_nil, List.length_cons, pow_zero, one_smul, zero_add,
    neg_one_smul, pow_succ, neg_mul, one_mul, neg_neg, testDerivatives,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
  have h₁ : (∑ i, -testD i (testD i g)) = -testLap g := by
    rw [Finset.sum_neg_distrib, sum_testLap]
  have h₂ : (∑ i, ∑ j, testD i (testD j (testD i (testD j g)))) = testLap (testLap g) := by
    rw [← sum_two_derivatives]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => testD_comm _ i j
  rw [h₁, h₂, ellipticTest, sub_eq_add_neg]

end QG.Scalar.Geometry.Dirichlet
