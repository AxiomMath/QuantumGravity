import QG.Scalar.Scattering.PhaseSpace.PairDensityBound

/-! A coefficient-majorant bound for the canonical density on bounded jets. -/

noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel MvPolynomial

private inductive DensityVariable (ι : Type)
  | derivative (B : Finset ι) (i : Index)
  | metric (B : Finset ι) (i j : Index)
  | scalar (B : Finset ι)

private def topDensityPolynomial (ι : Type) [Fintype ι] [DecidableEq ι] (c : Constants) :
    MvPolynomial (DensityVariable ι) ℂ :=
  jetLagrangianAt (C (c.vertex : ℂ)) (C (2 / (c.vertex : ℂ)^2)) (C ((2 : ℂ)⁻¹)) (C 1)
    (fun B i => X (.derivative B i))
    (fun B => (Matrix.of fun i j => X (.metric B i j), X (.scalar B))) Finset.univ

private def topDensityAssignment {ι : Type} (k : ι → Four) (U : Finset ι → Mode) :
    DensityVariable ι → ℂ
  | .derivative B i => derivativeMultiplier k B i
  | .metric B i j => (U B).1 i j
  | .scalar B => (U B).2

private theorem eval_topDensityPolynomial {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : Constants) (k : ι → Four) (U : Finset ι → Mode) :
    (topDensityPolynomial ι c).eval (topDensityAssignment k U) = treeDensityAtTop c k U := by
  let F := MvPolynomial.eval (topDensityAssignment k U)
  have hmode (B : Finset ι) :
      jetModeMap F (Matrix.of fun i j => X (.metric B i j), X (.scalar B)) = U B := by
    refine Prod.ext (Matrix.ext fun i j => ?_) ?_
    · change F (X (.metric B i j)) = (U B).1 i j
      exact eval_X _
    · change F (X (.scalar B)) = (U B).2
      exact eval_X _
  dsimp only [F] at hmode
  simp only [topDensityPolynomial, map_jetLagrangianAt, eval_C, eval_X, topDensityAssignment, hmode]

/-- At fixed arity and coupling the density is bounded uniformly over momenta
and coefficient families whose entries have a common norm bound. -/
theorem exists_treeDensity_bound (ι : Type) [Fintype ι] [DecidableEq ι]
    (c : Constants) (M : ℝ) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (k : ι → Four) (U : Finset ι → Mode),
      (∀ B i, ‖derivativeMultiplier k B i‖ ≤ M) →
      (∀ B i j, ‖(U B).1 i j‖ ≤ M) →
      (∀ B, ‖(U B).2‖ ≤ M) →
      ‖treeDensityAtTop c k U‖ ≤ K := by
  classical
  let P := topDensityPolynomial ι c
  let K := ∑ m ∈ P.support, ‖P.coeff m‖ * M ^ (∑ r ∈ m.support, m r)
  refine ⟨K, Finset.sum_nonneg (fun m _ => mul_nonneg (norm_nonneg _) (pow_nonneg hM _)),
    fun k U hd hm hs => ?_⟩
  let x := topDensityAssignment k U
  have hx (r : DensityVariable ι) : ‖x r‖ ≤ M := by
    cases r with
    | derivative B i => exact hd B i
    | metric B i j => exact hm B i j
    | scalar B => exact hs B
  rw [← eval_topDensityPolynomial c k U]
  change ‖P.eval x‖ ≤ K
  rw [eval_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum m.support m M]
  refine Finset.prod_le_prod₀ (fun r _ => norm_nonneg _) (fun r _ => ?_)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hx r) (m r)

end QG.Scalar.Scattering
