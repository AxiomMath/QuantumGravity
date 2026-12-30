import QG.Scalar.Measurements.NullFaces.Operators.RealNuclear
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Full white-basis covariance pairing for the translated finite-rank Hessian. -/

noncomputable section
open ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Fields

variable {H E : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The covariance increment for real white covariance `I / 4`. -/
def signedLocalCovariance (U : H →L[ℝ] H) : H →L[ℝ] H :=
  (4 : ℝ)⁻¹ • (U + U.adjoint + U.comp U.adjoint)

/-- All three covariance terms pair with the two Hessian slots of a
rank-one summand. The series is over the entire stochastic space. -/
theorem signedLocalCovariance_rankOne_sum {ι : Type*}
    (b : HilbertBasis ι ℝ H) (U : H →L[ℝ] H) (p q : H) :
    HasSum (fun i => (4 : ℝ)⁻¹ *
      (⟪p, U (b i)⟫_ℝ * ⟪q, b i⟫_ℝ +
       ⟪p, b i⟫_ℝ * ⟪q, U (b i)⟫_ℝ +
       ⟪p, U (b i)⟫_ℝ * ⟪q, U (b i)⟫_ℝ))
      ⟪p, signedLocalCovariance U q⟫_ℝ := by
  have h₁ := b.hasSum_inner_mul_inner (U.adjoint p) q
  have h₂ := b.hasSum_inner_mul_inner p (U.adjoint q)
  have h₃ := b.hasSum_inner_mul_inner (U.adjoint p) (U.adjoint q)
  simpa only [signedLocalCovariance, smul_apply, add_apply, comp_apply,
    real_inner_smul_right, inner_add_right, starRingEnd_apply, star_trivial,
    adjoint_inner_left, real_inner_comm _ (b _)] using
    ((h₁.add h₂).add h₃).mul_left ((4 : ℝ)⁻¹)

/-- This bound uses the full stochastic operator norm and is uniform over
the choice of the two rank-one Hessian slots. -/
theorem signedLocalCovariance_norm_le (U : H →L[ℝ] H) :
    ‖signedLocalCovariance U‖ ≤ (2 * ‖U‖ + ‖U‖ ^ 2) / 4 := by
  rw [signedLocalCovariance, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (4 : ℝ)⁻¹),
    div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ ‖U + U.adjoint‖ + ‖U.comp U.adjoint‖ := norm_add_le _ _
    _ ≤ (‖U‖ + ‖U.adjoint‖) + (‖U‖ * ‖U.adjoint‖) :=
      add_le_add (norm_add_le _ _) (opNorm_comp_le _ _)
    _ = _ := by rw [adjoint.norm_map]; ring

/-- Differentiating in the deterministic slot retains both single shears and
replaces each copy of the shear in the quadratic term in turn. -/
theorem signedLocalCovariance_hasFDerivAt (U : E →L[ℝ] H →L[ℝ] H) (z : E) :
    ∃ D : E →L[ℝ] H →L[ℝ] H,
      HasFDerivAt (fun w => signedLocalCovariance (U w)) D z ∧
      ∀ h, D h = (4 : ℝ)⁻¹ •
        (U h + (U h).adjoint + (U h).comp (U z).adjoint + (U z).comp (U h).adjoint) := by
  let A : E →L[ℝ] H →L[ℝ] H := adjoint.toContinuousLinearEquiv.toContinuousLinearMap.comp U
  have hU := U.hasFDerivAt (x := z)
  have hA := A.hasFDerivAt (x := z)
  have h := ((hU.add hA).add (hU.clm_comp hA)).const_smul ((4 : ℝ)⁻¹)
  refine ⟨_, h, fun v => ?_⟩
  change (4 : ℝ)⁻¹ • (U v + A v + ((U z).comp (A v) + (U v).comp (A z))) = _
  rw [add_comm ((U z).comp (A v)), ← add_assoc]
  rfl

/-- The two single-shear terms cost a constant, and the two mixed
quadratic terms cost one copy of the background shear. -/
theorem signedLocalCovariance_hasFDerivAt_bound (U : E →L[ℝ] H →L[ℝ] H) (z : E) :
    ∃ D : E →L[ℝ] H →L[ℝ] H,
      HasFDerivAt (fun w => signedLocalCovariance (U w)) D z ∧
      ‖D‖ ≤ (1 + ‖U z‖) * ‖U‖ / 2 := by
  obtain ⟨D, hD, hFormula⟩ := signedLocalCovariance_hasFDerivAt U z
  refine ⟨D, hD, opNorm_le_bound D (by positivity) fun h => ?_⟩
  rw [hFormula, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (4 : ℝ)⁻¹)]
  calc
    _ ≤ (4 : ℝ)⁻¹ * ((‖U h‖ + ‖(U h).adjoint‖) +
      (‖U h‖ * ‖(U z).adjoint‖) + (‖U z‖ * ‖(U h).adjoint‖)) := by
      gcongr
      exact (norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) (opNorm_comp_le _ _))) (opNorm_comp_le _ _))
    _ = ((1 + ‖U z‖) / 2) * ‖U h‖ := by simp only [adjoint.norm_map]; ring
    _ ≤ ((1 + ‖U z‖) / 2) * (‖U‖ * ‖h‖) :=
      mul_le_mul_of_nonneg_left (U.le_opNorm h) (by positivity)
    _ = _ := by ring

end QG.Scalar.Fields
