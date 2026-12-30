import QG.Scalar.Geometry.MassVariation.MassRayStrongOrbitNorm
import QG.Scalar.Geometry.MassVariation.MassRayInverseJetBound

/-! The original weak inverse estimate and bounded spatial Hessian
coefficient jets control the full strong inverse on compact dates. -/

noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff ENNReal
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open private scalarOrderZeroShift_zero from QG.Scalar.Geometry.MassVariation.MassRayWeakTranslationJets

@[reducible] private local instance : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

private local instance (i j : AuxiliaryJet) : Fact (1 ≤ coefficientExponent i j) :=
  ⟨by
    rcases i with i | i <;> rcases j with j | j <;> norm_num [coefficientExponent]
    rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top
      (ENNReal.div_ne_top (by norm_num) (by norm_num))]
    norm_num [ENNReal.toReal_div]⟩

local notation "StrongAux" => (AuxiliarySlot → ScalarCompletion 6)

/-- The compact-date weak inverse of the physical action lifts with one
strong bound when its first six translated operator derivatives are
uniformly bounded at the entrance. -/
theorem continuation_centre_uniform_strong_inverse_of_shift_bounds
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {M : ℝ} (hM : 0 ≤ M)
    (hshift : ∀ t ∈ K, ∀ n ≤ (6 : ℕ),
      ‖iteratedFDeriv ℝ n
        (fun x => weakHessianOperator (weakHessianCoefficientShift x
          (continuationCentreHessianCoefficients A t))) 0‖ ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∃ T₆ : StrongAux ≃L[ℝ] StrongAux,
      (∀ z, strongAuxiliaryForget (T₆ z) =
        weakHessianOperator (continuationCentreHessianCoefficients A t) (strongAuxiliaryForget z)) ∧
      ‖T₆.symm.toContinuousLinearMap‖ ≤ C := by
  obtain ⟨_,_,B,hB⟩ := A.stationary K hK 6
  let C := max 0 (B 0)
  have hC : 0 ≤ C := le_max_left _ _
  obtain ⟨D,hD,hJet⟩ := inverseJet_bound (X := Space3) (V := WeakAuxiliary) (W := WeakAuxiliary) hC hM 6
  obtain ⟨L,hL,hOrbit⟩ := weakAuxiliaryShift_strong_norm_iteratedFDeriv_le
  let N := (Fintype.card (Orders 6) : ℝ) * (D * L)
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  refine ⟨N,hN,fun t ht => ?_⟩
  obtain ⟨T,hT,hTbound,T₆,hT₆,hTi,_⟩ :=
    continuation_centre_hessian_strong_linear_inverse A t ((hB t ht).2.2.1)
  have hC' : ‖T.symm.toContinuousLinearMap‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro w
    exact (hTbound w).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  let H (x : Space3) := weakHessianOperator (weakHessianCoefficientShift x
    (continuationCentreHessianCoefficients A t))
  have hH : ContDiff ℝ 6 H := by
    have hop := weakHessianOperator.contDiff (n := (6 : ℕ∞ω))
    exact hop.comp (continuation_centre_hessian_coefficientShift_contDiff A t 6)
  have hzero (w : WeakAuxiliary) : weakAuxiliaryShift 0 w = w := by
    apply PiLp.ext
    intro q
    exact scalarOrderZeroShift_zero (w q)
  have hH₀ : T.toContinuousLinearMap = H 0 := by
    ext w : 1
    rw [hT]
    change weakHessianOperator (continuationCentreHessianCoefficients A t) w =
      weakHessianOperator (weakHessianCoefficientShift 0 (continuationCentreHessianCoefficients A t)) w
    rw [weakHessianOperator_coefficientShift, neg_zero]
    change _ = weakAuxiliaryShift 0
      (weakHessianOperator (continuationCentreHessianCoefficients A t) (weakAuxiliaryShift 0 w))
    rw [hzero,hzero]
  refine ⟨T₆,fun z => ?_,?_⟩
  · rw [hT₆, ← hT]
    rfl
  apply ContinuousLinearMap.opNorm_le_bound _ hN
  intro z
  let u (x : Space3) := weakAuxiliaryShift x (strongAuxiliaryForget (T₆.symm z))
  let v (x : Space3) := weakAuxiliaryShift x (strongAuxiliaryForget z)
  have hsmooth (w : StrongAux) :
      ContDiff ℝ 6 (fun x => weakAuxiliaryShift x (strongAuxiliaryForget w)) :=
    (strongAuxiliaryForget_range_iff _).mp (Set.mem_range_self w)
  have he (x : Space3) : H x (u x) = v x := by
    unfold H
    rw [weakHessianOperator_coefficientShift]
    change weakAuxiliaryShift x (weakHessianOperator (continuationCentreHessianCoefficients A t)
      (weakAuxiliaryShift (-x) (weakAuxiliaryShift x (strongAuxiliaryForget (T₆.symm z))))) =
      weakAuxiliaryShift x (strongAuxiliaryForget z)
    rw [weakAuxiliaryShift_cancel,hTi,← hT,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply]
  have hU := hJet H u v T 0 (L * ‖z‖) (by positivity)
    hH (hsmooth _) (hsmooth _) hH₀ he hC' (hshift t ht) (hOrbit z)
  have hStrong := strong_norm_le_weakAuxiliaryShift_iteratedFDeriv (T₆.symm z) (by positivity) hU
  change ‖T₆.symm z‖ ≤ N * ‖z‖
  simpa only [N,mul_assoc] using hStrong

end QG.Scalar.Geometry.Dirichlet
