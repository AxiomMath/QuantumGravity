import QG.Scalar.Geometry.MassVariation.MassRayStrongTranslationOrbit
import Mathlib.Analysis.Normed.Operator.Banach

/-! The actual stationary Hessian on the finite product of ordered
ScalarCompletion 6 spaces, with the original weak inverse on forgetting. -/

noncomputable section
open Filter Set ContinuousLinearMap
open scoped ContDiff Topology ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 200000

@[reducible] private local instance strongLinearInverseWeakNormedSpace : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

private local instance strongLinearInverseCoefficientExponent (i j : AuxiliaryJet) : Fact (1 ≤ coefficientExponent i j) :=
  ⟨by
    rcases i with i | i <;> rcases j with j | j <;> norm_num [coefficientExponent]
    rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top
      (ENNReal.div_ne_top (by norm_num) (by norm_num))]
    norm_num [ENNReal.toReal_div]⟩

/-- Keep the actual weak gradient of each ordered strong slot. This map
uses the same weak Dirichlet coordinates as the original Hessian inverse. -/
def strongAuxiliaryForget : (AuxiliarySlot → ScalarCompletion 6) →L[ℝ] WeakAuxiliary :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : AuxiliarySlot => ScalarCompletion 0)).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun q => dirichletForget (Nat.zero_le 6) ∘L ContinuousLinearMap.proj q)

theorem strongAuxiliaryForget_apply (u : AuxiliarySlot → ScalarCompletion 6) :
    strongAuxiliaryForget u = weakAuxiliaryOfStrong u := rfl

theorem strongAuxiliaryForget_injective : Function.Injective strongAuxiliaryForget := by
  intro u v huv
  funext q
  exact dirichletForget_zero_injective 6 (congrArg (fun z : WeakAuxiliary => z q) huv)

/-- The strong slot product is exactly the set of weak auxiliary
vectors whose isometric physical translation orbit is C⁶. -/
theorem strongAuxiliaryForget_range_iff (u : WeakAuxiliary) :
    u ∈ Set.range strongAuxiliaryForget ↔ ContDiff ℝ 6 (fun x => weakAuxiliaryShift x u) := by
  constructor
  · rintro ⟨v, rfl⟩
    apply (contDiff_piLp 2).mpr
    intro q
    exact scalarOrderZeroShift_contDiff_of_scalar (v q)
  · intro hu
    obtain ⟨v, hv, _⟩ := weakAuxiliary_recover_translation_jets hu
    exact ⟨v, PiLp.ext hv⟩

private theorem weakHessian_forward_contDiff_shift (K : WeakHessianCoefficients)
    (T : WeakAuxiliary ≃L[ℝ] WeakAuxiliary) (hT : T.toContinuousLinearMap = weakHessianOperator K)
    {n : ℕ} (hK : ContDiff ℝ n (fun x => weakHessianCoefficientShift x K))
    {u : WeakAuxiliary} (hu : ContDiff ℝ n (fun x => weakAuxiliaryShift x u)) :
    ContDiff ℝ n (fun x => weakAuxiliaryShift x (T u)) := by
  have he (x : Space3) : weakHessianOperator (weakHessianCoefficientShift x K)
      (weakAuxiliaryShift x u) = weakAuxiliaryShift x (T u) := by
    rw [weakHessianOperator_coefficientShift, ← hT]
    change weakAuxiliaryShift x (T (weakAuxiliaryShift (-x) (weakAuxiliaryShift x u))) = _
    rw [weakAuxiliaryShift_cancel]
  simp_rw [← he]
  exact (weakHessianOperator.contDiff.comp hK).clm_apply hu

private def strongLiftLinear (A : WeakAuxiliary →L[ℝ] WeakAuxiliary)
    (hA : ∀ u : AuxiliarySlot → ScalarCompletion 6, A (strongAuxiliaryForget u) ∈ Set.range strongAuxiliaryForget) :
    (AuxiliarySlot → ScalarCompletion 6) →ₗ[ℝ] (AuxiliarySlot → ScalarCompletion 6) where
  toFun u := (hA u).choose
  map_add' u v := by
    apply strongAuxiliaryForget_injective
    exact (hA (u + v)).choose_spec.trans (by
      simp only [map_add, (hA u).choose_spec, (hA v).choose_spec])
  map_smul' c u := by
    apply strongAuxiliaryForget_injective
    exact (hA (c • u)).choose_spec.trans (by
      simp only [RingHom.id_apply, map_smul, (hA u).choose_spec])

private theorem strongLiftLinear_forget (A : WeakAuxiliary →L[ℝ] WeakAuxiliary)
    (hA : ∀ u : AuxiliarySlot → ScalarCompletion 6, A (strongAuxiliaryForget u) ∈ Set.range strongAuxiliaryForget)
    (u : AuxiliarySlot → ScalarCompletion 6) :
    strongAuxiliaryForget (strongLiftLinear A hA u) = A (strongAuxiliaryForget u) :=
  (hA u).choose_spec

private theorem strongLiftLinear_closed (A : WeakAuxiliary →L[ℝ] WeakAuxiliary)
    (hA : ∀ u : AuxiliarySlot → ScalarCompletion 6, A (strongAuxiliaryForget u) ∈ Set.range strongAuxiliaryForget) :
    IsClosed ((strongLiftLinear A hA).graph : Set ((AuxiliarySlot → ScalarCompletion 6) × (AuxiliarySlot → ScalarCompletion 6))) := by
  have he : ((strongLiftLinear A hA).graph : Set ((AuxiliarySlot → ScalarCompletion 6) × (AuxiliarySlot → ScalarCompletion 6))) =
      {p | strongAuxiliaryForget p.2 = A (strongAuxiliaryForget p.1)} := by
    ext p
    rw [SetLike.mem_coe, LinearMap.mem_graph_iff, mem_ofPred_eq, ← strongLiftLinear_forget A hA p.1,
      strongAuxiliaryForget_injective.eq_iff]
  rw [he]
  exact isClosed_eq (strongAuxiliaryForget.continuous.comp continuous_snd)
    (A.continuous.comp (strongAuxiliaryForget.continuous.comp continuous_fst))

private def strongLiftCLM (A : WeakAuxiliary →L[ℝ] WeakAuxiliary)
    (hA : ∀ u : AuxiliarySlot → ScalarCompletion 6, A (strongAuxiliaryForget u) ∈ Set.range strongAuxiliaryForget) :
    (AuxiliarySlot → ScalarCompletion 6) →L[ℝ] (AuxiliarySlot → ScalarCompletion 6) :=
  { toLinearMap := strongLiftLinear A hA
    cont := by
      change Continuous (⇑(strongLiftLinear A hA))
      exact LinearMap.continuous_of_isClosed_graph (𝕜 := ℝ)
        (E := AuxiliarySlot → ScalarCompletion 6) (F := AuxiliarySlot → ScalarCompletion 6)
        (strongLiftLinear A hA) (strongLiftLinear_closed A hA) }

private theorem strongLiftCLM_forget (A : WeakAuxiliary →L[ℝ] WeakAuxiliary)
    (hA : ∀ u : AuxiliarySlot → ScalarCompletion 6, A (strongAuxiliaryForget u) ∈ Set.range strongAuxiliaryForget)
    (u : AuxiliarySlot → ScalarCompletion 6) :
    strongAuxiliaryForget (strongLiftCLM A hA u) = A (strongAuxiliaryForget u) :=
  strongLiftLinear_forget A hA u

private def strongLiftEquiv (T : WeakAuxiliary ≃L[ℝ] WeakAuxiliary)
    (hA : ∀ u : AuxiliarySlot → ScalarCompletion 6, T.toContinuousLinearMap (strongAuxiliaryForget u) ∈
      Set.range strongAuxiliaryForget)
    (hB : ∀ u : AuxiliarySlot → ScalarCompletion 6, T.symm.toContinuousLinearMap (strongAuxiliaryForget u) ∈
      Set.range strongAuxiliaryForget) :
    (AuxiliarySlot → ScalarCompletion 6) ≃L[ℝ] (AuxiliarySlot → ScalarCompletion 6) where
  toFun := strongLiftCLM T.toContinuousLinearMap hA
  invFun := strongLiftCLM T.symm.toContinuousLinearMap hB
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv u := by
    apply strongAuxiliaryForget_injective
    rw [strongLiftCLM_forget, strongLiftCLM_forget]
    exact T.symm_apply_apply _
  right_inv u := by
    apply strongAuxiliaryForget_injective
    rw [strongLiftCLM_forget, strongLiftCLM_forget]
    exact T.apply_symm_apply _
  continuous_toFun := (strongLiftCLM T.toContinuousLinearMap hA).continuous
  continuous_invFun := (strongLiftCLM T.symm.toContinuousLinearMap hB).continuous

/-- At the actual continuation entrance the original weak Hessian
restricts to a Banach-space isomorphism on the eight order-six scalar
slots with their product norm. Its strong inverse has a finite
entrance-dependent bound, and forgetting recovers exactly the given
weak inverse and its original bound. -/
theorem continuation_centre_hessian_strong_linear_inverse
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action BH.units (A.y t) 0) (A.a t) C) :
    ∃ T : WeakAuxiliary ≃L[ℝ] WeakAuxiliary,
      T.toContinuousLinearMap = weakHessianOperator (continuationCentreHessianCoefficients A t) ∧
      (∀ z, ‖T.symm z‖ ≤ C * ‖z‖) ∧
      ∃ T₆ : (AuxiliarySlot → ScalarCompletion 6) ≃L[ℝ] (AuxiliarySlot → ScalarCompletion 6),
        (∀ u, strongAuxiliaryForget (T₆ u) = T (strongAuxiliaryForget u)) ∧
        (∀ z, strongAuxiliaryForget (T₆.symm z) = T.symm (strongAuxiliaryForget z)) ∧
        ∃ C₆ ≥ (0 : ℝ), ∀ z, ‖T₆.symm z‖ ≤ C₆ * ‖z‖ := by
  obtain ⟨T, hT, hbound, hsmooth⟩ := continuation_centre_hessian_inverse_contDiff_shift A t hC
  have hK := continuation_centre_hessian_coefficientShift_contDiff A t 6
  have hA (u : AuxiliarySlot → ScalarCompletion 6) :
      T (strongAuxiliaryForget u) ∈ Set.range strongAuxiliaryForget :=
    (strongAuxiliaryForget_range_iff _).mpr (weakHessian_forward_contDiff_shift _ T hT hK
      ((strongAuxiliaryForget_range_iff _).mp (Set.mem_range_self u)))
  have hB (u : AuxiliarySlot → ScalarCompletion 6) :
      T.symm (strongAuxiliaryForget u) ∈ Set.range strongAuxiliaryForget :=
    (strongAuxiliaryForget_range_iff _).mpr (hsmooth 6 _
      ((strongAuxiliaryForget_range_iff _).mp (Set.mem_range_self u)))
  let T₆ := strongLiftEquiv T hA hB
  refine ⟨T, hT, hbound, T₆, strongLiftCLM_forget _ hA, strongLiftCLM_forget _ hB,
    ‖T₆.symm.toContinuousLinearMap‖, norm_nonneg T₆.symm.toContinuousLinearMap, fun z => T₆.symm.toContinuousLinearMap.le_opNorm z⟩

end QG.Scalar.Geometry.Dirichlet
