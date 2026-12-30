import QG.Scalar.Geometry.MassVariation.MassRayCompactValueRates
import QG.Scalar.Geometry.MassVariation.MassRayStrongOrbitNorm
import Mathlib.Analysis.Normed.Operator.Banach

/-! Restrict the original weak stationary Hessian to arbitrary fixed Dirichlet orders. -/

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

variable {m : ℕ}

/-- Keep the actual weak gradient of each ordered strong slot. This map
uses the same weak Dirichlet coordinates as the original Hessian inverse. -/
def forwardStrongForget : (AuxiliarySlot → ScalarCompletion m) →L[ℝ] WeakAuxiliary :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : AuxiliarySlot => ScalarCompletion 0)).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun q => dirichletForget (Nat.zero_le m) ∘L ContinuousLinearMap.proj q)

theorem forwardStrongForget_injective : Function.Injective (forwardStrongForget (m := m)) := by
  intro u v huv
  funext q
  exact dirichletForget_zero_injective m (congrArg (fun z : WeakAuxiliary => z q) huv)

/-- The strong slot product is exactly the set of weak auxiliary
vectors whose isometric physical translation orbit is Cᵐ. -/
theorem forwardStrongForget_range_iff (u : WeakAuxiliary) :
    u ∈ Set.range (forwardStrongForget (m := m)) ↔ ContDiff ℝ m (fun x => weakAuxiliaryShift x u) := by
  constructor
  · rintro ⟨v, rfl⟩
    apply (contDiff_piLp 2).mpr
    intro q
    exact scalarOrderZeroShift_contDiff_of_scalar (v q)
  · intro hu
    obtain ⟨v, hv, _⟩ := weakAuxiliary_recover_translation_jets hu
    exact ⟨v, PiLp.ext hv⟩

open private weakHessian_forward_contDiff_shift from QG.Scalar.Geometry.MassVariation.MassRayStrongLinearInverse

private def strongLiftLinear (A : WeakAuxiliary →L[ℝ] WeakAuxiliary)
    (hA : ∀ u : AuxiliarySlot → ScalarCompletion m, A (forwardStrongForget u) ∈ Set.range (forwardStrongForget (m := m))) :
    (AuxiliarySlot → ScalarCompletion m) →ₗ[ℝ] (AuxiliarySlot → ScalarCompletion m) where
  toFun u := (hA u).choose
  map_add' u v := by
    apply forwardStrongForget_injective
    exact (hA (u + v)).choose_spec.trans (by
      simp only [map_add, (hA u).choose_spec, (hA v).choose_spec])
  map_smul' c u := by
    apply forwardStrongForget_injective
    exact (hA (c • u)).choose_spec.trans (by
      simp only [RingHom.id_apply, map_smul, (hA u).choose_spec])

private theorem strongLiftLinear_forget (A : WeakAuxiliary →L[ℝ] WeakAuxiliary)
    (hA : ∀ u : AuxiliarySlot → ScalarCompletion m, A (forwardStrongForget u) ∈ Set.range (forwardStrongForget (m := m)))
    (u : AuxiliarySlot → ScalarCompletion m) :
    forwardStrongForget (strongLiftLinear A hA u) = A (forwardStrongForget u) :=
  (hA u).choose_spec

private theorem strongLiftLinear_closed (A : WeakAuxiliary →L[ℝ] WeakAuxiliary)
    (hA : ∀ u : AuxiliarySlot → ScalarCompletion m, A (forwardStrongForget u) ∈ Set.range (forwardStrongForget (m := m))) :
    IsClosed ((strongLiftLinear A hA).graph : Set ((AuxiliarySlot → ScalarCompletion m) × (AuxiliarySlot → ScalarCompletion m))) := by
  have he : ((strongLiftLinear A hA).graph : Set ((AuxiliarySlot → ScalarCompletion m) × (AuxiliarySlot → ScalarCompletion m))) =
      {p | forwardStrongForget p.2 = A (forwardStrongForget p.1)} := by
    ext p
    rw [SetLike.mem_coe, LinearMap.mem_graph_iff, mem_ofPred_eq, ← strongLiftLinear_forget A hA p.1,
      forwardStrongForget_injective.eq_iff]
  rw [he]
  exact isClosed_eq (forwardStrongForget.continuous.comp continuous_snd)
    (A.continuous.comp (forwardStrongForget.continuous.comp continuous_fst))

private def strongLiftCLM (A : WeakAuxiliary →L[ℝ] WeakAuxiliary)
    (hA : ∀ u : AuxiliarySlot → ScalarCompletion m, A (forwardStrongForget u) ∈ Set.range (forwardStrongForget (m := m))) :
    (AuxiliarySlot → ScalarCompletion m) →L[ℝ] (AuxiliarySlot → ScalarCompletion m) :=
  { toLinearMap := strongLiftLinear A hA
    cont := by
      change Continuous (⇑(strongLiftLinear A hA))
      exact LinearMap.continuous_of_isClosed_graph (𝕜 := ℝ)
        (E := AuxiliarySlot → ScalarCompletion m) (F := AuxiliarySlot → ScalarCompletion m)
        (strongLiftLinear A hA) (strongLiftLinear_closed A hA) }

private theorem strongLiftCLM_forget (A : WeakAuxiliary →L[ℝ] WeakAuxiliary)
    (hA : ∀ u : AuxiliarySlot → ScalarCompletion m, A (forwardStrongForget u) ∈ Set.range (forwardStrongForget (m := m)))
    (u : AuxiliarySlot → ScalarCompletion m) :
    forwardStrongForget (strongLiftCLM A hA u) = A (forwardStrongForget u) :=
  strongLiftLinear_forget A hA u

private def strongLiftEquiv (T : WeakAuxiliary ≃L[ℝ] WeakAuxiliary)
    (hA : ∀ u : AuxiliarySlot → ScalarCompletion m, T.toContinuousLinearMap (forwardStrongForget u) ∈
      Set.range (forwardStrongForget (m := m)))
    (hB : ∀ u : AuxiliarySlot → ScalarCompletion m, T.symm.toContinuousLinearMap (forwardStrongForget u) ∈
      Set.range (forwardStrongForget (m := m))) :
    (AuxiliarySlot → ScalarCompletion m) ≃L[ℝ] (AuxiliarySlot → ScalarCompletion m) where
  toFun := strongLiftCLM T.toContinuousLinearMap hA
  invFun := strongLiftCLM T.symm.toContinuousLinearMap hB
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv u := by
    apply forwardStrongForget_injective
    rw [strongLiftCLM_forget, strongLiftCLM_forget]
    exact T.symm_apply_apply _
  right_inv u := by
    apply forwardStrongForget_injective
    rw [strongLiftCLM_forget, strongLiftCLM_forget]
    exact T.apply_symm_apply _
  continuous_toFun := (strongLiftCLM T.toContinuousLinearMap hA).continuous
  continuous_invFun := (strongLiftCLM T.symm.toContinuousLinearMap hB).continuous

/-- At the actual continuation entrance the original weak Hessian
restricts to a Banach-space isomorphism on the eight order-m scalar
slots with their product norm. Its strong inverse has a finite
entrance-dependent bound, and forgetting recovers exactly the given
weak inverse and its original bound. -/
theorem forward_centre_hessian_strong_linear_inverse
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (m : ℕ) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action BH.units (A.y t) 0) (A.a t) C) :
    ∃ T : WeakAuxiliary ≃L[ℝ] WeakAuxiliary,
      T.toContinuousLinearMap = weakHessianOperator (continuationCentreHessianCoefficients A t) ∧
      (∀ z, ‖T.symm z‖ ≤ C * ‖z‖) ∧
      ∃ T₆ : (AuxiliarySlot → ScalarCompletion m) ≃L[ℝ] (AuxiliarySlot → ScalarCompletion m),
        (∀ u, forwardStrongForget (T₆ u) = T (forwardStrongForget u)) ∧
        (∀ z, forwardStrongForget (T₆.symm z) = T.symm (forwardStrongForget z)) ∧
        ∃ C₆ ≥ (0 : ℝ), ∀ z, ‖T₆.symm z‖ ≤ C₆ * ‖z‖ := by
  obtain ⟨T, hT, hbound, hsmooth⟩ := continuation_centre_hessian_inverse_contDiff_shift A t hC
  have hK := continuation_centre_hessian_coefficientShift_contDiff A t m
  have hA (u : AuxiliarySlot → ScalarCompletion m) :
      T (forwardStrongForget u) ∈ Set.range (forwardStrongForget (m := m)) :=
    (forwardStrongForget_range_iff _).mpr (weakHessian_forward_contDiff_shift _ T hT hK
      ((forwardStrongForget_range_iff _).mp (Set.mem_range_self u)))
  have hB (u : AuxiliarySlot → ScalarCompletion m) :
      T.symm (forwardStrongForget u) ∈ Set.range (forwardStrongForget (m := m)) :=
    (forwardStrongForget_range_iff _).mpr (hsmooth m _
      ((forwardStrongForget_range_iff _).mp (Set.mem_range_self u)))
  let T₆ := strongLiftEquiv T hA hB
  refine ⟨T, hT, hbound, T₆, strongLiftCLM_forget _ hA, strongLiftCLM_forget _ hB,
    ‖T₆.symm.toContinuousLinearMap‖, norm_nonneg T₆.symm.toContinuousLinearMap, fun z => T₆.symm.toContinuousLinearMap.le_opNorm z⟩

end QG.Scalar.Geometry.Dirichlet
