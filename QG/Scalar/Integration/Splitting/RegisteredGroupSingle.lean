import QG.Scalar.Integration.Splitting.RegisteredGroupActive
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-! A single incoming leg leaves only a finite spin space at fixed spatial momentum. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Boson.Removal Scattering
open private groupBase_sigma groupRow groupRow_read groupRow_local
  from QG.Scalar.Integration.Splitting.RegisteredGroupActive

set_option autoImplicit false

/-- A one-leg row intertwining spatial cuts disintegrates into compact operators. -/
theorem groupSingle_compact (c : Constants) {l : ℕ}
    (A : Lp ℂ 2 (dm 1) →L[ℂ] Lp ℂ 2 (dm (l + 1)))
    (hA : ∀ (B : Set Space3) (hB : MeasurableSet B) u,
      A (groupSpatialCut c 1 hB u) = groupSpatialCut c (l + 1) hB (A u)) :
    ∃ D : Space3 → Lp ℂ 2 (groupMeasure 0) →L[ℂ] Lp ℂ 2 (groupMeasure l),
      (∀ u, ∀ᵐ P ∂trialSpatialMeasure c, groupChart c l (A u) P = D P (groupChart c 0 u P)) ∧
      ∀ᵐ P ∂trialSpatialMeasure c, IsCompactOperator (D P) := by
  let : SigmaFinite (trialSpatialMeasure c) := groupBase_sigma c
  let : IsSeparable (groupMeasure 0) := isSeparable_of_sigmaFinite _
  let : IsSeparable (groupMeasure l) := isSeparable_of_sigmaFinite _
  obtain ⟨D, _, hD⟩ := group_disintegrate (groupRow c (k := 0) A) (groupRow_local c A hA)
  refine ⟨D, ?_, ?_⟩
  · intro u
    rw [← groupRow_read]
    exact hD _
  · have hId : IsCompactOperator (id : Lp ℂ 2 (groupMeasure 0) → Lp ℂ 2 (groupMeasure 0)) :=
      isCompactOperator_id_iff_finiteDimensional.mpr groupMeasure_zero_finiteDimensional
    exact Filter.Eventually.of_forall fun P => hId.continuous_comp (D P).continuous

end QG.Scalar.Integration.RegisteredSplitting
