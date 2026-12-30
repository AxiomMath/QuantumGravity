import QG.Scalar.Geometry.MassVariation.MassRayStrongAffineRates

/-! The physical spatial shift on all eight order-six Dirichlet increments. -/

noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048

open private jetsShift restrictShift scalarJets_shift from QG.Scalar.Geometry.Dirichlet.AuxOrbit
open private auxiliarySlot_shiftAuxFields from QG.Scalar.Geometry.Dirichlet.VariationOrbit

private def scalarOrderSixShift (x : Space3) : ScalarCompletion 6 →ₗᵢ[ℝ] ScalarCompletion 6 :=
  restrictShift (scalarSpace 6) (jetsShift 6 x) fun u => by
    refine (dense_scalar 6).induction_on u ?_ ?_
    · exact (Submodule.isClosed_topologicalClosure _).preimage
        ((jetsShift 6 x).continuous.comp continuous_subtype_val)
    · intro f
      change jetsShift 6 x (scalarJets 6 f) ∈ scalarSpace 6
      rw [← scalarJets_shift]
      exact (includeScalar 6 (shiftTest x f)).property

private theorem scalarOrderSixShift_test (x : Space3) (f : Test) :
    scalarOrderSixShift x (includeScalar 6 f) = includeScalar 6 (shiftTest x f) :=
  Subtype.ext (scalarJets_shift 6 x f).symm

private theorem dirichletValue_scalarOrderSixShift (x r : Space3) (u : ScalarCompletion 6) :
    dirichletValue 4 (scalarOrderSixShift x u) r = dirichletValue 4 u (r+x) := by
  let ev (y : Space3) := BoundedContinuousFunction.evalCLM ℝ y ∘L dirichletValue 4
  change ev r (scalarOrderSixShift x u) = ev (r+x) u
  refine (dense_scalar 6).induction_on u
    (isClosed_eq ((ev r).continuous.comp (scalarOrderSixShift x).continuous)
      (ev (r+x)).continuous) ?_
  intro f
  change (dirichletValue 4 (scalarOrderSixShift x (includeScalar 6 f))) r =
    (dirichletValue 4 (includeScalar 6 f)) (r+x)
  rw [scalarOrderSixShift_test]
  exact (congrFun (dirichletValue_test 4 (shiftTest x f)) r).trans
    ((shiftTest_apply x f r).trans (congrFun (dirichletValue_test 4 f) (r+x)).symm)

/-- Shift every physical slot by the same spatial displacement. -/
def strongAuxiliaryShift (x : Space3) (u : AuxiliarySlot → ScalarCompletion 6) :
    AuxiliarySlot → ScalarCompletion 6 :=
  fun q => scalarOrderSixShift x (u q)

@[simp] theorem norm_strongAuxiliaryShift (x : Space3) (u : AuxiliarySlot → ScalarCompletion 6) :
    ‖strongAuxiliaryShift x u‖ = ‖u‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun q =>
      ((scalarOrderSixShift x).norm_map (u q)).le.trans (norm_le_pi_norm u q)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun q =>
      ((scalarOrderSixShift x).norm_map (u q)).ge.trans (norm_le_pi_norm (strongAuxiliaryShift x u) q)

theorem strongAuxiliaryShift_schwartz (x : Space3) {z : StrongRayParameter}
    (hz : z ∈ SchwartzAuxiliaryParameters) :
    (z.1, strongAuxiliaryShift x z.2) ∈ SchwartzAuxiliaryParameters := by
  obtain ⟨b,hb⟩ := hz
  exact ⟨fun q => shiftTest x (b q), fun q => by
    change scalarOrderSixShift x (z.2 q) = includeScalar 6 (shiftTest x (b q))
    rw [hb q, scalarOrderSixShift_test]⟩

theorem shiftAuxFields_add (x : Space3) (a b : Aux) :
    shiftAuxFields x (a+b) = shiftAuxFields x a + shiftAuxFields x b := rfl

theorem shiftAuxFields_cancel (x : Space3) (a : Aux) :
    shiftAuxFields x (shiftAuxFields (-x) a) = a := by
  have H (q : AuxiliarySlot) : auxiliarySlot (shiftAuxFields x (shiftAuxFields (-x) a)) q =
      auxiliarySlot a q := by
    rw [auxiliarySlot_shiftAuxFields, auxiliarySlot_shiftAuxFields]
    funext r
    simp
  exact Prod.ext (Prod.ext (H (false,none)) (funext fun i => H (false,some i)))
    (Prod.ext (H (true,none)) (funext fun i => H (true,some i)))

theorem nativeAuxiliaryIncrement_shift (x : Space3) (u : AuxiliarySlot → ScalarCompletion 6) :
    nativeAuxiliaryIncrement (strongAuxiliaryShift x u) =
      shiftAuxFields x (nativeAuxiliaryIncrement u) := by
  have H (q : AuxiliarySlot) :
      auxiliarySlot (nativeAuxiliaryIncrement (strongAuxiliaryShift x u)) q =
        auxiliarySlot (shiftAuxFields x (nativeAuxiliaryIncrement u)) q := by
    rw [auxiliarySlot_shiftAuxFields, nativeAuxiliaryIncrement_slot, nativeAuxiliaryIncrement_slot]
    exact funext fun r => dirichletValue_scalarOrderSixShift x r (u q)
  exact Prod.ext (Prod.ext (H (false,none)) (funext fun i => H (false,some i)))
    (Prod.ext (H (true,none)) (funext fun i => H (true,some i)))

end QG.Scalar.Geometry.Dirichlet
