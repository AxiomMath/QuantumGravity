import QG.Scalar.Geometry.MassVariation.MassRayTranslationRecovery
import QG.Scalar.Geometry.MassVariation.MassRayHomogeneousMultiplier
import QG.Scalar.Geometry.MassVariation.MassRayWeakUniqueness

/-! Apply ordered Dirichlet recovery to the original inverse at the
actual continuation centre. -/

noncomputable section
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical

set_option synthInstance.maxSize 2048

open private scalarOrderZeroShift from QG.Scalar.Geometry.MassVariation.MassRayHessianTranslation

@[reducible] private local instance strongInverseWeakAuxiliaryNormedSpace : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

/-- Recover all eight ordered strong scalar slots of a weak auxiliary
from its Cˢ isometric translation orbit. -/
theorem weakAuxiliary_recover_translation_jets {s : ℕ} {u : WeakAuxiliary}
    (h : ContDiff ℝ s (fun x => weakAuxiliaryShift x u)) :
    ∃ v : AuxiliarySlot → ScalarCompletion s,
      (∀ q, dirichletForget (Nat.zero_le s) (v q) = u q) ∧
      ∀ q (a : Orders s), (v q).val a =
        spatialDifferentialWord (scalarGradientOrbit (u q)) (List.ofFn a.2) 0 := by
  have hs (q : AuxiliarySlot) :
      ContDiff ℝ s (fun x => scalarZeroGradient (scalarOrderZeroShift x (u q))) := by
    let P := PiLp.proj 2 (fun _ : AuxiliarySlot => ScalarCompletion 0) (𝕜 := ℝ) q
    exact (scalarZeroGradient ∘L P).contDiff.comp h
  choose v hv hj using fun q => scalar_recover_translation_jets (hs q)
  exact ⟨v, hv, hj⟩

/-- For every order-six translated forcing the actual continuation
Hessian inverse is realized in the ordered strong completion. The
original operator and its given weak inverse bound are retained. -/
theorem continuation_centre_hessian_inverse_recovers_scalar_six
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ) {C : ℝ}
    (hC : InverseBound (Energy.action BH.units (A.y t) 0) (A.a t) C) :
    ∃ T : WeakAuxiliary ≃L[ℝ] WeakAuxiliary,
      T.toContinuousLinearMap = weakHessianOperator (continuationCentreHessianCoefficients A t) ∧
      (∀ z, ‖T.symm z‖ ≤ C * ‖z‖) ∧
      ∀ z : WeakAuxiliary, ContDiff ℝ 6 (fun x => weakAuxiliaryShift x z) →
        ∃ v : AuxiliarySlot → ScalarCompletion 6, weakAuxiliaryOfStrong v = T.symm z ∧
          ∀ q (a : Orders 6), (v q).val a =
            spatialDifferentialWord (scalarGradientOrbit (T.symm z q)) (List.ofFn a.2) 0 := by
  obtain ⟨T, hT, hbound, hsmooth⟩ := continuation_centre_hessian_inverse_contDiff_shift A t hC
  refine ⟨T, hT, hbound, fun z hz => ?_⟩
  obtain ⟨v, hv, hj⟩ := weakAuxiliary_recover_translation_jets (hsmooth 6 z hz)
  exact ⟨v, PiLp.ext hv, hj⟩

end QG.Scalar.Geometry.Dirichlet
