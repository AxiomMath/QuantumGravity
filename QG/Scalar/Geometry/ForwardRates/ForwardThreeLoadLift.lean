import QG.Scalar.Geometry.ForwardRates.ForwardLowerInverse
import QG.Scalar.Geometry.MassVariation.MassRayStrongLoadLift
import QG.Scalar.Geometry.MassVariation.MassRayStrongLoadProducts
import QG.Scalar.Geometry.MassVariation.MassRayStrongLinearInverse
import QG.Scalar.Geometry.MassVariation.MassRayWeakLoad

/-! Reconstruct the strong Riesz vector from the ordered Lebesgue load
jets, using the original weak Riesz map on each derivative. -/

noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 2048

open private spatialDifferentialWord_clm from QG.Scalar.Geometry.MassVariation.MassRaySpatialMultiplierOrbit
open private multiplierTranslate_zero from QG.Scalar.Geometry.MassVariation.MassRayStrongLoadLift

@[reducible] private local instance threeLoadLiftNormedSpace : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

private def threeLoadGradientSlot (q : AuxiliarySlot) : WeakAuxiliary →L[ℝ] TensorL2 :=
  scalarZeroGradient ∘L PiLp.proj 2 (fun _ : AuxiliarySlot => ScalarCompletion 0) (𝕜 := ℝ) q

/-- Form ordered Dirichlet jets from the Riesz vectors of the respective
Lebesgue load jets, then project to the closed strong completion. -/
def threeAuxiliaryLoad : (Orders 3 → WeakAuxiliaryLoad) →L[ℝ] (AuxiliarySlot → ScalarCompletion 3) :=
  ContinuousLinearMap.pi fun q =>
    (scalarSpace 3).orthogonalProjectionOnto ∘L
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Orders 3 => TensorL2)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi fun a => threeLoadGradientSlot q ∘L weakAuxiliaryLoad ∘L ContinuousLinearMap.proj a

open private firstOrderIndex from QG.Scalar.Geometry.MassVariation.MassRayWeakTranslationJets

/-- If the supplied ordered load slots are physical derivatives, the
assembled strong vector is the exact lift of the original weak Riesz vector. -/
theorem threeAuxiliaryLoad_forget (F : Orders 3 → WeakAuxiliaryLoad)
    (f : AuxiliaryJet → Function3)
    (hf : ∀ i, SpatialJetMemLp (loadExponent i) (f i))
    (hF : ∀ a i, ⇑(F a i) =ᵐ[volume] spatialDerivative (f i) (List.ofFn a.2)) :
    forwardStrongForget (threeAuxiliaryLoad F) = weakAuxiliaryLoad (F (firstOrderIndex 3)) := by
  let F₀ := F (firstOrderIndex 3)
  have h₀ (i : AuxiliaryJet) : ⇑(F₀ i) =ᵐ[volume] f i := hF (firstOrderIndex 3) i
  have horbit (n : ℕ) : ContDiff ℝ n (fun x => weakAuxiliaryLoadShift x F₀) :=
    contDiff_pi.mpr fun i => (hf i).contDiff_translate (F₀ i) (h₀ i) n
  have hw (n : ℕ) := weakAuxiliaryLoad_contDiff_shift (horbit n)
  let w := weakAuxiliaryLoad F₀
  obtain ⟨v, hv, hjet⟩ := weakAuxiliary_recover_translation_jets (hw 3)
  have hl (a : Orders 3) :
      spatialDifferentialWord (fun x => weakAuxiliaryLoadShift x F₀) (List.ofFn a.2) =
        fun x => weakAuxiliaryLoadShift x (F a) := by
    funext x i
    let e : WeakAuxiliaryLoad →L[ℝ] SpatialLp (loadExponent i) := ContinuousLinearMap.proj i
    have he := congrFun (spatialDifferentialWord_clm e horbit (List.ofFn a.2)) x
    change spatialDifferentialWord (fun s => multiplierTranslate s (F₀ i)) (List.ofFn a.2) x =
      spatialDifferentialWord (fun x => weakAuxiliaryLoadShift x F₀) (List.ofFn a.2) x i at he
    rw [← he]
    exact congrFun (spatialDifferentialWord_multiplierTranslate (hf i) (F₀ i) (h₀ i) _
      (F a i) (hF a i)) x
  have hslot (q : AuxiliarySlot) (a : Orders 3) :
      (v q).val a = threeLoadGradientSlot q (weakAuxiliaryLoad (F a)) := by
    rw [hjet q a]
    have he (x : Space3) : scalarGradientOrbit (w q) x =
        (threeLoadGradientSlot q ∘ weakAuxiliaryLoad ∘ fun x => weakAuxiliaryLoadShift x F₀) x := by
      rw [Function.comp_apply, Function.comp_apply, weakAuxiliaryLoad_shift]
      rfl
    rw [funext he]
    rw [show (threeLoadGradientSlot q ∘ weakAuxiliaryLoad ∘ fun x => weakAuxiliaryLoadShift x F₀) =
      ((threeLoadGradientSlot q).comp weakAuxiliaryLoad) ∘ (fun x => weakAuxiliaryLoadShift x F₀) from rfl,
      spatialDifferentialWord_clm _ horbit, hl]
    change threeLoadGradientSlot q (weakAuxiliaryLoad (weakAuxiliaryLoadShift 0 (F a))) = _
    have hzero : weakAuxiliaryLoadShift 0 (F a) = F a := funext fun i => multiplierTranslate_zero (F a i)
    rw [hzero]
  have hProj : threeAuxiliaryLoad F = v := by
    funext q
    change (scalarSpace 3).orthogonalProjectionOnto
      (WithLp.toLp 2 fun a => threeLoadGradientSlot q (weakAuxiliaryLoad (F a))) = v q
    have e : (WithLp.toLp 2 fun a => threeLoadGradientSlot q (weakAuxiliaryLoad (F a))) = (v q).val :=
      PiLp.ext fun a => (hslot q a).symm
    rw [e, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rw [hProj]
  exact PiLp.ext hv

end QG.Scalar.Geometry.Dirichlet
