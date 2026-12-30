import QG.Scalar.Geometry.ForwardRates.ForwardThreeLoadLift

/-! Quantitative reconstruction of the strong Riesz load at any fixed order. -/

noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff InnerProductSpace
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 2048

open private spatialDifferentialWord_clm from QG.Scalar.Geometry.MassVariation.MassRaySpatialMultiplierOrbit
open private multiplierTranslate_zero from QG.Scalar.Geometry.MassVariation.MassRayStrongLoadLift

@[reducible] private local instance radialAuxiliaryLoadNormed : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

@[reducible] private local instance radialAuxiliaryLoadInner : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

open private threeLoadGradientSlot from QG.Scalar.Geometry.ForwardRates.ForwardThreeLoadLift

/-- Form ordered Dirichlet jets from the Riesz vectors of the respective
Lebesgue load jets, then project to the closed strong completion. -/
def radialAuxiliaryLoadAtOrder {m : ℕ} : (Orders m → WeakAuxiliaryLoad) →L[ℝ] (AuxiliarySlot → ScalarCompletion m) :=
  ContinuousLinearMap.pi fun q =>
    (scalarSpace m).orthogonalProjectionOnto ∘L
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Orders m => TensorL2)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi fun a => threeLoadGradientSlot q ∘L weakAuxiliaryLoad ∘L ContinuousLinearMap.proj a

open private firstOrderIndex from QG.Scalar.Geometry.MassVariation.MassRayWeakTranslationJets

/-- If the supplied ordered load slots are physical derivatives, the
assembled strong vector is the exact lift of the original weak Riesz vector. -/
theorem radialAuxiliaryLoadAtOrder_forget {m : ℕ} (F : Orders m → WeakAuxiliaryLoad)
    (f : AuxiliaryJet → Function3)
    (hf : ∀ i, SpatialJetMemLp (loadExponent i) (f i))
    (hF : ∀ a i, ⇑(F a i) =ᵐ[volume] spatialDerivative (f i) (List.ofFn a.2)) :
    forwardStrongForget (radialAuxiliaryLoadAtOrder F) = weakAuxiliaryLoad (F (firstOrderIndex m)) := by
  let F₀ := F (firstOrderIndex m)
  have h₀ (i : AuxiliaryJet) : ⇑(F₀ i) =ᵐ[volume] f i := hF (firstOrderIndex m) i
  have horbit (n : ℕ) : ContDiff ℝ n (fun x => weakAuxiliaryLoadShift x F₀) :=
    contDiff_pi.mpr fun i => (hf i).contDiff_translate (F₀ i) (h₀ i) n
  have hw (n : ℕ) := weakAuxiliaryLoad_contDiff_shift (horbit n)
  let w := weakAuxiliaryLoad F₀
  obtain ⟨v, hv, hjet⟩ := weakAuxiliary_recover_translation_jets (hw m)
  have hl (a : Orders m) :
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
  have hslot (q : AuxiliarySlot) (a : Orders m) :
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
  have hProj : radialAuxiliaryLoadAtOrder F = v := by
    funext q
    change (scalarSpace m).orthogonalProjectionOnto
      (WithLp.toLp 2 fun a => threeLoadGradientSlot q (weakAuxiliaryLoad (F a))) = v q
    have e : (WithLp.toLp 2 fun a => threeLoadGradientSlot q (weakAuxiliaryLoad (F a))) = (v q).val :=
      PiLp.ext fun a => (hslot q a).symm
    rw [e, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rw [hProj]
  exact PiLp.ext hv

/-- Compactly tested derivatives are retained by the strong load lift.
A uniform price for each physical Lebesgue word gives the same uniform
price for the strong Riesz lift at this fixed order. -/
theorem radial_auxiliary_load_at_order_price {m : ℕ} {B : ℝ}
    (f : AuxiliaryJet → Function3) (hf : ∀ i, SpatialJetMemLp (loadExponent i) (f i))
    (hB : ∀ a : Orders m, ∀ i,
      lpNorm (spatialDerivative (f i) (List.ofFn a.2)) (loadExponent i) volume ≤ B) :
    ∃ L : AuxiliarySlot → ScalarCompletion m, ‖L‖ ≤ ‖radialAuxiliaryLoadAtOrder (m := m)‖ * B ∧
      ∀ test : TestAux, compactAux test →
        ⟪forwardStrongForget L, includeWeakAux test⟫_ℝ = ∫ x, ∑ i, f i x * auxiliaryJet (testAux test) i x := by
  let F (a : Orders m) (i : AuxiliaryJet) := ((hf i).memLp (List.ofFn a.2)).toLp _
  have hPrice : ‖F‖ ≤ B := by
    apply (pi_norm_le_iff_of_nonempty F).2
    intro a
    apply (pi_norm_le_iff_of_nonempty (F a)).2
    intro i
    exact (Lp.norm_toLp _ _).trans_le (hB a i)
  refine ⟨radialAuxiliaryLoadAtOrder F, (radialAuxiliaryLoadAtOrder.le_opNorm F).trans
    (mul_le_mul_of_nonneg_left hPrice (radialAuxiliaryLoadAtOrder (m := m)).opNorm_nonneg), fun test ht => ?_⟩
  rw [radialAuxiliaryLoadAtOrder_forget F f hf (fun a i => ((hf i).memLp _).coeFn_toLp),
    weakAuxiliaryLoad_test _ _ ht]
  have hEq (i : AuxiliaryJet) : ⇑(F (firstOrderIndex m) i) =ᵐ[volume] f i :=
    ((hf i).memLp []).coeFn_toLp
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr hEq] with x hx
  simp only [hx]

end QG.Scalar.Geometry.Dirichlet
