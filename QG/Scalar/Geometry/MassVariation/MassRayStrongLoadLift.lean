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

open private translatedRepresentative_ae from QG.Scalar.Geometry.MassVariation.MassRayMultiplierDerivative
open private spatialDifferentialWord_clm from QG.Scalar.Geometry.MassVariation.MassRaySpatialMultiplierOrbit
open private scalarOrderZeroShift from QG.Scalar.Geometry.MassVariation.MassRayHessianTranslation

@[reducible] local instance strongLoadLiftNormedSpace : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

private theorem multiplierTranslate_zero {p : ℝ≥0∞} (F : SpatialLp p) :
    multiplierTranslate 0 F = F := by
  apply Lp.ext
  simpa only [add_zero] using multiplierTranslate_ae 0 F

private theorem directional_multiplierTranslate {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : Function3} (hf : SpatialJetMemLp p f)
    (F : SpatialLp p) (hF : ⇑F =ᵐ[volume] f) (i : Axis)
    (G : SpatialLp p) (hG : ⇑G =ᵐ[volume] spatialDirection i f) :
    spatialDirection i (fun x => multiplierTranslate x F) = fun x => multiplierTranslate x G := by
  have hd := hf.fderiv
  let D := (hd.memLp []).toLp (fderiv ℝ f)
  have hD : ⇑D =ᵐ[volume] fderiv ℝ f := (hd.memLp []).coeFn_toLp
  have hc := hd.contDiff_translate D hD 0
  funext x
  rw [spatialDirection, (hasFDerivAt_multiplierTranslate F D hF hD
    (fun y => ((hf.smooth 1).differentiable one_ne_zero y).hasFDerivAt)
    (hd.smooth 0).continuous x hc.continuous.continuousAt).fderiv]
  apply Lp.ext
  filter_upwards [multiplierDerivative_ae (multiplierTranslate x D) (axis i),
    translatedRepresentative_ae hD x, translatedRepresentative_ae hG x] with y h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  rfl

/-- Each ordered derivative of a translated smooth Lᵖ field is exactly the
translation of the corresponding physical derivative. -/
theorem spatialDifferentialWord_multiplierTranslate {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : Function3} (hf : SpatialJetMemLp p f) (F : SpatialLp p)
    (hF : ⇑F =ᵐ[volume] f) (a : List Axis) (G : SpatialLp p)
    (hG : ⇑G =ᵐ[volume] spatialDerivative f a) :
    spatialDifferentialWord (fun x => multiplierTranslate x F) a = fun x => multiplierTranslate x G := by
  induction a generalizing G with
  | nil =>
    have he : F = G := Lp.ext (hF.trans hG.symm)
    rw [he, spatialDifferentialWord_nil]
  | cons i a ih =>
    let A := (hf.memLp a).toLp (spatialDerivative f a)
    have hA : ⇑A =ᵐ[volume] spatialDerivative f a := (hf.memLp a).coeFn_toLp
    let H : SpatialJetMemLp p (spatialDerivative f a) := by
      refine ⟨spatialDifferentialWord_smooth hf.smooth a, fun l => ?_⟩
      simpa only [spatialDifferentialWord_real, spatialDerivative, List.foldr_append] using hf.memLp (l ++ a)
    rw [spatialDifferentialWord_cons, ih A hA]
    exact directional_multiplierTranslate H A hA i G hG

private def gradientSlot (q : AuxiliarySlot) : WeakAuxiliary →L[ℝ] TensorL2 :=
  scalarZeroGradient ∘L PiLp.proj 2 (fun _ : AuxiliarySlot => ScalarCompletion 0) (𝕜 := ℝ) q

/-- Form ordered Dirichlet jets from the Riesz vectors of the respective
Lebesgue load jets, then project to the closed strong completion. -/
def strongAuxiliaryLoad : (Orders 6 → WeakAuxiliaryLoad) →L[ℝ] (AuxiliarySlot → ScalarCompletion 6) :=
  ContinuousLinearMap.pi fun q =>
    (scalarSpace 6).orthogonalProjectionOnto ∘L
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Orders 6 => TensorL2)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi fun a => gradientSlot q ∘L weakAuxiliaryLoad ∘L ContinuousLinearMap.proj a

open private firstOrderIndex from QG.Scalar.Geometry.MassVariation.MassRayWeakTranslationJets

/-- If the supplied ordered load slots are physical derivatives, the
assembled strong vector is the exact lift of the original weak Riesz vector. -/
theorem strongAuxiliaryLoad_forget (F : Orders 6 → WeakAuxiliaryLoad)
    (f : AuxiliaryJet → Function3)
    (hf : ∀ i, SpatialJetMemLp (loadExponent i) (f i))
    (hF : ∀ a i, ⇑(F a i) =ᵐ[volume] spatialDerivative (f i) (List.ofFn a.2)) :
    strongAuxiliaryForget (strongAuxiliaryLoad F) = weakAuxiliaryLoad (F (firstOrderIndex 6)) := by
  let F₀ := F (firstOrderIndex 6)
  have h₀ (i : AuxiliaryJet) : ⇑(F₀ i) =ᵐ[volume] f i := hF (firstOrderIndex 6) i
  have horbit (n : ℕ) : ContDiff ℝ n (fun x => weakAuxiliaryLoadShift x F₀) :=
    contDiff_pi.mpr fun i => (hf i).contDiff_translate (F₀ i) (h₀ i) n
  have hw (n : ℕ) := weakAuxiliaryLoad_contDiff_shift (horbit n)
  let w := weakAuxiliaryLoad F₀
  obtain ⟨v, hv, hjet⟩ := weakAuxiliary_recover_translation_jets (hw 6)
  have hl (a : Orders 6) :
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
  have hslot (q : AuxiliarySlot) (a : Orders 6) :
      (v q).val a = gradientSlot q (weakAuxiliaryLoad (F a)) := by
    rw [hjet q a]
    have he (x : Space3) : scalarGradientOrbit (w q) x =
        (gradientSlot q ∘ weakAuxiliaryLoad ∘ fun x => weakAuxiliaryLoadShift x F₀) x := by
      rw [Function.comp_apply, Function.comp_apply, weakAuxiliaryLoad_shift]
      rfl
    rw [funext he]
    rw [show (gradientSlot q ∘ weakAuxiliaryLoad ∘ fun x => weakAuxiliaryLoadShift x F₀) =
      ((gradientSlot q).comp weakAuxiliaryLoad) ∘ (fun x => weakAuxiliaryLoadShift x F₀) from rfl,
      spatialDifferentialWord_clm _ horbit, hl]
    change gradientSlot q (weakAuxiliaryLoad (weakAuxiliaryLoadShift 0 (F a))) = _
    have hzero : weakAuxiliaryLoadShift 0 (F a) = F a := funext fun i => multiplierTranslate_zero (F a i)
    rw [hzero]
  have hProj : strongAuxiliaryLoad F = v := by
    funext q
    change (scalarSpace 6).orthogonalProjectionOnto
      (WithLp.toLp 2 fun a => gradientSlot q (weakAuxiliaryLoad (F a))) = v q
    have e : (WithLp.toLp 2 fun a => gradientSlot q (weakAuxiliaryLoad (F a))) = (v q).val :=
      PiLp.ext fun a => (hslot q a).symm
    rw [e, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rw [hProj]
  exact PiLp.ext hv

/-- Assemble a Cⁿ strong load on the parameter domain from the finitely many
Cⁿ jet suppliers. The original weak representation is recovered on every
physical smooth comparison parameter. -/
theorem strongAuxiliaryLoad_contDiffOn
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U S : Set X} {n : ℕ∞ω}
    (f : AuxiliaryJet → X → Function3)
    (hf : ∀ z ∈ S, ∀ i, SpatialJetMemLp (loadExponent i) (f i z))
    (hrep : ∀ a : Orders 6, ∀ i, HasSmoothLpRepresentative n U S (loadExponent i)
      (fun z => spatialDerivative (f i z) (List.ofFn a.2))) :
    ∃ F : X → (AuxiliarySlot → ScalarCompletion 6), ContDiffOn ℝ n F U ∧
      ∀ z (hz : z ∈ S), strongAuxiliaryForget (F z) = weakAuxiliaryLoad
        (fun i => ((hf z hz i).memLp []).toLp (f i z)) := by
  choose L hL hrep using hrep
  let F (z : X) : Orders 6 → WeakAuxiliaryLoad := fun a i => L a i z
  have hF : ContDiffOn ℝ n F U :=
    contDiffOn_pi.mpr fun a => contDiffOn_pi.mpr fun i => hL a i
  have hA : ContDiff ℝ n (fun L : Orders 6 → WeakAuxiliaryLoad => strongAuxiliaryLoad L) := by
    exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n)
      (E := Orders 6 → WeakAuxiliaryLoad) (F := AuxiliarySlot → ScalarCompletion 6) strongAuxiliaryLoad
  refine ⟨(fun L : Orders 6 → WeakAuxiliaryLoad => strongAuxiliaryLoad L) ∘ F,
    hA.comp_contDiffOn hF, fun z hz => ?_⟩
  rw [Function.comp_apply, strongAuxiliaryLoad_forget (F z) (fun i => f i z) (hf z hz)
    (fun a i => hrep a i z hz)]
  congr 1
  funext i
  exact Lp.ext ((hrep (firstOrderIndex 6) i z hz).trans ((hf z hz i).memLp []).coeFn_toLp.symm)

end QG.Scalar.Geometry.Dirichlet
