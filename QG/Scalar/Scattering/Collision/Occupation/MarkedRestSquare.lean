import QG.Scalar.Scattering.Collision.Occupation.MarkedRestCoarea
import QG.Scalar.Scattering.Collision.Occupation.AddedMarkBlockBound
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! The integrated physical marked bound at almost every small positive total. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- Common-total localization of the full ordered pair-to-triple rest chart. -/
theorem lintegral_markedRestPairTripleMap_on {S : Set Four} (hS : MeasurableSet S)
    {f : Shell 2 × Shell 3 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z in (fun z : Shell 2 × Shell 3 => total z.1) ⁻¹' S, f z ∂conservingMeasure 2 3) =
      conservingNormalization *
        ∫⁻ P in S, restFibreWeight 1 P *
          (∫⁻ uv, f (markedRestPairTripleMap (P, uv)) ∂phaseTwo.prod (restShapeVolume 1))
          ∂(volume.restrict futureCone) := by
  let T (z : Shell 2 × Shell 3) := total z.1
  let U := T ⁻¹' S
  let μ := restTotalMeasure 1
  let ν := phaseTwo.prod (restShapeVolume 1)
  have hT : Measurable T := by
    unfold T total nullVec
    fun_prop
  have hU : MeasurableSet U := hT hS
  have hg : Measurable ((U.indicator f) ∘ markedRestPairTripleMap) :=
    (hf.indicator hU).comp measurable_markedRestPairTripleMap
  have hfv : Measurable (fun P =>
      ∫⁻ uv, f (markedRestPairTripleMap (P, uv)) ∂ν) :=
    (hf.comp measurable_markedRestPairTripleMap).lintegral_prod_right'
  change (∫⁻ z in U, f z ∂conservingMeasure 2 3) = _
  rw [← lintegral_indicator hU, conservingMeasure_eq_markedRestPairTripleMap,
    lintegral_smul_measure, smul_eq_mul, lintegral_map (hf.indicator hU) measurable_markedRestPairTripleMap]
  congr 1
  change (∫⁻ x, ((U.indicator f) ∘ markedRestPairTripleMap) x ∂μ.prod ν) = _
  rw [lintegral_prod _ hg.aemeasurable]
  have hμ : ∀ᵐ P ∂μ, P ∈ futureCone :=
    (withDensity_absolutelyContinuous (volume.restrict futureCone) (restFibreWeight 1)).ae_le
      (ae_restrict_mem isOpen_futureCone.measurableSet)
  have he : (∫⁻ P in S, (∫⁻ uv, f (markedRestPairTripleMap (P, uv)) ∂ν) ∂μ) =
      ∫⁻ P in S, restFibreWeight 1 P * (∫⁻ uv, f (markedRestPairTripleMap (P, uv)) ∂ν)
        ∂(volume.restrict futureCone) := by
    dsimp only [μ, restTotalMeasure]
    rw [restrict_withDensity hS,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_restFibreWeight 1) hfv]
    rfl
  rw [← he]
  rw [← lintegral_indicator hS]
  apply lintegral_congr_ae
  filter_upwards [hμ] with P hP
  have htotal (uv : Angle × RestShapes 1) : T (markedRestPairTripleMap (P, uv)) = P :=
    total_boostedRestPair _ hP _
  by_cases h : P ∈ S
  · rw [indicator_of_mem h]
    apply lintegral_congr
    intro uv
    exact indicator_of_mem (show markedRestPairTripleMap (P, uv) ∈ U by simpa only [U, mem_preimage, htotal] using h) _
  · rw [indicator_of_notMem h, ← lintegral_zero (μ := ν)]
    apply lintegral_congr
    intro uv
    exact indicator_of_notMem (show markedRestPairTripleMap (P, uv) ∉ U by simpa only [U, mem_preimage, htotal] using h) _

/-- The squared physical coefficient in one incoming and outgoing spin
entry, with the outgoing mass-squared coarea density. -/
def markedRestEntrySquare (A : CollisionData) (c : Constants) (i : Hel) (j : Spins 3)
    (P : Four) : ℝ≥0∞ :=
  restFibreWeight 1 P *
    ∫⁻ uv : Angle × RestShapes 1,
      ENNReal.ofReal (‖markedRestKernel A c P (uv.1, i) (uv.2, j)‖^2)
      ∂phaseTwo.prod (restShapeVolume 1)

/-- All spin entries of the exact marked column obey the sharp physical
square bound at almost every small positive total. -/
theorem exists_ae_markedRestEntrySquare_bound (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ b : ℕ, ∀ (A : CollisionData), A.Rs ≤ 1/2 →
      ∀ᵐ P ∂(volume : Measure Four).restrict
        {P | P ∈ futureCone ∧ c.vertex * invariantMass P < 1},
      ∀ (i : Hel) (j : Spins 3), markedRestEntrySquare A c i j P ≤
        9 * addedMarkSquareBound (C * invariantMass P^3 *
          (1 + Real.log (1/(c.vertex * invariantMass P)))^b) (c.vertex * invariantMass P) := by
  obtain ⟨C, hC, b, hB⟩ := exists_lintegral_addedMark_block_on_total_set_bound c
  refine ⟨C, hC, b, ?_⟩
  intro A hA
  let D : Set Four := {P | P ∈ futureCone ∧ c.vertex * invariantMass P < 1}
  have hD : MeasurableSet D := by
    have hz : Measurable (fun P : Four => c.vertex * invariantMass P) := by
      unfold invariantMass minkowski
      fun_prop
    exact isOpen_futureCone.measurableSet.inter
      (measurableSet_lt hz (measurable_const (a := (1 : ℝ))))
  change ∀ᵐ P ∂(volume : Measure Four).restrict D, _
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  let f (z : Shell 2 × Shell 3) :=
    ENNReal.ofReal (‖marked A c true z.1 z.2 ![sc, Sum.inl i] j -
      marked A c false z.1 z.2 ![sc, Sum.inl i] j‖^2)
  have hf : Measurable f := (((measurable_marked A c true _ _).sub
    (measurable_marked A c false _ _)).norm.pow_const 2).ennreal_ofReal
  have hm : Measurable (markedRestEntrySquare A c i j) :=
    (measurable_restFibreWeight 1).mul
      ((hf.comp measurable_markedRestPairTripleMap).lintegral_prod_right' (ν := phaseTwo.prod (restShapeVolume 1)))
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hm
  intro S hS _
  let T := S ∩ D
  have hT : MeasurableSet T := hS.inter hD
  have hTF : T ⊆ futureCone := fun _ h => h.2.1
  have hTs : ∀ P ∈ T, c.vertex * invariantMass P < 1 := fun _ h => h.2.2
  have hbound := hB A T hA hT hTF hTs ![sc, Sum.inl i] j
  change (∫⁻ z in (fun z : Shell 2 × Shell 3 => total z.1) ⁻¹' T, f z ∂conservingMeasure 2 3) ≤ _ at hbound
  rw [lintegral_markedRestPairTripleMap_on hT hf] at hbound
  have hν : ((volume : Measure Four).restrict futureCone).restrict T = volume.restrict T := by
    rw [Measure.restrict_restrict hT, inter_eq_left.mpr hTF]
  rw [hν] at hbound
  change conservingNormalization * (∫⁻ P in T, markedRestEntrySquare A c i j P) ≤ _ at hbound
  have hn : conservingNormalization ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have ht : conservingNormalization ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [Measure.restrict_restrict hS]
  change (∫⁻ P in T, markedRestEntrySquare A c i j P) ≤ _
  rw [lintegral_const_mul' _ _ (by finiteness)]
  apply (ENNReal.mul_le_mul_iff_right hn ht).mp
  change _ ≤ 9 * (conservingNormalization * _) at hbound
  rw [mul_left_comm (9 : ℝ≥0∞) conservingNormalization] at hbound
  exact hbound

end QG.Scalar.Scattering
