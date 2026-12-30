import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderDivergence
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderTaylorTime
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceUpdate

/-! Physical translations differentiate the same Taylor coefficient that
occurs in the cylinder, so the spatial coefficient cost uses the
physical configuration derivative. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 1600000

open private sourceTranslationModes_norm sourceTranslation_hasFDerivAt
  sourceDensity_translationDerivative generatorMode_finite generatorMode from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceTranslation
open private modeTaylorSeries_congr_ae_for_sources from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxSourceUpdate

/-- The one-parameter translation generator along a physical axis,
including the modulation in the longitudinal direction. -/
def physicalAxisFrequency (Q : ℝ) (i : Axis) : Unit → ℤ → Space3 → ℝ :=
  fun _ l k => shiftedFrequency Q l k i

private theorem physicalAxisFrequency_measurable (Q : ℝ) (i : Axis) (j : Unit) (l : ℤ) :
    Measurable (physicalAxisFrequency Q i j l) := by
  unfold physicalAxisFrequency shiftedFrequency
  fun_prop

private def axisTranslate (s : ℕ) (Q : ℝ) (i : Axis) (a : HarmonicLp 1) (x : ℝ) :
    HarmonicLp 1 :=
  sourceTranslation (physicalAxisFrequency Q i) (physicalAxisFrequency_measurable Q i)
    (sourceDensity_measurable s a)
    ((modeSourceNorm_sourceDensity s a).trans_lt enorm_lt_top) (fun _ => x)

private theorem sourceTranslationModes_eq_physicalAxis (Q : ℝ) (i : Axis)
    (f : ModeDensity) (x : ℝ) :
    sourceTranslationModes (physicalAxisFrequency Q i) (fun _ => x) f =
      physicalTranslateModes Q (x • axis i) f := by
  funext l k
  simp only [sourceTranslationModes, physicalTranslateModes, translationArgument, Fintype.sum_unique,
    physicalAxisFrequency]
  congr 2
  rw [real_inner_smul_right, show ⟪k, axis i⟫_ℝ = k i by simp [axis, EuclideanSpace.inner_single_right]]
  simp only [shiftedFrequency, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h : axis i 2 = axis (2 : Axis) i := by
    by_cases hi : i = 2 <;> simp [axis, hi, eq_comm]
  rw [h]
  ring

private theorem axisTranslate_density (s : ℕ) (Q : ℝ) (i : Axis) (a : HarmonicLp 1)
    (x : ℝ) (l : ℤ) :
    sourceDensity s (axisTranslate s Q i a x) l =ᵐ[volume]
      physicalTranslateModes Q (x • axis i) (sourceDensity s a) l := by
  rw [← sourceTranslationModes_eq_physicalAxis Q i]
  exact sourceDensity_sourceTranslation _ _ _ _ _ l

private theorem axisTranslate_zero (s : ℕ) (Q : ℝ) (i : Axis) (a : HarmonicLp 1) :
    axisTranslate s Q i a 0 = a := by
  apply source_eq_of_density_ae (s := s)
  intro l
  filter_upwards [axisTranslate_density s Q i a 0 l] with k hk
  simp [hk, physicalTranslateModes, cis]

private theorem norm_axisTranslate (s : ℕ) (Q : ℝ) (i : Axis) (a : HarmonicLp 1) (x : ℝ) :
    ‖axisTranslate s Q i a x‖ = ‖a‖ := by
  rw [← toReal_enorm, ← toReal_enorm, ← modeSourceNorm_sourceDensity s, ← modeSourceNorm_sourceDensity s]
  congr 1
  rw [modeSourceNorm_congr_ae (axisTranslate_density s Q i a x),
    ← sourceTranslationModes_eq_physicalAxis Q i]
  exact sourceTranslationModes_norm (physicalAxisFrequency Q i) (physicalAxisFrequency_measurable Q i)
    (fun _ => x) s (sourceDensity_measurable s a)

private theorem axisTranslate_hasDerivAt_zero (s : ℕ) (Q : ℝ) (i : Axis) (a da : HarmonicLp 1)
    (h₁ : sourceMoment s 1 (physicalAxisFrequency Q i) (sourceDensity s a) 1 < (∞ : ℝ≥0∞))
    (h₂ : sourceMoment s 1 (physicalAxisFrequency Q i) (sourceDensity s a) 2 < (∞ : ℝ≥0∞))
    (hda : ∀ l, sourceDensity s da l =ᵐ[volume] phaseModeDerivative Q i (sourceDensity s a) l) :
    HasDerivAt (axisTranslate s Q i a) da 0 := by
  have hx : HasDerivAt (fun x : ℝ => fun _ : Unit => x) (fun _ => 1) 0 :=
    hasDerivAt_pi.mpr fun _ => hasDerivAt_id' 0
  have h := (sourceTranslation_hasFDerivAt (physicalAxisFrequency Q i)
    (physicalAxisFrequency_measurable Q i) (sourceDensity_measurable s a)
    ((modeSourceNorm_sourceDensity s a).trans_lt enorm_lt_top) h₁ h₂ (fun _ => 0)).comp_hasDerivAt 0 hx
  refine h.congr_deriv ?_
  apply source_eq_of_density_ae (s := s)
  intro l
  refine (sourceDensity_translationDerivative (physicalAxisFrequency Q i)
    (physicalAxisFrequency_measurable Q i) (sourceDensity_measurable s a) h₁
    (fun _ => 0) (fun _ => 1) l).trans ?_
  filter_upwards [hda l] with k hk
  rw [hk, phaseModeDerivative, auxModeMultiplier_eq_shifted]
  simp [sourceTranslationModes, translationArgument, physicalAxisFrequency, cis]

private theorem coefficientTail_axisTranslate {c : Constants} (P : ReducedTaylorData c) (s : ℕ)
    (Q : ℝ) (i : Axis) (A : ReducedComponent → HarmonicLp 1) (hA : P.Fits s A)
    (k : ReducedCoefficient) (x : ℝ) :
    coefficientTail P s (fun j => axisTranslate s Q i (A j) x) k =
      axisTranslate s Q i (coefficientTail P s A k) x := by
  let B (j : ReducedComponent) := axisTranslate s Q i (A j) x
  have hnn (j : ReducedComponent) : ‖B j‖₊ = ‖A j‖₊ :=
    NNReal.eq (norm_axisTranslate s Q i (A j) x)
  have hnorm : ‖B‖ = ‖A‖ := by simp [Pi.norm_def, hnn]
  have hB : P.Fits s B := by
    intro k
    rw [← ofReal_norm, hnorm, ofReal_norm]
    exact hA k
  let C := coordinateTaylorCoefficient (P.series k)
  have hF (Z : ReducedComponent → HarmonicLp 1) (hZ : P.Fits s Z) (l : ℤ) :
      sourceDensity s (coefficientTail P s Z k) l =ᵐ[volume]
        modeTaylorSeries C (fun j => sourceDensity s (Z j)) l :=
    (sourceTaylorSum_smooth_and_density s (P.series k) Z (P.inner_pos k)
      ((P.inner_lt k).trans_le (P.hasSeries k).r_le) (hZ k)).2 l
  apply source_eq_of_density_ae (s := s)
  intro l
  refine (hF B hB l).trans ?_
  refine (modeTaylorSeries_congr_ae_for_sources C
    (fun j m => axisTranslate_density s Q i (A j) x m) l).trans ?_
  rw [← physicalTranslateModes_modeTaylorSeries]
  refine EventuallyEq.trans ?_ (axisTranslate_density s Q i (coefficientTail P s A k) x l).symm
  filter_upwards [hF A hA l] with p hp
  simp only [physicalTranslateModes, hp]

private theorem phaseModeDerivative_finite_of_axisMoment (s : ℕ) (Q : ℝ) (i : Axis)
    (b : HarmonicLp 1)
    (hb : sourceMoment s 1 (physicalAxisFrequency Q i) (sourceDensity s b) 1 < (∞ : ℝ≥0∞)) :
    modeSourceNorm s 1 (phaseModeDerivative Q i (sourceDensity s b)) < (∞ : ℝ≥0∞) := by
  have he : phaseModeDerivative Q i (sourceDensity s b) =
      generatorMode (physicalAxisFrequency Q i) (sourceDensity s b) () := by
    funext l k
    simp only [phaseModeDerivative, auxModeMultiplier_eq_shifted, generatorMode, physicalAxisFrequency]
  rw [he]
  exact generatorMode_finite _ (physicalAxisFrequency_measurable Q i)
    (sourceDensity_measurable s b) hb ()

private theorem normalizedCylinderCoefficient_derivative_eq (s : ℕ) (hs : 0 < s)
    (Q : ℝ) (i : Axis) (b db : HarmonicLp 1)
    (hdb : ∀ l, sourceDensity s db l =ᵐ[volume] phaseModeDerivative Q i (sourceDensity s b) l) :
    normalizedCylinderCoefficient s db = normalizedCylinderCoefficientDerivative s hs Q i b := by
  have hSource : (fun p : PhaseFrequency => sourceDensity s db p.1 p.2) =ᵐ[phaseFrequencyMeasure]
      fun p => phaseModeDerivative Q i (sourceDensity s b) p.1 p.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (measurable_from_prod_countable_right (sourceDensity_measurable s db))
      (measurable_from_prod_countable_right (phaseModeDerivative_measurable Q i
        (sourceDensity_measurable s b))))).mpr (Measure.ae_count_iff.mpr hdb)
  apply Lp.ext
  filter_upwards [hSource, normalizedCylinderCoefficient_ae s db, normalizedCylinderCoefficient_ae s b,
    normalizedCylinderCoefficientDerivative_ae s hs Q i b] with p hsrc hD hB hDer
  rw [hD, hsrc, hDer]
  simp only [phaseModeDerivative, cylinderDerivativeDensity, hB]
  ring

/-- The carrier derivative of a reduced Taylor coefficient is bounded by
the weighted source norm of the compatible physical gradient. Polynomial
frequency moments justify differentiation and do not enter the bound. -/
theorem exists_norm_reducedCoefficientDerivative_le {c : Constants} (P : ReducedTaylorData c)
    (s : ℕ) (hs : 0 < s) (k : ReducedCoefficient) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
      ∀ (Q : ℝ) (i : Axis) (A V : ReducedComponent → HarmonicLp 1),
        ‖A‖ < δ → P.Fits s A →
        (∀ j l, sourceDensity s (V j) l =ᵐ[volume] phaseModeDerivative Q i (sourceDensity s (A j)) l) →
        (∀ j, sourceMoment s 1 (physicalAxisFrequency Q i) (sourceDensity s (A j)) 1 < (∞ : ℝ≥0∞)) →
        (∀ j, sourceMoment s 1 (physicalAxisFrequency Q i) (sourceDensity s (A j)) 2 < (∞ : ℝ≥0∞)) →
        sourceMoment s 1 (physicalAxisFrequency Q i) (sourceDensity s (coefficientTail P s A k)) 1 < (∞ : ℝ≥0∞) →
        sourceMoment s 1 (physicalAxisFrequency Q i) (sourceDensity s (coefficientTail P s A k)) 2 < (∞ : ℝ≥0∞) →
        ‖normalizedCylinderCoefficientDerivative s hs Q i (coefficientTail P s A k)‖ ≤ K * ‖V‖ := by
  obtain ⟨δ, K, hδ, hK, hBound⟩ := exists_cylinderTaylorCoefficient_timeDerivative_bound
    s (P.series k) (P.inner_pos k) ((P.inner_lt k).trans_le (P.hasSeries k).r_le)
  refine ⟨δ, K, hδ, hK, fun Q i A V hsmall hA hv h₁ h₂ hb₁ hb₂ => ?_⟩
  let A' (x : ℝ) (j : ReducedComponent) := axisTranslate s Q i (A j) x
  have hA₀ : A' 0 = A := funext fun j => axisTranslate_zero s Q i (A j)
  have hA' : HasDerivAt A' V 0 := hasDerivAt_pi.mpr fun j =>
    axisTranslate_hasDerivAt_zero s Q i (A j) (V j) (h₁ j) (h₂ j) (hv j)
  obtain ⟨d, hd, hn⟩ := hBound A' 0 V (hA₀ ▸ hsmall) hA'
  let b := coefficientTail P s A k
  let db : HarmonicLp 1 := sourceOfMode (phaseModeDerivative_finite_of_axisMoment s Q i b hb₁)
  have hdb (l : ℤ) : sourceDensity s db l =ᵐ[volume] phaseModeDerivative Q i (sourceDensity s b) l :=
    sourceDensity_sourceOfMode _ l
  have hb := ((normalizedCylinderCoefficient s).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (axisTranslate_hasDerivAt_zero s Q i b db hb₁ hb₂ hdb)
  have he : (fun x => normalizedCylinderCoefficient s (coefficientTail P s (A' x) k)) =
      (fun x => normalizedCylinderCoefficient s (axisTranslate s Q i b x)) := by
    funext x
    rw [coefficientTail_axisTranslate P s Q i A hA k x]
  change HasDerivAt (fun x => normalizedCylinderCoefficient s (coefficientTail P s (A' x) k)) d 0 at hd
  rw [he] at hd
  have h := hb.unique hd
  change normalizedCylinderCoefficient s db = d at h
  rw [normalizedCylinderCoefficient_derivative_eq s hs Q i b db hdb] at h
  rw [show coefficientTail P s A k = b by rfl, h]
  exact hn

end QG.Scalar.Geometry.AuxiliaryPrice
