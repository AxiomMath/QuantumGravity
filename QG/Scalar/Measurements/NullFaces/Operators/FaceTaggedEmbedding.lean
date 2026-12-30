import QG.Scalar.Measurements.NullFaces.Operators.FaceTaggedCube
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The same cube spaces in scalar coordinates, with counting on the pair
of cube and polarization labels and Lebesgue measure on each cube. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory.TaggedCubes

open QG.ScalarModel QG.Boson QG.Recognition

variable {ι : Type}

abbrev Point (ι : Type) := (ι × Fin 3) × Space3

def onCube (C : TaggedCubes ι) : Set (Point ι) :=
  {x | x.2 ∈ C.cube x.1.1}

def scalarCopy (C : TaggedCubes ι) (f : Amp) (x : Point ι) : ℂ :=
  C.copy f x.1.1 x.2 x.1.2

variable (C : TaggedCubes ι) [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

theorem measurable_onCube : MeasurableSet C.onCube := by
  have h : C.onCube = ⋃ p : ι × Fin 3, ({p} : Set (ι × Fin 3)) ×ˢ C.cube p.1 := by
    ext x
    simp only [onCube, mem_ofPred_eq, mem_iUnion, mem_prod, mem_singleton_iff]
    exact ⟨fun hx => ⟨x.1, rfl, hx⟩, fun ⟨p, hp, hx⟩ => hp.symm ▸ hx⟩
  rw [h]
  exact MeasurableSet.iUnion fun p => (measurableSet_singleton p).prod (C.measurableCube p.1)

def momentumMeasure : Measure (Point ι) :=
  (Measure.count.prod volume).restrict C.onCube

instance : SigmaFinite C.momentumMeasure := by
  unfold momentumMeasure
  infer_instance

theorem ae_onCube : ∀ᵐ x ∂C.momentumMeasure, x ∈ C.onCube :=
  ae_restrict_mem C.measurable_onCube

private def tagMeasure (p : ι × Fin 3) : Measure (Point ι) :=
  ((volume : Measure Space3).restrict (C.cube p.1)).map (Prod.mk p)

omit [Countable ι] in
private theorem tag_embedding (p : ι × Fin 3) : MeasurableEmbedding (Prod.mk p : Space3 → Point ι) := by
  refine ⟨fun _ _ h => congrArg Prod.snd h, measurable_prodMk_left, fun s hs => ?_⟩
  have he : (Prod.mk p : Space3 → Point ι) '' s = ({p} : Set (ι × Fin 3)) ×ˢ s := by
    ext x
    simp [Prod.ext_iff, and_comm, eq_comm]
  rw [he]
  exact (measurableSet_singleton p).prod hs

private theorem momentumMeasure_sum : C.momentumMeasure = Measure.sum C.tagMeasure := by
  rw [momentumMeasure, Measure.count, Measure.prod_sum_left, Measure.restrict_sum _ C.measurable_onCube]
  congr 1
  funext p
  rw [Measure.dirac_prod, Measure.restrict_map measurable_prodMk_left C.measurable_onCube]
  rfl

private theorem scalarCopy_aestronglyMeasurable {f : Amp} (hf : Amplitude f) :
    AEStronglyMeasurable (C.scalarCopy f) C.momentumMeasure := by
  rw [C.momentumMeasure_sum, aestronglyMeasurable_sum_measure_iff]
  intro p
  rw [tagMeasure, (tag_embedding p).aestronglyMeasurable_map_iff]
  exact (C.copy_aestronglyMeasurable hf p.1 p.2).mono_measure Measure.restrict_le_self

theorem scalarCopy_memLp {f : Amp} (hf : Amplitude f) :
    MemLp (C.scalarCopy f) 2 C.momentumMeasure := by
  rw [memLp_two_iff_integrable_sq_norm (C.scalarCopy_aestronglyMeasurable hf)]
  refine ⟨(C.scalarCopy_aestronglyMeasurable hf).norm.pow 2, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  have hm (p : ι × Fin 3) : AEMeasurable (fun k => ENNReal.ofReal (‖C.copy f p.1 k p.2‖ ^ 2)) volume :=
    (C.copy_aestronglyMeasurable hf p.1 p.2).norm.aemeasurable.pow_const 2 |>.ennreal_ofReal
  have hi : Integrable (fun k => ∑ a, ‖f k a‖ ^ 2) volume :=
    integrable_finsetSum _ fun a _ => (hf.1 a).integrable_norm_pow (by decide : 2 ≠ 0)
  convert hasFiniteIntegral_iff_enorm.mp hi.2 using 1
  simp only [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [C.momentumMeasure_sum, lintegral_sum_measure, ENNReal.tsum_prod']
  simp only [tagMeasure, (tag_embedding _).lintegral_map, scalarCopy, tsum_fintype]
  have hrestrict (Q : ι) (j : Fin 3) :
      (∫⁻ k in C.cube Q, ENNReal.ofReal (‖C.copy f Q k j‖ ^ 2)) =
        ∫⁻ k, ENNReal.ofReal (‖C.copy f Q k j‖ ^ 2) := by
    rw [← lintegral_indicator (C.measurableCube Q)]
    apply lintegral_congr
    intro k
    by_cases h : k ∈ C.cube Q
    · rw [indicator_of_mem h]
    · simp [indicator_of_notMem h, C.copy_eq_zero f Q h]
  simp_rw [hrestrict]
  rw [show (∑' Q, ∑ j, ∫⁻ k, ENNReal.ofReal (‖C.copy f Q k j‖ ^ 2)) =
      ∑' Q, ∫⁻ k, ∑ j, ENNReal.ofReal (‖C.copy f Q k j‖ ^ 2) from
    tsum_congr fun Q => (lintegral_finsetSum' _ fun j _ => hm (Q,j)).symm,
    ← lintegral_tsum (fun Q => Finset.aemeasurable_fun_sum _ fun j _ => hm (Q,j))]
  apply lintegral_congr_ae
  filter_upwards [hf.2, C.partition] with k hfk hs
  have hn := hs.mul_right (∑ a, ‖f k a‖ ^ 2)
  simp only [one_mul] at hn
  simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), C.copy_norm_sq_pointwise f _ k hfk]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun Q => mul_nonneg (sq_nonneg (C.window Q k))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hn.summable, hn.tsum_eq]

theorem scalarCopy_pair {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    (∫ x, conj (C.scalarCopy f x) * C.scalarCopy g x ∂C.momentumMeasure) = pairAmp f g := by
  let d (x : Point ι) := conj (C.scalarCopy f x) * C.scalarCopy g x
  have hi : Integrable d C.momentumMeasure :=
    (C.scalarCopy_memLp hf).star.integrable_mul (C.scalarCopy_memLp hg)
  rw [C.momentumMeasure_sum] at hi
  have hs : Summable (fun p => ∫ x, d x ∂C.tagMeasure p) := by
    apply hi.summable_integral.of_norm_bounded
    intro p
    exact norm_integral_le_integral_norm _
  change (∫ x, d x ∂C.momentumMeasure) = _
  rw [C.momentumMeasure_sum, integral_sum_measure hi, hs.tsum_prod' (fun _ => (hasSum_sum_of_ne_finset_zero (s := Finset.univ) (by simp)).summable)]
  have htag (Q : ι) :
      (∑' j : Fin 3, ∫ x, d x ∂C.tagMeasure (Q,j)) = ⟪C.cubePart hf Q, C.cubePart hg Q⟫_ℂ := by
    rw [tsum_fintype, C.cubePart_inner hf hg]
    simp only [tagMeasure, (tag_embedding _).integral_map, d, scalarCopy]
    have hlocal (j : Fin 3) :
        (∫ k in C.cube Q, conj (C.copy f Q k j) * C.copy g Q k j) =
          ∫ k, conj (C.copy f Q k j) * C.copy g Q k j := by
      rw [← integral_indicator (C.measurableCube Q)]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro k
      by_cases h : k ∈ C.cube Q
      · rw [indicator_of_mem h]
      · simp [indicator_of_notMem h, C.copy_eq_zero f Q h]
    simp_rw [hlocal]
    change (∑ j, ∫ k, conj (C.copy f Q k j) * C.copy g Q k j) =
      ∫ k, ∑ j, conj (C.copy f Q k j) * C.copy g Q k j
    rw [integral_finsetSum]
    exact fun j _ => (C.copy_memLp hf Q j).star.integrable_mul (C.copy_memLp hg Q j)
  simp_rw [htag]
  exact (C.cubePart_hasSum_inner hf hg).tsum_eq

/-- Insert a momentum amplitude into one specified cube and polarization.
The same momentum wave may be inserted at two distinct tags. -/
def taggedMode (p : ι × Fin 3) (g : Space3 → ℂ) (x : Point ι) : ℂ :=
  if x.1 = p then g x.2 else 0

theorem taggedMode_memLp (p : ι × Fin 3) {g : Space3 → ℂ}
    (hg : MemLp g 2 ((volume : Measure Space3).restrict (C.cube p.1))) :
    MemLp (taggedMode p g) 2 C.momentumMeasure := by
  rw [C.momentumMeasure_sum]
  have hm : ∀ q, AEStronglyMeasurable (taggedMode p g) (C.tagMeasure q) := by
    intro q
    rw [tagMeasure, (tag_embedding q).aestronglyMeasurable_map_iff]
    by_cases h : q = p
    · subst q
      simpa [Function.comp_def, taggedMode] using hg.aestronglyMeasurable
    · simp only [Function.comp_def, taggedMode, ite_eq_right h]
      exact aestronglyMeasurable_const
  have hmeas := aestronglyMeasurable_sum_measure_iff.mpr hm
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine ⟨hmeas.norm.pow 2, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  rw [lintegral_sum_measure, tsum_eq_single p]
  · rw [tagMeasure, (tag_embedding p).lintegral_map]
    simpa [taggedMode] using
      hasFiniteIntegral_iff_enorm.mp (hg.integrable_norm_pow (by decide : 2 ≠ 0)).2
  · intro q hq
    rw [tagMeasure, (tag_embedding q).lintegral_map]
    simp [taggedMode, hq]

theorem taggedMode_pair (p q : ι × Fin 3) {f g : Space3 → ℂ}
    (hf : MemLp f 2 ((volume : Measure Space3).restrict (C.cube p.1)))
    (hg : MemLp g 2 ((volume : Measure Space3).restrict (C.cube q.1))) :
    (∫ x, conj (taggedMode p f x) * taggedMode q g x ∂C.momentumMeasure) =
      if p = q then ∫ k in C.cube p.1, conj (f k) * g k else 0 := by
  by_cases h : p = q
  · subst q
    rw [ite_eq_left rfl, C.momentumMeasure_sum]
    rw [integral_sum_measure (by
      rw [← C.momentumMeasure_sum]
      exact (C.taggedMode_memLp p hf).star.integrable_mul (C.taggedMode_memLp p hg)),
      tsum_eq_single p]
    · rw [tagMeasure, (tag_embedding p).integral_map]
      simp [taggedMode]
    · intro q hq
      rw [tagMeasure, (tag_embedding q).integral_map]
      simp [taggedMode, hq]
  · rw [ite_eq_right h]
    apply integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro x
    by_cases hx : x.1 = p
    · simp [taggedMode, hx, h]
    · simp [taggedMode, hx]


end QG.Scalar.Laboratory.TaggedCubes
