import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleChart

/-! The two actual sorted cuts used by the localized rest-fibre matching. -/

noncomputable section
open Filter Function MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel QG.Scalar.Binding

open private rotationInv from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyOrbit

private theorem total_spatialRotation (R : VacancyRotation) (q : Shell 3) :
    total (R.val ∘ q) = ((total q).1, R.val (total q).2) := by
  apply Prod.ext
  · simp only [total, Prod.fst_sum, nullVec, Function.comp_apply, R.val.norm_map]
  · simp only [total, Prod.snd_sum, nullVec, Function.comp_apply, map_sum]

private theorem total_triple_reverse (q : Shell 3) :
    total (-q) = ((total q).1, -(total q).2) := by
  apply Prod.ext
  · simp only [total, Prod.fst_sum, nullVec, Pi.neg_apply, norm_neg]
  · simp only [total, Prod.snd_sum, nullVec, Pi.neg_apply, Finset.sum_neg_distrib]

theorem sortedUnitRestTriple_rotate (R : VacancyRotation) (q : Shell 3) :
    R.val ∘ q ∈ sortedUnitRestTriple ↔ q ∈ sortedUnitRestTriple := by
  have closes (T : VacancyRotation) {p : Shell 3} (hp : p ∈ sortedUnitRestTriple) :
      T.val ∘ p ∈ sortedUnitRestTriple := by
    refine ⟨⟨tripleFrameDomain_rotate_perm hp.1.1 T (Equiv.refl _), ?_⟩, ?_⟩
    · change StrictMono (fun i => ‖(T.val ∘ p) i‖)
      simpa only [Function.comp_apply, T.val.norm_map] using
        (show StrictMono (fun i => ‖p i‖) from hp.1.2)
    · change total (T.val ∘ p) = (1, 0)
      rw [total_spatialRotation, show total p = (1,0) from hp.2]
      simp
  refine ⟨fun hq => ?_, closes R⟩
  have h := closes (rotationInv R) hq
  have he : (rotationInv R).val ∘ (R.val ∘ q) = q := by
    funext i
    exact R.val.symm_apply_apply (q i)
  rwa [he] at h

theorem sortedUnitRestTriple_reverse (q : Shell 3) :
    -q ∈ sortedUnitRestTriple ↔ q ∈ sortedUnitRestTriple := by
  have closes {p : Shell 3} (hp : p ∈ sortedUnitRestTriple) :
      -p ∈ sortedUnitRestTriple := by
    refine ⟨⟨tripleFrameDomain_neg hp.1.1, ?_⟩, ?_⟩
    · change StrictMono (fun i => ‖(-p) i‖)
      simpa only [Pi.neg_apply, norm_neg] using
        (show StrictMono (fun i => ‖p i‖) from hp.1.2)
    · change total (-p) = (1, 0)
      rw [total_triple_reverse, show total p = (1,0) from hp.2]
      simp
  exact ⟨fun hq => by simpa only [neg_neg] using closes hq, closes⟩

/-- The two cuts retain every regular sorted unit-rest triple between them. -/
def sortedTriplePiece (balanced : Bool) : Set (Shell 3) :=
  sortedUnitRestTriple ∩ if balanced then balancedSortedTriplePatch else balancedSortedTriplePatchᶜ

theorem sortedTriplePiece_subset (b : Bool) : sortedTriplePiece b ⊆ sortedUnitRestTriple :=
  inter_subset_left

theorem measurableSet_sortedTriplePiece (b : Bool) : MeasurableSet (sortedTriplePiece b) := by
  cases b
  · exact measurableSet_sortedUnitRestTriple.inter isOpen_balancedSortedTriplePatch.measurableSet.compl
  · exact measurableSet_sortedUnitRestTriple.inter isOpen_balancedSortedTriplePatch.measurableSet

theorem sortedTriplePiece_rotate (b : Bool) (R : VacancyRotation) (q : Shell 3) :
    R.val ∘ q ∈ sortedTriplePiece b ↔ q ∈ sortedTriplePiece b := by
  cases b <;> simp [sortedTriplePiece, sortedUnitRestTriple_rotate, balancedSortedTriplePatch_rotate]

theorem sortedTriplePiece_reverse (b : Bool) (q : Shell 3) :
    -q ∈ sortedTriplePiece b ↔ q ∈ sortedTriplePiece b := by
  cases b <;> simp [sortedTriplePiece, sortedUnitRestTriple_reverse, balancedSortedTriplePatch_neg]

theorem sortedTriplePiece_pos (b : Bool) :
    0 < occupationRestMeasure 1 (sortedTriplePiece b) := by
  cases b
  · apply occupationRestMeasure_complementSorted_regular_pos.trans_le
    apply measure_mono_ae
    filter_upwards [ae_occupationRestMeasure_total 1] with q hq h
    exact ⟨⟨h.1, hq⟩, h.2⟩
  · apply occupationRestMeasure_balancedSorted_regular_pos.trans_le
    apply measure_mono_ae
    filter_upwards [ae_occupationRestMeasure_total 1] with q hq h
    exact ⟨⟨⟨h.1, h.2.1⟩, hq⟩, h.2⟩

/-- Ordered lengths with their actual range in the selected unit-rest cut. -/
def sortedTriplePieceLengths (b : Bool) : Set (Fin 3 → ℝ) :=
  (fun q : Shell 3 => fun i : Fin 3 => ‖q i‖) '' sortedTriplePiece b

def sortedTriplePieceChart (b : Bool) :
    sortedTriplePiece b ≃ᵐ VacancySO3 × sortedTriplePieceLengths b :=
  sortedTripleProductChart (measurableSet_sortedTriplePiece b) (sortedTriplePiece_subset b)
    (fun R q => (sortedTriplePiece_rotate b R q).mpr)

theorem sortedTriplePieceChart_apply (b : Bool) (q : sortedTriplePiece b) :
    sortedTriplePieceChart b q =
      (tripleFrameMatrix q.val, ⟨fun i => ‖q.val i‖, ⟨q.val, q.property, rfl⟩⟩) :=
  sortedTripleProductChart_apply _ _ _ q

theorem sortedTriplePieceChart_symm_rotate (b : Bool) (R : VacancyRotation)
    (z : VacancySO3 × sortedTriplePieceLengths b) :
    ((sortedTriplePieceChart b).symm (vacancySpatialRotationMatrix R * z.1, z.2)).val =
      R.val ∘ ((sortedTriplePieceChart b).symm z).val := by
  let e := sortedTriplePieceChart b
  let q := e.symm z
  let q' : sortedTriplePiece b := ⟨R.val ∘ q.val, (sortedTriplePiece_rotate b R q.val).mpr q.property⟩
  have hq : e q = z := e.apply_symm_apply z
  rw [sortedTriplePieceChart_apply] at hq
  have horient : tripleFrameMatrix q.val = z.1 := congrArg Prod.fst hq
  have h : e q' = (vacancySpatialRotationMatrix R * z.1, z.2) := by
    rw [sortedTriplePieceChart_apply]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change tripleFrameMatrix (R.val ∘ q.val) = _
      rw [show tripleFrameMatrix (R.val ∘ q.val) =
        vacancySpatialRotationMatrix R * tripleFrameMatrix q.val from
        tripleFrameMatrix_rotate_perm q.property.1.1.1 R (Equiv.refl _), horient]
    · exact (funext fun i => R.val.norm_map (q.val i)).trans
        (congrArg (fun w : VacancySO3 × sortedTriplePieceLengths b => w.2.val) hq)
  exact congrArg Subtype.val (e.symm_apply_eq.mpr h.symm)

theorem sortedTriplePieceChart_symm_reverse (b : Bool)
    (z : VacancySO3 × sortedTriplePieceLengths b) :
    ((sortedTriplePieceChart b).symm (z.1 * vacancyFrameHalfTurn, z.2)).val =
      -((sortedTriplePieceChart b).symm z).val := by
  let e := sortedTriplePieceChart b
  let q := e.symm z
  let q' : sortedTriplePiece b := ⟨-q.val, (sortedTriplePiece_reverse b q.val).mpr q.property⟩
  have hq : e q = z := e.apply_symm_apply z
  rw [sortedTriplePieceChart_apply] at hq
  have horient : tripleFrameMatrix q.val = z.1 := congrArg Prod.fst hq
  have h : e q' = (z.1 * vacancyFrameHalfTurn, z.2) := by
    rw [sortedTriplePieceChart_apply]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change tripleFrameMatrix (-q.val) = _
      rw [tripleFrameMatrix_reverse q.property.1.1.1, horient]
    · exact (funext fun i => norm_neg (q.val i)).trans
        (congrArg (fun w : VacancySO3 × sortedTriplePieceLengths b => w.2.val) hq)
  exact congrArg Subtype.val (e.symm_apply_eq.mpr h.symm)

theorem measurableSet_sortedTriplePieceLengths (b : Bool) :
    MeasurableSet (sortedTriplePieceLengths b) := by
  have hr := (sortedTripleChart_embedding (measurableSet_sortedTriplePiece b)
    (sortedTriplePiece_subset b)).measurableSet_range
  rw [sortedTripleChart_range (sortedTriplePiece_subset b)
    (fun R q => (sortedTriplePiece_rotate b R q).mpr)] at hr
  have hsec : Measurable (fun d : Fin 3 → ℝ => ((1 : VacancySO3), d)) :=
    measurable_const.prodMk measurable_id
  simpa [sortedTriplePieceLengths] using hsec hr

/-- The physical length measure on precisely the attained length vectors. -/
def sortedTriplePieceLengthMeasure (b : Bool) : Measure (sortedTriplePieceLengths b) :=
  Measure.comap Subtype.val (Measure.map (fun q : Shell 3 => fun i : Fin 3 => ‖q i‖)
    ((occupationRestMeasure 1).restrict (sortedTriplePiece b)))

theorem sortedTriplePieceLengthMeasure_map (b : Bool) :
    Measure.map (Subtype.val : sortedTriplePieceLengths b → (Fin 3 → ℝ))
      (sortedTriplePieceLengthMeasure b) =
    Measure.map (fun q : Shell 3 => fun i : Fin 3 => ‖q i‖)
      ((occupationRestMeasure 1).restrict (sortedTriplePiece b)) := by
  let d (q : Shell 3) (i : Fin 3) := ‖q i‖
  let μ := (occupationRestMeasure 1).restrict (sortedTriplePiece b)
  have hd : Measurable d := Measurable.of_eval fun i => (continuous_apply i).norm.measurable
  unfold sortedTriplePieceLengthMeasure
  rw [(MeasurableEmbedding.subtype_coe (measurableSet_sortedTriplePieceLengths b)).map_comap,
    Subtype.range_coe]
  apply Measure.restrict_eq_self_of_ae_mem
  apply (ae_map_iff (μ := μ) hd.aemeasurable
    (p := fun x => x ∈ sortedTriplePieceLengths b) (measurableSet_sortedTriplePieceLengths b)).2
  filter_upwards [ae_restrict_mem (μ := occupationRestMeasure 1) (measurableSet_sortedTriplePiece b)]
    with q hq
  exact ⟨q, hq, rfl⟩

theorem sortedTriplePieceLengthMeasure_univ (b : Bool) :
    sortedTriplePieceLengthMeasure b univ = occupationRestMeasure 1 (sortedTriplePiece b) := by
  let d (q : Shell 3) (i : Fin 3) := ‖q i‖
  have hd : Measurable d := Measurable.of_eval fun i => (continuous_apply i).norm.measurable
  have h := congrArg (fun m : Measure (Fin 3 → ℝ) => m univ) (sortedTriplePieceLengthMeasure_map b)
  rwa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    Measure.map_apply hd MeasurableSet.univ, preimage_univ, preimage_univ,
    Measure.restrict_apply_univ] at h

theorem sortedTriplePieceLengthMeasure_nullSingleton (b : Bool) :
    NullSingletonClass (sortedTriplePieceLengthMeasure b) := by
  let _ := tripleLengthMarginal_nullSingleton (sortedTriplePiece b)
  constructor
  intro a
  unfold sortedTriplePieceLengthMeasure
  rw [(MeasurableEmbedding.subtype_coe (measurableSet_sortedTriplePieceLengths b)).comap_apply,
    image_singleton, measure_singleton]

theorem sortedTriplePieceChart_measurePreserving (b : Bool) :
    MeasurePreserving (sortedTriplePieceChart b)
      (Measure.comap (Subtype.val : sortedTriplePiece b → Shell 3) (occupationRestMeasure 1))
      (vacancySO3Haar.prod (sortedTriplePieceLengthMeasure b)) := by
  let d (q : Shell 3) (i : Fin 3) := ‖q i‖
  let val := (Subtype.val : sortedTriplePieceLengths b → (Fin 3 → ℝ))
  let μ0 : Measure (Shell 3) := occupationRestMeasure 1
  let _ : IsFiniteMeasure μ0 := finite_occupationRestMeasure 1
  let μ := Measure.comap (Subtype.val : sortedTriplePiece b → Shell 3) μ0
  let ν := Measure.map d (μ0.restrict (sortedTriplePiece b))
  let νD := sortedTriplePieceLengthMeasure b
  let e := sortedTriplePieceChart b
  have hval := MeasurableEmbedding.subtype_coe (measurableSet_sortedTriplePieceLengths b)
  let _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  let _ : IsFiniteMeasure νD := inferInstanceAs (IsFiniteMeasure (Measure.comap val ν))
  refine ⟨e.measurable, (MeasurableEmbedding.id.prodMap hval).map_injective ?_⟩
  change Measure.map (Prod.map id val) (Measure.map e μ) = Measure.map (Prod.map id val) _
  rw [Measure.map_map (measurable_id.prodMap hval.measurable) e.measurable,
    ← Measure.map_prod_map vacancySO3Haar νD measurable_id hval.measurable, Measure.map_id,
    sortedTriplePieceLengthMeasure_map b]
  have he : Prod.map id val ∘ e = (fun q : sortedTriplePiece b => (tripleFrameMatrix q.val, d q.val)) := by
    funext q
    change Prod.map id val (sortedTriplePieceChart b q) = _
    rw [sortedTriplePieceChart_apply]
    rfl
  rw [he]
  exact sortedTripleChart_productLaw (measurableSet_sortedTriplePiece b)
    (sortedTriplePiece_subset b) (sortedTriplePiece_rotate b)

/-- On each cut the chart has full product range in square norm, with
the physical lengths measure and normalized Haar orientation. -/
def sortedTriplePieceLp (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G]
    [MeasurableSpace G] [BorelSpace G] (b : Bool) :
    Lp G 2 (vacancySO3Haar.prod (Measure.map (fun q : Shell 3 => fun i : Fin 3 => ‖q i‖)
      ((occupationRestMeasure 1).restrict (sortedTriplePiece b)))) ≃ₗᵢ[ℂ]
        Lp G 2 (Measure.comap (Subtype.val : sortedTriplePiece b → Shell 3)
          (occupationRestMeasure 1)) :=
  sortedTripleProductLp (measurableSet_sortedTriplePiece b) (sortedTriplePiece_subset b)
    (sortedTriplePiece_rotate b)

end QG.Scalar.Scattering.AnnularFrame
