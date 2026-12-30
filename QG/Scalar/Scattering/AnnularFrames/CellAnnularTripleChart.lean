import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleOrientation
import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleRegular
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Orientation and ordered lengths identify the regular sorted unit-rest shell. -/

noncomputable section
open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Matrix

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel QG.Scalar.Binding

open private tripleSort_unique tripleFrameLegs
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleFrame
open private vacancyAxes vacancyFrameBasis vacancyFrameResidual
  from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyRotationFrame
open private rotationInv vacancyAct_inv from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyOrbit

def sortedUnitRestTriple : Set (Shell 3) :=
  tripleFrameDomain ∩ {q | StrictMono (fun i => ‖q i‖)} ∩ {q | total q = (1, 0)}

theorem measurableSet_sortedUnitRestTriple : MeasurableSet sortedUnitRestTriple := by
  refine (isOpen_tripleFrameDomain.measurableSet.inter ?_).inter ?_
  · have hs : {q : Shell 3 | StrictMono (fun i => ‖q i‖)} =
        ⋂ i : Fin 3, ⋂ j : Fin 3, ⋂ _ : i < j, {q | ‖q i‖ < ‖q j‖} := by
      ext q
      simp [StrictMono]
    rw [hs]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ =>
        measurableSet_lt (continuous_apply i).norm.measurable (continuous_apply j).norm.measurable
  · apply measurableSet_eq_fun _ measurable_const
    unfold total nullVec
    fun_prop

private theorem tripleSort_eq_refl {q : Shell 3} (hq : q ∈ sortedUnitRestTriple) :
    tripleSort q = Equiv.refl (Fin 3) :=
  (tripleSort_unique (σ := Equiv.refl _) hq.1.2).symm

private theorem tripleFrameMatrix_col {q p : Shell 3}
    (hq : q ∈ tripleFrameDomain) (hp : p ∈ tripleFrameDomain)
    (h : tripleFrameMatrix q = tripleFrameMatrix p) (i : Fin 3) :
    (tripleFrame ⟨q, hq⟩).val i = (tripleFrame ⟨p, hp⟩).val i := by
  simp only [tripleFrameMatrix, dite_eq_left hq, dite_eq_left hp] at h
  have he := congrArg (fun A : VacancySO3 => A.val) h
  apply vacancyFrameBasis.toBasis.repr.injective
  ext j
  exact congrFun (congrFun he j) i

private theorem spatial_total_unitRest {q : Shell 3} (hq : total q = (1,0)) :
    q 0 + q 1 + q 2 = 0 := by
  simpa [total, nullVec, Fin.sum_univ_three, add_assoc] using congrArg Prod.snd hq

private theorem normalize_of_frameMatrix_eq {q p : Shell 3}
    (hq : q ∈ sortedUnitRestTriple) (hp : p ∈ sortedUnitRestTriple)
    (h : tripleFrameMatrix q = tripleFrameMatrix p) :
    NormedSpace.normalize (q 0) = NormedSpace.normalize (p 0) ∧
      NormedSpace.normalize (vacancyFrameResidual (q 0) (q 1)) =
        NormedSpace.normalize (vacancyFrameResidual (p 0) (p 1)) := by
  constructor
  · simpa [tripleFrame, tripleFrameLegs, vacancyAxes, tripleSort_eq_refl hq, tripleSort_eq_refl hp]
      using tripleFrameMatrix_col hq.1.1 hp.1.1 h 0
  · simpa [tripleFrame, tripleFrameLegs, vacancyAxes, tripleSort_eq_refl hq, tripleSort_eq_refl hp]
      using tripleFrameMatrix_col hq.1.1 hp.1.1 h 1

/-- Rest closure determines the angle from the three lengths. The frame
then recovers both spanning momenta and hence the remaining leg. -/
theorem tripleOrientationLengths_injOn :
    InjOn (fun q : Shell 3 => (tripleFrameMatrix q, fun i : Fin 3 => ‖q i‖))
      sortedUnitRestTriple := by
  intro q hq p hp h
  have hlen (i : Fin 3) : ‖q i‖ = ‖p i‖ := congrFun (congrArg Prod.snd h) i
  obtain ⟨ha, hb⟩ := normalize_of_frameMatrix_eq hq hp (congrArg Prod.fst h)
  have h₀ : q 0 = p 0 := by
    rw [← NormedSpace.norm_smul_normalize (q 0), ← NormedSpace.norm_smul_normalize (p 0),
      hlen 0, ha]
  have hq₂ := eq_neg_of_add_eq_zero_right (spatial_total_unitRest hq.2)
  have hp₂ := eq_neg_of_add_eq_zero_right (spatial_total_unitRest hp.2)
  have hsumNorm : ‖q 0 + q 1‖ = ‖p 0 + p 1‖ := by
    simpa only [hq₂, hp₂, norm_neg] using hlen 2
  have hinner : ⟪q 0, q 1⟫_ℝ = ⟪p 0, p 1⟫_ℝ := by
    have hsq := congrArg (fun r : ℝ => r ^ 2) hsumNorm
    rw [norm_add_sq_real, norm_add_sq_real, hlen 0, hlen 1] at hsq
    linarith
  let a := NormedSpace.normalize (q 0)
  have hac : ⟪a, q 1⟫_ℝ = ⟪a, p 1⟫_ℝ := by
    dsimp only [a, NormedSpace.normalize]
    rw [real_inner_smul_left, real_inner_smul_left, hinner, h₀]
  have hresNorm : ‖vacancyFrameResidual (q 0) (q 1)‖ =
      ‖vacancyFrameResidual (p 0) (p 1)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    unfold vacancyFrameResidual
    rw [← ha]
    change ‖q 1 - ⟪a,q 1⟫_ℝ • a‖ ^ 2 = ‖p 1 - ⟪a,p 1⟫_ℝ • a‖ ^ 2
    have hac' := (real_inner_comm a (q 1)).trans (hac.trans (real_inner_comm (p 1) a))
    rw [norm_sub_sq_real, norm_sub_sq_real, hlen 1, hac, real_inner_smul_right,
      real_inner_smul_right, hac']
  have hres : vacancyFrameResidual (q 0) (q 1) = vacancyFrameResidual (p 0) (p 1) := by
    rw [← NormedSpace.norm_smul_normalize (vacancyFrameResidual (q 0) (q 1)),
      ← NormedSpace.norm_smul_normalize (vacancyFrameResidual (p 0) (p 1)), hresNorm, hb]
  have h₁ : q 1 = p 1 := by
    unfold vacancyFrameResidual at hres
    rw [← ha] at hres
    change q 1 - ⟪a,q 1⟫_ℝ • a = p 1 - ⟪a,p 1⟫_ℝ • a at hres
    rw [hac] at hres
    exact sub_left_injective hres
  have h₂ : q 2 = p 2 := by rw [hq₂, hp₂, h₀, h₁]
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

private def orientationLengths (q : Shell 3) : VacancySO3 × (Fin 3 → ℝ) :=
  (tripleFrameMatrix q, fun i => ‖q i‖)

private theorem measurable_orientationLengths : Measurable orientationLengths :=
  measurable_tripleFrameMatrix.prodMk
    (Measurable.of_eval fun i => (continuous_apply i).norm.measurable)

theorem sortedTripleChart_embedding {S : Set (Shell 3)} (hS : MeasurableSet S)
    (hsub : S ⊆ sortedUnitRestTriple) :
    MeasurableEmbedding (fun q : S => (tripleFrameMatrix q.val, fun i : Fin 3 => ‖q.val i‖)) := by
  let φ := orientationLengths
  change MeasurableEmbedding (φ ∘ (Subtype.val : S → Shell 3))
  refine ⟨fun p q h => Subtype.ext (tripleOrientationLengths_injOn (hsub p.property) (hsub q.property) h),
    measurable_orientationLengths.comp measurable_subtype_coe, ?_⟩
  intro T hT
  rw [image_comp]
  exact ((MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr hT).image_of_measurable_injOn
    measurable_orientationLengths (tripleOrientationLengths_injOn.mono
      ((Subtype.coe_image_subset S T).trans hsub))

/-- The coordinate chart and its measurable inverse on any regular
sorted unit-rest cut. The range is measured by the pushforward. -/
def sortedTripleChart {S : Set (Shell 3)} (hS : MeasurableSet S)
    (hsub : S ⊆ sortedUnitRestTriple) :
    S ≃ᵐ range (fun q : S => (tripleFrameMatrix q.val, fun i : Fin 3 => ‖q.val i‖)) :=
  (sortedTripleChart_embedding hS hsub).equivRange

/-- A rotation-stable cut has the full orientation orbit over each
admitted ordered length vector. -/
theorem sortedTripleChart_range {S : Set (Shell 3)} (hsub : S ⊆ sortedUnitRestTriple)
    (hrot : ∀ (R : VacancyRotation) (q : Shell 3), q ∈ S → R.val ∘ q ∈ S) :
    range (fun q : S => (tripleFrameMatrix q.val, fun i : Fin 3 => ‖q.val i‖)) =
      univ ×ˢ ((fun q : Shell 3 => fun i : Fin 3 => ‖q i‖) '' S) := by
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨mem_univ _, ⟨q, q.property, rfl⟩⟩
  · rintro ⟨_, q, hq, he⟩
    obtain ⟨R, hR⟩ := vacancySpatialRotationMatrix_surjective
      (z.1 * (tripleFrameMatrix q)⁻¹)
    refine ⟨⟨R.val ∘ q, hrot R q hq⟩, Prod.ext ?_ ?_⟩
    · change tripleFrameMatrix (R.val ∘ q) = z.1
      rw [show tripleFrameMatrix (R.val ∘ q) =
          vacancySpatialRotationMatrix R * tripleFrameMatrix q from
        tripleFrameMatrix_rotate_perm (hsub hq).1.1 R (Equiv.refl _), hR]
      simp
    · exact (funext fun i => R.val.norm_map (q i)).trans he

/-- The inverse chart is defined for every orientation over every length
vector attained in the cut. -/
def sortedTripleProductChart {S : Set (Shell 3)} (hS : MeasurableSet S)
    (hsub : S ⊆ sortedUnitRestTriple)
    (hrot : ∀ (R : VacancyRotation) (q : Shell 3), q ∈ S → R.val ∘ q ∈ S) :
    S ≃ᵐ VacancySO3 × ((fun q : Shell 3 => fun i : Fin 3 => ‖q i‖) '' S : Set _) := by
  let D := (fun q : Shell 3 => fun i : Fin 3 => ‖q i‖) '' S
  let f (q : S) : VacancySO3 × D :=
    (tripleFrameMatrix q.val, ⟨fun i => ‖q.val i‖, ⟨q.val, q.property, rfl⟩⟩)
  let val (z : VacancySO3 × D) : VacancySO3 × (Fin 3 → ℝ) := (z.1, z.2.val)
  have hinj : Injective val := by
    intro a b h
    exact Prod.ext (congrArg (fun z : VacancySO3 × (Fin 3 → ℝ) => z.1) h)
      (Subtype.ext (congrArg (fun z : VacancySO3 × (Fin 3 → ℝ) => z.2) h))
  have he : MeasurableEmbedding (val ∘ f) := sortedTripleChart_embedding hS hsub
  have hf : Bijective f := ⟨he.injective.of_comp, fun z => by
    have hz : val z ∈ range (val ∘ f) := by
      change val z ∈ range (fun q : S => (tripleFrameMatrix q.val, fun i : Fin 3 => ‖q.val i‖))
      rw [sortedTripleChart_range hsub hrot]
      exact ⟨mem_univ _, z.2.property⟩
    obtain ⟨q, hq⟩ := hz
    exact ⟨q, hinj hq⟩⟩
  let e := Equiv.ofBijective f hf
  refine ⟨e, he.measurable.fst.prodMk he.measurable.snd.subtype_mk, ?_⟩
  intro T hT
  have hval : Measurable val := measurable_fst.prodMk measurable_snd.subtype_val
  have himage : e.symm ⁻¹' T = val ⁻¹' ((val ∘ f) '' T) := by
    ext z
    constructor
    · intro hz
      exact ⟨e.symm z, hz, congrArg val (e.apply_symm_apply z)⟩
    · rintro ⟨q, hq, hz⟩
      have h : e q = z := hinj hz
      simpa only [mem_preimage, ← h, Equiv.symm_apply_apply] using hq
  rw [himage]
  exact hval (he.measurableSet_image.mpr hT)

theorem sortedTripleProductChart_apply {S : Set (Shell 3)} (hS : MeasurableSet S)
    (hsub : S ⊆ sortedUnitRestTriple)
    (hrot : ∀ (R : VacancyRotation) (q : Shell 3), q ∈ S → R.val ∘ q ∈ S) (q : S) :
    sortedTripleProductChart hS hsub hrot q =
      (tripleFrameMatrix q.val, ⟨fun i => ‖q.val i‖, ⟨q.val, q.property, rfl⟩⟩) := by
  rfl

theorem sortedTripleChart_productLaw {S : Set (Shell 3)} (hS : MeasurableSet S)
    (hsub : S ⊆ sortedUnitRestTriple)
    (hrot : ∀ R : VacancyRotation, ∀ q, R.val ∘ q ∈ S ↔ q ∈ S) :
    Measure.map (fun q : S => (tripleFrameMatrix q.val, fun i : Fin 3 => ‖q.val i‖))
        (Measure.comap (Subtype.val : S → Shell 3) (occupationRestMeasure 1)) =
      vacancySO3Haar.prod (Measure.map (fun q : Shell 3 => fun i : Fin 3 => ‖q i‖)
        ((occupationRestMeasure 1).restrict S)) := by
  let val := (Subtype.val : S → Shell 3)
  change Measure.map (orientationLengths ∘ val)
    (Measure.comap val (occupationRestMeasure 1)) = _
  rw [← Measure.map_map measurable_orientationLengths measurable_subtype_coe,
    (MeasurableEmbedding.subtype_coe hS).map_comap, Subtype.range_coe]
  exact tripleFrameMatrix_length_product hS (fun q hq => (hsub hq).1.1) hrot

/-- Pullback of product waves is onto the full labelled-coordinate cut.
Every square-integrable wave extends measurably through the chart inverse. -/
def sortedTripleProductLp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [MeasurableSpace G] [BorelSpace G] {S : Set (Shell 3)} (hS : MeasurableSet S)
    (hsub : S ⊆ sortedUnitRestTriple)
    (hrot : ∀ R : VacancyRotation, ∀ q, R.val ∘ q ∈ S ↔ q ∈ S) :
    Lp G 2 (vacancySO3Haar.prod (Measure.map (fun q : Shell 3 => fun i : Fin 3 => ‖q i‖)
      ((occupationRestMeasure 1).restrict S))) ≃ₗᵢ[ℂ]
        Lp G 2 (Measure.comap (Subtype.val : S → Shell 3) (occupationRestMeasure 1)) := by
  let φ := orientationLengths ∘ (Subtype.val : S → Shell 3)
  let μ := Measure.comap (Subtype.val : S → Shell 3) (occupationRestMeasure 1)
  let ν := vacancySO3Haar.prod (Measure.map (fun q : Shell 3 => fun i : Fin 3 => ‖q i‖)
    ((occupationRestMeasure 1).restrict S))
  have he : MeasurableEmbedding φ := sortedTripleChart_embedding hS hsub
  have hm : MeasurePreserving φ μ ν := ⟨he.measurable, sortedTripleChart_productLaw hS hsub hrot⟩
  refine LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ φ hm) ?_
  intro f
  let g := Function.extend φ (⇑f) (fun _ => (0 : G))
  have hg : g ∘ φ = f := by
    funext q
    change Function.extend φ (⇑f) (fun _ => (0 : G)) (φ q) = f q
    exact he.injective.extend_apply (⇑f) (fun _ => (0 : G)) q
  have hmem : MemLp g 2 ν := by
    rw [← hm.map_eq, he.memLp_map_measure_iff, hg]
    exact Lp.memLp f
  refine ⟨hmem.toLp g, ?_⟩
  apply Lp.ext
  change Lp.compMeasurePreserving φ hm (hmem.toLp g) =ᵐ[μ] f
  rw [Lp.toLp_compMeasurePreserving]
  simpa only [hg] using MemLp.coeFn_toLp (hmem.comp_measurePreserving hm)

end QG.Scalar.Scattering.AnnularFrame
