import QG.Scalar.Scattering.AnnularFrames.CellAnnularSpectatorRegularAction

/-! A positive-marked region selecting exactly one ordering of five physical legs. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel QG.Scalar.Binding Canonical.LogMass

open private activeTripleWeight measurable_activeTripleWeight
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularOrderedTripleSpectators
open private measurable_onShell appendMomentum
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalCoarea
open private orderedTripleTwoSpectatorDensity_pos
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularSpectatorWindows
open private tripleSortedCut_pos from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleRegular
open private sampleAxis norm_sampleAxis sampleAngle sampleLastLeg_mem sampleEnergies
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularTriplePatchMeasure
open private rotationIdentity from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyOrbit
open private restShape_perm from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct
open private reserve_restShape_rotate from QG.Scalar.Scattering.Reserves.ReserveHalfRotation
open private measurable_tripleRestShape
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularOrderedTripleMeasure

/-- Near cancellation of the soft momenta limits the boost of the active triple.
Their increasing energies select an ordering of the two soft slots. -/
def markedFiveSpectators : Set (Shell 2) :=
  {k | (∀ i, (1/16 : ℝ) < ‖k i‖ ∧ ‖k i‖ < (3/32 : ℝ)) ∧
    ‖k 0‖ < ‖k 1‖ ∧ ‖k 0 + k 1‖ < (1/100 : ℝ)}

theorem markedFiveSpectators_subset : markedFiveSpectators ⊆ orderedTripleTwoSpectatorWindow :=
  fun _ h i => ⟨(h.1 i).1, (h.1 i).2.trans (by norm_num)⟩

theorem isOpen_markedFiveSpectators : IsOpen markedFiveSpectators := by
  rw [show markedFiveSpectators = (⋂ i : Fin 2,
      (fun k : Shell 2 => ‖k i‖) ⁻¹' Ioo (1/16 : ℝ) (3/32)) ∩
      ({k : Shell 2 | ‖k 0‖ < ‖k 1‖} ∩ {k : Shell 2 | ‖k 0 + k 1‖ < (1/100 : ℝ)}) from by
    ext k
    simp [markedFiveSpectators]]
  exact (isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i).norm).inter
    ((isOpen_lt (continuous_apply 0).norm (continuous_apply 1).norm).inter
      (isOpen_lt ((continuous_apply 0).add (continuous_apply 1)).norm continuous_const))

theorem markedFiveSpectators_orthogonal (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Shell 2) :
    R ∘ k ∈ markedFiveSpectators ↔ k ∈ markedFiveSpectators := by
  simp only [markedFiveSpectators, mem_ofPred_eq, comp_apply, ← map_add, R.norm_map]

private theorem markedFiveSpectators_nonempty : markedFiveSpectators.Nonempty := by
  let k : Shell 2 := ![(5/64 : ℝ) • sampleAxis, (-(11/128) : ℝ) • sampleAxis]
  have hn := norm_sampleAxis
  have h₀ : ‖k 0‖ = 5/64 := by norm_num [k, norm_smul, hn, Real.norm_eq_abs]
  have h₁ : ‖k 1‖ = 11/128 := by norm_num [k, norm_smul, hn, Real.norm_eq_abs]
  have hsum : k 0 + k 1 = (-(1/128) : ℝ) • sampleAxis := by
    change (5/64 : ℝ) • sampleAxis + (-(11/128) : ℝ) • sampleAxis = _
    rw [← add_smul]
    congr 1
    norm_num
  refine ⟨k, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [h₀, h₁]
  · norm_num [h₀, h₁]
  · rw [hsum]
    norm_num [norm_smul, hn, Real.norm_eq_abs]

theorem markedFiveSpectators_pos :
    0 < orderedTripleSpectatorMomentumMeasure 2 (1,0) markedFiveSpectators := by
  let S := markedFiveSpectators
  have hS : MeasurableSet S := isOpen_markedFiveSpectators.measurableSet
  have hvol := isOpen_markedFiveSpectators.measure_pos volume markedFiveSpectators_nonempty
  apply pos_iff_ne_zero.mpr
  intro hz
  change ((volume.withDensity (fun k : Shell 2 => ENNReal.ofReal (onShell k))).withDensity
    (activeTripleWeight 2 (1,0))) S = 0 at hz
  rw [withDensity_apply (activeTripleWeight 2 (1,0)) hS, restrict_withDensity hS _,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_onShell 2)
      (measurable_activeTripleWeight 2 (1,0))] at hz
  have hzero := (setLIntegral_eq_zero_iff hS ((measurable_onShell 2).mul
    (measurable_activeTripleWeight 2 (1,0)))).mp hz
  have hfalse : ∀ᵐ k ∂(volume : Measure (Shell 2)).restrict S, False := by
    filter_upwards [(ae_restrict_iff' hS).mpr hzero, ae_restrict_mem hS] with k hk hmem
    exact (orderedTripleTwoSpectatorDensity_pos (markedFiveSpectators_subset hmem)).ne' hk
  exact hvol.ne' (by
    have hnull := ae_iff.mp hfalse
    simpa [Measure.restrict_apply MeasurableSet.univ] using hnull)

/-- The length chamber in either cut where all active momenta have a lower margin. -/
def markedFiveLengths (b : Bool) : Set (sortedTriplePieceLengths b) :=
  {d | ∀ i : Fin 3, (3/20 : ℝ) < d.val i}

theorem measurableSet_markedFiveLengths (b : Bool) : MeasurableSet (markedFiveLengths b) := by
  rw [show markedFiveLengths b = ⋂ i : Fin 3,
      (fun d : sortedTriplePieceLengths b => d.val i) ⁻¹' Ioi (3/20 : ℝ) from by
    ext d
    simp [markedFiveLengths]]
  exact MeasurableSet.iInter fun i => measurableSet_Ioi.preimage
    ((measurable_pi_apply i).comp measurable_subtype_coe)

private theorem markedFiveRestPatch_pos (b : Bool) :
    0 < occupationRestMeasure 1 {q : Shell 3 | q ∈ sortedTriplePiece b ∧
      ∀ i : Fin 3, (3/20 : ℝ) < ‖q i‖} := by
  let minLeg : Set (Shell 3) := {q | ∀ i : Fin 3, (3/20 : ℝ) < ‖q i‖}
  have ho : IsOpen minLeg := by
    convert isOpen_iInter_of_finite
      (fun i : Fin 3 => isOpen_lt (continuous_const : Continuous (fun _ : Shell 3 => (3/20 : ℝ))) (continuous_apply i).norm) using 1
    ext q
    simp [minLeg]
  cases b
  · let U := minLeg ∩ {q : Shell 3 | ‖q 0‖ < (1/5 : ℝ)}
    let z : Space3 × Angle := ((2/5 : ℝ) • sampleAxis, sampleAngle)
    have hU : IsOpen U := ho.inter (isOpen_lt (continuous_apply 0).norm continuous_const)
    have hpos : 0 < occupationRestMeasure 1 U := by
      apply occupationRestMeasure_one_pos_of_open hU
        (z := z) (sampleLastLeg_mem _ (by norm_num) (by norm_num))
      obtain ⟨h₀, h₁, h₂⟩ := sampleEnergies (2/5) (by norm_num) (by norm_num)
      constructor
      · intro i
        fin_cases i <;> norm_num [z, h₀, h₁, h₂]
      · change ‖triplePairCoordinates z 0‖ < 1/5
        norm_num [z, h₀]
    apply tripleSortedCut_pos hpos
    filter_upwards [ae_tripleFrameDomain, ae_occupationRestMeasure_total 1] with q hq ht h
    let σ := tripleSort q
    have hsorted := tripleSort_strict hq.1
    have hsmall : ¬ q ∘ σ ∈ balancedSortedTriplePatch := by
      intro hp
      have hz := hp.2 (σ.symm 0)
      have h₀ : ‖q 0‖ < (1/5 : ℝ) := h.2
      simp only [comp_apply, Equiv.apply_symm_apply] at hz
      exact (not_lt_of_ge h₀.le) hz
    exact ⟨⟨⟨⟨tripleFrameDomain_rotate_perm hq rotationIdentity σ, hsorted⟩,
      (total_perm σ q).trans ht⟩, hsmall⟩, fun i => h.1 (σ i)⟩
  · apply lt_of_lt_of_le occupationRestMeasure_balancedSorted_regular_pos
    apply measure_mono_ae
    filter_upwards [ae_occupationRestMeasure_total 1] with q ht h
    have hp : q ∈ balancedSortedTriplePatch := h.2
    exact ⟨⟨⟨⟨h.1, hp.1⟩, ht⟩, hp⟩, fun i => (by norm_num : (3/20 : ℝ) < 1/5).trans (hp.2 i)⟩

theorem markedFiveLengths_pos (b : Bool) : 0 < sortedTriplePieceLengthMeasure b (markedFiveLengths b) := by
  let S : Set (Fin 3 → ℝ) := ⋂ i : Fin 3, (fun d => d i) ⁻¹' Ioi (3/20 : ℝ)
  have hS : MeasurableSet S :=
    MeasurableSet.iInter fun i => measurableSet_Ioi.preimage (measurable_pi_apply i)
  have h := congrArg (fun μ : Measure (Fin 3 → ℝ) => μ S) (sortedTriplePieceLengthMeasure_map b)
  rw [Measure.map_apply measurable_subtype_coe hS,
    Measure.map_apply (Measurable.of_eval fun i => (continuous_apply i).norm.measurable) hS,
    Measure.restrict_apply ((Measurable.of_eval fun i => (continuous_apply i).norm.measurable) hS)] at h
  have h₁ : (Subtype.val : sortedTriplePieceLengths b → (Fin 3 → ℝ)) ⁻¹' S = markedFiveLengths b := by
    ext d
    simp [S, markedFiveLengths]
  have h₂ : (fun q : Shell 3 => fun i : Fin 3 => ‖q i‖) ⁻¹' S ∩ sortedTriplePiece b =
      {q : Shell 3 | q ∈ sortedTriplePiece b ∧ ∀ i : Fin 3, (3/20 : ℝ) < ‖q i‖} := by
    ext q
    simp [S, and_comm]
  rw [h₁, h₂] at h
  exact h.symm ▸ markedFiveRestPatch_pos b

theorem exists_markedFiveLength_windows (b : Bool) :
    ∃ s : ℕ → Set (sortedTriplePieceLengths b), (∀ j, MeasurableSet (s j)) ∧
      (∀ j, 0 < sortedTriplePieceLengthMeasure b (s j)) ∧
      (∀ j, s j ⊆ markedFiveLengths b) ∧ Pairwise (Disjoint on s) := by
  let _ := sortedTriplePieceLengthMeasure_nullSingleton b
  let μ := sortedTriplePieceLengthMeasure b
  let S := markedFiveLengths b
  have hS := measurableSet_markedFiveLengths b
  have hpos : 0 < (μ.restrict S) univ := by
    rw [Measure.restrict_apply_univ]
    exact markedFiveLengths_pos b
  obtain ⟨s, hs, hp, hd⟩ := exists_disjoint_positive_windows (μ.restrict S) hpos
  refine ⟨fun j => s j ∩ S, fun j => (hs j).inter hS, ?_,
    fun _ => inter_subset_right, fun i j hij => (hd hij).mono inter_subset_left inter_subset_left⟩
  intro j
  rw [← Measure.restrict_apply (hs j)]
  exact hp j

private theorem markedResidual_margin {k : Shell 2} (hk : k ∈ markedFiveSpectators) :
    (4/5 : ℝ) < (((1,0) : Four) - total k).1 - ‖(((1,0) : Four) - total k).2‖ := by
  simp only [Prod.fst_sub, Prod.snd_sub, total, nullVec, Fin.sum_univ_two, Prod.fst_add,
    Prod.snd_add, zero_sub, norm_neg]
  linarith [(hk.1 0).2, (hk.1 1).2, hk.2.2]

private theorem markedResidual_future {k : Shell 2} (hk : k ∈ markedFiveSpectators) :
    ((1,0) : Four) - total k ∈ futureCone := by
  change ‖(((1,0) : Four) - total k).2‖ < (((1,0) : Four) - total k).1
  linarith [markedResidual_margin hk]

private theorem marked_boost_leg {Q : Four} (hQ : Q ∈ futureCone)
    (hm : (4/5 : ℝ) < Q.1 - ‖Q.2‖) {p : Space3} (hp : (3/20 : ℝ) < ‖p‖) :
    (1/10 : ℝ) < ‖(boostTo Q (invariantMass Q • nullVec p)).2‖ := by
  have hmass := invariantMass_pos_of_future Q hQ
  have he : invariantMass Q • nullVec p = nullVec (invariantMass Q • p) := by
    apply Prod.ext
    · simp [nullVec, norm_smul, Real.norm_of_nonneg hmass.le]
    · rfl
  rw [he, ← boostTo_null_energy Q hQ]
  change (1/10 : ℝ) < (Q.1 * ‖invariantMass Q • p‖ +
    ⟪Q.2, invariantMass Q • p⟫_ℝ) / invariantMass Q
  rw [norm_smul, Real.norm_of_nonneg hmass.le, real_inner_smul_right]
  have hform : (Q.1 * (invariantMass Q * ‖p‖) +
        invariantMass Q * ⟪Q.2, p⟫_ℝ) / invariantMass Q =
      Q.1 * ‖p‖ + ⟪Q.2, p⟫_ℝ := by field_simp [hmass.ne']
  rw [hform]
  have hi := (abs_le.mp (abs_real_inner_le_norm Q.2 p)).1
  have hlow : (4/5 : ℝ) * (3/20 : ℝ) < (Q.1 - ‖Q.2‖) * ‖p‖ :=
    mul_lt_mul'' hm hp (by norm_num) (by norm_num)
  linarith [mul_sub ‖p‖ Q.1 ‖Q.2‖]

end QG.Scalar.Scattering.AnnularFrame
