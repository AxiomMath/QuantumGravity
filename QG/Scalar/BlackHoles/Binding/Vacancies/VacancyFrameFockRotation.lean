import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameFock
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation

/-! Exact rotation transport for the joint physical frame. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.Canonical.BindingRanges
open scoped BigOperators ENNReal InnerProductSpace Classical

namespace QG.Scalar.Binding

open private vacancyFrameSide_properties from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameFock

open private VacancyFrameFamily.insertSide_rotation VacancyFrameFamily.insertMate_rotation
  from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameHaar
open private vacancyFock_boost_singleScalar from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation

/-- Simultaneously rotate physical momentum and the proper frame coordinate. -/
def vacancyFrameRotation (R : VacancyRotation) : VacancyFrameCoordinates ≃ᵐ VacancyFrameCoordinates :=
  ((MeasurableEquiv.refl ℝ).prodCongr R.val.toHomeomorph.toMeasurableEquiv).prodCongr
    (MeasurableEquiv.mulLeft (vacancySpatialRotationMatrix R))

private theorem vacancyFrameRotation_reference_preserving (I : Set ℝ) (hI : MeasurableSet I)
    (R : VacancyRotation) :
    MeasurePreserving (vacancyFrameRotation R) (vacancyFrameReference I) (vacancyFrameReference I) := by
  have hPre : vacancyIsometryTotals R.val ⁻¹' vacancyRegion I = vacancyRegion I := by
    ext z
    simp [vacancyIsometryTotals, vacancyRegion]
  have h := (vacancyIsometryTotals_measurePreserving R.val).restrict_preimage (vacancyRegion_measurable hI)
  rw [hPre] at h
  exact h.prod (measurePreserving_mul_left vacancySO3Haar (vacancySpatialRotationMatrix R))

private theorem vacancyFrameJoint_map_of_shell_equiv {m : ℕ} {c : Constants} {I : Set ℝ}
    {S T : Set (Shell (m + 2))} (e : VacancyFrameCoordinates ≃ᵐ VacancyFrameCoordinates)
    (J : Shell (m + 2) ≃ᵐ Shell (m + 2))
    (hS : MeasurableSet (vacancyFrameStrip c I S))
    (hJ : MeasurePreserving J (volume : Measure (Shell (m + 2))) volume)
    (hpre : J ⁻¹' vacancyFrameStrip c I T = vacancyFrameStrip c I S)
    (hco : ∀ k ∈ vacancyFrameStrip c I S, vacancyFrameCoordinates c (J k) =
      e (vacancyFrameCoordinates c k)) :
    Measure.map e (vacancyFrameJoint c I S) = vacancyFrameJoint c I T := by
  let P := vacancyFrameCoordinates (m := m) c
  have hP : Measurable P := vacancyFrameCoordinates_measurable c
  have hEq : e ∘ P =ᵐ[volume.restrict (vacancyFrameStrip c I S)] P ∘ J :=
    (ae_restrict_mem hS).mono fun k hk => (hco k hk).symm
  have hrestrict : Measure.map J (volume.restrict (vacancyFrameStrip c I S)) =
      volume.restrict (vacancyFrameStrip c I T) := by
    rw [← hpre, ← J.restrict_map, hJ.map_eq]
  unfold vacancyFrameJoint
  change Measure.map e (Measure.map P (volume.restrict (vacancyFrameStrip c I S))) =
    Measure.map P (volume.restrict (vacancyFrameStrip c I T))
  rw [Measure.map_map e.measurable hP, Measure.map_congr hEq, ← Measure.map_map hP J.measurable, hrestrict]

private theorem vacancyFrameDensity_transport {m : ℕ} {c : Constants} {I : Set ℝ}
    {b : ℝ} (hb : ∀ d ∈ I, d ≤ b) {S T : Set (Shell (m + 2))}
    (e : VacancyFrameCoordinates ≃ᵐ VacancyFrameCoordinates)
    (href : MeasurePreserving e (vacancyFrameReference I) (vacancyFrameReference I))
    (hmap : Measure.map e (vacancyFrameJoint c I S) = vacancyFrameJoint c I T) :
    (fun z => vacancyFrameDensity c I T (e z)) =ᵐ[vacancyFrameReference I] vacancyFrameDensity c I S := by
  let _ := vacancyFrameJoint_isFinite c hb S
  have h := e.measurableEmbedding.rnDeriv_map (vacancyFrameJoint c I S) (vacancyFrameReference I)
  rw [href.map_eq, hmap] at h
  exact h

private theorem vacancyFrameStrip_rotate {m : ℕ} {c : Constants} (F : VacancyFrameFamily m) (j : ℕ)
    (I : Set ℝ) {S : Set (Shell (m + 2))}
    (hside : S = (F.toVacancyOrbitFamily.insertSupport j).side ∨
      S = (F.toVacancyOrbitFamily.insertSupport j).mate) (R : VacancyRotation) :
    vacancyShellIsometry R.val (m + 2) ⁻¹' vacancyFrameStrip c I S = vacancyFrameStrip c I S := by
  have hs : vacancyShellIsometry R.val (m + 2) ⁻¹' S = S :=
    hside.elim (fun h => h ▸ VacancyFrameFamily.insertSide_rotation F j R) (fun h => h ▸ VacancyFrameFamily.insertMate_rotation F j R)
  ext k
  change (vacancyTotals c (vacancyShellIsometry R.val (m + 2) k) ∈ vacancyRegion I ∧
    k ∈ vacancyShellIsometry R.val (m + 2) ⁻¹' S) ↔ (vacancyTotals c k ∈ vacancyRegion I ∧ k ∈ S)
  rw [vacancyTotals_isometry, hs]
  simp [vacancyIsometryTotals, vacancyRegion]

/-- The joint Radon–Nikodym density is invariant under simultaneous spatial rotations. -/
theorem VacancyFrameFamily.frameDensity_rotate_ae {m : ℕ} (F : VacancyFrameFamily m) (j : ℕ)
    (c : Constants) {I : Set ℝ} (hI : MeasurableSet I) {b : ℝ} (hb : ∀ d ∈ I, d ≤ b)
    {S : Set (Shell (m + 2))}
    (hside : S = (F.toVacancyOrbitFamily.insertSupport j).side ∨
      S = (F.toVacancyOrbitFamily.insertSupport j).mate) (R : VacancyRotation) :
    (fun z => vacancyFrameDensity c I S (vacancyFrameRotation R z)) =ᵐ[vacancyFrameReference I]
      vacancyFrameDensity c I S := by
  obtain ⟨hS, hSframe, _⟩ := vacancyFrameSide_properties F j hside
  let J := (vacancyShellIsometry R.val (m + 2)).toHomeomorph.toMeasurableEquiv
  apply vacancyFrameDensity_transport hb (vacancyFrameRotation R) (vacancyFrameRotation_reference_preserving I hI R)
  exact vacancyFrameJoint_map_of_shell_equiv _ J (vacancyFrameStrip_measurable c hI hS)
    (vacancyShellIsometry_measurePreserving R.val (m + 2)) (vacancyFrameStrip_rotate F j I hside R)
    (fun k hk => vacancyFrameCoordinates_rotate c (hSframe hk.2) R)

/-- Rotate coefficients by inverse pullback in their actual moving reference space. -/
def vacancyFrameCoefficientRotation {I : Set ℝ} (hI : MeasurableSet I) (R : VacancyRotation) :
    VacancyFrameL2 I →ₗᵢ[ℂ] VacancyFrameL2 I :=
  Lp.compMeasurePreservingₗᵢ ℂ (vacancyFrameRotation R).symm
    ((vacancyFrameRotation_reference_preserving I hI R).symm)

private theorem vacancyFrameCoefficientRotation_ae {I : Set ℝ} (hI : MeasurableSet I)
    (R : VacancyRotation) (f : VacancyFrameL2 I) :
    vacancyFrameCoefficientRotation hI R f =ᵐ[vacancyFrameReference I]
      f ∘ (vacancyFrameRotation R).symm :=
  Lp.coeFn_compMeasurePreserving f _

private theorem VacancyFrameFamily.frameWave_rotation_ae {m : ℕ} (F : VacancyFrameFamily m) (j : ℕ)
    (c : Constants) {I : Set ℝ} (hI : MeasurableSet I) {b : ℝ} (hb : ∀ d ∈ I, d ≤ b)
    {S : Set (Shell (m + 2))}
    (hside : S = (F.toVacancyOrbitFamily.insertSupport j).side ∨
      S = (F.toVacancyOrbitFamily.insertSupport j).mate) (R : VacancyRotation)
    (f : VacancyFrameL2 I) :
    (fun k => vacancyFrameWave c I S (vacancyFrameCoefficientRotation hI R f)
        (vacancyShellIsometry R.val (m + 2) k)) =ᵐ[volume] vacancyFrameWave c I S f := by
  obtain ⟨hS, hSframe, _⟩ := vacancyFrameSide_properties F j hside
  have hAC := (F.frameJoint_mutualAC j c hI hside).1
  let J := vacancyShellIsometry R.val (m + 2)
  let P := vacancyFrameCoordinates (m := m) c
  let T := vacancyFrameStrip c I S
  let e := vacancyFrameRotation R
  have hP : Measurable P := vacancyFrameCoordinates_measurable c
  have hT : MeasurableSet T := vacancyFrameStrip_measurable c hI hS
  have hpre : J ⁻¹' T = T := vacancyFrameStrip_rotate F j I hside R
  have hd := hAC.ae_eq (F.frameDensity_rotate_ae j c hI hb hside R)
  have hDensity : ∀ᵐ k ∂volume.restrict T, vacancyFrameDensity c I S (e (P k)) =
      vacancyFrameDensity c I S (P k) :=
    (Measure.tendsto_ae_map hP.aemeasurable).eventually hd
  have hrepr := vacancyFrameWave_congr_ae c hI hS hAC (vacancyFrameCoefficientRotation_ae hI R f)
  have hrepr' := (vacancyShellIsometry_measurePreserving R.val (m + 2)).quasiMeasurePreserving.ae hrepr
  rw [ae_restrict_iff' hT] at hDensity
  filter_upwards [hDensity, hrepr'] with k hD hF
  change vacancyFrameWave c I S (vacancyFrameCoefficientRotation hI R f) (J k) =
    vacancyFrameWave c I S f k
  rw [hF]
  have hTk : J k ∈ T ↔ k ∈ T := show k ∈ J ⁻¹' T ↔ k ∈ T by rw [hpre]
  by_cases hk : k ∈ T
  · have hco : P (J k) = e (P k) := vacancyFrameCoordinates_rotate c (hSframe hk.2) R
    change T.indicator (vacancyFrameNormalize c I S (f ∘ e.symm) ∘ P) (J k) =
      T.indicator (vacancyFrameNormalize c I S f ∘ P) k
    rw [indicator_of_mem (hTk.mpr hk), indicator_of_mem hk, Function.comp_apply,
      Function.comp_apply, hco]
    simp only [vacancyFrameNormalize, Function.comp_apply, e.symm_apply_apply, hD hk]
  · change T.indicator (vacancyFrameNormalize c I S (f ∘ e.symm) ∘ P) (J k) =
      T.indicator (vacancyFrameNormalize c I S f ∘ P) k
    rw [indicator_of_notMem (fun h => hk (hTk.mp h)), indicator_of_notMem hk]

/-- The actual rest-stabilizer Fock rotation intertwines the joint coefficient rotation. -/
theorem VacancyFrameFamily.frameFockInsert_rotation {m : ℕ} (F : VacancyFrameFamily m) (j : ℕ)
    {c : Constants} (x : Realized c) {I : Set ℝ} (hI : MeasurableSet I)
    {b : ℝ} (hb : ∀ d ∈ I, d ≤ b) {S : Set (Shell (m + 2))}
    (hside : S = (F.toVacancyOrbitFamily.insertSupport j).side ∨
      S = (F.toVacancyOrbitFamily.insertSupport j).mate)
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (f : VacancyFrameL2 I) :
    x.F.boost A (F.frameFockInsert j x hI hb hside f) = F.frameFockInsert j x hI hb hside
      (vacancyFrameCoefficientRotation hI (vacancyLorentzRotation A hA) f) :=
  vacancyFock_boost_singleScalar x.F A hA
    (F.frameFockInsert_wave j x hI hb hside f)
    (F.frameFockInsert_wave j x hI hb hside _)
    (F.frameFockInsert_other j x hI hb hside f)
    (F.frameFockInsert_other j x hI hb hside _)
    (F.frameWave_rotation_ae j c hI hb hside (vacancyLorentzRotation A hA) f)

end QG.Scalar.Binding
