import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameFockRotation

/-! Reflected-mate transport of jointly normalized physical vacancy coefficients. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.Canonical.BindingRanges
open scoped BigOperators ENNReal InnerProductSpace Classical ComplexConjugate Matrix

namespace QG.Scalar.Binding

open private vacancyFrameJoint_map_of_shell_equiv vacancyFrameDensity_transport
  from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyFrameFockRotation

open TopologicalSpace

open private fockWave_ext from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertMap
open private vacancyOrbitMate_support from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertSymmetry

private theorem vacancyFrameHaar_right_preserving (g : VacancySO3) :
    MeasurePreserving (fun q : VacancySO3 => q * g) vacancySO3Haar vacancySO3Haar := by
  let V := Measure.map (fun q : VacancySO3 => q * g) vacancySO3Haar
  let _ : IsFiniteMeasure V := vacancySO3Haar.isFiniteMeasure_map _
  let _ : Measure.IsMulLeftInvariant V := ⟨fun h => by
    have hcomm : (fun q : VacancySO3 => h * q) ∘ (fun q => q * g) =
        (fun q : VacancySO3 => q * g) ∘ (fun q => h * q) := by
      funext q
      exact (mul_assoc h q g).symm
    change Measure.map (h * ·) (Measure.map (· * g) vacancySO3Haar) = _
    rw [Measure.map_map (measurable_const_mul h) (measurable_mul_const g), hcomm,
      ← Measure.map_map (measurable_mul_const g) (measurable_const_mul h),
      (measurePreserving_mul_left vacancySO3Haar h).map_eq]⟩
  let K : PositiveCompacts VacancySO3 := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  have he := Measure.haarMeasure_unique V K
  change V = V Set.univ • vacancySO3Haar at he
  have hV : V Set.univ = 1 := by
    rw [show V = Measure.map (fun q : VacancySO3 => q * g) vacancySO3Haar from rfl,
      Measure.map_apply (measurable_mul_const g) MeasurableSet.univ, preimage_univ,
      vacancySO3Haar_univ]
  rw [hV, one_smul] at he
  exact ⟨measurable_mul_const g, he⟩

/-- Momentum reversal and the right half-turn of the proper frame. -/
def vacancyFrameReflection : VacancyFrameCoordinates ≃ᵐ VacancyFrameCoordinates :=
  ((MeasurableEquiv.refl ℝ).prodCongr
    (LinearIsometryEquiv.neg ℝ (E := Space3)).toHomeomorph.toMeasurableEquiv).prodCongr
    (MeasurableEquiv.mulRight vacancyFrameHalfTurn)

private theorem vacancyFrameReflection_reference_preserving (I : Set ℝ) (hI : MeasurableSet I) :
    MeasurePreserving vacancyFrameReflection (vacancyFrameReference I) (vacancyFrameReference I) := by
  have h := vacancyReflectTotals_measurePreserving.restrict_preimage (vacancyRegion_measurable hI)
  have hPre : vacancyReflectTotals ⁻¹' vacancyRegion I = vacancyRegion I :=
    Set.ext fun z => vacancyReflectTotals_mem_region z
  rw [hPre] at h
  exact h.prod (vacancyFrameHaar_right_preserving vacancyFrameHalfTurn)

private theorem vacancyFrameStrip_reflect {m : ℕ} (c : Constants) (I : Set ℝ)
    (F : VacancyFrameFamily m) (j : ℕ) :
    let P := F.toVacancyOrbitFamily.insertSupport j
    (fun k : Shell (m + 2) => -k) ⁻¹' vacancyFrameStrip c I P.mate =
      vacancyFrameStrip c I P.side := by
  let O := F.toVacancyOrbitFamily
  let P := O.insertSupport j
  have hmate : P.mate = (fun k : Shell (m + 2) => -k) '' P.side :=
    vacancyOrbitMate_support O j
  dsimp only
  ext k
  change (vacancyTotals c (-k) ∈ vacancyRegion I ∧ -k ∈ P.mate) ↔
    (vacancyTotals c k ∈ vacancyRegion I ∧ k ∈ P.side)
  rw [vacancyTotals_neg, vacancyReflectTotals_mem_region, hmate]
  have hk : (-k : Shell (m + 2)) ∈ (fun k => -k) '' P.side ↔ k ∈ P.side := by
    constructor
    · rintro ⟨r, hr, h⟩
      rwa [neg_inj.mp h] at hr
    · exact fun h => ⟨k, h, rfl⟩
  rw [hk]

/-- The reflected mate density is the transported source density on the joint space. -/
theorem VacancyFrameFamily.frameDensity_mate_ae {m : ℕ} (F : VacancyFrameFamily m) (j : ℕ)
    (c : Constants) {I : Set ℝ} (hI : MeasurableSet I) {b : ℝ} (hb : ∀ d ∈ I, d ≤ b) :
    let P := F.toVacancyOrbitFamily.insertSupport j
    (fun z => vacancyFrameDensity c I P.mate (vacancyFrameReflection z)) =ᵐ[vacancyFrameReference I]
      vacancyFrameDensity c I P.side := by
  let P := F.toVacancyOrbitFamily.insertSupport j
  let J := (vacancyShellIsometry (LinearIsometryEquiv.neg ℝ (E := Space3)) (m + 2)).toHomeomorph.toMeasurableEquiv
  dsimp only
  apply vacancyFrameDensity_transport hb vacancyFrameReflection (vacancyFrameReflection_reference_preserving I hI)
  exact vacancyFrameJoint_map_of_shell_equiv vacancyFrameReflection J
    (vacancyFrameStrip_measurable c hI P.sideMeasured)
    (vacancyShellIsometry_measurePreserving (LinearIsometryEquiv.neg ℝ (E := Space3)) (m + 2))
    (vacancyFrameStrip_reflect c I F j)
    (fun k hk => vacancyFrameCoordinates_neg c (F.insertSupport_framed j (Or.inl hk.2)))

/-- The mate coefficient is complex conjugation after inverse joint reflection. -/
def vacancyFrameCoefficientMate {I : Set ℝ} (hI : MeasurableSet I) (f : VacancyFrameL2 I) :
    VacancyFrameL2 I :=
  (((Lp.memLp f).comp_measurePreserving
    (vacancyFrameReflection_reference_preserving I hI).symm).star).toLp
      (star (f ∘ vacancyFrameReflection.symm))

private theorem vacancyFrameCoefficientMate_ae {I : Set ℝ} (hI : MeasurableSet I)
    (f : VacancyFrameL2 I) :
    vacancyFrameCoefficientMate hI f =ᵐ[vacancyFrameReference I] star (f ∘ vacancyFrameReflection.symm) :=
  MemLp.coeFn_toLp _

private theorem vacancyFrameNormalize_reflect {m : ℕ} (c : Constants) {I : Set ℝ}
    {S T : Set (Shell (m + 2))} (f : VacancyFrameCoordinates → ℂ) (z : VacancyFrameCoordinates)
    (h : vacancyFrameDensity c I T (vacancyFrameReflection z) = vacancyFrameDensity c I S z) :
    vacancyFrameNormalize c I T (star (f ∘ vacancyFrameReflection.symm))
        (vacancyFrameReflection z) =
      conj (vacancyFrameNormalize c I S f z) := by
  have hf : star (f ∘ vacancyFrameReflection.symm) (vacancyFrameReflection z) = conj (f z) := by
    change conj (f (vacancyFrameReflection.symm (vacancyFrameReflection z))) = _
    rw [vacancyFrameReflection.symm_apply_apply]
  unfold vacancyFrameNormalize
  rw [hf, h, map_mul, Complex.conj_ofReal]

private theorem VacancyFrameFamily.frameWave_mate_ae {m : ℕ} (F : VacancyFrameFamily m) (j : ℕ)
    (c : Constants) {I : Set ℝ} (hI : MeasurableSet I) {b : ℝ} (hb : ∀ d ∈ I, d ≤ b)
    (f : VacancyFrameL2 I) :
    let P := F.toVacancyOrbitFamily.insertSupport j
    (fun k => vacancyFrameWave c I P.mate (vacancyFrameCoefficientMate hI f) (-k))
      =ᵐ[volume] fun k => conj (vacancyFrameWave c I P.side f k) := by
  let P := F.toVacancyOrbitFamily.insertSupport j
  let T := vacancyFrameStrip c I P.side
  let U := vacancyFrameStrip c I P.mate
  let K := vacancyFrameCoordinates (m := m) c
  let e := vacancyFrameReflection
  have hACs := (F.frameJoint_mutualAC j c hI (Or.inl rfl : P.side = P.side ∨ P.side = P.mate)).1
  have hACm := (F.frameJoint_mutualAC j c hI (Or.inr rfl : P.mate = P.side ∨ P.mate = P.mate)).1
  have hT := vacancyFrameStrip_measurable c hI P.sideMeasured
  have hK : Measurable K := vacancyFrameCoordinates_measurable c
  have hd := hACs.ae_eq (F.frameDensity_mate_ae j c hI hb)
  have hDensity : ∀ᵐ k ∂volume.restrict T, vacancyFrameDensity c I P.mate (e (K k)) =
      vacancyFrameDensity c I P.side (K k) :=
    (Measure.tendsto_ae_map hK.aemeasurable).eventually hd
  have hrep := vacancyFrameWave_congr_ae c hI P.mateMeasured hACm (vacancyFrameCoefficientMate_ae hI f)
  have hneg : MeasurePreserving (fun k : Shell (m + 2) => -k) (volume : Measure (Shell (m + 2))) volume :=
    vacancyShellIsometry_measurePreserving (LinearIsometryEquiv.neg ℝ (E := Space3)) (m + 2)
  let f' : VacancyFrameCoordinates → ℂ := star (f ∘ e.symm)
  have hrep' : ∀ᵐ k ∂(volume : Measure (Shell (m + 2))),
      vacancyFrameWave c I P.mate (vacancyFrameCoefficientMate hI f) (-k) =
        vacancyFrameWave c I P.mate f' (-k) :=
    hneg.quasiMeasurePreserving.ae hrep
  have hpre : (fun k : Shell (m + 2) => -k) ⁻¹' U = T := vacancyFrameStrip_reflect c I F j
  rw [ae_restrict_iff' hT] at hDensity
  dsimp only
  filter_upwards [hDensity, hrep'] with k hD hF
  refine hF.trans ?_
  have hTk : -k ∈ U ↔ k ∈ T := Set.ext_iff.mp hpre k
  by_cases hk : k ∈ T
  · have hco : K (-k) = e (K k) := vacancyFrameCoordinates_neg c (F.insertSupport_framed j (Or.inl hk.2))
    change U.indicator (vacancyFrameNormalize c I P.mate (star (f ∘ e.symm)) ∘ K) (-k) =
      conj (T.indicator (vacancyFrameNormalize c I P.side f ∘ K) k)
    rw [indicator_of_mem (hTk.mpr hk), indicator_of_mem hk, Function.comp_apply,
      Function.comp_apply, hco]
    exact vacancyFrameNormalize_reflect c f (K k) (hD hk)
  · change U.indicator (vacancyFrameNormalize c I P.mate (star (f ∘ e.symm)) ∘ K) (-k) =
      conj (T.indicator (vacancyFrameNormalize c I P.side f ∘ K) k)
    rw [indicator_of_notMem (fun h => hk (hTk.mp h)), indicator_of_notMem hk, map_zero]

/-- The physical Fock mate maps the source side to the reflected side with the transported joint coefficient. -/
theorem VacancyFrameFamily.frameFockInsert_mate {m : ℕ} (F : VacancyFrameFamily m) (j : ℕ)
    {c : Constants} (x : Realized c) {I : Set ℝ} (hI : MeasurableSet I)
    {b : ℝ} (hb : ∀ d ∈ I, d ≤ b) (f : VacancyFrameL2 I) :
    let P := F.toVacancyOrbitFamily.insertSupport j
    x.θ.boundary.symmetry.mate (F.frameFockInsert j x hI hb
      (Or.inl rfl : P.side = P.side ∨ P.side = P.mate) f) =
      F.frameFockInsert j x hI hb (Or.inr rfl : P.mate = P.side ∨ P.mate = P.mate)
        (vacancyFrameCoefficientMate hI f) := by
  let P := F.toVacancyOrbitFamily.insertSupport j
  let T := x.θ.boundary.symmetry
  let hSide : P.side = P.side ∨ P.side = P.mate := Or.inl rfl
  let hMate : P.mate = P.side ∨ P.mate = P.mate := Or.inr rfl
  let g := vacancyFrameCoefficientMate hI f
  change T.mate (F.frameFockInsert j x hI hb hSide f) = F.frameFockInsert j x hI hb hMate g
  apply fockWave_ext x.F
  intro n
  have hm := vacancyFock_wave_mate x.F T (F.frameFockInsert j x hI hb hSide f) n
  by_cases hn : n = m + 2
  · subst n
    have H := hm.trans (QG.Boson.mateSector_congr (F.frameFockInsert_wave j x hI hb hSide f))
    have hneg : MeasurePreserving (fun k : Shell (m + 2) => -k) (volume : Measure (Shell (m + 2))) volume :=
      vacancyShellIsometry_measurePreserving (LinearIsometryEquiv.neg ℝ (E := Space3)) (m + 2)
    have hflip := hneg.quasiMeasurePreserving.ae (F.frameWave_mate_ae j c hI hb f)
    filter_upwards [H, F.frameFockInsert_wave j x hI hb hMate g, hflip] with k hw hv h
    rw [hw, hv]
    funext σ
    change conj (vacancyScalarSector (vacancyFrameWave c I P.side f) (-k) σ) =
      vacancyScalarSector (vacancyFrameWave c I P.mate g) k σ
    change vacancyFrameWave c I P.mate g (-(-k)) = conj (vacancyFrameWave c I P.side f (-k)) at h
    rw [neg_neg] at h
    change conj (if σ = vacancyScalarSpin (m + 2) then vacancyFrameWave c I P.side f (-k) else 0) =
      if σ = vacancyScalarSpin (m + 2) then vacancyFrameWave c I P.mate g k else 0
    by_cases hσ : σ = vacancyScalarSpin (m + 2)
    · rw [ite_eq_left hσ, ite_eq_left hσ]
      exact h.symm
    · rw [ite_eq_right hσ, ite_eq_right hσ, map_zero]
  · have H := hm.trans (QG.Boson.mateSector_congr (F.frameFockInsert_other j x hI hb hSide f n hn))
    filter_upwards [H, F.frameFockInsert_other j x hI hb hMate g n hn] with k hw hv
    rw [hw, hv]
    funext σ
    exact map_zero (starRingEnd ℂ)

private theorem vacancyFrameHalfTurn_mul_self :
    vacancyFrameHalfTurn * vacancyFrameHalfTurn = 1 := by
  apply Subtype.ext
  change Matrix.diagonal (![(-1 : ℝ), -1, 1] : Fin 3 → ℝ) *
    Matrix.diagonal (![(-1 : ℝ), -1, 1] : Fin 3 → ℝ) = 1
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> norm_num

theorem vacancyFrameReflection_involutive : Function.Involutive vacancyFrameReflection := by
  intro z
  rcases z with ⟨⟨d, p⟩, q⟩
  change ((d, -(-p)), (q * vacancyFrameHalfTurn) * vacancyFrameHalfTurn) = ((d, p), q)
  rw [neg_neg, mul_assoc, vacancyFrameHalfTurn_mul_self, mul_one]

theorem vacancyFrameCoefficientMate_involutive {I : Set ℝ} (hI : MeasurableSet I) :
    Function.Involutive (vacancyFrameCoefficientMate hI) := by
  intro f
  let e := vacancyFrameReflection
  have hinv (z : VacancyFrameCoordinates) : e.symm (e.symm z) = z := by
    apply e.injective
    rw [e.apply_symm_apply]
    apply e.injective
    rw [e.apply_symm_apply]
    exact (vacancyFrameReflection_involutive z).symm
  have hPres := (vacancyFrameReflection_reference_preserving I hI).symm
  apply Lp.ext
  filter_upwards [vacancyFrameCoefficientMate_ae hI (vacancyFrameCoefficientMate hI f),
    hPres.quasiMeasurePreserving.ae (vacancyFrameCoefficientMate_ae hI f)] with z hleft hright
  change vacancyFrameCoefficientMate hI (vacancyFrameCoefficientMate hI f) z =
    conj (vacancyFrameCoefficientMate hI f (e.symm z)) at hleft
  change vacancyFrameCoefficientMate hI f (e.symm z) = conj (f (e.symm (e.symm z))) at hright
  rw [hleft, hright, hinv, starRingEnd_self_apply]

/-- The coefficient mate reflects the momentum argument of an exact measurable total cut. -/
theorem vacancyFrameCoefficientMate_cut {I : Set ℝ} (hI : MeasurableSet I)
    {A : Set VacancyTotals} (hA : MeasurableSet A) (f : VacancyFrameL2 I) :
    vacancyFrameCoefficientMate hI (vacancyFrameCoefficientCut hA f) =
      vacancyFrameCoefficientCut (vacancyReflectTotals_measurePreserving.measurable hA)
        (vacancyFrameCoefficientMate hI f) := by
  let e := vacancyFrameReflection
  let hR := vacancyReflectTotals_measurePreserving.measurable hA
  have he (z : VacancyFrameCoordinates) : e.symm z = e z := by
    have h := e.symm_apply_apply (e z)
    change e.symm (e (e z)) = e z at h
    rw [vacancyFrameReflection_involutive z] at h
    exact h
  have hPres := (vacancyFrameReflection_reference_preserving I hI).symm
  have hpull := hPres.quasiMeasurePreserving.ae (vacancyFrameCoefficientCut_ae hA f)
  apply Lp.ext
  filter_upwards [vacancyFrameCoefficientMate_ae hI (vacancyFrameCoefficientCut hA f),
    vacancyFrameCoefficientCut_ae hR (vacancyFrameCoefficientMate hI f),
    vacancyFrameCoefficientMate_ae hI f, hpull] with z hleft hright hmate hcut
  change vacancyFrameCoefficientMate hI (vacancyFrameCoefficientCut hA f) z =
    conj (vacancyFrameCoefficientCut hA f (e.symm z)) at hleft
  change vacancyFrameCoefficientCut hA f (e.symm z) =
    (Prod.fst ⁻¹' A).indicator f (e.symm z) at hcut
  change vacancyFrameCoefficientMate hI f z = conj (f (e.symm z)) at hmate
  have hz : e.symm z ∈ Prod.fst ⁻¹' A ↔ z ∈ Prod.fst ⁻¹' (vacancyReflectTotals ⁻¹' A) := by
    rw [he]
    rfl
  rw [hleft, hright, hcut]
  by_cases hzA : e.symm z ∈ Prod.fst ⁻¹' A
  · rw [indicator_of_mem hzA, indicator_of_mem (hz.mp hzA), hmate]
  · rw [indicator_of_notMem hzA, indicator_of_notMem (fun hzR => hzA (hz.mpr hzR)), map_zero]

/-- Applying the same coefficient conjugation to the reflected side recovers the source side. -/
theorem VacancyFrameFamily.frameFockInsert_mate_reverse {m : ℕ} (F : VacancyFrameFamily m) (j : ℕ)
    {c : Constants} (x : Realized c) {I : Set ℝ} (hI : MeasurableSet I)
    {b : ℝ} (hb : ∀ d ∈ I, d ≤ b) (f : VacancyFrameL2 I) :
    let P := F.toVacancyOrbitFamily.insertSupport j
    x.θ.boundary.symmetry.mate (F.frameFockInsert j x hI hb
      (Or.inr rfl : P.mate = P.side ∨ P.mate = P.mate) f) =
      F.frameFockInsert j x hI hb (Or.inl rfl : P.side = P.side ∨ P.side = P.mate)
        (vacancyFrameCoefficientMate hI f) := by
  have h := congrArg x.θ.boundary.symmetry.mate
    (F.frameFockInsert_mate j x hI hb (vacancyFrameCoefficientMate hI f))
  rw [x.θ.boundary.symmetry.involutive, vacancyFrameCoefficientMate_involutive hI f] at h
  exact h.symm

end QG.Scalar.Binding
