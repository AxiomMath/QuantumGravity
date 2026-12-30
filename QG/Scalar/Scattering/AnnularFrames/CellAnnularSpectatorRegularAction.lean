import QG.Scalar.Scattering.AnnularFrames.CellAnnularSpectatorRegularCopies

/-! The scalar regular classes under physical rotations and momentum return. -/

noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel QG.Scalar.Binding Canonical.LogMass

open private activeTripleWeight measurable_activeTripleWeight
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularOrderedTripleSpectators
open private measurable_onShell from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalCoarea
open private reserveRotateFour reserve_total_rotate reserve_mass_rotate
  from QG.Scalar.Scattering.Reserves.ReserveHalfRotation
open private scalarPair scalarMultiplicityWindow rawScalarWindow scalarWindowValue
  multiplicityRegularCopy ae_multiplicityRegularCopy multiplicityRegularCopy_orthogonal
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularSpectatorRegularCopies
open private halfTurn_sq from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleSpinChart

local instance : MeasurableSpace Component := ⊤
local instance : MeasurableSingletonClass Component := ⟨fun _ => trivial⟩
local instance : IsFiniteMeasure tripleLabelMeasure :=
  ⟨tripleLabelMeasure_univ.trans_lt (by norm_num)⟩

private theorem measurePreserving_withDensity_invariant {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {R : α → α} (hR : MeasurePreserving R μ μ) {w : α → ℝ≥0∞}
    (hw : Measurable w) (hinv : ∀ k, w (R k) = w k) :
    MeasurePreserving R (μ.withDensity w) (μ.withDensity w) := by
  refine ⟨hR.measurable, ?_⟩
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF hR.measurable]
  have hFR : Measurable (fun k => F (R k)) := hF.comp hR.measurable
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hFR, lintegral_withDensity_eq_lintegral_mul _ hw hF]
  have h := hR.lintegral_comp (hw.mul hF)
  simpa only [Pi.mul_apply, hinv] using h

theorem orderedTripleSpectatorMomentumMeasure_orthogonal (n : ℕ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) :
    MeasurePreserving (fun k : Shell n => R ∘ k)
      (orderedTripleSpectatorMomentumMeasure n (1,0)) (orderedTripleSpectatorMomentumMeasure n (1,0)) := by
  have hR : MeasurePreserving (fun k : Shell n => R ∘ k) volume volume :=
    volume_preserving_pi (fun _ : Fin n => LinearIsometryEquiv.measurePreserving R)
  have hleg : ∀ k : Shell n, ENNReal.ofReal (onShell (R ∘ k)) = ENNReal.ofReal (onShell k) := by
    intro k
    simp [onShell, legMeasure]
  have h := measurePreserving_withDensity_invariant hR (measurable_onShell n) hleg
  refine measurePreserving_withDensity_invariant h (measurable_activeTripleWeight n (1,0)) ?_
  intro k
  have he : ((1,0) : Four) - total (R ∘ k) = reserveRotateFour R (((1,0) : Four) - total k) := by
    rw [reserve_total_rotate]
    simp [reserveRotateFour]
  have hcone (P : Four) : reserveRotateFour R P ∈ futureCone ↔ P ∈ futureCone := by
    change ‖R P.2‖ < P.1 ↔ ‖P.2‖ < P.1
    rw [R.norm_map]
  simp only [activeTripleWeight, he, Set.indicator_apply, hcone, restFibreWeight, reserve_mass_rotate]

private def orderedTripleSpinAction (b : Bool) (n : ℕ) (R : Space3 → Space3)
    (G : VacancySO3 → VacancySO3) : OrderedTripleSpinCoordinates b n → OrderedTripleSpinCoordinates b n :=
  Prod.map (Prod.map (fun k => R ∘ k) (Prod.map (Prod.map G id) id)) id

private theorem orderedTripleSpinAction_measurePreserving (b : Bool) (n : ℕ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (G : VacancySO3 → VacancySO3)
    (hG : MeasurePreserving G vacancySO3Haar vacancySO3Haar) :
    MeasurePreserving (orderedTripleSpinAction b n R G)
      (orderedTripleSpinCoordinateMeasure b n (1,0)) (orderedTripleSpinCoordinateMeasure b n (1,0)) :=
  ((orderedTripleSpectatorMomentumMeasure_orthogonal n R).prod
    ((hG.prod (MeasurePreserving.id (sortedTriplePieceLengthMeasure b))).prod
      (MeasurePreserving.id tripleLabelMeasure))).prod (MeasurePreserving.id _)

/-- Physical momentum pullback on a Cartesian class supported entirely on scalar labels. -/
def orderedTriplePhysicalScalarAction (n : ℕ) (R : Space3 → Space3)
    (p : OrderedTripleOccupationSpin n) : OrderedTripleOccupationSpin n :=
  (R ∘ p.1, p.2)

private theorem orderedTriplePhysicalScalarAction_measurePreserving (b : Bool) (n : ℕ)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (G : VacancySO3 → VacancySO3)
    (hG : MeasurePreserving G vacancySO3Haar vacancySO3Haar)
    (hcomm : orderedTriplePhysicalScalarAction n R ∘ orderedTripleSpinCoordinateMap b n (1,0) =
      orderedTripleSpinCoordinateMap b n (1,0) ∘ orderedTripleSpinAction b n R G) :
    MeasurePreserving (orderedTriplePhysicalScalarAction n R)
      (orderedTripleCutSpinMeasure b n (1,0)) (orderedTripleCutSpinMeasure b n (1,0)) := by
  let h := orderedTripleOccupationSpinMap_measurePreserving b n (1,0)
  let ha := orderedTripleSpinAction_measurePreserving b n R G hG
  have hm : Measurable (orderedTriplePhysicalScalarAction n R) :=
    (Measurable.of_eval fun j => R.continuous.measurable.comp
      ((measurable_pi_apply j).comp measurable_fst)).prodMk measurable_snd
  refine ⟨hm, ?_⟩
  have hmeasure : Measure.map (orderedTripleSpinCoordinateMap b n (1,0))
      (orderedTripleSpinCoordinateMeasure b n (1,0)) = orderedTripleCutSpinMeasure b n (1,0) := h.map_eq
  rw [← hmeasure, Measure.map_map hm h.measurable, hcomm, ← Measure.map_map h.measurable ha.measurable]
  exact congrArg (Measure.map (orderedTripleSpinCoordinateMap b n (1,0))) ha.map_eq

private theorem orderedTriplePhysicalScalarAction_rotation_commutes (b : Bool) (n : ℕ) (g : VacancySO3) :
    orderedTriplePhysicalScalarAction n (tripleMatrixRotation g).val ∘
      orderedTripleSpinCoordinateMap b n (1,0) =
    orderedTripleSpinCoordinateMap b n (1,0) ∘
      orderedTripleSpinAction b n (tripleMatrixRotation g).val (g * ·) := by
  funext z
  have h := orderedTripleOccupationMap_rotate b n (1,0) (tripleMatrixRotation g) z.1
  rw [vacancySpatialRotationMatrix_tripleMatrixRotation] at h
  have hz : reserveRotateFour (tripleMatrixRotation g).val (1,0) = (1,0) := by
    simp [reserveRotateFour]
  rw [hz] at h
  exact congrArg (fun q => (q, occupationSlotEquiv 1 n Component z.2)) h.symm

private theorem orderedTriplePhysicalScalarAction_reversal_commutes (b : Bool) (n : ℕ) :
    orderedTriplePhysicalScalarAction n Neg.neg ∘ orderedTripleSpinCoordinateMap b n (1,0) =
    orderedTripleSpinCoordinateMap b n (1,0) ∘
      orderedTripleSpinAction b n Neg.neg (· * vacancyFrameHalfTurn) := by
  funext z
  have h := orderedTripleOccupationMap_reverse b n (1,0) z.1
  simp only [neg_zero] at h
  exact congrArg (fun q => (q, occupationSlotEquiv 1 n Component z.2)) h.symm

theorem orderedTriplePhysicalScalarRotation_measurePreserving (b : Bool) (n : ℕ) (g : VacancySO3) :
    MeasurePreserving (orderedTriplePhysicalScalarAction n (tripleMatrixRotation g).val)
      (orderedTripleCutSpinMeasure b n (1,0)) (orderedTripleCutSpinMeasure b n (1,0)) :=
  orderedTriplePhysicalScalarAction_measurePreserving b n (tripleMatrixRotation g).val (g * ·)
    (measurePreserving_mul_left vacancySO3Haar g)
    (orderedTriplePhysicalScalarAction_rotation_commutes b n g)

theorem orderedTriplePhysicalScalarReversal_measurePreserving (b : Bool) (n : ℕ) :
    MeasurePreserving (orderedTriplePhysicalScalarAction n Neg.neg)
      (orderedTripleCutSpinMeasure b n (1,0)) (orderedTripleCutSpinMeasure b n (1,0)) :=
  orderedTriplePhysicalScalarAction_measurePreserving b n (LinearIsometryEquiv.neg ℝ) (· * vacancyFrameHalfTurn)
    (regularHaar_right _) (orderedTriplePhysicalScalarAction_reversal_commutes b n)

private abbrev phase := regularReversalPhase vacancyFrameHalfTurn halfTurn_sq

private theorem ae_orderedTripleTwoSpectatorRegularCopy_coordinates (b : Bool)
    {s : Set (sortedTriplePieceLengths b)} (hs : MeasurableSet s)
    (hp : 0 < sortedTriplePieceLengthMeasure b s) (f : RotationWaves ℂ) :
    (⇑(orderedTripleTwoSpectatorRegularCopy b hs hp f) ∘ orderedTripleSpinCoordinateMap b 2 (1,0))
      =ᵐ[orderedTripleSpinCoordinateMeasure b 2 (1,0)] fun z =>
        phase f z.1.2.1.1 * scalarWindowValue b hs ((z.1.1, (z.1.2.1.2, z.1.2.2)), z.2) := by
  let E := orderedTripleOccupationSpinLpEquiv b 2 (1,0)
  let h := orderedTripleOccupationSpinMap_measurePreserving b 2 (1,0)
  let hG := orderedTripleTwoSpectatorProductChart_measurePreserving b
  let x := multiplicityRegularCopy b hs hp f
  let y := Lp.compMeasurePreservingₗᵢ ℂ _ hG x
  let v := E.symm y
  have hv := Lp.coeFn_compMeasurePreserving v h
  change ⇑(E v) =ᵐ[orderedTripleSpinCoordinateMeasure b 2 (1,0)]
    (v ∘ orderedTripleSpinCoordinateMap b 2 (1,0)) at hv
  rw [E.apply_symm_apply] at hv
  exact hv.symm.trans ((Lp.coeFn_compMeasurePreserving x hG).trans
    (hG.quasiMeasurePreserving.ae (ae_multiplicityRegularCopy b hs hp f)))

private theorem scalarWindowValue_orthogonal (b : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) (R : Space3 ≃ₗᵢ[ℝ] Space3) (z : OrderedTripleTwoSpectatorMultiplicity b) :
    scalarWindowValue b hs ((R ∘ z.1.1, z.1.2), z.2) = scalarWindowValue b hs z := by
  have h : ((R ∘ z.1.1, z.1.2), z.2) ∈ scalarMultiplicityWindow b s ↔
      z ∈ scalarMultiplicityWindow b s := by
    simp only [scalarMultiplicityWindow, mem_prod, mem_univ, and_true,
      orderedTripleTwoSpectatorWindow_orthogonal]
  by_cases haz : z ∈ scalarMultiplicityWindow b s <;> simp [scalarWindowValue, h, haz]

private theorem scalarWindowValue_real (b : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) (z : OrderedTripleTwoSpectatorMultiplicity b) :
    conj (scalarWindowValue b hs z) = scalarWindowValue b hs z := by
  by_cases haz : z ∈ scalarMultiplicityWindow b s <;> simp [scalarWindowValue, haz]

private theorem orderedTripleSpinCoordinateOrientation_qmp (b : Bool) :
    QuasiMeasurePreserving (fun z : OrderedTripleSpinCoordinates b 2 => z.1.2.1.1)
      (orderedTripleSpinCoordinateMeasure b 2 (1,0)) vacancySO3Haar :=
  (Measure.quasiMeasurePreserving_fst (ν := orderedTripleTwoSpectatorMultiplicityMeasure b)).comp
    (orderedTripleTwoSpectatorProductChart_measurePreserving b).quasiMeasurePreserving

private theorem orderedTripleCut_ae (b : Bool) {p : OrderedTripleOccupationSpin 2 → Prop}
    (hp : MeasurableSet {z | p z})
    (h : ∀ᵐ z ∂orderedTripleSpinCoordinateMeasure b 2 (1,0),
      p (orderedTripleSpinCoordinateMap b 2 (1,0) z)) :
    ∀ᵐ z ∂orderedTripleCutSpinMeasure b 2 (1,0), p z := by
  let hmap := orderedTripleOccupationSpinMap_measurePreserving b 2 (1,0)
  have he : Measure.map (orderedTripleSpinCoordinateMap b 2 (1,0))
      (orderedTripleSpinCoordinateMeasure b 2 (1,0)) = orderedTripleCutSpinMeasure b 2 (1,0) := hmap.map_eq
  exact (congrArg (fun μ => ∀ᵐ z ∂μ, p z) he).mp
    ((ae_map_iff hmap.measurable.aemeasurable hp).mpr h)

theorem orderedTripleTwoSpectatorRegularCopy_rotation (b : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) (hp : 0 < sortedTriplePieceLengthMeasure b s)
    (g : VacancySO3) (f : RotationWaves ℂ) :
    ∀ᵐ p ∂orderedTripleCutSpinMeasure b 2 (1,0),
      orderedTripleTwoSpectatorRegularCopy b hs hp (regularComplexRotation g f) p =
        orderedTripleTwoSpectatorRegularCopy b hs hp f
          (orderedTriplePhysicalScalarAction 2 (tripleMatrixRotation g⁻¹).val p) := by
  let R := (tripleMatrixRotation g⁻¹).val
  let U := orderedTripleTwoSpectatorRegularCopy b hs hp
  have hP := orderedTriplePhysicalScalarRotation_measurePreserving b 2 g⁻¹
  apply orderedTripleCut_ae b
    (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
      ((Lp.stronglyMeasurable (U f)).measurable.comp hP.measurable))
  let a := orderedTripleSpinAction b 2 R (g⁻¹ * ·)
  have ha := orderedTripleSpinAction_measurePreserving b 2 R (g⁻¹ * ·)
    (measurePreserving_mul_left vacancySO3Haar g⁻¹)
  have hφ : ⇑(phase (regularComplexRotation g f)) =ᵐ[vacancySO3Haar]
      fun u => phase f (g⁻¹ * u) := by
    rw [regularReversalPhase_rotation]
    exact ae_regularComplexRotation g (phase f)
  filter_upwards [ae_orderedTripleTwoSpectatorRegularCopy_coordinates b hs hp (regularComplexRotation g f),
    ha.quasiMeasurePreserving.ae (ae_orderedTripleTwoSpectatorRegularCopy_coordinates b hs hp f),
    (orderedTripleSpinCoordinateOrientation_qmp b).ae hφ] with z h₁ h₂ h₃
  change U (regularComplexRotation g f) (orderedTripleSpinCoordinateMap b 2 (1,0) z) =
    U f ((orderedTriplePhysicalScalarAction 2 R ∘ orderedTripleSpinCoordinateMap b 2 (1,0)) z)
  rw [orderedTriplePhysicalScalarAction_rotation_commutes b 2 g⁻¹]
  change U (regularComplexRotation g f) (orderedTripleSpinCoordinateMap b 2 (1,0) z) =
    U f (orderedTripleSpinCoordinateMap b 2 (1,0) (a z))
  rw [show U (regularComplexRotation g f) (orderedTripleSpinCoordinateMap b 2 (1,0) z) = _ from h₁,
    show U f (orderedTripleSpinCoordinateMap b 2 (1,0) (a z)) = _ from h₂]
  change phase (regularComplexRotation g f) z.1.2.1.1 *
    scalarWindowValue b hs ((z.1.1, (z.1.2.1.2, z.1.2.2)), z.2) =
    phase f (g⁻¹ * z.1.2.1.1) *
      scalarWindowValue b hs ((R ∘ z.1.1, (z.1.2.1.2, z.1.2.2)), z.2)
  rw [show phase (regularComplexRotation g f) z.1.2.1.1 = _ from h₃,
    scalarWindowValue_orthogonal b hs R ((z.1.1, (z.1.2.1.2, z.1.2.2)), z.2)]

theorem orderedTripleTwoSpectatorRegularCopy_reversal (b : Bool) {s : Set (sortedTriplePieceLengths b)}
    (hs : MeasurableSet s) (hp : 0 < sortedTriplePieceLengthMeasure b s) (f : RotationWaves ℂ) :
    ∀ᵐ p ∂orderedTripleCutSpinMeasure b 2 (1,0),
      orderedTripleTwoSpectatorRegularCopy b hs hp (regularConjugation f) p =
        conj (orderedTripleTwoSpectatorRegularCopy b hs hp f (orderedTriplePhysicalScalarAction 2 Neg.neg p)) := by
  let R := LinearIsometryEquiv.neg ℝ (E := Space3)
  let U := orderedTripleTwoSpectatorRegularCopy b hs hp
  have hP := orderedTriplePhysicalScalarReversal_measurePreserving b 2
  apply orderedTripleCut_ae b
    (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
      (Complex.continuous_conj.measurable.comp
        ((Lp.stronglyMeasurable (U f)).measurable.comp hP.measurable)))
  let a := orderedTripleSpinAction b 2 R (· * vacancyFrameHalfTurn)
  have ha := orderedTripleSpinAction_measurePreserving b 2 R _ (regularHaar_right vacancyFrameHalfTurn)
  have hφ : ⇑(phase (regularConjugation f)) =ᵐ[vacancySO3Haar]
      fun u => conj (phase f (u * vacancyFrameHalfTurn)) := by
    rw [← regularReversalPhase_conjugation]
    have hc := (regularHaar_right vacancyFrameHalfTurn).quasiMeasurePreserving.ae
      (ae_regularConjugation (phase f))
    exact (ae_regularRightInvolution vacancyFrameHalfTurn halfTurn_sq
      (regularConjugation (phase f))).trans hc
  filter_upwards [ae_orderedTripleTwoSpectatorRegularCopy_coordinates b hs hp (regularConjugation f),
    ha.quasiMeasurePreserving.ae (ae_orderedTripleTwoSpectatorRegularCopy_coordinates b hs hp f),
    (orderedTripleSpinCoordinateOrientation_qmp b).ae hφ] with z h₁ h₂ h₃
  change U (regularConjugation f) (orderedTripleSpinCoordinateMap b 2 (1,0) z) =
    conj (U f ((orderedTriplePhysicalScalarAction 2 Neg.neg ∘ orderedTripleSpinCoordinateMap b 2 (1,0)) z))
  rw [orderedTriplePhysicalScalarAction_reversal_commutes b 2]
  change U (regularConjugation f) (orderedTripleSpinCoordinateMap b 2 (1,0) z) =
    conj (U f (orderedTripleSpinCoordinateMap b 2 (1,0) (a z)))
  rw [show U (regularConjugation f) (orderedTripleSpinCoordinateMap b 2 (1,0) z) = _ from h₁,
    show U f (orderedTripleSpinCoordinateMap b 2 (1,0) (a z)) = _ from h₂]
  change phase (regularConjugation f) z.1.2.1.1 *
    scalarWindowValue b hs ((z.1.1, (z.1.2.1.2, z.1.2.2)), z.2) =
    conj (phase f (z.1.2.1.1 * vacancyFrameHalfTurn) *
      scalarWindowValue b hs ((R ∘ z.1.1, (z.1.2.1.2, z.1.2.2)), z.2))
  rw [show phase (regularConjugation f) z.1.2.1.1 = _ from h₃, map_mul,
    scalarWindowValue_orthogonal b hs R ((z.1.1, (z.1.2.1.2, z.1.2.2)), z.2), scalarWindowValue_real]

theorem orderedTripleTwoSpectatorRegularCopy_scalarSupport (b : Bool)
    {s : Set (sortedTriplePieceLengths b)} (hs : MeasurableSet s)
    (hp : 0 < sortedTriplePieceLengthMeasure b s) (f : RotationWaves ℂ) :
    ∀ᵐ p ∂orderedTripleCutSpinMeasure b 2 (1,0),
      (occupationSlotEquiv 1 2 Component).symm p.2 ≠ scalarPair →
        orderedTripleTwoSpectatorRegularCopy b hs hp f p = 0 := by
  have hc : Measurable (fun p : OrderedTripleOccupationSpin 2 =>
      (occupationSlotEquiv 1 2 Component).symm p.2) :=
    (occupationSlotEquiv 1 2 Component).symm.measurable.comp measurable_snd
  apply orderedTripleCut_ae b
    ((measurableSet_eq_fun hc measurable_const).compl.imp
      (measurableSet_eq_fun (Lp.stronglyMeasurable
        (orderedTripleTwoSpectatorRegularCopy b hs hp f)).measurable measurable_const))
  filter_upwards [ae_orderedTripleTwoSpectatorRegularCopy_coordinates b hs hp f] with z hz hz'
  change (occupationSlotEquiv 1 2 Component).symm (occupationSlotEquiv 1 2 Component z.2) ≠
    scalarPair at hz'
  rw [(occupationSlotEquiv 1 2 Component).symm_apply_apply] at hz'
  have hn : ((z.1.1, (z.1.2.1.2, z.1.2.2)), z.2) ∉ scalarMultiplicityWindow b s :=
    fun hm => hz' hm.2
  change orderedTripleTwoSpectatorRegularCopy b hs hp f (orderedTripleSpinCoordinateMap b 2 (1,0) z) = 0
  rw [show orderedTripleTwoSpectatorRegularCopy b hs hp f
    (orderedTripleSpinCoordinateMap b 2 (1,0) z) = _ from hz]
  simp [scalarWindowValue, hn]

theorem exists_orderedTripleTwoSpectatorRegularActions (b : Bool) :
    ∃ F : ℕ → RotationWaves ℂ →ₗᵢ[ℂ] Lp ℂ 2 (orderedTripleCutSpinMeasure b 2 (1,0)),
      OrthogonalFamily ℂ (fun _ : ℕ => RotationWaves ℂ) F ∧
      (∀ j g f, ∀ᵐ p ∂orderedTripleCutSpinMeasure b 2 (1,0),
        F j (regularComplexRotation g f) p =
          F j f (orderedTriplePhysicalScalarAction 2 (tripleMatrixRotation g⁻¹).val p)) ∧
      (∀ j f, ∀ᵐ p ∂orderedTripleCutSpinMeasure b 2 (1,0),
        F j (regularConjugation f) p = conj (F j f (orderedTriplePhysicalScalarAction 2 Neg.neg p))) ∧
      (∀ j f, ∀ᵐ p ∂orderedTripleCutSpinMeasure b 2 (1,0),
        (occupationSlotEquiv 1 2 Component).symm p.2 ≠ scalarPair → F j f p = 0) := by
  obtain ⟨s, hs, hp, hd⟩ := exists_sortedTripleLength_windows b
  let F (j : ℕ) := orderedTripleTwoSpectatorRegularCopy b (hs j) (hp j)
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro i j hij x y
    let I := (orderedTripleOccupationSpinLpEquiv b 2 (1,0)).symm.toLinearIsometry.comp
      (Lp.compMeasurePreservingₗᵢ ℂ _ (orderedTripleTwoSpectatorProductChart_measurePreserving b))
    change ⟪I (multiplicityRegularCopy b (hs i) (hp i) x),
      I (multiplicityRegularCopy b (hs j) (hp j) y)⟫_ℂ = 0
    rw [I.inner_map_map]
    exact multiplicityRegularCopy_orthogonal b _ _ _ _ (hd hij) x y
  · exact fun j => orderedTripleTwoSpectatorRegularCopy_rotation b (hs j) (hp j)
  · exact fun j => orderedTripleTwoSpectatorRegularCopy_reversal b (hs j) (hp j)
  · exact fun j => orderedTripleTwoSpectatorRegularCopy_scalarSupport b (hs j) (hp j)

end QG.Scalar.Scattering.AnnularFrame
