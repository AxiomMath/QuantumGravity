import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationCoordinateFive
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleCoordinate

/-! Identify the Cartesian Wick coordinate with the localized five-column value. -/

noncomputable section
open MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal
open private modeMeasure modesEquiv modesEquiv_preserving from QG.Boson.Removal.Modes
open private coordinateProbe from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationCoordinateFive
open private pairSlot fiveOutput from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveHS
open private orientedFiveColumn from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOrientedFive

private abbrev IncidentMode := Space3 × Component

private def coordinateSlotChart {k l : ℕ} (ω : Fin l ⊕ Fin k ≃ Fin 5) :
    (Modes l × Modes k) ≃ᵐ (Fin 5 → IncidentMode) :=
  ((modesEquiv l).symm.prodCongr (modesEquiv k).symm).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin l ⊕ Fin k => IncidentMode)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ => IncidentMode) ω))

private theorem coordinate_slotChart_preserving {k l : ℕ} (ω : Fin l ⊕ Fin k ≃ Fin 5) :
    MeasurePreserving (coordinateSlotChart ω) ((dm l).prod (dm k))
      (Measure.pi (fun _ : Fin 5 => modeMeasure)) :=
  (measurePreserving_piCongrLeft (fun _ : Fin 5 => modeMeasure) ω).comp <|
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin l ⊕ Fin k => modeMeasure)).comp <|
      ((modesEquiv_preserving l).symm).prod ((modesEquiv_preserving k).symm)

private theorem coordinate_slotChart_apply {k l : ℕ} (ω : Fin l ⊕ Fin k ≃ Fin 5)
    (z : Modes l × Modes k) (i : Fin 5) :
    coordinateSlotChart ω z i =
      Sum.elim (fun t => (z.1.1 t,z.1.2 t)) (fun t => (z.2.1 t,z.2.2 t)) (ω.symm i) := by
  obtain ⟨t, rfl⟩ := ω.surjective i
  cases t <;> simp [coordinateSlotChart, MeasurableEquiv.piCongrLeft_apply_apply,
    MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi, modesEquiv,
    MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
  all_goals rfl

/-- Read an ordered pair of outgoing and incoming basis lists in measured slot order. -/
def responseCalibrationCoordinateAmplitudes {k l : ℕ} (ω : Fin l ⊕ Fin k ≃ Fin 5)
    {I : Fin 5 → Type*} (e : ∀ i, I i → Amp)
    (Q : ∀ t : Fin l, I (ω (.inl t))) (P : ∀ t : Fin k, I (ω (.inr t))) (i : Fin 5) : Amp :=
  Sum.elim (fun t => e (ω (.inl t)) (Q t)) (fun t => e (ω (.inr t)) (P t)) (ω.symm i)

private theorem coordinate_amplitudes_valid {k l : ℕ} (ω : Fin l ⊕ Fin k ≃ Fin 5)
    {I : Fin 5 → Type*} (e : ∀ i, I i → Amp) (he : ∀ i a, Amplitude (e i a))
    (Q : ∀ t : Fin l, I (ω (.inl t))) (P : ∀ t : Fin k, I (ω (.inr t))) (i : Fin 5) :
    Amplitude (responseCalibrationCoordinateAmplitudes ω e Q P i) := by
  unfold responseCalibrationCoordinateAmplitudes
  cases h : ω.symm i with
  | inl t => exact he _ _
  | inr t => exact he _ _

private theorem coordinate_slotChart_kernel {k l : ℕ} (ω : Fin l ⊕ Fin k ≃ Fin 5)
    (c : Constants) (j : ℕ) (ρ μ : ℝ → ℝ) (g : Space3 → ℝ) (r t : ℝ) (s : Fin 3 → ℝ)
    (mark : Fin 5 → Option Bool) (b : Space3) (z : Modes l × Modes k) :
    responseCalibrationOrientedFiveOutput c j ρ μ s (fun i => responseCalibrationRowSigns ω (.inr i))
      (fun i => responseCalibrationLocalColumn c g r (responseCalibrationFiveScales t s i)
        (pairSlot i) (mark i) b (coordinateSlotChart ω z i).2 (coordinateSlotChart ω z i).1) =
      responseCalibrationPositionMiddleKernel c j ρ μ g r t s ω mark b z.1 z.2 := by
  simp only [responseCalibrationOrientedFiveOutput, fiveOutput, orientedFiveColumn,
    responseCalibrationPositionMiddleKernel, coordinate_slotChart_apply,
    show pairSlot 0 = true from rfl, show pairSlot 1 = true from rfl,
    show pairSlot 2 = false from rfl, show pairSlot 3 = false from rfl,
    show pairSlot 4 = false from rfl, ite_true, Bool.false_eq_true, ite_false]
  rfl

/-- Exact coefficient in the undivided Wick basis. Its value has the five
signed real divisors from the physical columns, one per incident mode. -/
theorem responseCalibration_middleCoordinate_eq_orientedFive
    {k l : ℕ} (ω : Fin l ⊕ Fin k ≃ Fin 5)
    (hout : responseCalibrationRowSigns ω (.inr 0) = true)
    (hin : responseCalibrationRowSigns ω (.inr 1) = false)
    (c : Constants) (j : ℕ) {ρ μ : ℝ → ℝ} (hρ : Measurable ρ) (hμ : Measurable μ)
    (hρ₁ : ∀ x, |ρ x| ≤ 1) (hμ₁ : ∀ x, |μ x| ≤ 1)
    {g : Space3 → ℝ} (hg : Measurable g) {r t : ℝ} (hr : r ≠ 0) (ht : 0 < t)
    (s : Fin 3 → ℝ) (hs : ∀ i, 0 < s i) (mark : Fin 5 → Option Bool) (b : Space3)
    {I : Fin 5 → Type*} (e : ∀ i, I i → Amp) (he : ∀ i a, Amplitude (e i a))
    (Q : ∀ t : Fin l, I (ω (.inl t))) (P : ∀ t : Fin k, I (ω (.inr t)))
    (hK : MemLp (fun z : Modes l × Modes k =>
      responseCalibrationPositionMiddleKernel c j ρ μ g r t s ω mark b z.1 z.2) 2 ((dm l).prod (dm k))) :
    ⟪responseCalibrationWickKernel e he 1 (fun u => ⟨ω (.inr u), P u⟩) (fun u => ⟨ω (.inl u), Q u⟩),
      hK.toLp _⟫_ℂ = responseCalibrationOrientedFiveValue c j ρ μ g b r t s
        (fun i => responseCalibrationRowSigns ω (.inr i)) mark (responseCalibrationCoordinateAmplitudes ω e Q P) := by
  let f := responseCalibrationCoordinateAmplitudes ω e Q P
  let out (i : Fin 5) := responseCalibrationRowSigns ω (.inr i)
  let K (z : Fin 5 → IncidentMode) := responseCalibrationOrientedFiveOutput c j ρ μ s out
      (fun i => responseCalibrationLocalColumn c g r (responseCalibrationFiveScales t s i)
        (pairSlot i) (mark i) b (z i).2 (z i).1) * ∏ i, coordinateProbe out f z i
  have hFubini := responseCalibration_fiveCoordinate_eq_value c j hρ hμ hρ₁ hμ₁ hg hr ht s hs
    out hout hin mark b f (coordinate_amplitudes_valid ω e he Q P)
  have hProd (z : Modes l × Modes k) : (∏ i, coordinateProbe out f (coordinateSlotChart ω z) i) =
      (∏ u, conj (e (ω (.inl u)) (Q u) (z.1.1 u) (z.1.2 u))) *
      (∏ u, e (ω (.inr u)) (P u) (z.2.1 u) (z.2.2 u)) := by
    rw [← Fintype.prod_equiv ω (fun u => coordinateProbe out f (coordinateSlotChart ω z) (ω u))
      (fun i => coordinateProbe out f (coordinateSlotChart ω z) i) (fun _ => rfl), Fintype.prod_sum_type]
    congr 1 <;> apply Finset.prod_congr rfl <;> intro u _ <;>
      simp [coordinateProbe, out, responseCalibrationRowSigns, f, responseCalibrationCoordinateAmplitudes,
        coordinate_slotChart_apply]
  rw [responseCalibration_middleCoordinate_eq_integral]
  calc
    _ = ∫ z, K (coordinateSlotChart ω z) ∂(dm l).prod (dm k) := by
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only [K]
      rw [hProd, coordinate_slotChart_kernel, mul_assoc]
    _ = ∫ z, K z ∂Measure.pi (fun _ : Fin 5 => modeMeasure) :=
      (coordinate_slotChart_preserving ω).integral_comp' K
    _ = _ := hFubini.2

end QG.Scalar.Fields

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Removal Fields FittedTaylorWickSymmetry Canonical.BH.RegularFlow
open private dyadicRho_le_one from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationAnnuli
open private installedPositionMiddleBasisAmp_pair from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledMiddleSpan

/-- The coefficient used in the installed finite Wick split is the oriented
five-column value times the inverse of the Wick basis divisors. -/
theorem installedPositionMiddleCoordinate_eq_orientedFive {j : ℕ}
    (c : Constants) (B : Assignment j) (L r : ℝ) (ε : Fin 3 → Bool)
    (hL : 0 < L) (hr : r ≠ 0) (mark : Fin 5 → Option Bool) (b d : Space3)
    {I : Fin 5 → Type*}
    (basis : ∀ a, HilbertBasis (I a) ℂ
      (QG.Scalar.Laboratory.faceOneBodyBand (responseCalibrationBand
        (responseCalibrationFiveScales (radius B.2.1) (radius ∘ B.2.2) a))))
    (w : (∀ t : Fin (Fintype.card (TrialNegativeSlots ε) + 1), I (responseCalibrationInstalledSlots ε (.inl t))) ×
         (∀ t : Fin (Fintype.card (TrialPositiveSlots ε) + 1), I (responseCalibrationInstalledSlots ε (.inr t)))) :
    let ω := responseCalibrationInstalledSlots ε
    let e := installedPositionMiddleBasisAmp B basis (-d)
    let he := installedPositionMiddleBasisAmp_valid B basis (-d)
    let K := installedPositionMiddleLp c B L r ε hL hr mark b
    let P := fun t => (⟨ω (.inr t), w.2 t⟩ : Σ a, I a)
    let Q := fun t => (⟨ω (.inl t), w.1 t⟩ : Σ a, I a)
    let n := (Fintype.card (TrialPositiveSlots ε) + 1) + (Fintype.card (TrialNegativeSlots ε) + 1)
    ⟪responseCalibrationWickKernel e he 1 P Q, K⟫_ℂ * (r : ℂ)^n =
      responseCalibrationOrientedFiveValue c j (dyadicCut 0).rho step (patch L) b r
        (radius B.2.1) (radius ∘ B.2.2) (fun i => responseCalibrationRowSigns ω (.inr i)) mark
        (responseCalibrationCoordinateAmplitudes ω e w.1 w.2) * (r : ℂ)^5 := by
  intro ω e he K P Q n
  have hn : n = 5 := by
    have hcard := Fintype.card_congr ω
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard
    dsimp [n]
    omega
  rw [hn]
  congr 1
  exact responseCalibration_middleCoordinate_eq_orientedFive ω rfl rfl c j
    ((dyadicCut 0).smooth 0).1.continuous.measurable (step_smooth 0).continuous.measurable
    (fun x => (abs_of_nonneg ((dyadicCut 0).positive x)).trans_le (dyadicRho_le_one x))
    (fun x => (abs_of_nonneg (Real.smoothTransition.nonneg (x - 1))).trans_le
      (Real.smoothTransition.le_one (x - 1))) (patch_measurable L) hr (radius_pos _) _ (fun i => radius_pos _)
    mark b e he w.1 w.2 (installedPositionMiddleKernel_memLp c B L r ε hL hr mark b)


/-- The installed split with the identified coefficients, permitting the
basis translation used in the uniform measured tail. -/
theorem installedPositionMiddleForm_eq_orientedFive_finite_add_tail {j : ℕ}
    (c : Constants) (B : Assignment j) (L r : ℝ) (ε : Fin 3 → Bool)
    {I : Fin 5 → Type*} [∀ a, DecidableEq (I a)]
    (basis : ∀ a, HilbertBasis (I a) ℂ
      (QG.Scalar.Laboratory.faceOneBodyBand (responseCalibrationBand
        (responseCalibrationFiveScales (radius B.2.1) (radius ∘ B.2.2) a))))
    (b d : Space3) {H : Hilbert} (S : Sectors H) (m : ℕ) (x y : H.E)
    (hL : 0 < L) (hr : r ≠ 0) (mark : Fin 5 → Option Bool)
    (R : Finset ((∀ t : Fin (Fintype.card (TrialNegativeSlots ε) + 1), I (responseCalibrationInstalledSlots ε (.inl t))) ×
         (∀ t : Fin (Fintype.card (TrialPositiveSlots ε) + 1), I (responseCalibrationInstalledSlots ε (.inr t))))) :
    let ω := responseCalibrationInstalledSlots ε
    let P := fun t => ω (.inr t)
    let Q := fun t => ω (.inl t)
    let e := installedPositionMiddleBasisAmp B basis (-d)
    let he := installedPositionMiddleBasisAmp_valid B basis (-d)
    let C (w : (∀ t, I (Q t)) × (∀ t, I (P t))) :=
      responseCalibrationOrientedFiveValue c j (dyadicCut 0).rho step (patch L) b r
        (radius B.2.1) (radius ∘ B.2.2) (fun i => responseCalibrationRowSigns ω (.inr i)) mark
        (responseCalibrationCoordinateAmplitudes ω e w.1 w.2) * (r : ℂ)^5
    let A := responseCalibrationIndexedWickTerm S e he P Q m r C x y
    installedPositionMiddleForm c B L r ε S m mark b x y =
      (∑ w ∈ R, A w) + ∑' w, (A w - Set.indicator (↑R) A w) := by
  intro ω P Q e he C A
  have hSplit := installedPositionMiddleForm_eq_band_finite_add_tail c B L r ε S m x y e he
    (installedPositionMiddleBasisAmp_pair B basis (-d)) P Q hL hr mark b R
    (fun t a => responseCalibration_translate_support (-(-d)) (basis (P t) a))
    (fun t a => responseCalibration_translate_support (-(-d)) (basis (Q t) a))
    (installedPositionMiddleEndpoint_mem_translatedBandSpan B ε basis (-d) S m x y)
  let K := installedPositionMiddleLp c B L r ε hL hr mark b
  let Ccart (w : (∀ t, I (Q t)) × (∀ t, I (P t))) :=
    ⟪responseCalibrationWickKernel e he 1 (fun t => ⟨P t, w.2 t⟩) (fun t => ⟨Q t, w.1 t⟩), K⟫_ℂ *
      (r : ℂ)^((Fintype.card (TrialPositiveSlots ε) + 1) + (Fintype.card (TrialNegativeSlots ε) + 1))
  have hC : Ccart = C := funext fun w =>
    installedPositionMiddleCoordinate_eq_orientedFive c B L r ε hL hr mark b d basis w
  let ACart := responseCalibrationIndexedWickTerm S e he P Q m r Ccart x y
  change _ = (∑ w ∈ R, ACart w) + ∑' w, (ACart w - Set.indicator (↑R) ACart w) at hSplit
  have hA : ACart = A := congrArg (fun coef => responseCalibrationIndexedWickTerm S e he P Q m r coef x y) hC
  rwa [hA] at hSplit

end QG.Scalar.Scattering.ParticleCalibration
