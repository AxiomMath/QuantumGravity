import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMeasuredIndices

/-! The installed decomposition with its absolutely summable measured error. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering

private theorem measured_dividedLeg_zero (c : Constants) (g : Space3 → ℝ)
    (s r : ℝ) (mark : Option Bool) (pair : Bool) (b : Space3) :
    responseCalibrationDividedLeg c g s r mark pair b 0 = 0 := by
  funext p a
  simp [responseCalibrationDividedLeg, weightedAmp, trialLocalizedWave]

private theorem measured_projectedOutput_eq_indicator (c : Constants)
    {g : Space3 → ℝ} (hg : Measurable g) (hG : ∀ p, |g p| ≤ 1) (hgi : Integrable g)
    (b : Space3) {r t : ℝ} (hr : 0 < r) (s : Fin 3 → ℝ)
    (hv : ∀ i, 0 < responseCalibrationFiveScales t s i)
    (mark : Fin 5 → Option Bool) (output : (Fin 5 → Amp) → ℂ) (D : ℝ)
    (hOut : ∀ y, (∀ i, Amplitude (y i)) → ‖output y‖ ≤ D * ∏ i, normAmp (y i))
    {I : ℝ → Type*} (e : ∀ a, I a → QG.Scalar.Laboratory.faceOneBodyBand (responseCalibrationBand a))
    (T : ∀ a, Finset (I a)) (a : ∀ i, I (responseCalibrationFiveScales t s i)) :
    let v := responseCalibrationFiveScales t s
    let f i := responseCalibrationTranslate (-b) (frameRep (e (v i) (a i)))
    let fp i := if a i ∈ T (v i) then f i else 0
    output (responseCalibrationDividedFiveColumns c g b r t s mark fp) =
      if ∀ i, a i ∈ T (v i) then output (responseCalibrationDividedFiveColumns c g b r t s mark f) else 0 := by
  intro v f fp
  by_cases ha : ∀ i, a i ∈ T (v i)
  · have hfp : fp = f := funext fun i => ite_eq_left (ha i)
    rw [hfp, ite_eq_left ha]
  · obtain ⟨i, hi⟩ := not_forall.mp ha
    rw [ite_eq_right ha]
    have hzero : responseCalibrationDividedFiveColumns c g b r t s mark fp i = 0 := by
      unfold responseCalibrationDividedFiveColumns
      rw [show fp i = 0 from ite_eq_right hi, measured_dividedLeg_zero]
    have hvalid (k : Fin 5) : Amplitude (responseCalibrationDividedFiveColumns c g b r t s mark fp k) := by
      unfold responseCalibrationDividedFiveColumns
      apply responseCalibration_dividedLeg_valid c hg hG hgi (hv k) hr
      by_cases h : a k ∈ T (v k)
      · rw [show fp k = f k from ite_eq_left h]
        exact responseCalibration_translate_valid (-b) (QG.Scalar.Laboratory.faceOneBodyBand_valid (e _ _))
      · rw [show fp k = 0 from ite_eq_right h]
        exact zero_amplitude
    have hprod : (∏ k, normAmp (responseCalibrationDividedFiveColumns c g b r t s mark fp k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hzero, normAmp_zero])
    exact norm_le_zero_iff.mp ((hOut _ hvalid).trans_eq (by rw [hprod, mul_zero]))

end QG.Scalar.Fields

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Fields Recognition FittedTaylorWickSymmetry Canonical.BH.RegularFlow
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private measuredRetained measured_all_retained measured_amplitudes_eq measured_wickTerm_map
  from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMeasuredIndices
open private translated_joint_pair from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMeasuredRemainder

variable {j : ℕ} (B : Assignment j) (ε : Fin 3 → Bool)

local notation "inN" => Fintype.card (TrialPositiveSlots ε) + 1
local notation "outN" => Fintype.card (TrialNegativeSlots ε) + 1
local notation "ω" => responseCalibrationInstalledSlots ε
local notation "pairRadius" => radius B.2.1
local notation "tripleRadii" => (radius ∘ B.2.2)
local notation "slotRadii" => responseCalibrationFiveScales pairRadius tripleRadii
local notation "Annuli" => ResponseCalibrationFiveAnnuli pairRadius tripleRadii
local notation "slotAnnulus" => responseCalibrationFiveAnnulus pairRadius tripleRadii

private theorem installed_measured_degree : inN + outN = 5 := by
  have h := Fintype.card_congr ω
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  omega

private theorem installed_measured_scale_pos (i : Fin 5) : 0 < slotRadii i := by
  fin_cases i <;> exact radius_pos _

private theorem installed_measured_bands_disjoint {a b : Annuli} (h : a ≠ b) :
    Disjoint (responseCalibrationBand a.val) (responseCalibrationBand b.val) := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp a.property
  obtain ⟨q, _, hq⟩ := Finset.mem_image.mp b.property
  have hIndex (u : Fin 5) : ∃ A : Index j, slotRadii u = radius A := by
    fin_cases u
    · exact ⟨B.2.1, rfl⟩
    · exact ⟨B.2.1, rfl⟩
    · exact ⟨B.2.2 0, rfl⟩
    · exact ⟨B.2.2 1, rfl⟩
    · exact ⟨B.2.2 2, rfl⟩
  obtain ⟨A, hA⟩ := hIndex i
  obtain ⟨C, hC⟩ := hIndex q
  have hAC : A ≠ C := by
    intro hEq
    apply h
    apply Subtype.ext
    rw [← hi, ← hq, hA, hC, hEq]
  rw [← hi, ← hq, hA, hC]
  exact annulus_pairwise_disjoint j hAC

private theorem installed_measured_patch_bound (L : ℝ) (p : Space3) : |patch L p| ≤ 1 := by
  unfold patch trialPositionBump
  exact abs_le.mpr ⟨by linarith [Real.smoothTransition.nonneg (2 - ‖L⁻¹ • p‖ ^ 2)],
    Real.smoothTransition.le_one _⟩

/-- The exact installed five-leg form equals its finite measured Wick
contraction plus an absolutely convergent remainder with the sharp counts
from both original endpoints. -/
theorem installedPositionMiddle_measured_remainder
    (c : Constants) (L : ℝ) (hL : 0 < L) (mark : Fin 5 → Option Bool) (D δ : ℝ) (hδ : 0 < δ)
    (hOut : ∀ y, (∀ i, Amplitude (y i)) →
      ‖responseCalibrationOrientedFiveOutput c j (dyadicCut 0).rho step tripleRadii
        (fun i => responseCalibrationRowSigns ω (.inr i)) y‖ ≤ D * ∏ i, normAmp (y i))
    {I : ℝ → Type*} (basis : ∀ a, HilbertBasis (I a) ℂ
      (QG.Scalar.Laboratory.faceOneBodyBand (responseCalibrationBand a))) :
    let A (a : Annuli) := responseCalibrationBand a.val
    let hA (a : Annuli) : MeasurableSet (A a) := measurableSet_Ico.preimage measurable_norm
    let P (i : Fin inN) := slotAnnulus (ω (.inr i))
    let Q (i : Fin outN) := slotAnnulus (ω (.inl i))
    ∃ T : ∀ a, Finset (I a), ∀ (b : Space3) (r : ℝ), 0 < r →
      ∀ {H : Hilbert} (S : Sectors H) (m : ℕ) (nx ny : Annuli → ℕ) (x y : H.E),
      countNumberSector S (m+inN) x = x → countNumberSector S (m+outN) y = y →
      (∀ a : Annuli, ((relativeEntry_countBandNumber (A a) (hA a)).spectral S).P {(nx a : ℝ)} x = x) →
      (∀ a : Annuli, ((relativeEntry_countBandNumber (A a) (hA a)).spectral S).P {(ny a : ℝ)} y = y) →
      let e (i : Fin 5) := installedPositionMiddleBasisAmp B (fun i => basis (slotRadii i)) b i
      let he (i : Fin 5) := installedPositionMiddleBasisAmp_valid B (fun i => basis (slotRadii i)) b i
      let C (w : (∀ u, I (Q u).val) × (∀ u, I (P u).val)) :=
        responseCalibrationOrientedFiveValue c j (dyadicCut 0).rho step (patch L) b r pairRadius tripleRadii
          (fun u => responseCalibrationRowSigns ω (.inr u)) mark
          (responseCalibrationCoordinateAmplitudes ω e w.1 w.2) * (r : ℂ)^5
      let F := responseCalibrationIndexedWickTerm S e he (fun (u : Fin inN) => ω (.inr u))
        (fun (u : Fin outN) => ω (.inl u)) m r C x y
      let R := measuredRetained (fun (u : Fin inN) => slotRadii (ω (.inr u)))
        (fun (u : Fin outN) => slotRadii (ω (.inl u))) T
      let E w := F w - Set.indicator (↑R) F w
      installedPositionMiddleForm c B L r ε S m mark b x y = (∑ w ∈ R, F w) + (∑' w, E w) ∧
      Summable (fun w => ‖E w‖) ∧ ‖∑' w, E w‖ ≤
        δ * ((Real.sqrt (∏ i, (nx (P i) : ℝ) / r^2) * ‖x‖) *
          (Real.sqrt (∏ i, (ny (Q i) : ℝ) / r^2) * ‖y‖)) := by
  classical
  intro A hA P Q
  let v0 := responseCalibrationFiveScales pairRadius tripleRadii
  let f (a : ℝ) (z : I a) := frameRep (basis a z)
  let output := responseCalibrationOrientedFiveOutput c j (dyadicCut 0).rho step tripleRadii
    (fun i => responseCalibrationRowSigns ω (.inr i))
  let hv := installed_measured_scale_pos B
  let hg := patch_measurable L
  let hG := installed_measured_patch_bound L
  let hgi := patch_integrable hL
  obtain ⟨T, hT⟩ := responseCalibration_five_uniform_tensor_approx_of_output c hg hG hgi pairRadius tripleRadii hv
    mark D (fun a z => basis a z) (fun a => (basis a).orthonormal)
    (ε := ENNReal.ofReal (δ^2)) (ENNReal.ofReal_pos.mpr (pow_pos hδ _))
  refine ⟨T, fun b r hr H S m nx ny x y hx hy hnx hny => ?_⟩
  intro e he C F R E
  have hSplit := installedPositionMiddleForm_eq_orientedFive_finite_add_tail c B L r ε
    (fun i => basis (v0 i)) b (-b) S m x y hL hr.ne' mark R
  let G (a : Space3) :=
    let f := installedPositionMiddleBasisAmp B (fun i => basis (v0 i)) a
    let hf := installedPositionMiddleBasisAmp_valid B (fun i => basis (v0 i)) a
    responseCalibrationIndexedWickTerm S f hf (fun (u : Fin inN) => ω (.inr u))
      (fun (u : Fin outN) => ω (.inl u)) m r
      (fun w => responseCalibrationOrientedFiveValue c j (dyadicCut 0).rho step (patch L)
        b r pairRadius tripleRadii (fun i => responseCalibrationRowSigns ω (.inr i)) mark
        (responseCalibrationCoordinateAmplitudes ω f w.1 w.2) * (r : ℂ)^5) x y
  change _ = (∑ w ∈ R, G (- -b) w) + (∑' w, (G (- -b) w - Set.indicator (↑R) (G (- -b)) w))
    at hSplit
  rw [neg_neg] at hSplit
  refine ⟨hSplit, ?_⟩
  let eqv := responseCalibrationFiveSlotEquiv (t := pairRadius) (s := tripleRadii) (I := I) ω
  let full := responseCalibrationFiveTailOfOutput c (patch L) b r pairRadius tripleRadii mark output (fun a z => basis a z) T
  have hF : (∑' w, ENNReal.ofReal ((r^5 * ‖full (eqv w)‖)^2)) ≤ ENNReal.ofReal (δ^2) := by
    calc
      _ = ∑' a, ENNReal.ofReal ((r^5 * ‖full a‖)^2) :=
        eqv.tsum_eq (fun a => ENNReal.ofReal ((r^5 * ‖full a‖)^2))
      _ ≤ _ := (hT output hOut b r hr).le
  let eJ (a : Annuli) (z : I a.val) := responseCalibrationTranslate (-b) (f a.val z)
  let heJ (a : Annuli) (z : I a.val) : Amplitude (eJ a z) :=
    responseCalibration_translate_valid (-b) (QG.Scalar.Laboratory.faceOneBodyBand_valid (basis a.val z))
  have hall : ∀ a b : Annuli, a ≠ b → Disjoint (A a) (A b) := fun _ _ h => installed_measured_bands_disjoint B h
  have ho := translated_joint_pair A hall (fun a z => basis a.val z) (fun a => (basis a.val).orthonormal) b
  have hf (a : Annuli) (z : I a.val) : ∀ᵐ p ∂volume, p ∉ A a → eJ a z p = 0 :=
    responseCalibration_translate_support (-b) (basis a.val z)
  have hDegree := installed_measured_degree ε
  let C' w := ((r^(inN+outN) : ℝ) : ℂ) * full (eqv w)
  have hTail := @responseCalibration_full_five_remainder_le Annuli inferInstance (Classical.decEq Annuli)
    (fun a => I a.val) H S eJ heJ ho A hA hf hall inN outN P Q hDegree m r hr
    (fun w => full (eqv w)) δ hδ.le hF nx ny x y hx hy hnx hny
  have hEq : E = responseCalibrationIndexedWickTerm S eJ heJ P Q m r C' x y := by
    funext w
    have hMap : responseCalibrationIndexedWickTerm S e he
        (fun (u : Fin inN) => ω (.inr u)) (fun (u : Fin outN) => ω (.inl u)) m r C' x y w =
        responseCalibrationIndexedWickTerm S eJ heJ P Q m r C' x y w :=
      measured_wickTerm_map S eJ heJ slotAnnulus (fun (u : Fin inN) => ω (.inr u))
        (fun (u : Fin outN) => ω (.inl u)) m r C' x y w
    rw [← hMap]
    dsimp only [E, F]
    have ha := measured_amplitudes_eq ω (fun a z => responseCalibrationTranslate (-b) (f a z)) w
    have hproj := measured_projectedOutput_eq_indicator c hg hG hgi b hr tripleRadii hv mark output D hOut
      (fun a z => basis a z) T (eqv w)
    have hmem := measured_all_retained ω T w
    change w ∈ R ↔ ∀ i, eqv w i ∈ T (v0 i) at hmem
    have hC : C' w = C w - (if w ∈ R then C w else 0) := by
      dsimp only [C', full, C, responseCalibrationFiveTailOfOutput, responseCalibrationOrientedFiveValue]
      rw [show responseCalibrationCoordinateAmplitudes ω e w.1 w.2 = _ from ha]
      dsimp only at hproj
      rw [hproj, hDegree, Complex.ofReal_pow]
      by_cases h : w ∈ R
      · rw [ite_eq_left (hmem.mp h), ite_eq_left h]
        change (r : ℂ)^5 * (output _ - output _) = output _ * (r : ℂ)^5 - output _ * (r : ℂ)^5
        rw [sub_self, sub_self, mul_zero]
      · rw [ite_eq_right (mt hmem.mpr h), ite_eq_right h, sub_zero, sub_zero]
        change (r : ℂ)^5 * output _ = output _ * (r : ℂ)^5
        ring
    by_cases h : w ∈ R
    · rw [indicator_of_mem h, sub_self]
      simp [responseCalibrationIndexedWickTerm, hC, h]
    · rw [indicator_of_notMem h, sub_zero]
      simp [responseCalibrationIndexedWickTerm, hC, h]
  rw [hEq]
  exact hTail

end QG.Scalar.Scattering.ParticleCalibration
