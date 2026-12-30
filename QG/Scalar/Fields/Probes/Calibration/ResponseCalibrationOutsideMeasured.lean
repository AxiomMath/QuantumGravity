import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsideCount
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOutsidePair
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMeasuredRemainder

/-! Integrate the measured remainder on the actual outside rows. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Classical

namespace QG.Scalar.Fields
open ScalarModel Boson Removal Recognition Scattering

/-- The measured tensor difference after its original divided Wick contraction, prior to
any assertion about an installed operator. -/
def responseCalibrationMeasuredFiveFormTail (c : Constants) (j : ℕ) (ρ μ : ℝ → ℝ)
    (g : Space3 → ℝ) (b : Space3) (r t : ℝ) (s : Fin 3 → ℝ) (mark : Fin 5 → Option Bool)
    {I : ℝ → Type*} (e : ∀ a, I a → QG.Scalar.Laboratory.faceOneBodyBand (responseCalibrationBand a))
    (T : ∀ a, Finset (I a)) {k l : ℕ} (ω : Fin l ⊕ Fin k ≃ Fin 5)
    {H : Hilbert} (S : Sectors H) (m : ℕ) (x y : H.E) : ℂ :=
  let J := ResponseCalibrationFiveAnnuli t s
  let f (a : J) (i : I a.val) := responseCalibrationTranslate (-b) (frameRep (e a.val i))
  let hf (a : J) (i : I a.val) :=
    responseCalibration_translate_valid (-b) (QG.Scalar.Laboratory.faceOneBodyBand_valid (e a.val i))
  let P (i : Fin k) := responseCalibrationFiveAnnulus t s (ω (.inr i))
  let Q (i : Fin l) := responseCalibrationFiveAnnulus t s (ω (.inl i))
  let E := responseCalibrationFiveSlotEquiv (t := t) (s := s) (I := I) ω
  let F := responseCalibrationMeasuredFiveTail c j ρ μ g b r t s mark e T
  ∑' w, responseCalibrationIndexedWickTerm S f hf P Q m r
      (fun w => ((r ^ (k+l) : ℝ) : ℂ) * F (E w)) x y w

/-- A remainder with any fixed orientation and any prescribed signed
inside insertion can be integrated against the two physical outside rows.
The common finite lists precede the translation, divisor and endpoint
counts. Measurability of the resulting position form is explicit. -/
theorem responseCalibration_integrateMeasuredFiveTail (c : Constants)
    {L₀ H₀ : ℝ} (hL : 0 < L₀) (hH : 0 ≤ H₀)
    (j : ℕ) {ρ μ : ℝ → ℝ} (hρ : Measurable ρ) (hμ : Measurable μ)
    (hρ₁ : ∀ x, |ρ x| ≤ 1) (hμ₁ : ∀ x, |μ x| ≤ 1)
    {g : Space3 → ℝ} (hg : Measurable g) (hG : ∀ p, |g p| ≤ 1) (hgi : Integrable g)
    {t : ℝ} (ht : 0 < t) (s : Fin 3 → ℝ)
    (h₀ : L₀ ≤ s 0) (h₀H : 2 * s 0 ≤ H₀) (h₁ : L₀ ≤ s 1) (h₁H : 2 * s 1 ≤ H₀)
    (h₂ : 0 < s 2) (h₂H : s 2 ≤ H₀) (mark : Fin 5 → Option Bool)
    {I : ℝ → Type*} (e : ∀ a, I a → QG.Scalar.Laboratory.faceOneBodyBand (responseCalibrationBand a))
    (ho : ∀ a, Orthonormal ℂ (e a)) (ε : ℝ) (hε : 0 < ε)
    {k l : ℕ} (ω : Fin l ⊕ Fin k ≃ Fin 5) (hdeg : k + l = 5)
    {H : Hilbert} (S : Sectors H) :
    let J := ResponseCalibrationFiveAnnuli t s
    let B (a : J) := responseCalibrationBand a.val
    let hB (a : J) : MeasurableSet (B a) := measurableSet_Ico.preimage measurable_norm
    let P (i : Fin k) := responseCalibrationFiveAnnulus t s (ω (.inr i))
    let Q (i : Fin l) := responseCalibrationFiveAnnulus t s (ω (.inl i))
    (∀ a b : J, a ≠ b → Disjoint (B a) (B b)) →
    ∃ T : ∀ a, Finset (I a), ∀ {r a₀ : ℝ} (hr : 0 < r) (ha₀ : 0 < a₀)
      {A₀ : Set Space3} (hA₀ : MeasurableSet A₀) (m K K' : ℕ) (n n' : J → ℕ) (x y : H.E),
      (∀ a : J, a.val ≠ a₀ → Disjoint (responseCalibrationOutsideAnnulus a₀) (B a)) →
      (∀ a : J, ((relativeEntry_countBandNumber (B a) (hB a)).spectral S).P
        {((n a + if a.val = a₀ then 1 else 0 : ℕ) : ℝ)} x = x) →
      (∀ a : J, ((relativeEntry_countBandNumber (B a) (hB a)).spectral S).P
        {((n' a + if a.val = a₀ then 1 else 0 : ℕ) : ℝ)} y = y) →
      (((relativeEntry_countBandNumber (responseCalibrationOutsideAnnulus a₀)
        (responseCalibration_outsideAnnulus_measurable a₀)).spectral S).P {(K : ℝ)} x = x) →
      (((relativeEntry_countBandNumber (responseCalibrationOutsideAnnulus a₀)
        (responseCalibration_outsideAnnulus_measurable a₀)).spectral S).P {(K' : ℝ)} y = y) →
      let U := responseCalibrationOutsideRow S (m+k) c.quantum.le ha₀ hr.le hA₀ x
      let V := responseCalibrationOutsideRow S (m+l) c.quantum.le ha₀ hr.le hA₀ y
      let F (i : Spins 1) (b : Space3) :=
        responseCalibrationMeasuredFiveFormTail c j ρ μ g b r t s mark e T ω S m (U i b) (V i b)
      let D := ε * (Real.sqrt (∏ i, (n (P i) : ℝ) / r^2) *
        Real.sqrt (∏ i, (n' (Q i) : ℝ) / r^2))
      (∀ i, AEStronglyMeasurable (F i) volume) →
      (∀ i, Integrable (F i)) ∧
      ‖∑ i : Spins 1, ∫ b, F i b‖ ≤
        D * Real.sqrt ((2 * c.hbar * (min 1 a₀⁻¹ * a₀) / r^2) * K *
          (sectorInner (S.wave (1+(m+k)) x) (S.wave (1+(m+k)) x)).re) *
        Real.sqrt ((2 * c.hbar * (min 1 a₀⁻¹ * a₀) / r^2) * K' *
          (sectorInner (S.wave (1+(m+l)) y) (S.wave (1+(m+l)) y)).re) := by
  classical
  intro J B hB P Q hd
  obtain ⟨T, hT⟩ := responseCalibration_measured_five_remainder_le c hL hH j hρ hμ hρ₁ hμ₁
    hg hG hgi ht s h₀ h₀H h₁ h₁H h₂ h₂H mark e ho ε hε ω hdeg S hd
  refine ⟨T, ?_⟩
  intro r a₀ hr ha₀ A₀ hA₀ m K K' n n' x y hd₀ hx' hy' hx hy U V F D hm
  apply responseCalibration_integratePhysicalOutsidePair S (m+k) (m+l) K K'
    c.quantum ha₀ hr hA₀ x y hx hy (by positivity : 0 ≤ D) hm
  intro i
  filter_upwards with b
  have hpost (N : ℕ) (u : H.E) (d : J → ℕ)
      (hu : ∀ a : J, ((relativeEntry_countBandNumber (B a) (hB a)).spectral S).P
        {((d a + if a.val = a₀ then 1 else 0 : ℕ) : ℝ)} u = u) (a : J) :
      let R := responseCalibrationOutsideRow S N c.quantum.le ha₀ hr.le hA₀ u i b
      ((relativeEntry_countBandNumber (B a) (hB a)).spectral S).P {(d a : ℝ)} R = R := by
    intro R
    by_cases ha : a.val = a₀
    · have he : B a = responseCalibrationOutsideAnnulus a₀ := by
        change responseCalibrationBand a.val = _
        rw [ha]
        rfl
      have hv := hu a
      simp only [ite_eq_left ha] at hv
      simpa only [he] using responseCalibration_outsideRow_active_count S N c.quantum.le ha₀ hr.le
        hA₀ u i b (d a) (by simpa only [he] using hv)
    · have hv := hu a
      simp only [ite_eq_right ha, add_zero] at hv
      exact responseCalibration_outsideRow_spectator_count S N c.quantum.le ha₀ hr.le
        hA₀ u i b (hB a) (hd₀ a ha) (d a) hv
  have h := (hT b r hr m n n' (U i b) (V i b)
    (responseCalibration_outsideRow_total S (m+k) c.quantum.le ha₀ hr.le hA₀ x i b)
    (responseCalibration_outsideRow_total S (m+l) c.quantum.le ha₀ hr.le hA₀ y i b)
    (hpost (m+k) x n hx') (hpost (m+l) y n' hy')).2
  change ‖F i b‖ ≤ _ at h
  convert h using 1; dsimp only [D]; ring

end QG.Scalar.Fields
