import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFullTensor
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveHS

/-! Apply the uniform measured Hilbert tensor tail to the original count sectors. -/

noncomputable section
open scoped BigOperators Classical ComplexConjugate ENNReal InnerProductSpace
open MeasureTheory

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition Oscillator Scattering
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock

/-- Count each distinct incident annulus once even when several slots use it. -/
abbrev ResponseCalibrationFiveAnnuli (t : ℝ) (s : Fin 3 → ℝ) :=
  ↥((Finset.univ : Finset (Fin 5)).image (responseCalibrationFiveScales t s))

def responseCalibrationFiveAnnulus (t : ℝ) (s : Fin 3 → ℝ) (i : Fin 5) :
    ResponseCalibrationFiveAnnuli t s :=
  ⟨responseCalibrationFiveScales t s i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩

/-- Put the outgoing and incoming mode choices back into their original
measured slots. The slot partition carries the chosen Wick orientation. -/
def responseCalibrationFiveSlotEquiv {t : ℝ} {s : Fin 3 → ℝ} {I : ℝ → Type*} {k l : ℕ}
    (ω : Fin l ⊕ Fin k ≃ Fin 5) :
    ((∀ i, I (responseCalibrationFiveScales t s (ω (.inl i)))) ×
      (∀ i, I (responseCalibrationFiveScales t s (ω (.inr i))))) ≃
        (∀ i, I (responseCalibrationFiveScales t s i)) :=
  (Equiv.sumPiEquivProdPi (fun w => I (responseCalibrationFiveScales t s (ω w)))).symm.trans
    (Equiv.piCongrLeft (fun i => I (responseCalibrationFiveScales t s i)) ω)

private theorem pair_zero_of_disjoint_support {B D : Set Space3} (hd : Disjoint B D)
    (f g : Amp) (hf : ∀ᵐ p ∂volume, p ∉ B → f p = 0)
    (hg : ∀ᵐ p ∂volume, p ∉ D → g p = 0) : pairAmp f g = 0 := by
  unfold pairAmp
  rw [← integral_zero (α := Space3) (G := ℂ)]
  apply integral_congr_ae
  filter_upwards [hf, hg] with p hp hq
  by_cases h : p ∈ B
  · rw [hq (fun h' => Set.disjoint_left.mp hd h h')]
    simp
  · rw [hp h]
    simp

private theorem translated_joint_pair {J : Type*} {I : J → Type*} (B : J → Set Space3)
    (hd : ∀ a b, a ≠ b → Disjoint (B a) (B b))
    (e : ∀ a, I a → QG.Scalar.Laboratory.faceOneBodyBand (B a)) (ho : ∀ a, Orthonormal ℂ (e a))
    (b : Space3) (x y : Σ a, I a) :
    pairAmp (responseCalibrationTranslate (-b) (frameRep (e x.1 x.2)))
      (responseCalibrationTranslate (-b) (frameRep (e y.1 y.2))) = if x = y then 1 else 0 := by
  classical
  obtain ⟨a, x⟩ := x
  obtain ⟨a', y⟩ := y
  by_cases h : a = a'
  · subst a'
    rw [responseCalibration_translate_pair,
      ← ampLp_inner (QG.Scalar.Laboratory.faceOneBodyBand_valid (e a x)) (QG.Scalar.Laboratory.faceOneBodyBand_valid (e a y)),
      QG.Scalar.Laboratory.ampLp_faceOneBodyBand_rep, QG.Scalar.Laboratory.ampLp_faceOneBodyBand_rep, ← Submodule.coe_inner]
    have hJ := (orthonormal_iff_ite.mp (ho a)) x y
    simpa only [Sigma.mk.inj_iff, true_and, heq_eq_eq] using hJ
  · rw [pair_zero_of_disjoint_support (hd _ _ h) _ _
      (responseCalibration_translate_support (-b) (e a x))
      (responseCalibration_translate_support (-b) (e a' y))]
    exact (ite_eq_right (fun h' => h (congrArg Sigma.fst h'))).symm

/-- The coefficient difference between the measured value and its projection
onto the common translated finite lists. -/
def responseCalibrationMeasuredFiveTail (c : Constants) (j : ℕ) (ρ μ : ℝ → ℝ) (g : Space3 → ℝ)
    (b : Space3) (r t : ℝ) (s : Fin 3 → ℝ) (mark : Fin 5 → Option Bool)
    {I : ℝ → Type*} (e : ∀ a, I a → QG.Scalar.Laboratory.faceOneBodyBand (responseCalibrationBand a))
    (T : ∀ a, Finset (I a)) (a : ∀ i, I (responseCalibrationFiveScales t s i)) : ℂ :=
  let v := responseCalibrationFiveScales t s
  let fs i := responseCalibrationTranslate (-b) (frameRep (e (v i) (a i)))
  let fp i := if a i ∈ T (v i) then fs i else 0
  responseCalibrationFiveValue c j ρ μ g b r t s mark fs -
    responseCalibrationFiveValue c j ρ μ g b r t s mark fp

/-- The same translated finite spans as in the Hilbert tensor approximation
give an absolutely convergent applied remainder on the entire original
count sectors. At fixed stage the spans are independent of the center, the
positive divisor, both endpoint vectors and their counts. -/
theorem responseCalibration_measured_five_remainder_le (c : Constants)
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
    let v := responseCalibrationFiveAnnulus t s
    let B (a : J) := responseCalibrationBand a.val
    let hB (a : J) : MeasurableSet (B a) := measurableSet_Ico.preimage measurable_norm
    let P (i : Fin k) := v (ω (.inr i))
    let Q (i : Fin l) := v (ω (.inl i))
    (∀ a b : J, a ≠ b → Disjoint (B a) (B b)) →
    ∃ T : ∀ a, Finset (I a), ∀ (b : Space3) (r : ℝ), 0 < r →
      ∀ (m : ℕ) (n n' : J → ℕ) (x y : H.E),
      countNumberSector S (m+k) x = x → countNumberSector S (m+l) y = y →
      (∀ a, ((relativeEntry_countBandNumber (B a) (hB a)).spectral S).P {(n a : ℝ)} x = x) →
      (∀ a, ((relativeEntry_countBandNumber (B a) (hB a)).spectral S).P {(n' a : ℝ)} y = y) →
      let f (a : J) (i : I a.val) := responseCalibrationTranslate (-b) (frameRep (e a.val i))
      let hf (a : J) (i : I a.val) :=
        responseCalibration_translate_valid (-b) (QG.Scalar.Laboratory.faceOneBodyBand_valid (e a.val i))
      let E := responseCalibrationFiveSlotEquiv (t := t) (s := s) (I := I) ω
      let F := responseCalibrationMeasuredFiveTail c j ρ μ g b r t s mark e T
      let C := responseCalibrationIndexedWickTerm S f hf P Q m r
        (fun w => ((r^(k+l) : ℝ) : ℂ) * F (E w)) x y
      (Summable fun w => ‖C w‖) ∧ ‖∑' w, C w‖ ≤
        ε * ((Real.sqrt (∏ i, (n (P i) : ℝ) / r^2) * ‖x‖) *
          (Real.sqrt (∏ i, (n' (Q i) : ℝ) / r^2) * ‖y‖)) := by
  classical
  intro J v B hB P Q hd
  let decJ : DecidableEq J := Classical.decEq J
  obtain ⟨T, hT⟩ := responseCalibration_five_uniform_tensor_approx c hL hH j hρ hμ hρ₁ hμ₁
    hg hG hgi ht s h₀ h₀H h₁ h₁H h₂ h₂H mark e ho
    (ε := ENNReal.ofReal (ε^2)) (ENNReal.ofReal_pos.mpr (pow_pos hε _))
  refine ⟨T, fun b r hr m n n' x y hx hy hnx hny => ?_⟩
  intro f hf E F C
  have hF : (∑' w, ENNReal.ofReal ((r^5 * ‖F (E w)‖)^2)) ≤ ENNReal.ofReal (ε^2) := by
    calc
      _ = ∑' a, ENNReal.ofReal ((r^5 * ‖F a‖)^2) :=
        E.tsum_eq (fun a => ENNReal.ofReal ((r^5 * ‖F a‖)^2))
      _ ≤ _ := (hT b r hr).le
  have hfo := translated_joint_pair B hd (fun a => e a.val) (fun a => ho a.val) b
  have hfs (a : J) (i : I a.val) : ∀ᵐ p ∂volume, p ∉ B a → f a i p = 0 :=
    responseCalibration_translate_support (-b) (e a.val i)
  exact @responseCalibration_full_five_remainder_le J inferInstance decJ (fun a => I a.val)
    H S f hf hfo B hB hfs hd k l P Q hdeg m r hr (fun w => F (E w)) ε hε.le hF n n' x y hx hy hnx hny

end QG.Scalar.Fields
