import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationLegHS
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationTensorTail

/-! Uniform finite-span Hilbert tensor approximation for the divided quintic. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Classical ENNReal InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Scattering

private def pairSlot (i : Fin 5) : Bool := decide (i.val < 2)

private def fiveOutput (c : Constants) (j : ℕ) (ρ μ : ℝ → ℝ) (s : Fin 3 → ℝ)
    (y : Fin 5 → Amp) : ℂ :=
  pairAmp (y 0) (y 1) * responseCalibrationCubicValue c j ρ μ s (y 2) (y 3) (y 4)

private theorem fiveValue_eq_output (c : Constants) (j : ℕ) (ρ μ : ℝ → ℝ)
    (g : Space3 → ℝ) (b : Space3) (r t : ℝ) (s : Fin 3 → ℝ)
    (mark : Fin 5 → Option Bool) (f : Fin 5 → Amp) :
    responseCalibrationFiveValue c j ρ μ g b r t s mark f = fiveOutput c j ρ μ s
      (fun i => responseCalibrationDividedLeg c g (responseCalibrationFiveScales t s i)
        r (mark i) (pairSlot i) b (f i)) := by
  unfold responseCalibrationFiveValue fiveOutput
  dsimp only [responseCalibrationDividedLeg]
  change _ = pairAmp
    (trialLocalizedWave g (responseCalibrationChi t) (responseCalibrationPairTaper t) b
      (weightedAmp (f 0) (responseCalibrationIncident c t r (mark 0))))
    (trialLocalizedWave g (responseCalibrationChi t) (responseCalibrationPairTaper t) b
      (weightedAmp (f 1) (responseCalibrationIncident c t r (mark 1)))) * _
  rw [responseCalibration_localize_pair_eq, responseCalibration_localize_pair_eq]
  rfl

private theorem fiveOutput_norm_le (c : Constants) (j : ℕ) (ρ μ : ℝ → ℝ) (s : Fin 3 → ℝ)
    (D : ℝ) (hC : ∀ f g h : Amp, Amplitude f → Amplitude g → Amplitude h →
      ‖responseCalibrationCubicValue c j ρ μ s f g h‖ ≤ D * normAmp f * normAmp g * normAmp h)
    (y : Fin 5 → Amp) (hy : ∀ i, Amplitude (y i)) :
    ‖fiveOutput c j ρ μ s y‖ ≤ D * ∏ i, normAmp (y i) := by
  rw [fiveOutput, norm_mul]
  refine (mul_le_mul (pair_bound (hy 0) (hy 1)) (hC _ _ _ (hy 2) (hy 3) (hy 4))
    (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq ?_
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_one]
  change _ = D * (normAmp (y 0) * (normAmp (y 1) * (normAmp (y 2) * (normAmp (y 3) * normAmp (y 4)))))
  ring

private theorem ofReal_finset_prod_sq {I : Type*} (S : Finset I) (f : I → ℝ) :
    ENNReal.ofReal ((∏ i ∈ S, f i)^2) = ∏ i ∈ S, ENNReal.ofReal ((f i)^2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, mul_pow,
      ENNReal.ofReal_mul (sq_nonneg _), ih]

/-- The finite projection on the actual translated annular modes acts by
exactly the basis-column cutoff used in the coefficient sum. -/
theorem responseCalibration_translated_projection_column {I : Type*} (s : ℝ)
    (e : I → QG.Scalar.Laboratory.faceOneBodyBand (responseCalibrationBand s)) (he : Orthonormal ℂ e)
    (T : Finset I) (b : Space3) (k : I) :
    let f i := responseCalibrationTranslate (-b) (frameRep (e i))
    (∑ i ∈ T, pairAmp (f i) (f k) • f i) = if k ∈ T then f k else 0 := by
  classical
  intro f
  have h (i : I) : pairAmp (f i) (f k) = if i = k then 1 else 0 := by
    dsimp only [f]
    rw [responseCalibration_translate_pair,
      ← ampLp_inner (QG.Scalar.Laboratory.faceOneBodyBand_valid (e i)) (QG.Scalar.Laboratory.faceOneBodyBand_valid (e k)),
      QG.Scalar.Laboratory.ampLp_faceOneBodyBand_rep, QG.Scalar.Laboratory.ampLp_faceOneBodyBand_rep]
    exact (orthonormal_iff_ite.mp he) i k
  simp_rw [h, ite_smul, one_smul, zero_smul]
  exact Finset.sum_ite_eq' _ _ _

set_option maxHeartbeats 500000 in
/-- On the original physical screen and annuli, choose the input spans once
at the given stage. Both occurrences of the same annulus use one common
list, even with different signs or inserted energies. Uniformly in the window
centre and in every positive divisor, the squared Hilbert tensor error of
the projected measured value is arbitrarily small after factoring its five
divisors out. Coefficients use the incoming and outgoing orientations already
present in `responseCalibrationFiveValue`. -/
theorem responseCalibration_five_uniform_tensor_approx (c : Constants)
    {L₀ H₀ : ℝ} (hL : 0 < L₀) (hH : 0 ≤ H₀)
    (j : ℕ) {ρ μ : ℝ → ℝ} (hρ : Measurable ρ) (hμ : Measurable μ)
    (hρ₁ : ∀ x, |ρ x| ≤ 1) (hμ₁ : ∀ x, |μ x| ≤ 1)
    {g : Space3 → ℝ} (hg : Measurable g) (hG : ∀ p, |g p| ≤ 1) (hgi : Integrable g)
    {t : ℝ} (ht : 0 < t) (s : Fin 3 → ℝ)
    (h₀ : L₀ ≤ s 0) (h₀H : 2 * s 0 ≤ H₀) (h₁ : L₀ ≤ s 1) (h₁H : 2 * s 1 ≤ H₀)
    (h₂ : 0 < s 2) (h₂H : s 2 ≤ H₀) (mark : Fin 5 → Option Bool)
    {I : ℝ → Type*} (e : ∀ a, I a → QG.Scalar.Laboratory.faceOneBodyBand (responseCalibrationBand a))
    (he : ∀ a, Orthonormal ℂ (e a)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    let v := responseCalibrationFiveScales t s
    ∃ T : ∀ a, Finset (I a), ∀ b : Space3, ∀ r : ℝ, 0 < r →
      (∑' a : ∀ i, I (v i),
        let f i := responseCalibrationTranslate (-b) (frameRep (e (v i) (a i)))
        let fp i := if a i ∈ T (v i) then f i else 0
        ENNReal.ofReal ((r^5 * ‖responseCalibrationFiveValue c j ρ μ g b r t s mark f -
          responseCalibrationFiveValue c j ρ μ g b r t s mark fp‖)^2)) < ε := by
  classical
  intro v
  obtain ⟨C, hC, hCub⟩ := responseCalibration_cubicValue_bound c hL hH
  let D := C * Real.sqrt (s 2)
  have hOut (y : Fin 5 → Amp) (hy : ∀ i, Amplitude (y i)) :
      ‖fiveOutput c j ρ μ s y‖ ≤ D * ∏ i, normAmp (y i) :=
    fiveOutput_norm_le c j ρ μ s D (fun f g h hf hg hh =>
      (hCub j ρ μ hρ hμ hρ₁ hμ₁ s h₀ h₀H h₁ h₁H h₂ h₂H f g h hf hg hh).2) y hy
  have hv (i : Fin 5) : 0 < v i := by
    fin_cases i
    · exact ht
    · exact ht
    · exact hL.trans_le h₀
    · exact hL.trans_le h₁
    · exact h₂
  let Z (i : Fin 5) (a : I (v i)) : ℝ :=
    normAmp (responseCalibrationDividedLeg c g (v i) 1 (mark i) (pairSlot i) 0 (frameRep (e (v i) a)))
  let W (i : Fin 5) (a : I (v i)) : ℝ≥0∞ := ENNReal.ofReal (Z i a ^ 2)
  have hW (i : Fin 5) : (∑' a, W i a) ≠ ∞ := by
    have hsum := responseCalibration_dividedLeg_sq_summable c hg hG hgi (hv i) one_pos
      (mark i) (pairSlot i) (e (v i)) (he (v i))
    dsimp only [W]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum]
    exact ENNReal.ofReal_ne_top
  obtain ⟨T, hT⟩ := responseCalibration_uniform_tensor_tail v W hW
    (C := ENNReal.ofReal (D^2)) ENNReal.ofReal_ne_top hε
  refine ⟨T, fun b r hr => ?_⟩
  let f (a : ∀ i, I (v i)) (i : Fin 5) :=
    responseCalibrationTranslate (-b) (frameRep (e (v i) (a i)))
  let fp (a : ∀ i, I (v i)) (i : Fin 5) := if a i ∈ T (v i) then f a i else 0
  let V (a : ∀ i, I (v i)) := responseCalibrationFiveValue c j ρ μ g b r t s mark (f a)
  let Vp (a : ∀ i, I (v i)) := responseCalibrationFiveValue c j ρ μ g b r t s mark (fp a)
  let A (i : Fin 5) (u : Amp) := responseCalibrationDividedLeg c g (v i) r (mark i) (pairSlot i) b u
  let F (a : ∀ i, I (v i)) := ENNReal.ofReal ((r^5 * ‖V a‖)^2)
  have hf (a : ∀ i, I (v i)) (i : Fin 5) : Amplitude (f a i) :=
    responseCalibration_translate_valid (-b) (QG.Scalar.Laboratory.faceOneBodyBand_valid (e (v i) (a i)))
  have hA (i : Fin 5) {u : Amp} (hu : Amplitude u) : Amplitude (A i u) :=
    responseCalibration_dividedLeg_valid c hg hG hgi (hv i) hr (mark i) (pairSlot i) b hu
  have hA0 (i : Fin 5) : A i 0 = 0 := by
    funext p a
    simp [A, responseCalibrationDividedLeg, weightedAmp, trialLocalizedWave]
  have hZA (a : ∀ i, I (v i)) (i : Fin 5) : r * normAmp (A i (f a i)) = Z i (a i) := by
    rw [show r * normAmp (A i (f a i)) = _ from responseCalibration_dividedLeg_norm_scale
      c hg hG hgi (hv i) hr (mark i) (pairSlot i) b (hf a i)]
    rw [← responseCalibration_translate_norm b, responseCalibration_dividedLeg_translate]
  have hF (a : ∀ i, I (v i)) : F a ≤ ENNReal.ofReal (D^2) * ∏ i, W i (a i) := by
    have hV : ‖V a‖ ≤ D * ∏ i, normAmp (A i (f a i)) := by
      unfold V
      rw [fiveValue_eq_output]
      exact hOut _ (fun i => hA i (hf a i))
    have hScaled : r^5 * ‖V a‖ ≤ D * ∏ i, Z i (a i) := by
      refine (mul_le_mul_of_nonneg_left hV (pow_nonneg hr.le _)).trans_eq ?_
      have hDiv : (∏ _i : Fin 5, r) = r^5 := by simp
      rw [mul_left_comm (r^5) D, ← hDiv, ← Finset.prod_mul_distrib]
      simp_rw [hZA]
    refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hScaled 2)).trans_eq ?_
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), ofReal_finset_prod_sq]
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun a => ?_) (hT F hF)
  change ENNReal.ofReal ((r^5 * ‖V a - Vp a‖)^2) ≤ if ∀ i, a i ∈ T (v i) then 0 else F a
  by_cases h : ∀ i, a i ∈ T (v i)
  · have heq : fp a = f a := funext fun i => ite_eq_left (h i)
    simp [Vp, V, heq, h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hi' : A i (fp a i) = 0 := by rw [show fp a i = 0 from ite_eq_right hi, hA0]
    have hProd : (∏ k, normAmp (A k (fp a k))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi', normAmp_zero])
    have hVp : Vp a = 0 := by
      apply norm_le_zero_iff.mp
      unfold Vp
      rw [fiveValue_eq_output]
      exact (hOut _ (fun k => hA k (by
        by_cases hk : a k ∈ T (v k)
        · rw [show fp a k = f a k from ite_eq_left hk]
          exact hf a k
        · rw [show fp a k = 0 from ite_eq_right hk]
          exact zero_amplitude))).trans_eq (by rw [hProd, mul_zero])
    simp [hVp, h, F]

end QG.Scalar.Fields
