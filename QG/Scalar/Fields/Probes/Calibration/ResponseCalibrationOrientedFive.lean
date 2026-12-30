import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationCubicExpansion
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveHS

/-! The five-leg majorant is unchanged under the physical cubic polarization. -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate ENNReal

namespace QG.Scalar.Fields
open ScalarModel Boson Scattering
open private pairSlot fiveOutput fiveOutput_norm_le ofReal_finset_prod_sq
  from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveHS
open private commutingBranch_valid from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationCubicExpansion

private theorem rotateScalar_normAmp (f : Amp) : normAmp (rotateScalar f) = normAmp f := by
  simp only [normAmp, rotateScalar, sign_pair, undo_pair]

private theorem realMate_normAmp (f : Amp) : normAmp (realMate f) = normAmp f := by
  simp only [normAmp, mate_pair, Complex.conj_re]

private theorem commutingBranch_normAmp (out : Bool) {f : Amp} (hf : Amplitude f) :
    normAmp (responseCalibrationCommutingBranch out f) = (Real.sqrt 2)⁻¹ * normAmp f := by
  have h (g : Amp) (hg : Amplitude g) (z : ℂ) : normAmp (z • g) = ‖z‖ * normAmp g := by
    rw [← ampLp_norm (amplitude_smul z hg), ampLp_smul z hg, norm_smul, ampLp_norm hg]
  have h₂ : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  cases out
  · unfold responseCalibrationCommutingBranch
    simp only [Bool.false_eq_true, ite_false, h _ (rotate_valid hf), rotateScalar_normAmp,
      norm_div, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg h₂, one_div]
  · unfold responseCalibrationCommutingBranch
    simp only [ite_true, h _ (mate_valid (rotate_valid hf)), realMate_normAmp, rotateScalar_normAmp,
      norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg h₂, one_div]

private theorem commutingBranch_normAmp_le (out : Bool) {f : Amp} (hf : Amplitude f) :
    normAmp (responseCalibrationCommutingBranch out f) ≤ normAmp f := by
  rw [commutingBranch_normAmp out hf]
  have h₂ : 1 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (inv_le_one_of_one_le₀ h₂)

private def orientedFiveColumn (out : Fin 5 → Bool) (y : Fin 5 → Amp) (i : Fin 5) : Amp :=
  if pairSlot i then y i else responseCalibrationCommutingBranch (out i) (y i)

/-- The first pair slot is outgoing and the second incoming. Each of the
three cubic slots uses the orientation of its original occupation. -/
def responseCalibrationOrientedFiveOutput (c : Constants) (j : ℕ) (ρ μ : ℝ → ℝ)
    (s : Fin 3 → ℝ) (out : Fin 5 → Bool) (y : Fin 5 → Amp) : ℂ :=
  fiveOutput c j ρ μ s (orientedFiveColumn out y)

theorem responseCalibration_orientedFiveOutput_norm_le (c : Constants) (j : ℕ) (ρ μ : ℝ → ℝ)
    (s : Fin 3 → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hC : ∀ f g h : Amp, Amplitude f → Amplitude g → Amplitude h →
      ‖responseCalibrationCubicValue c j ρ μ s f g h‖ ≤ D * normAmp f * normAmp g * normAmp h)
    (out : Fin 5 → Bool) (y : Fin 5 → Amp) (hy : ∀ i, Amplitude (y i)) :
    ‖responseCalibrationOrientedFiveOutput c j ρ μ s out y‖ ≤ D * ∏ i, normAmp (y i) := by
  have hv (i : Fin 5) : Amplitude (orientedFiveColumn out y i) := by
    unfold orientedFiveColumn
    split
    · exact hy i
    · exact commutingBranch_valid _ (hy i)
  have hn (i : Fin 5) : normAmp (orientedFiveColumn out y i) ≤ normAmp (y i) := by
    unfold orientedFiveColumn
    split
    · exact le_rfl
    · exact commutingBranch_normAmp_le _ (hy i)
  exact (fiveOutput_norm_le c j ρ μ s D hC _ hv).trans
    (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) (fun i _ => hn i)) hD)

def responseCalibrationDividedFiveColumns (c : Constants) (g : Space3 → ℝ) (b : Space3)
    (r t : ℝ) (s : Fin 3 → ℝ) (mark : Fin 5 → Option Bool) (f : Fin 5 → Amp) (i : Fin 5) : Amp :=
  responseCalibrationDividedLeg c g (responseCalibrationFiveScales t s i) r (mark i) (pairSlot i) b (f i)

/-- Divided signed input columns followed by the actual polarized cubic.
The signs of the real incident energy marks are left on the original legs. -/
def responseCalibrationOrientedFiveValue (c : Constants) (j : ℕ) (ρ μ : ℝ → ℝ)
    (g : Space3 → ℝ) (b : Space3) (r t : ℝ) (s : Fin 3 → ℝ) (out : Fin 5 → Bool)
    (mark : Fin 5 → Option Bool) (f : Fin 5 → Amp) : ℂ :=
  responseCalibrationOrientedFiveOutput c j ρ μ s out (responseCalibrationDividedFiveColumns c g b r t s mark f)

set_option maxHeartbeats 500000 in
/-- The same translated input lists control every output form with the
given product bound in the five divided column norms. -/
theorem responseCalibration_five_uniform_tensor_approx_of_output (c : Constants)
    {g : Space3 → ℝ} (hg : Measurable g) (hG : ∀ p, |g p| ≤ 1) (hgi : Integrable g)
    (t : ℝ) (s : Fin 3 → ℝ) (hv : ∀ i, 0 < responseCalibrationFiveScales t s i)
    (mark : Fin 5 → Option Bool) (D : ℝ)
    {I : ℝ → Type*} (e : ∀ a, I a → QG.Scalar.Laboratory.faceOneBodyBand (responseCalibrationBand a))
    (he : ∀ a, Orthonormal ℂ (e a)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    let v := responseCalibrationFiveScales t s
    ∃ T : ∀ a, Finset (I a), ∀ (output : (Fin 5 → Amp) → ℂ),
      (∀ y, (∀ i, Amplitude (y i)) → ‖output y‖ ≤ D * ∏ i, normAmp (y i)) →
      ∀ (b : Space3) (r : ℝ), 0 < r →
      (∑' a : ∀ i, I (v i),
        let f i := responseCalibrationTranslate (-b) (frameRep (e (v i) (a i)))
        let fp i := if a i ∈ T (v i) then f i else 0
        ENNReal.ofReal ((r^5 * ‖output (responseCalibrationDividedFiveColumns c g b r t s mark f) -
          output (responseCalibrationDividedFiveColumns c g b r t s mark fp)‖)^2)) < ε := by
  classical
  intro v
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
  refine ⟨T, fun output hOut b r hr => ?_⟩
  let f (a : ∀ i, I (v i)) (i : Fin 5) := responseCalibrationTranslate (-b) (frameRep (e (v i) (a i)))
  let fp (a : ∀ i, I (v i)) (i : Fin 5) := if a i ∈ T (v i) then f a i else 0
  let V (a : ∀ i, I (v i)) := output (responseCalibrationDividedFiveColumns c g b r t s mark (f a))
  let Vp (a : ∀ i, I (v i)) := output (responseCalibrationDividedFiveColumns c g b r t s mark (fp a))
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
    have hV : ‖V a‖ ≤ D * ∏ i, normAmp (A i (f a i)) := hOut _ (fun i => hA i (hf a i))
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
      exact (hOut (fun k => A k (fp a k)) (fun k => hA k (by
        by_cases hk : a k ∈ T (v k)
        · rw [show fp a k = f a k from ite_eq_left hk]
          exact hf a k
        · rw [show fp a k = 0 from ite_eq_right hk]
          exact zero_amplitude))).trans_eq (by rw [hProd, mul_zero])
    simp [hVp, h, F]

/-- One translated list per annulus, uniformly in all cubic orientations. -/
theorem responseCalibration_orientedFive_uniform_tensor_approx (c : Constants)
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
    ∃ T : ∀ a, Finset (I a), ∀ (out : Fin 5 → Bool) (b : Space3) (r : ℝ), 0 < r →
      (∑' a : ∀ i, I (v i),
        let f i := responseCalibrationTranslate (-b) (frameRep (e (v i) (a i)))
        let fp i := if a i ∈ T (v i) then f i else 0
        ENNReal.ofReal ((r^5 * ‖responseCalibrationOrientedFiveValue c j ρ μ g b r t s out mark f -
          responseCalibrationOrientedFiveValue c j ρ μ g b r t s out mark fp‖)^2)) < ε := by
  intro v
  obtain ⟨C, hC, hCub⟩ := responseCalibration_cubicValue_bound c hL hH
  let D := C * Real.sqrt (s 2)
  have hv (i : Fin 5) : 0 < v i := by
    fin_cases i
    · exact ht
    · exact ht
    · exact hL.trans_le h₀
    · exact hL.trans_le h₁
    · exact h₂
  obtain ⟨T, hT⟩ := responseCalibration_five_uniform_tensor_approx_of_output c hg hG hgi t s hv mark D e he hε
  refine ⟨T, fun out b r hr => hT (responseCalibrationOrientedFiveOutput c j ρ μ s out) ?_ b r hr⟩
  exact responseCalibration_orientedFiveOutput_norm_le c j ρ μ s (mul_nonneg hC (Real.sqrt_nonneg _))
    (fun f g h hf hg hh => (hCub j ρ μ hρ hμ hρ₁ hμ₁ s h₀ h₀H h₁ h₁H h₂ h₂H f g h hf hg hh).2) out

end QG.Scalar.Fields
