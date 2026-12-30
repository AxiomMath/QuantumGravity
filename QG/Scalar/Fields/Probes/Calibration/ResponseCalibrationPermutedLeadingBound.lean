import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiniteSymbol
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPermutedCubicBound

/-! The deterministic leading price for the oriented divided columns. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering
open private pairSlot from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveHS
open private measured_amplitude_sum from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiniteSymbol

private theorem measured_dividedLeg_norm_le (c : Constants) {g : Space3 → ℝ}
    (hg : Measurable g) (hG : ∀ p, |g p| ≤ 1) (hgi : Integrable g)
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (mark : Option Bool) (pair : Bool)
    (b : Space3) {f : Amp} (hf : Amplitude f) :
    ‖ampLp (responseCalibrationDividedLeg c g s r mark pair b f)‖ ≤
      (if pair then Real.sqrt (min 1 s⁻¹) else 1) *
      (Real.sqrt (2*c.hbar) * ((Real.sqrt s * normAmp f / r) * responseCalibrationMarkCost c s mark)) := by
  let a := weightedAmp f (responseCalibrationIncident c s r mark)
  let y := trialLocalizedWave g (responseCalibrationChi s) (responseCalibrationChi s) b a
  have ha := calibration_weight_bound hf (responseCalibrationIncident_measurable c s r mark)
    (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hr.le) (responseCalibrationMarkCost_nonneg c hs.le mark))
    (responseCalibrationIncident_le c hs hr mark)
  have hy := responseCalibration_localize_bound hg hG hgi b s ha.1
  have hnorm : normAmp y ≤
      Real.sqrt (2*c.hbar) * ((Real.sqrt s * normAmp f / r) * responseCalibrationMarkCost c s mark) := by
    refine hy.2.trans (ha.2.trans_eq ?_)
    rw [show c.hbar * (2*s) = (2*c.hbar) * s from by ring,
      Real.sqrt_mul (mul_nonneg (by norm_num) c.quantum.le)]
    ring
  rw [ampLp_norm (responseCalibration_dividedLeg_valid c hg hG hgi hs hr mark pair b hf)]
  cases pair
  · simpa only [responseCalibrationDividedLeg, Bool.false_eq_true, ite_false, one_mul] using hnorm
  · change normAmp (trialLocalizedWave g (responseCalibrationChi s) (responseCalibrationPairTaper s) b a) ≤
      Real.sqrt (min 1 s⁻¹) * _
    rw [responseCalibration_localize_pair_eq]
    exact (calibration_weight_bound hy.1 (responseCalibrationPairTaper_measurable s)
      (Real.sqrt_nonneg _) (responseCalibrationPairTaper_le hs)).2.trans
      (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))

/-- Uniform in the stage, centre, patch width and orientation. The sign
marks retain precisely their physical costs in the assigned annuli. -/
theorem responseCalibration_orientedFiveValue_permuted_le (c : Constants) {L H : ℝ} (hL : 0 < L) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) {ρ μ : ℝ → ℝ} (hρ : Measurable ρ) (hμ : Measurable μ)
      (hρ₁ : ∀ x, |ρ x| ≤ 1) (hμ₁ : ∀ x, |μ x| ≤ 1)
      {g : Space3 → ℝ}, Measurable g → (∀ p, |g p| ≤ 1) → Integrable g →
      ∀ (b : Space3) {r t : ℝ}, 0 < r → 0 < t → ∀ (s : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)),
      L ≤ s (σ 0) → 2*s (σ 0) ≤ H → L ≤ s (σ 1) → 2*s (σ 1) ≤ H →
      (∀ i, 0 < s i) → s (σ 2) ≤ H → ∀ (out : Fin 5 → Bool) (mark : Fin 5 → Option Bool)
      (f : Fin 5 → Amp), (∀ i, Amplitude (f i)) →
      ‖responseCalibrationOrientedFiveValue c j ρ μ g b r t s out mark f‖ ≤
        (C * min 1 t⁻¹ * Real.sqrt (s (σ 2)) *
          ∏ i, responseCalibrationMarkCost c (responseCalibrationFiveScales t s i) (mark i)) *
        ∏ i, Real.sqrt (responseCalibrationFiveScales t s i) * normAmp (f i) / r := by
  obtain ⟨D, hD, hCubic⟩ := responseCalibration_cubicValue_bound_permuted c hL hH
  let J := Real.sqrt (2*c.hbar)
  refine ⟨D * J^5, mul_nonneg hD (pow_nonneg (Real.sqrt_nonneg _) _), ?_⟩
  intro j ρ μ hρ hμ hρ₁ hμ₁ g hg hG hgi b r t hr ht s σ h₀ h₀H h₁ h₁H hs h₂H out mark f hf
  let v := responseCalibrationFiveScales t s
  let W (i : Fin 5) := if pairSlot i then Real.sqrt (min 1 (v i)⁻¹) else 1
  let q (i : Fin 5) := Real.sqrt (v i) * normAmp (f i) / r
  let cost (i : Fin 5) := responseCalibrationMarkCost c (v i) (mark i)
  let Y := responseCalibrationDividedFiveColumns c g b r t s mark f
  have hv (i : Fin 5) : 0 < v i := by
    fin_cases i
    · exact ht
    · exact ht
    · exact hs 0
    · exact hs 1
    · exact hs 2
  have hY (i : Fin 5) : Amplitude (Y i) :=
    responseCalibration_dividedLeg_valid c hg hG hgi (hv i) hr (mark i) (pairSlot i) b (hf i)
  have hLeg (i : Fin 5) : normAmp (Y i) ≤ W i * (J * (q i * cost i)) := by
    rw [← ampLp_norm (hY i)]
    exact measured_dividedLeg_norm_le c hg hG hgi (hv i) hr (mark i) (pairSlot i) b (hf i)
  have hPair : (∏ i, W i) = min 1 t⁻¹ := by
    rw [Fin.prod_univ_five]
    change Real.sqrt (min 1 t⁻¹) * Real.sqrt (min 1 t⁻¹) * 1 * 1 * 1 = _
    rw [mul_one, mul_one, mul_one, ← pow_two, Real.sq_sqrt (le_min zero_le_one (inv_nonneg.mpr ht.le))]
  refine (responseCalibration_orientedFiveOutput_norm_le c j ρ μ s
    (mul_nonneg hD (Real.sqrt_nonneg (s (σ 2))))
    (fun F G H hF hG hH => (hCubic j ρ μ hρ hμ hρ₁ hμ₁ s σ h₀ h₀H h₁ h₁H (hs (σ 2)) h₂H F G H hF hG hH).2)
    out Y hY).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) (fun i _ => hLeg i))
    (mul_nonneg hD (Real.sqrt_nonneg _))).trans_eq ?_
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hPair]
  change _ = D * J^5 * min 1 t⁻¹ * Real.sqrt (s (σ 2)) * (∏ i, cost i) * ∏ i, q i
  ring

private theorem measured_ampLp_sum {ι : Type*} (R : Finset ι) (f : ι → Amp)
    (h : ∀ i ∈ R, Amplitude (f i)) : ampLp (∑ i ∈ R, f i) = ∑ i ∈ R, ampLp (f i) := by
  classical
  induction R using Finset.induction_on with
  | empty => simp
  | insert a R ha ih =>
    have hR : ∀ i ∈ R, Amplitude (f i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ampLp_add (h a (Finset.mem_insert_self _ _)) (measured_amplitude_sum R f hR), ih hR]

private theorem measured_combination_norm {ι : Type*} [Fintype ι] (e : ι → Amp)
    (he : ∀ i, Amplitude (e i)) (ho : Orthonormal ℂ (fun i => ampLp (e i))) (z : ι → ℂ) :
    normAmp (∑ i, z i • e i) = Real.sqrt (responseCalibrationRadiusSq z) := by
  let f (i : ι) := z i • e i
  have hF (i : ι) : Amplitude (f i) := amplitude_smul _ (he i)
  have h0 : Amplitude (∑ i, f i) := measured_amplitude_sum _ f fun i _ => hF i
  rw [← ampLp_norm h0, measured_ampLp_sum _ f (fun i _ => hF i)]
  simp_rw [show ∀ i, ampLp (f i) = z i • ampLp (e i) from fun i => ampLp_smul _ (he i)]
  rw [← Real.sqrt_sq (norm_nonneg (∑ i, z i • ampLp (e i))),
    @InnerProductSpace.norm_sq_eq_re_inner ℂ, ho.inner_sum z z Finset.univ]
  simp only [responseCalibrationRadiusSq, map_sum, Complex.conj_mul', ← Complex.ofReal_pow]
  congr 1

end QG.Scalar.Fields
