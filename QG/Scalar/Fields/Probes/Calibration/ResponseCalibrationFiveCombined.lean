import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationFiveValue

/-! The deterministic leading bound for two localized pair slots and three ordered plane
slots, with signed energy on the incident side. -/

noncomputable section
open Set MeasureTheory
open scoped BigOperators

namespace QG.Scalar.Fields
open ScalarModel Boson Scattering

/-- Each slot retains its original annulus. The two pair slots both use $t$. -/
def responseCalibrationFiveScales (t : ℝ) (s : Fin 3 → ℝ) : Fin 5 → ℝ :=
  ![t, t, s 0, s 1, s 2]

/-- The measured deterministic value at the center $b$. The pair uses
the physical output taper on both columns, and the three other columns
feed the original conserving plane. The slot inputs are supplied in
their assigned orientations. -/
def responseCalibrationFiveValue (c : Constants) (j : ℕ) (ρ μ : ℝ → ℝ) (g : Space3 → ℝ)
    (b : Space3) (r t : ℝ) (s : Fin 3 → ℝ) (mark : Fin 5 → Option Bool)
    (f : Fin 5 → Amp) : ℂ :=
  let v i := responseCalibrationFiveScales t s i
  let x i := weightedAmp (f i) (responseCalibrationIncident c (v i) r (mark i))
  let y i := trialLocalizedWave g (responseCalibrationChi (v i))
    (responseCalibrationChi (v i)) b (x i)
  pairAmp (weightedAmp (y 0) (responseCalibrationPairTaper t))
    (weightedAmp (y 1) (responseCalibrationPairTaper t)) *
    responseCalibrationCubicValue c j ρ μ s (y 2) (y 3) (y 4)

/-- The bound is uniform in the center, window, unit dilation divisor
and stage. Each leg retains its own divided occupation factor and any
signed unit-energy cost. -/
theorem responseCalibration_fiveValue_bound
    (c : Constants) {L H : ℝ} (hL : 0 < L) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (ρ μ : ℝ → ℝ) (g : Space3 → ℝ),
      Measurable ρ → Measurable μ → (∀ x, |ρ x| ≤ 1) → (∀ x, |μ x| ≤ 1) →
      Measurable g → (∀ x, |g x| ≤ 1) → Integrable g →
      ∀ (b : Space3) (r t : ℝ) (s : Fin 3 → ℝ),
        0 < r → 0 < t → L ≤ s 0 → 2 * s 0 ≤ H → L ≤ s 1 → 2 * s 1 ≤ H →
        0 < s 2 → s 2 ≤ H →
      ∀ (mark : Fin 5 → Option Bool) (f : Fin 5 → Amp), (∀ i, Amplitude (f i)) →
      ‖responseCalibrationFiveValue c j ρ μ g b r t s mark f‖ ≤
        C * min 1 t⁻¹ * Real.sqrt (s 2) *
          ∏ i : Fin 5, (Real.sqrt (responseCalibrationFiveScales t s i) * normAmp (f i) / r) *
            responseCalibrationMarkCost c (responseCalibrationFiveScales t s i) (mark i) := by
  obtain ⟨D, hD, hCubic⟩ := responseCalibration_cubicValue_bound c hL hH
  let J := Real.sqrt (2 * c.hbar)
  refine ⟨D * J^5, mul_nonneg hD (pow_nonneg (Real.sqrt_nonneg _) _), ?_⟩
  intro j ρ μ g hρm hμm hρ hμ hgm hG hgi b r t s hr ht h₀ h₀H h₁ h₁H h₂ h₂H mark f hf
  let v := responseCalibrationFiveScales t s
  let x (i : Fin 5) := weightedAmp (f i) (responseCalibrationIncident c (v i) r (mark i))
  let y (i : Fin 5) :=
    trialLocalizedWave g (responseCalibrationChi (v i)) (responseCalibrationChi (v i)) b (x i)
  let W := min 1 t⁻¹
  let z (i : Fin 5) := weightedAmp (y i) (responseCalibrationPairTaper t)
  let q (i : Fin 5) := (Real.sqrt (v i) * normAmp (f i) / r) *
    responseCalibrationMarkCost c (v i) (mark i)
  have hW : 0 ≤ W := le_min zero_le_one (inv_nonneg.mpr ht.le)
  have hv (i : Fin 5) : 0 < v i := by
    fin_cases i
    · exact ht
    · exact ht
    · exact hL.trans_le h₀
    · exact hL.trans_le h₁
    · exact h₂
  have hx (i : Fin 5) := calibration_weight_bound (hf i)
    (responseCalibrationIncident_measurable c (v i) r (mark i))
    (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hr.le)
      (responseCalibrationMarkCost_nonneg c (hv i).le (mark i)))
    (responseCalibrationIncident_le c (hv i) hr (mark i))
  have hy (i : Fin 5) := responseCalibration_localize_bound hgm hG hgi b (v i) (hx i).1
  have hz (i : Fin 5) := calibration_weight_bound (hy i).1
    (responseCalibrationPairTaper_measurable t) (Real.sqrt_nonneg _)
    (responseCalibrationPairTaper_le ht)
  have hyq (i : Fin 5) : normAmp (y i) ≤ J * q i := by
    refine (hy i).2.trans ((hx i).2.trans_eq ?_)
    have he : c.hbar * (2 * v i) = (2 * c.hbar) * v i := by ring
    rw [he, Real.sqrt_mul (mul_nonneg (by norm_num) c.quantum.le)]
    dsimp only [J, q]
    ring
  have hq (i : Fin 5) : 0 ≤ q i :=
    mul_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hr.le)
      (responseCalibrationMarkCost_nonneg c (hv i).le (mark i))
  have hPair : ‖pairAmp (z 0) (z 1)‖ ≤ W * (J * q 0) * (J * q 1) := by
    have hzi (i : Fin 5) : normAmp (z i) ≤ Real.sqrt W * (J * q i) :=
      (hz i).2.trans (mul_le_mul_of_nonneg_left (hyq i) (Real.sqrt_nonneg _))
    refine (pair_bound (hz 0).1 (hz 1).1).trans ((mul_le_mul (hzi 0) (hzi 1)
      (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hq 0)))).trans_eq ?_)
    calc
      _ = (Real.sqrt W)^2 * (J * q 0) * (J * q 1) := by ring
      _ = _ := by rw [Real.sq_sqrt hW]
  have hTri : ‖responseCalibrationCubicValue c j ρ μ s (y 2) (y 3) (y 4)‖ ≤
      D * Real.sqrt (s 2) * (J * q 2) * (J * q 3) * (J * q 4) := by
    refine (hCubic j ρ μ hρm hμm hρ hμ s h₀ h₀H h₁ h₁H h₂ h₂H
      (y 2) (y 3) (y 4) (hy 2).1 (hy 3).1 (hy 4).1).2.trans ?_
    have hJ : 0 ≤ J := Real.sqrt_nonneg _
    have hY (i : Fin 5) : 0 ≤ normAmp (y i) := Real.sqrt_nonneg _
    have hJq (i : Fin 5) : 0 ≤ J * q i := mul_nonneg hJ (hq i)
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hyq 2)
      (mul_nonneg hD (Real.sqrt_nonneg _))) (hyq 3) (hY 3)
      (mul_nonneg (mul_nonneg hD (Real.sqrt_nonneg _)) (hJq 2))) (hyq 4) (hY 4)
      (mul_nonneg (mul_nonneg (mul_nonneg hD (Real.sqrt_nonneg _)) (hJq 2)) (hJq 3))
  change ‖pairAmp (z 0) (z 1) * responseCalibrationCubicValue c j ρ μ s (y 2) (y 3) (y 4)‖ ≤
    D * J^5 * W * Real.sqrt (s 2) * ∏ i : Fin 5, q i
  rw [norm_mul]
  have hJ : 0 ≤ J := Real.sqrt_nonneg _
  have hp : 0 ≤ W * (J * q 0) * (J * q 1) :=
    mul_nonneg (mul_nonneg hW (mul_nonneg hJ (hq 0))) (mul_nonneg hJ (hq 1))
  refine (mul_le_mul hPair hTri (norm_nonneg _) hp).trans_eq ?_
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_one]
  change _ = D * J^5 * W * Real.sqrt (s 2) * (q 0 * (q 1 * (q 2 * (q 3 * q 4))))
  ring

end QG.Scalar.Fields
