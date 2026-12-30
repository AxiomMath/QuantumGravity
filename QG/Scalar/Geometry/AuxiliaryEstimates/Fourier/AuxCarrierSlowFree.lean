import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierSlowMultipliers
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFreeTraces

/-! Quadratic slow scores for the actual free Cauchy rate slots. -/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical QG.Geometry

private def scaleMode (a : ℂ) (f : ModeDensity) : ModeDensity := fun l k => a * f l k

private theorem carrierDividedMode_scale (Q : ℝ) (a : ℂ) (f : ModeDensity) :
    carrierDividedMode Q (scaleMode a f) = scaleMode a (carrierDividedMode Q f) := by
  funext l k
  simp only [carrierDividedMode, scaleMode]
  ring

private theorem carrierMeanMode_scale (a : ℂ) (f : ModeDensity) :
    carrierMeanMode (scaleMode a f) = scaleMode a (carrierMeanMode f) := by
  funext l k
  by_cases hl : l = 0 <;> simp [carrierMeanMode, scaleMode, hl]

/-- Both carrier directions obey the quadratic divided-rate and mean-rate
prices in the initial free slots. The division uses the full shifted
frequency, while the mean derivative spends one ordinary envelope order. -/
theorem carrierFreeRates_slowBudgets (c : Constants) {S Q B : ℝ} {u : CarrierData}
    (hu : CarrierInput S Q B u) {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2) (j : RateIndex) :
    let b := freeCarrierConstant c * ENNReal.ofReal (B * weakScale S ^ 2)
    modeSourceNorm 45 p (carrierDividedMode Q (carrierFreeRates c Q u j)) ≤ b ∧
    modeSourceNorm 44 p (carrierMeanMode (carrierFreeRates c Q u j)) ≤ b := by
  let a := ENNReal.ofReal (B * weakScale S ^ 2)
  let C := freeCarrierConstant c
  have hC₀ : 1 ≤ C := le_max_left ..
  have hC₁ : ‖(c.kappa : ℂ)‖ₑ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂ : ‖(↑(c.kappa⁻¹ : ℝ) : ℂ)‖ₑ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  let Pr (D : ℝ≥0∞) (f : ModeDensity) :=
    modeSourceNorm 45 p (carrierDividedMode Q f) ≤ D ∧ modeSourceNorm 44 p (carrierMeanMode f) ≤ D
  have hmono {D D' : ℝ≥0∞} {f : ModeDensity} (h : Pr D f) (hle : D ≤ D') : Pr D' f :=
    ⟨h.1.trans hle, h.2.trans hle⟩
  have hscale (z : ℂ) {f : ModeDensity} (h : Pr a f) (hz : ‖z‖ₑ ≤ C) : Pr (C * a) (scaleMode z f) := by
    refine ⟨?_, ?_⟩
    · rw [carrierDividedMode_scale, show scaleMode z _ = (fun l k => z * carrierDividedMode Q f l k) from rfl,
        modeSourceNorm_const_mul]
      exact mul_le_mul' hz h.1
    · rw [carrierMeanMode_scale, show scaleMode z _ = (fun l k => z * carrierMeanMode f l k) from rfl,
        modeSourceNorm_const_mul]
      exact mul_le_mul' hz h.2
  have hp₀ (i : Component) : Pr a (harmonic (u.p i)) := by
    have h := (hu.1.2.2.2.2 i).1
    refine ⟨(modeSourceNorm_divided_harmonic_le Q 45 _ hp).trans ?_,
      (modeSourceNorm_order_mono (by decide : 44 ≤ 45) p _).trans
        ((modeSourceNorm_mean_harmonic_le 45 _ hp).trans ?_)⟩
    · exact (le_add_of_nonneg_left bot_le).trans (le_self_add.trans h)
    · exact le_add_self.trans h
  have hq₀ (i : Component) (k : Axis) : Pr a (harmonic (modulationD Q (u.q i) k)) := by
    have h := (hu.1.2.2.2.2 i).1
    have ha : modeSourceNorm 45 p (harmonic (u.q i)) ≤ a :=
      (modeSourceNorm_harmonic_le_aNorm 45 hp _).trans (le_self_add.trans (le_self_add.trans h))
    have hm := carrier_harmonic_measurable ((u.regular i).1.2.1 0).continuous
    have he := carrier_harmonic_modulationD_ae hu i k
    have hd (l : ℤ) : carrierDividedMode Q (harmonic (modulationD Q (u.q i) k)) l =ᵐ[volume]
        carrierDividedMode Q (phaseModeDerivative Q k (harmonic (u.q i))) l :=
      (he l).mono fun x hx => by simp only [carrierDividedMode, hx]
    have hz (l : ℤ) : carrierMeanMode (harmonic (modulationD Q (u.q i) k)) l =ᵐ[volume]
        carrierMeanMode (phaseModeDerivative Q k (harmonic (u.q i))) l := by
      by_cases hl : l = 0
      · simpa only [carrierMeanMode, hl, ite_true] using he l
      · simp [carrierMeanMode, hl]
    constructor
    · rw [modeSourceNorm_congr_ae hd]
      exact (modeSourceNorm_divided_derivative_le Q k 45 p hm).trans ha
    · rw [modeSourceNorm_congr_ae hz]
      exact (modeSourceNorm_mean_derivative_le Q k 44 p hm).trans ha
  have hzero : Pr (C * a) 0 := by
    have hz (s : ℕ) : modeSourceNorm s p 0 = 0 := by
      have he (l : ℤ) : weightedMode s 0 l = 0 := by funext x; simp [weightedMode]
      simp [modeSourceNorm, he]
    refine ⟨?_, ?_⟩
    · rw [show carrierDividedMode Q 0 = 0 by funext l x; simp [carrierDividedMode], hz]
      exact bot_le
    · rw [show carrierMeanMode 0 = 0 by funext l x; simp [carrierMeanMode], hz]
      exact bot_le
  change Pr (C * a) (carrierFreeRates c Q u j)
  rcases j with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩
  · exact hscale _ (hq₀ (tt i j) k) hC₁
  · exact hscale _ (hp₀ (tt i j)) hC₂
  · exact hmono (hp₀ sc) (le_mul_of_one_le_left bot_le hC₀)
  · exact hmono (hq₀ sc i) (le_mul_of_one_le_left bot_le hC₀)
  · exact hzero
  · exact hzero

end QG.Scalar.Geometry.AuxiliaryPrice
