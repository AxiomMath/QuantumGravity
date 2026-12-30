import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockCenteredEnergy
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonAnnular

/-! Centered ordinary-displacement moments of bounded annular labels. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private closing_weighted_amplitude from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonAnnular

variable {H : Hilbert}

/-- An annular displacement has a centered energy graph whose price is
linear in the label per power. Its mean is bounded separately. -/
theorem rareReturn_closing_displaced_annular_centered_power {h : ℝ}
    (S : Sectors H) (hh : 0 < h) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {r R : ℝ}, 0 < r → 0 ≤ R → ∀ {g : Amp}, Amplitude g →
      (∀ᵐ k ∂volume, ¬(r ≤ ‖k‖ ∧ ‖k‖ ≤ R) → g k = 0) →
      ∀ {v z : H.E}, Graph ((S.fock h).energy.power m) v z →
        let W := (1+R)^m * (1+r^(-3/4 : ℝ))
        let a := (pairAmp g (weightAmp (fun k => h*‖k‖) g)).re
        |a| ≤ h*R*(normAmp g)^2 ∧ ∃ y,
          Graph ((S.fock h).energy.mult fun e : ℝ => ((e-a : ℝ) : ℂ)^m)
            (S.displacement g v) y ∧
          ‖y‖ ≤ (2+C*(h*R*W*normAmp g))^m * ‖z‖ := by
  obtain ⟨C, hC, hPoly⟩ := rareReturn_closing_displaced_centered_power S hh m
  refine ⟨C, hC, ?_⟩
  intro r R hr hR g hg hSupport v z hz W a
  let ω (k : Space3) := h*‖k‖
  let W₁ := (1+R)^1 * (1+r^(-3/4 : ℝ))
  have hωm : Measurable ω := measurable_const.mul continuous_norm.measurable
  have hω₀ (k : Space3) : 0 ≤ ω k := mul_nonneg hh.le (norm_nonneg _)
  have hLabel (j : ℕ) (k : Space3) (hk : r ≤ ‖k‖ ∧ ‖k‖ ≤ R) :
      labelWeight j k ≤ (1+R)^j * (1+r^(-3/4 : ℝ)) := by
    dsimp only [labelWeight]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add_right hk.2 1) j)
      (add_le_add_right (Real.rpow_le_rpow_of_nonpos hr hk.1 (by norm_num)) 1)
      (by positivity) (by positivity)
  have hSome : ∀ᵐ k ∂volume, g k ≠ 0 → r ≤ ‖k‖ ∧ ‖k‖ ≤ R :=
    hSupport.mono fun _ h hg' => by by_contra hz; exact hg' (h hz)
  have hg₁ : Amplitude (weightAmp (labelWeight 1) g) := (closing_weighted_amplitude hg
    (LabelBounds.measurable_labelWeight 1) (show 0 ≤ W₁ by dsimp [W₁]; positivity)
    (hSome.mono fun k hk hnz => by
      rw [abs_of_nonneg (by dsimp [labelWeight]; positivity)]
      exact hLabel 1 k (hk hnz))).1
  obtain ⟨hω, hNω⟩ := closing_weighted_amplitude hg hωm (mul_nonneg hh.le hR)
    (hSome.mono fun k hk hnz => by
      rw [abs_of_nonneg (hω₀ k)]
      exact mul_le_mul_of_nonneg_left (hk hnz).2 hh.le)
  have hWeighted (j : ℕ) (hj : j ≤ m) :
      Amplitude (weightAmp (fun k => ω k * labelWeight j k) g) ∧
        normAmp (weightAmp (fun k => ω k * labelWeight j k) g) ≤ h*R*W*normAmp g := by
    apply closing_weighted_amplitude hg (hωm.mul (LabelBounds.measurable_labelWeight j))
      (by dsimp [W]; positivity)
    filter_upwards [hSome] with k hk hnz
    change |ω k * labelWeight j k| ≤ h * R * W
    rw [abs_of_nonneg (mul_nonneg (hω₀ k) (by dsimp [labelWeight]; positivity))]
    apply mul_le_mul (mul_le_mul_of_nonneg_left (hk hnz).2 hh.le) _
      (by dsimp [labelWeight]; positivity) (by positivity)
    exact (hLabel j k (hk hnz)).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith) hj) (by positivity))
  have hω₁ : Amplitude (weightAmp ω (weightAmp (labelWeight 1) g)) := by
    have he : weightAmp ω (weightAmp (labelWeight 1) g) =
        weightAmp (fun k => ω k * labelWeight 1 k) g := by funext k i; simp [weightAmp, mul_assoc]
    rw [he]
    exact (closing_weighted_amplitude hg (hωm.mul (LabelBounds.measurable_labelWeight 1))
      (show 0 ≤ h*R*W₁ by dsimp [W₁]; positivity) (hSome.mono fun k hk hnz => by
        change |ω k * labelWeight 1 k| ≤ h * R * W₁
        rw [abs_of_nonneg (mul_nonneg (hω₀ k) (by dsimp [labelWeight]; positivity))]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hk hnz).2 hh.le) (hLabel 1 k (hk hnz))
          (by dsimp [labelWeight]; positivity) (by positivity))).1
  have hB : 0 ≤ h*R*W*normAmp g := by dsimp [W, normAmp]; positivity
  have hStone (j : ℕ) (hj : j < m) :
      let f := weightAmp (labelWeight (j+1)) (Complex.I • weightAmp ω g)
      Amplitude f ∧ normAmp f ≤ h*R*W*normAmp g := by
    have he : weightAmp (labelWeight (j+1)) (Complex.I • weightAmp ω g) =
        Complex.I • weightAmp (fun k => ω k * labelWeight (j+1) k) g := by
      funext k i
      simp only [weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    rw [he]
    obtain ⟨hf, hfN⟩ := hWeighted (j+1) (Nat.succ_le_of_lt hj)
    have hIf := amplitude_smul Complex.I hf
    refine ⟨hIf, ?_⟩
    rw [← ampLp_norm hIf, ampLp_smul _ hf, norm_smul, Complex.norm_I, one_mul, ampLp_norm hf]
    exact hfN
  have hMean : |(pairAmp g (weightAmp ω g)).re| ≤ h*R*(normAmp g)^2 := by
    calc
      _ ≤ ‖pairAmp g (weightAmp ω g)‖ := Complex.abs_re_le_norm _
      _ ≤ normAmp g * normAmp (weightAmp ω g) := pair_bound hg hω
      _ ≤ normAmp g * (h*R*normAmp g) := mul_le_mul_of_nonneg_left hNω (by dsimp [normAmp]; positivity)
      _ = _ := by ring
  exact ⟨hMean, hPoly hg hg₁ hω hω₁ _ hB hStone hz⟩

end QG.Scalar.Fields
