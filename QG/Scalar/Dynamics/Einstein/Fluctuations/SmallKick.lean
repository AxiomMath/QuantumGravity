import QG.Scalar.Fields.Transfers.MovingDisplacementPolynomial
import QG.Scalar.Fields.Probes.Moments.ResponseLiteralStone
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

/-! Uniform laboratory energy bounds for the ordinary factors of a small kick. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields QG.Spectral
open private weightAmp_budget labelWeight_nonneg labelWeight_ge_one frequency_labelWeight_le
  from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private freeEnergyFrequency_measurable from QG.Scalar.Integration.Calibration.OrdinaryEnergyConjugation
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

private theorem smallKick_frequency_dilate {L : ℝ} (hL : 0 < L) (h t : ℝ) (f : Amp) :
    weightAmp (fun k => h * ‖k‖) (t • dilate L f) =
      (t / L) • dilate L (weightAmp (fun k => h * ‖k‖) f) := by
  have hTL : (t / L : ℝ) * L = t := div_mul_cancel₀ _ hL.ne'
  funext k i
  simp only [weightAmp, dilate, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
    norm_smul, Real.norm_of_nonneg hL.le, Complex.ofReal_mul]
  have hTL' : ((t / L : ℝ) : ℂ) * (L : ℂ) = (t : ℂ) := by exact_mod_cast hTL
  linear_combination -((h : ℂ) * (‖k‖ : ℂ) * (L ^ (3/2 : ℝ) : ℝ) * f (L • k) i) * hTL'

/-- Both signs of the ordinary bounded-strength kick preserve the same
laboratory free-energy graph with one constant for all dilations `L ≥ 1`. -/
theorem small_kick_ordinary_power {H : Hilbert} (c : Constants) (S : Sectors H)
    (z : Label) (m : ℕ) : ∃ C > (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ t : ℝ, |t| ≤ 1 →
      ∀ {v w : H.E}, Graph ((S.fock c.hbar).energy.power m) v w →
        (S.fock c.hbar).energy.graphBound m (S.displacement (t • dilate L (amplitude c.hbar z)) v)
          (C * ‖w‖) := by
  let f := amplitude c.hbar z
  let ω (k : Space3) := c.hbar * ‖k‖
  let F := weightAmp ω f
  let N := c.hbar * normAmp (weightAmp (labelWeight (m + 2)) f)
  have hN : 0 ≤ N := mul_nonneg c.quantum.le (Real.sqrt_nonneg _)
  have hf : Amplitude f := amplitude_valid c.quantum z
  have hfW : Amplitude (weightAmp (labelWeight (m + 2)) f) :=
    weighted_amplitude_valid (m + 2) c.quantum z
  have hωm : Measurable ω := freeEnergyFrequency_measurable c.hbar
  have hω (k : Space3) : 0 ≤ ω k := mul_nonneg c.quantum.le (norm_nonneg _)
  have hF : Amplitude F := (weightAmp_budget hf hωm hfW c.quantum.le fun k => by
    rw [abs_of_nonneg (hω k), abs_of_nonneg (labelWeight_nonneg _ k)]
    exact (le_mul_of_one_le_right (hω k) (labelWeight_ge_one 0 k)).trans
      (frequency_labelWeight_le c.quantum.le (by omega : 0 + 1 ≤ m + 2) k)).1
  have hFW (j : ℕ) (hj : j + 1 ≤ m + 2) :
      Amplitude (weightAmp (labelWeight j) F) ∧ normAmp (weightAmp (labelWeight j) F) ≤ N := by
    have he : weightAmp (labelWeight j) F = weightAmp (fun k => ω k * labelWeight j k) f := by
      funext k i
      simp only [F, weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    rw [he]
    refine weightAmp_budget hf (hωm.mul (LabelBounds.measurable_labelWeight j)) hfW
      c.quantum.le fun k => ?_
    rw [abs_of_nonneg (mul_nonneg (hω k) (labelWeight_nonneg j k)),
      abs_of_nonneg (labelWeight_nonneg _ k)]
    exact frequency_labelWeight_le c.quantum.le hj k
  obtain ⟨K, hK, hPoly⟩ := moving_displacement_power_polynomial S c.quantum m
  let A := normAmp f * normAmp F
  have hA : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨(3 + K * N + A)^m, by positivity, ?_⟩
  intro L hL t ht v w hv
  have hL₀ := zero_lt_one.trans_le hL
  let g := t • dilate L f
  let u := weightAmp ω g
  have he : u = (t / L) • dilate L F := smallKick_frequency_dilate hL₀ c.hbar t f
  have hg : Amplitude g := line_valid (dilate_valid hL₀ hf) t
  have hgW : Amplitude (weightAmp (labelWeight 1) g) :=
    (response_scaled_label_weight (c := c) z hL₀ t 1).2.1
  have hu : Amplitude u := he ▸ line_valid (dilate_valid hL₀ hF) (t / L)
  have hs : |t / L| ≤ 1 := by
    rw [abs_div, abs_of_pos hL₀]
    exact (div_le_iff₀ hL₀).mpr (by simpa only [one_mul] using ht.trans hL)
  have huN : normAmp u ≤ normAmp F := by
    rw [he, normAmp_real_smul _ (dilate_valid hL₀ hF)]
    simp only [normAmp, dilate_pair hL₀]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hs
  have hgN : normAmp g ≤ normAmp f := by
    dsimp only [g]
    rw [normAmp_real_smul _ (dilate_valid hL₀ hf)]
    simp only [normAmp, dilate_pair hL₀]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) ht
  have hsW : |t / L| * L ^ (3/4 : ℝ) ≤ 1 := by
    rw [abs_div, abs_of_pos hL₀, div_mul_eq_mul_div]
    apply (div_le_iff₀ hL₀).mpr
    rw [one_mul]
    calc
      _ ≤ L ^ (3/4 : ℝ) := mul_le_of_le_one_left (Real.rpow_nonneg hL₀.le _) ht
      _ ≤ L := by
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (3/4 : ℝ) ≤ 1))
  have huW (j : ℕ) (hj : j + 1 ≤ m + 2) :
      Amplitude (weightAmp (labelWeight j) u) ∧ normAmp (weightAmp (labelWeight j) u) ≤ N := by
    obtain ⟨hFWValid, hFWNorm⟩ := hFW j hj
    obtain ⟨hDil, hDilNorm⟩ := response_dilated_label_weight_positive hL₀ hF j hFWValid
    rw [max_eq_left ((inv_le_one₀ hL₀).mpr hL), max_eq_right hL, one_pow, one_mul] at hDilNorm
    rw [he, weightAmp_real_smul]
    refine ⟨line_valid hDil (t / L), ?_⟩
    rw [normAmp_real_smul _ hDil]
    calc
      _ ≤ |t / L| * (L ^ (3/4 : ℝ) * normAmp (weightAmp (labelWeight j) F)) :=
        mul_le_mul_of_nonneg_left hDilNorm (abs_nonneg _)
      _ ≤ N := by
        rw [← mul_assoc]
        exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hsW).trans hFWNorm
  have hωW : Amplitude (weightAmp ω (weightAmp (labelWeight 1) g)) := by
    have he' : weightAmp ω (weightAmp (labelWeight 1) g) = weightAmp (labelWeight 1) u := by
      funext k i
      simp only [u, weightAmp, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he']
    exact (huW 1 (by omega)).1
  have hStone (j : ℕ) (hj : j < m) :
      Amplitude (weightAmp (labelWeight (j + 1)) (Complex.I • u)) ∧
        normAmp (weightAmp (labelWeight (j + 1)) (Complex.I • u)) ≤ N := by
    have he' : weightAmp (labelWeight (j + 1)) (Complex.I • u) =
        Complex.I • weightAmp (labelWeight (j + 1)) u := by
      funext k i
      simp only [weightAmp, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he']
    obtain ⟨hValid, hNorm⟩ := huW (j+1) (by omega)
    have hI := amplitude_smul Complex.I hValid
    refine ⟨hI, ?_⟩
    rwa [← ampLp_norm hI, ampLp_smul _ hValid, norm_smul, Complex.norm_I, one_mul, ampLp_norm hValid]
  have hMean : |(pairAmp g u).re| ≤ A :=
    (Complex.abs_re_le_norm _).trans ((pair_bound hg hu).trans
      (mul_le_mul hgN huN (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  obtain ⟨q, hq, hqN⟩ := hPoly hg hgW hu hωW N hN hStone hv
  refine ⟨q, hq, hqN.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (add_le_add le_rfl hMean) m) (norm_nonneg _)

end QG.Scalar.Dynamics.Einstein
