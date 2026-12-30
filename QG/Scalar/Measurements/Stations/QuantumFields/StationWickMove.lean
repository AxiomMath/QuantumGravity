import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut

/-! Energy graph control for the ordinary low-band translations in the station Wick comparison. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.Boson QG.Recognition QG.Scalar.Fields

set_option autoImplicit false

private theorem stationWickMove_weight_budget {g : Amp} (hg : Amplitude g)
    {w : Space3 → ℝ} (hm : Measurable w) {B : ℝ} (hB : 0 ≤ B)
    (hDom : ∀ᵐ k ∂volume, g k = 0 ∨ |w k| ≤ B) :
    Amplitude (weightAmp w g) ∧ normAmp (weightAmp w g) ≤ B * normAmp g := by
  let f : Amp := (B : ℂ) • g
  have hf : Amplitude f := amplitude_smul _ hg
  have hPoint : ∀ᵐ k ∂volume, ∀ i, ‖weightAmp w g k i‖ ≤ ‖f k i‖ := by
    filter_upwards [hDom] with k hk i
    rcases hk with hk | hk
    · simp [weightAmp, f, hk]
    · simp only [weightAmp, f, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hB]
      exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)
  have hw : Amplitude (weightAmp w g) := by
    refine ⟨fun i => (hf.1 i).mono ?_ (hPoint.mono fun k h => h i), ?_⟩
    · exact hm.complex_ofReal.aestronglyMeasurable.mul (hg.1 i).aestronglyMeasurable
    · filter_upwards [hg.2] with k hk using screen_smul (w k : ℂ) hk
  have hNorm : normAmp (weightAmp w g) ≤ normAmp f := by
    rw [← ampLp_norm hw, ← ampLp_norm hf]
    apply Lp.norm_le_norm_of_ae_le
    simp only [ampLp, dite_eq_left hw, dite_eq_left hf]
    filter_upwards [(packFrame_memLp _ hw).coeFn_toLp, (packFrame_memLp _ hf).coeFn_toLp,
      hPoint] with k hwk hfk hk
    rw [hwk, hfk, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hk i) 2)
  refine ⟨hw, hNorm.trans_eq ?_⟩
  rw [← ampLp_norm hf, show f = (B : ℂ) • g from rfl, ampLp_smul _ hg,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg hB, ampLp_norm hg]

private theorem stationWickMove_radial (r : ℝ) (hr : 0 ≤ r) :
    r * (1 + r ^ (-3 / 4 : ℝ)) ≤ 2 * (1 + r) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  have hQuarter : r ^ (1 / 4 : ℝ) ≤ 1 + r := by
    by_cases hSmall : r ≤ 1
    · exact (Real.rpow_le_one hr.le hSmall (by norm_num)).trans (by linarith)
    · have hLarge : r ^ (1 / 4 : ℝ) ≤ r ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hSmall) (by norm_num)
      rw [Real.rpow_one] at hLarge
      exact hLarge.trans (by linarith)
  have hPower : r * r ^ (-3 / 4 : ℝ) = r ^ (1 / 4 : ℝ) := by
    calc
      _ = r ^ (1 : ℝ) * r ^ (-3 / 4 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hr]; norm_num
  rw [mul_add, mul_one, hPower]
  linarith

/-- The first energy graph is preserved by ordinary displacement by a
unit-norm-bounded amplitude supported at physical energy at most `R`.
The graph norm estimate is uniform over the amplitude and the input. -/
theorem stationWickMove_low_graph_bound {H : Hilbert} {h : ℝ}
    (S : Sectors H) (hh : 0 < h) :
    let E := (S.fock h).energy
    ∃ K > (0 : ℝ), ∀ (R : ℝ), 1 ≤ R → ∀ (g : Amp), Amplitude g → normAmp g ≤ 1 →
      (∀ᵐ k ∂volume, R < h * ‖k‖ → g k = 0) →
      ∀ v z : H.E, Graph (E.power 1) v z →
        ∃ z', Graph (E.power 1) (S.displacement g v) z' ∧ ‖z'‖ ≤ K * (1 + R)^3 * ‖z‖ := by
  intro E
  obtain ⟨C, hC, hMove⟩ := moving_displacement_power_polynomial_without_infrared S hh 1
  let A := 2 * h * (1 + h⁻¹)^2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨4 + C * A, by positivity, ?_⟩
  intro R hR g hg hgNorm hSupp v z hz
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  let ω (k : Space3) := h * ‖k‖
  have hω (k : Space3) : 0 ≤ ω k := mul_nonneg hh.le (norm_nonneg _)
  have hm : Measurable ω := measurable_const.mul continuous_norm.measurable
  let B := A * (1 + R)^2
  have hB : 0 ≤ B := mul_nonneg hA (sq_nonneg _)
  obtain ⟨hEnergy, hEnergyNorm⟩ := stationWickMove_weight_budget hg hm hR₀ (w := ω) (by
    filter_upwards [hSupp] with k hk
    by_cases hCut : R < ω k
    · exact Or.inl (hk hCut)
    · exact Or.inr ((abs_of_nonneg (hω k)).trans_le (le_of_not_gt hCut)))
  have hLabel (k : Space3) (hk : ω k ≤ R) : ω k * labelWeight 1 k ≤ B := by
    have hRad : ‖k‖ ≤ h⁻¹ * R := by
      rw [← div_eq_inv_mul, le_div_iff₀ hh, mul_comm]
      exact hk
    have hRad' : 1 + ‖k‖ ≤ (1 + h⁻¹) * (1 + R) := by
      calc
        _ ≤ 1 + h⁻¹ * R := add_le_add_right hRad _
        _ ≤ _ := by nlinarith [inv_nonneg.mpr hh.le]
    calc
      ω k * labelWeight 1 k = h * (1 + ‖k‖) * (‖k‖ * (1 + ‖k‖ ^ (-3 / 4 : ℝ))) := by
        simp only [ω, labelWeight, pow_one]
        ring
      _ ≤ h * (1 + ‖k‖) * (2 * (1 + ‖k‖)) :=
        mul_le_mul_of_nonneg_left (stationWickMove_radial _ (norm_nonneg k)) (by positivity)
      _ = 2 * h * (1 + ‖k‖)^2 := by ring
      _ ≤ 2 * h * ((1 + h⁻¹) * (1 + R))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRad' 2) (by positivity)
      _ = B := by dsimp only [A, B]; ring
  let w (k : Space3) := ω k * labelWeight 1 k
  obtain ⟨hWeighted, hWeightedNorm⟩ :=
    stationWickMove_weight_budget hg (hm.mul (LabelBounds.measurable_labelWeight 1)) hB (w := w) (by
      filter_upwards [hSupp] with k hk
      by_cases hCut : R < ω k
      · exact Or.inl (hk hCut)
      · rw [abs_of_nonneg (mul_nonneg (hω _) (by unfold labelWeight; positivity) : 0 ≤ w k)]
        exact Or.inr (hLabel k (le_of_not_gt hCut)))
  have hEnergyLabel : Amplitude (weightAmp ω (weightAmp (labelWeight 1) g)) := by
    convert hWeighted using 1
    funext k
    simp only [w, weightAmp, Complex.ofReal_mul, mul_smul]
  have hColumn (j : ℕ) (hj : j < 1) :
      Amplitude (weightAmp (labelWeight (j + 1)) (Complex.I • weightAmp ω g)) ∧
      normAmp (weightAmp (labelWeight (j + 1)) (Complex.I • weightAmp ω g)) ≤ B := by
    have hj₀ : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    subst j
    have hEq : weightAmp (labelWeight 1) (Complex.I • weightAmp ω g) =
        Complex.I • weightAmp w g := by
      funext k i
      simp only [w, weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    rw [hEq]
    have hI := amplitude_smul Complex.I hWeighted
    refine ⟨hI, ?_⟩
    rw [← ampLp_norm hI, ampLp_smul _ hWeighted, norm_smul, Complex.norm_I, one_mul,
      ampLp_norm hWeighted]
    exact hWeightedNorm.trans (mul_le_of_le_one_right hB hgNorm)
  obtain ⟨z', hz', hNorm⟩ := hMove hg hEnergy hEnergyLabel B hB hColumn
    (v := v) (z := z) (by simpa only [Nat.cast_one] using hz)
  refine ⟨z', by simpa only [Nat.cast_one] using hz', hNorm.trans ?_⟩
  have hProduct : normAmp g * normAmp (weightAmp ω g) ≤ R := by
    calc
      _ ≤ 1 * (R * normAmp g) :=
        mul_le_mul hgNorm hEnergyNorm (Real.sqrt_nonneg _) zero_le_one
      _ ≤ R := by rw [one_mul]; exact mul_le_of_le_one_right hR₀ hgNorm
  have hBase : 1 ≤ 1 + R := by linarith
  have hCube : (1 + R)^2 ≤ (1 + R)^3 := pow_le_pow_right₀ hBase (by decide)
  have hOne : 1 ≤ (1 + R)^3 := one_le_pow₀ hBase
  have hLinear : R ≤ (1 + R)^3 :=
    (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hBase (by decide))
  rw [pow_one]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ 3 + C * B + R := add_le_add_right hProduct _
    _ ≤ 3 * (1 + R)^3 + (C * A) * (1 + R)^3 + 1 * (1 + R)^3 := by
      dsimp only [B]
      rw [← mul_assoc]
      exact add_le_add (add_le_add (by nlinarith only [hOne])
        (mul_le_mul_of_nonneg_left hCube (mul_nonneg hC.le hA))) (by simpa only [one_mul] using hLinear)
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
