import QG.Scalar.Dynamics.Einstein.Fluctuations.ScaledCharge
import QG.Scalar.Dynamics.Einstein.Fluctuations.RapidCharge
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEndpointCentre

/-! Transfer the physical scale-relative price from the particle
comparison to the actual column, including shrinking openings. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Boson Fields Radiation
open private subpower_zero_add from QG.Scalar.Fields.Returns.Closing.RareReturnFilteredColumn
open private normAmp_eq_integral_density from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private sqAmp_integrable sqAmp_nonneg from QG.Scalar.Fields.Returns.Laws.CoherentPhysicalCharge

set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {c : Constants} {x : Realized c}

/-- The raw clock comparison and the first free graph of its input.
The scale b is one for the absolute reading. On opening rays it is
the amplitude of the data in the normalized Schwartz plane. -/
def ParticleColumn (F : Factors x) (S : Sectors x.H) (L b : ℝ)
    (y grad : Amp) (a : ℝ) (u : x.H.E) (A : ℝ) : Prop :=
  SmoothEnergy y ∧ Amplitude (toAmp c y) ∧ X 2 grad ∧
    xNorm 2 grad + normAmp (toAmp c y) + xNorm 2 y ≤ A * b ∧
    let v := (fittedFrame F S L 1 y).symm u
    (S.fock c.hbar).energy.graphBound 1 v A ∧
      ClockRawTimeComparison F S L 1 y grad a v 0 (A * b)

private theorem flux_budget {y : Amp} (hy : X 2 y) : ‖flux y‖ ≤ xNorm 2 y ^ 2 := by
  obtain ⟨ha, hb⟩ := Geometry.Dirichlet.amplitude_norm_of_X hy
  apply le_trans _ (pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2)
  change ‖flux y‖ ≤ normAmp y ^ 2
  have hNorm : normAmp y = Real.sqrt (∫ k, ScalarModel.sq y k) := normAmp_eq_integral_density ha
  rw [hNorm, Real.sq_sqrt (integral_nonneg (sqAmp_nonneg y))]
  apply norm_integral_le_of_norm_le (sqAmp_integrable ha)
  exact .of_forall fun k => by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (sqAmp_nonneg y k) (norm_nonneg _))]
    by_cases hk : ‖k‖ = 0
    · simpa only [hk, mul_zero] using sqAmp_nonneg y k
    · rw [div_mul_cancel₀ _ hk]

/-- Each rapid placement error costs at most one more unit of the
strength-scaled price. Only the actual column pays a high-order bound. -/
theorem charge_scaled_transfer (F : Factors x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (L b A : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hA : subpower atTop L A 0) (y grad : ℕ → Amp) (fitted : ℕ → ℝ)
    (u v : ℕ → x.H.E) (R : ℕ → Prop) (hPoly : PolynomialColumn x.D.energy L u)
    (hNear : ∀ p > (0 : ℝ), ∀ᶠ n in atTop, ‖u n - v n‖ ≤ L n ^ (-p))
    (hFit : ∀ᶠ n in atTop, R n →
      (L n)⁻¹ ≤ b n ∧ b n ≤ 1 ∧ |fitted n| ≤ L n ∧
        ParticleColumn F S (L n) (b n) (y n) (grad n) (fitted n) (v n) (A n)) :
    ∃ T : ℕ → ℝ, subpower atTop L T 0 ∧ ∀ᶠ n in atTop, R n →
      CenteredChargeBound x (L n • (fitted n, flux (y n))) (u n) (T n * b n) := by
  obtain ⟨T, hT, hCharge⟩ := charge_scaled_subpower F S hF L b A hL hA y grad fitted v R (by
    filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hFit] with n hn hP hR
    exact ⟨hn, (hP hR).1, (hP hR).2.2.2⟩)
  have hOne : subpower atTop L (fun _ => 1) 0 := by
    intro ε hε
    filter_upwards [hL.eventually_ge_atTop (1 : ℝ)] with n hn
    rw [abs_one, zero_add]
    exact Real.one_le_rpow hn hε.le
  refine ⟨_, subpower_zero_add hL hT hOne, ?_⟩
  filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hFit, hCharge,
    charge_of_rapid (x := x) hL hPoly hNear, hA (1/2) (by norm_num)] with n hn hf hc ht hAn hR
  obtain ⟨hb, hOneB, he, hSmooth, _, _, hSize, hGraph, _⟩ := hf hR
  have hPos := zero_le_one.trans hn
  have hA₀ : 0 ≤ A n := (norm_nonneg _).trans hGraph.choose_spec.2
  have hBound : xNorm 2 (y n) ≤ Real.sqrt (L n) := by
    rw [zero_add, ← Real.sqrt_eq_rpow] at hAn
    exact (le_add_of_nonneg_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans
      (hSize.trans ((mul_le_of_le_one_right hA₀ hOneB).trans ((le_abs_self _).trans hAn)))
  have hFlux : ‖flux (y n)‖ ≤ L n := (flux_budget (hSmooth 2)).trans
    ((pow_le_pow_left₀ (Real.sqrt_nonneg _) hBound 2).trans_eq (Real.sq_sqrt hPos))
  have hC : ‖L n • (fitted n, flux (y n))‖ ≤ L n ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hPos, Prod.norm_def, Real.norm_eq_abs, pow_two]
    exact mul_le_mul_of_nonneg_left (max_le he hFlux) hPos
  apply (ht _ _ hC (hc hR)).mono
  rw [abs_one, add_mul, one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) ((inv_nonneg.mpr hPos).trans hb)) hb

end QG.Scalar.Dynamics.Einstein
