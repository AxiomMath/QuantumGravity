import QG.Scalar.Fields.Newton.Activation.NewtonGateValue
import QG.Scalar.Fields.Newton.Activation.NewtonReadingEnergy
import QG.Scalar.Fields.Newton.Activation.NewtonOrderedLeg
import QG.Scalar.Fields.Newton.Activation.NewtonOrderedSlope
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedSoft

/-! The five diagonal measurements in each of the two ordered Gram copies. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.CellRegion QG.Spectral
open private trialOrderedAbsSine trialOrderedAbsCosine trialOrderedAbsDefect
  trialOrderedAbsSubtraction trialOrderedAbsLength trialOrderedLengthBound_nonneg
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedSoft

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- Joint reference of one lower edge, with its actual reserve filter. -/
def newtonOrderedCenter (c : Constants) (F : Profiles) (j : ℕ)
    (q r h : ℝ) (f : Amp) (L : ℝ) : ℝ × ℝ × ℝ :=
  newtonOrderedPoint (fun t => newtonReading f L r (newtonOrderedLeg c F j q r h t))

private theorem ordered_rate {m K h C N r y : ℝ} (hm : 0 < m)
    (hK : 0 ≤ K) (hh : 1 ≤ h) (hC : 0 ≤ C) (hN : 0 ≤ N) (hr : 0 < r) (hy : 0 ≤ y) :
    K*h*3 * (Fintype.card (Fin 5) : ℝ) * (1/m * (1 + C*N) / r * y) ≤
      (15*K*(1+C)/m)*h*(1+N)/r*y := by
  have h₁ : 1+C*N ≤ (1+C)*(1+N) := by linarith
  have h₂ := zero_lt_one.trans_le hh
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  calc
    _ ≤ K*h*3 * 5 * (1/m * ((1+C)*(1+N)) / r * y) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
/-- Both copies use the same incident order-one graph. Each measurement
has one factor of the height, uniformly also in the taper and lower edge. -/
theorem newton_ordered_value (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    {a : ℝ} (ha : 0 < a) :
    ∃ K ≥ (0:ℝ), ∀ (F : Profiles) (j : ℕ) (q r h : ℝ), 0 < r → 1 ≤ h →
      ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f →
      (∀ l, Amplitude (weightAmp (labelWeight l) f)) → Amplitude (toEnergy c f) →
      L * normAmp (toEnergy c f)^2 / 4 ≤ c.mass * a * r →
      ∀ {v y : x.H.E}, Graph ((S.fock c.hbar).energy.power 1) v y →
      let z := newtonOrderedCenter c F j q r h f L
      let u := S.scaling L (S.displacement (L • f) v)
      let δ := K*h*(1+normAmp (weightAmp (labelWeight 2) f))/r * ‖y‖
      let test := fun (g : ℝ × ℝ × ℝ → ℝ) (B : ℝ) =>
        ‖trialOrderedRead x F j q r h g B u - g z • u‖ ≤ δ
      ‖z‖ ≤ 16*a ∧ test (trialOrderedSineSymbol a) 1 ∧ test (trialOrderedCosineSymbol a) 1 ∧
        test (trialOrderedDefectSymbol a h) 1 ∧ test (trialOrderedSubtractionSymbol a) 1 ∧
        test (trialOrderedLengthSymbol a h) (trialOrderedLengthBound h a) := by
  obtain ⟨K,hK,hSlope⟩ := newton_ordered_slope ha
  obtain ⟨C,hC,hGate⟩ := newton_gate_value (ι := Fin 5) c S
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  refine ⟨15*K*(1+C)/c.mass,by positivity,?_⟩
  intro F j q r h hr hh L hL f hf hfW hE hLower v y hy z u δ test
  let w := newtonOrderedLeg c F j q r h
  let p := fun t => newtonReading f L r (w t)
  let Z := trialOrderedMeasurement (c := c) F j q r h
  have hw := newtonOrderedLeg_measurable c F j q r h
  have hW := abs_newtonOrderedLeg_le c F j q r h
  have hp : ‖p‖ ≤ 4*a := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    refine (newton_reading_bound hE (zero_lt_one.trans_le hL) hr (hw i) (hW i)).trans ?_
    calc
      _ = L * normAmp (toEnergy c f)^2 / 4 * (4 / (c.mass*r)) := by ring
      _ ≤ c.mass * a * r * (4 / (c.mass*r)) := mul_le_mul_of_nonneg_right hLower (by positivity)
      _ = _ := by field_simp
  have hz : ‖z‖ ≤ 16*a := by
    have h₀ := newtonOrderedPoint_lipschitz p 0
    rw [newtonOrderedPoint_zero, sub_zero, sub_zero] at h₀
    exact h₀.trans (by linarith only [hp,ha])
  have hTest (g : ℝ × ℝ × ℝ → ℝ) (hg : g ∈ [trialOrderedSineSymbol a,
      trialOrderedCosineSymbol a, trialOrderedDefectSymbol a h, trialOrderedSubtractionSymbol a,
      trialOrderedLengthSymbol a h]) (hMeas : Measurable g) {B : ℝ} (hB : 0 ≤ B)
      (hBound : ∀ n (k : Shell n), |g (Z.value n k)| ≤ B) : test g B := by
    let Y := trialOrderedRead x F j q r h g B
    let G := g ∘ newtonOrderedPoint
    have hWave (n : ℕ) : ∀ᵐ k ∂volume, S.wave n (Y u) k =
        (G (newtonReadings r w k) : ℂ) • S.wave n u k := by
      have hY := trialOrderedRead_wave x F j q r h hMeas hB hBound n u
      rw [hFree] at hY
      filter_upwards [hY] with k hk
      simp only [trialOrderedMeasurement_eq_newtonOrderedPoint] at hk
      exact hk
    have h₀ := zero_lt_one.trans_le hh
    have hLip (n : ℕ) (k : Shell n) :
        |G (newtonReadings r w k) - G p| ≤ K*h*3 * ‖newtonReadings r w k - p‖ := by
      have H := hSlope h hh (Z.value n k) z (norm_nonneg _)
        (trialOrderedMeasuredMomentum_le F j q r k hr) hz g hg
      rw [show Z.value n k = newtonOrderedPoint (newtonReadings r w k) from
        trialOrderedMeasurement_eq_newtonOrderedPoint c F j q r h n k] at H
      rw [mul_assoc (K*h)]
      exact H.trans (mul_le_mul_of_nonneg_left (newtonOrderedPoint_lipschitz _ p) (by positivity))
    exact (hGate (by positivity : 0 < 1/c.mass) hr w hw hW hL hf hfW hy Y G
      (by positivity : 0 ≤ K*h*3) hWave hLip).trans
        (ordered_rate hm hK hh hC (Real.sqrt_nonneg _) hr (norm_nonneg y))
  refine ⟨hz, hTest _ (by simp) (trialOrderedSineSymbol_measurable a) zero_le_one
    (fun _ _ => trialOrderedAbsSine a _), hTest _ (by simp) (trialOrderedCosineSymbol_measurable a)
      zero_le_one (fun _ _ => trialOrderedAbsCosine a _), ?_, ?_, ?_⟩
  · exact hTest _ (by simp) (trialOrderedDefectSymbol_measurable a h) zero_le_one
      (fun _ _ => trialOrderedAbsDefect h a _)
  · exact hTest _ (by simp) (trialOrderedSubtractionSymbol_measurable a) zero_le_one
      (fun _ _ => trialOrderedAbsSubtraction a _)
  · exact hTest _ (by simp) (trialOrderedLengthSymbol_measurable a h)
      (trialOrderedLengthBound_nonneg h a ha) (trialOrderedAbsLength F j q r h a ha hr)

end QG.Scalar.Fields
