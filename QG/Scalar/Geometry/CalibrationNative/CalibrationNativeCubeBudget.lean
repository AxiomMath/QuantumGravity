import QG.Scalar.Geometry.CalibrationNative.CalibrationNativeCenter
import QG.Scalar.Geometry.CalibrationNative.RegisteredCalibrationResidualPower

/-! A fixed-order norm budget on the exact native centered powers. -/

noncomputable section

namespace QG.Scalar.Geometry

open QG.Scalar.Integration

open ScalarModel ScalarModel.BH Boson Witness Recognition QG.Spectral QG.Scalar.Fields
open private selectedCutCenter_eq_add_drift from QG.Scalar.Integration.Calibration.SelectedCutCenterWeights
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false

private theorem calibration_logPower_bound (q : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    let δ : ℝ := 1 / (20*((q : ℝ)+1))
    (1 + Real.log L)^q ≤ (1+δ⁻¹)^q * L^(1/20 : ℝ) := by
  intro δ
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hL₀ := zero_lt_one.trans_le hL
  have hP : 1 ≤ L^δ := Real.one_le_rpow hL hδ.le
  have hLog := Real.log_le_rpow_div hL₀.le hδ
  have hNorm : 1 + Real.log L ≤ (1+δ⁻¹) * L^δ := by
    rw [add_mul, one_mul, inv_mul_eq_div]
    linarith
  have hExp : δ * (q : ℝ) ≤ 1/20 := by
    dsimp only [δ]
    rw [div_mul_eq_mul_div, one_mul]
    exact (div_le_iff₀ (by positivity : 0 < 20*((q : ℝ)+1))).2 (by ring_nf; linarith)
  refine (pow_le_pow_left₀ (by positivity [Real.log_nonneg hL]) hNorm q).trans ?_
  rw [mul_pow, ← Real.rpow_natCast (L^δ) q, ← Real.rpow_mul hL₀.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hExp) (by positivity)

/-- The literal graph has a uniform fixed-order bound with the specified
scale, given uniform incident and comoving ordinary recentering prices. -/
theorem calibrationNativeCenteredPower_budget {c : Constants} {x : Realized c}
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hF : x.F = S.fock c.hbar) (m : ℕ)
    {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {f s : Amp}, Amplitude f →
      (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
      normAmp (weightAmp (labelWeight (m+1)) f) ≤ U →
      normAmp (weightAmp (labelWeight (2*(m+1)+1)) f) ≤ U →
      Amplitude s → (∀ m, Amplitude (weightAmp (labelWeight m) s)) →
      normAmp (weightAmp (labelWeight (m+2)) s) ≤ V →
      ∀ {v : x.H.E} (hv : v ∈ movingEnergyCore (S.fock c.hbar).energy),
      let g := dilate L (L • f)
      let b := selectedReceiverCenterEnergy E L g
      let y := E.W S B g (x.F.D (dilate L s) (S.scaling L v))
      ∃ z : x.H.E, Graph (x.F.energy.mult fun e => ((e - L*b : ℝ) : ℂ)^m) y z ∧
        ‖z‖ ≤ C * L^(((m : ℝ) + 1)/20) * ‖movingCorePower (S.fock c.hbar).energy m ⟨v,hv⟩‖ := by
  obtain ⟨A, hA, hCenter⟩ := calibrationNativeCenter_weighted E (m+1)
    (by norm_num : (0 : ℝ) < 1/20) (by norm_num : (1/20 : ℝ) ≤ 1/4) hU
  obtain ⟨K, hK, D, hD, Q, hQ, hCentered⟩ := calibration_nativeCenteredPower_of_weightedInput E S B hF m hU
  let q := (m+4)*3*m
  let Δ : ℝ := 1 / (20*((q : ℝ)+1))
  let M := (1 + D*V + c.hbar*V^2)^m
  let J := (Q*A+2)^m
  have hM : 0 < M := by dsimp only [M]; positivity [c.quantum]
  have hJ : 0 < J := by dsimp only [J]; positivity
  refine ⟨J * K * (1+Δ⁻¹)^q * M, by positivity, ?_⟩
  intro L hL f s hf hfW hCenterLabel hResidualLabel hs hsW hsN v hv g b y
  let a := selectedCutCenter E L g
  let P := movingCorePower (S.fock c.hbar).energy m ⟨v,hv⟩
  let T := L^(1/20 : ℝ)
  have hT : 1 ≤ T := Real.one_le_rpow hL (by norm_num)
  have hCenterNorm : normAmp (weightAmp (labelWeight (m+1)) a) ≤ A*T :=
    (hCenter hL hf (hfW (m+1)) (hfW (2*(m+1)+1)) hCenterLabel hResidualLabel).2
  have haW (m : ℕ) : Amplitude (weightAmp (labelWeight m) a) := by
    obtain ⟨_, _, hb⟩ := calibrationNativeDrift_weighted E m (by norm_num : (0 : ℝ) < 1/20)
      (by norm_num : (1/20 : ℝ) ≤ 1/4)
    rw [show a = selectedCutCenter E L (dilate L (L • f)) from rfl,
      selectedCutCenter_eq_add_drift E (zero_lt_one.trans_le hL) f, weighted_amp_add]
    exact amplitude_add (hfW m) (hb hL hf (hfW (2*m+1))).1
  obtain ⟨z, hz, hzN⟩ := hCentered hL hf hfW hResidualLabel hs hsW hv haW
  refine ⟨z, hz, hzN.trans ?_⟩
  let W := normAmp (weightAmp (labelWeight (m+2)) s)
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hC₁ : (Q * normAmp (weightAmp (labelWeight (m+1)) a) + 2)^m ≤ J * T^m := by
    rw [← mul_pow]
    apply pow_le_pow_left₀
    · exact add_nonneg (mul_nonneg hQ (Real.sqrt_nonneg _)) (by norm_num)
    · calc
        _ ≤ Q * (A*T) + 2 := by gcongr
        _ ≤ Q * (A*T) + 2*T := by linarith
        _ = _ := by ring
  have hC₂ : (1 + D*W + c.hbar*W^2)^m ≤ M := by
    dsimp only [M]
    gcongr <;> positivity [c.quantum]
  change (Q * normAmp (weightAmp (labelWeight (m+1)) a) + 2)^m *
    (K * (1 + Real.log L)^q * (1 + D*W + c.hbar*W^2)^m * ‖P‖) ≤ _
  calc
    _ ≤ (J * T^m) * (K * ((1+Δ⁻¹)^q * L^(1/20 : ℝ)) * M * ‖P‖) := by
      gcongr <;> first | exact calibration_logPower_bound q hL | positivity [Real.log_nonneg hL, c.quantum]
    _ = _ := by
      have hL₀ := zero_lt_one.trans_le hL
      have he : T^m * L^(1/20 : ℝ) = L^(((m : ℝ) + 1)/20) := by
        dsimp only [T]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL₀.le, ← Real.rpow_add hL₀]
        congr 1
        ring
      change _ = J * K * (1+Δ⁻¹)^q * M * L^(((m : ℝ) + 1)/20) * ‖P‖
      rw [← he]
      ring

/-- The literal graph has a uniform third power bound with the specified
scale, given uniform incident and comoving ordinary recentering prices. -/
theorem calibrationNativeCube_budget {c : Constants} {x : Realized c}
    (E : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hF : x.F = S.fock c.hbar)
    {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {f s : Amp}, Amplitude f →
      (∀ m, Amplitude (weightAmp (labelWeight m) f)) →
      normAmp (weightAmp (labelWeight 4) f) ≤ U →
      normAmp (weightAmp (labelWeight 9) f) ≤ U →
      Amplitude s → (∀ m, Amplitude (weightAmp (labelWeight m) s)) →
      normAmp (weightAmp (labelWeight 5) s) ≤ V →
      ∀ {v : x.H.E} (hv : v ∈ movingEnergyCore (S.fock c.hbar).energy),
      let g := dilate L (L • f)
      let b := selectedReceiverCenterEnergy E L g
      let y := E.W S B g (x.F.D (dilate L s) (S.scaling L v))
      ∃ z : x.H.E, Graph (x.F.energy.mult fun e => ((e - L*b : ℝ) : ℂ)^3) y z ∧
        ‖z‖ ≤ C * L^(39/20 : ℝ) * ‖movingCorePower (S.fock c.hbar).energy 3 ⟨v,hv⟩‖ := by
  obtain ⟨C,hC,hPower⟩ := calibrationNativeCenteredPower_budget E S B hF 3 hU hV
  refine ⟨C,hC,?_⟩
  intro L hL f s hf hfW h4 h9 hs hsW h5 v hv g b y
  obtain ⟨z,hz,hBound⟩ := hPower hL hf hfW h4 h9 hs hsW h5 hv
  have hExponent : ((3 : ℝ)+1)/20 ≤ 39/20 := by norm_num
  refine ⟨z,hz,hBound.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hExponent) hC.le)
    (norm_nonneg _)

end QG.Scalar.Geometry
