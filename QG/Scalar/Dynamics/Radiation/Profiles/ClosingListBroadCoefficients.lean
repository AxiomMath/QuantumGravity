import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadCenter
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadCoefficientRate
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadScalar
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadVelocity

/-! The original shell's three coefficients satisfy the broad normalization. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering Fields

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

theorem broad_coefficient_price {c : Constants} {N : ℕ}
    (C : WickVertexCubeFamily N) (w : SplittingWindows N c) (m : ℕ)
    (K₁ K₂ : ℝ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) :
    ∀ᶠ L : ℝ in atTop, ∀ {R : ℝ} (hL : 1 ≤ L), 1 ≤ R →
      ∀ i, L/R ≤ idealColourCutRadius w i → idealColourCutRadius w i ≤ L^(102/100 : ℝ) →
      ∀ {f : Amp} (hf : Amplitude f),
        Amplitude (weightAmp (fun k => (1+‖k‖)^(m+1)) f) →
        normAmp (weightAmp (fun k => (1+‖k‖)^(m+1)) f) ≤ L^(1/10000 : ℝ) →
        let κ := L^(11/1000 : ℝ)*R^(1/2 : ℝ)
        let A := L^(1/1000 : ℝ)
        let g := newtonCubicVelocity C w i hL hf
        |newtonCubicScalar C w i L f/L^2| ≤ A ∧
          K₁*normAmp (weightAmp (labelWeight m) g)/L*R^(1/2 : ℝ) ≤ κ*A ∧
          K₂*(pulseShellCost w i (dilate L (L • f))*(1+idealColourCutRadius w i/(L/R))) ≤ κ^2*A := by
  obtain ⟨Kscalar, hKscalar, scalar⟩ := broad_scalar_local C w
  obtain ⟨Kvelocity, hKvelocity, velocity⟩ := broad_velocity_weight C w
  let K := 1 + Kscalar + Kvelocity + K₁ + K₂
  have hK : 1 ≤ K := by dsimp only [K]; linarith
  have hK₀ := zero_le_one.trans hK
  have hScalarK : Kscalar ≤ K := by dsimp only [K]; linarith
  have hVelocityK : Kvelocity ≤ K := by dsimp only [K]; linarith
  have h₁K : K₁ ≤ K := by dsimp only [K]; linarith
  have h₂K : K₂ ≤ K := by dsimp only [K]; linarith
  filter_upwards [broad_coefficient_rate K hK m] with L rates
  intro R hL hR i hRadius hi f hf hWeight hWeightNorm κ A g
  let s := idealColourCutRadius w i
  let u := wickVertexDyadicStageLength (w.J i)
  let d := normAmp (idealColourLocalCenter w i (dilate L (L • f)))
  have hs : 1 ≤ s := idealColourCut_radius_one w i
  have hs₀ := zero_le_one.trans hs
  have hu₀ := zero_le_one.trans (idealColourCut_stage w i).1
  have hL₀ := zero_lt_one.trans_le hL
  have hR₀ := zero_le_one.trans hR
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hCentre : (1+6*L/s)^(m+1)*d ≤ L*(144*u)^(m+1)*L^(1/10000 : ℝ) :=
    (broad_center_cut w i (m+1) hL₀ hf hWeight).trans
      (mul_le_mul_of_nonneg_left hWeightNorm (by positivity))
  obtain ⟨hScalar, hVelocity, hQuadratic⟩ := rates (s := s) (j := w.J i) (R := R) (d := d)
    hs hi (w.stage i).1 (w.stage i).2 hR hRadius hd hCentre
  have hCap {k : ℝ} (hk : k ≤ K) (p : ℕ) : k*u^122/s*d^p ≤ K*u^122/s*d^p :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk (pow_nonneg hu₀ _)) hs₀) (pow_nonneg hd p)
  have hVelNorm : normAmp (weightAmp (labelWeight m) g) ≤
      ((1+6*L/s)^m*(2+24*u*(s/L)))*(K*u^122/s*d^2) :=
    (velocity hL i m hf).2.2.trans
      (mul_le_mul_of_nonneg_left (hCap hVelocityK 2) (by positivity))
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_div, abs_of_nonneg (sq_nonneg L)]
    exact (div_le_div_of_nonneg_right
      ((scalar hL i hf).trans (hCap hScalarK 3))
      (sq_nonneg L)).trans hScalar
  · exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul h₁K hVelNorm
        (Real.sqrt_nonneg _) hK₀) hL₀.le) (Real.rpow_nonneg hR₀ _)).trans hVelocity
  · have hCost : 0 ≤ pulseShellCost w i (dilate L (L • f))*(1+s/(L/R)) :=
      mul_nonneg (pulseShellCost_nonnegative w i _) (by positivity)
    exact (mul_le_mul_of_nonneg_right h₂K hCost).trans hQuadratic

end QG.Scalar.Dynamics.Radiation
