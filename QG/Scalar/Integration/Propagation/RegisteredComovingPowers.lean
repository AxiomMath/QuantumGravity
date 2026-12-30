import QG.Scalar.Integration.Propagation.RegisteredComovingQuadratic
import QG.Scalar.Integration.Propagation.RegisteredJointDilation

/-! Comoving power estimates for the literal pulled-back Wick action. -/

noncomputable section

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel Boson QG.Spectral QG.Scalar.Geometry
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

private theorem labelWeight_norm_mono {j n : ℕ} (hj : j ≤ n) {f : Amp} (hf : Amplitude f)
    (hw : Amplitude (weightAmp (labelWeight n) f)) :
    normAmp (weightAmp (labelWeight j) f) ≤ normAmp (weightAmp (labelWeight n) f) := by
  have hb := weightAmp_budget hf (LabelBounds.measurable_labelWeight j) hw zero_le_one fun k => by
    simp only [labelWeight, one_mul,
      abs_of_nonneg (show 0 ≤ (1 + ‖k‖)^j * (1 + ‖k‖^(-3 / 4 : ℝ)) by positivity),
      abs_of_nonneg (show 0 ≤ (1 + ‖k‖)^n * (1 + ‖k‖^(-3 / 4 : ℝ)) by positivity)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) hj) (by positivity)
  simpa only [one_mul] using hb.2

/-- The true Wick quadratic pullback has joint power graphs at the physical
time, with a logarithmic cost on the one required normalized label norm. -/
theorem quadratic_power {H : Hilbert} {c : Constants} (E : Shear c) (S : Sectors H) (B : WhiteBasis)
    {N : ℝ} (hN : 0 ≤ N) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ} (hL : 0 < L) {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight (2*(m+2))) f) ≤ N →
      ∀ {v w : H.E}, Graph ((S.jointEnergy c.hbar 1).power m) v w →
        let d := shift (dilate L (L • f))
        let Q := (E.form d).quadraticPart.pullback (dilationFrame hL)
        (S.jointEnergy c.hbar 1).graphBound m (Q.action S B (-1 / c.hbar) v)
          (C * scaleCost L ^ (3*m*(2*(m+2))) * ‖w‖) := by
  let A := S.jointEnergy c.hbar 1
  let τ : ℝ := -1 / c.hbar
  let n := 2*(m+2)
  have hScale := S.jointScale c.quantum zero_le_one
  obtain ⟨C, hC, hGraph⟩ := quadratic_graphControl E S hScale
  let D := ∑ j ∈ Finset.range (m+1), C j * N
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => mul_nonneg (hC j).le hN
  let T := 3 * (1 + D) * |τ| + 5
  refine ⟨(4 * T^3 * Real.exp 2)^m, by unfold T; positivity, ?_⟩
  intro L hL f hf hw hSize v w hv d Q
  let h := scaleCost L
  let K (j : ℕ) := C j * h ^ (2*(j+2)) * normAmp (weightAmp (labelWeight (2*(j+2))) f)
  have hK : Q.GraphControl S B A K := hGraph B hL hf hw
  obtain ⟨z, hz, hzN⟩ := wickPowerPolynomial_of_scalarThirdDifference S B Q
    hScale.nonnegative hK (joint_pullback_thirdScalar E S B hL d hK) m τ hv
  refine ⟨z, hz, hzN.trans ?_⟩
  have hh : 1 ≤ h := scaleCost_one hL
  have hOne : 1 ≤ h^n := one_le_pow₀ hh
  have hTerm (j : ℕ) (hj : j ∈ Finset.range (m+1)) : K j ≤ C j * N * h^n := by
    have hExponent : 2*(j+2) ≤ n := by dsimp only [n]; have := Finset.mem_range.mp hj; omega
    have hNorm := (labelWeight_norm_mono hExponent hf (hw n)).trans hSize
    calc
      K j ≤ C j * h^n * N :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh hExponent) (hC j).le)
          hNorm (Real.sqrt_nonneg _) (mul_nonneg (hC j).le (pow_nonneg (zero_le_one.trans hh) _))
      _ = _ := by ring
  have hSum : (∑ j ∈ Finset.range (m+1), K j) ≤ D * h^n := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum hTerm
  have hBase : 3 * (1 + ∑ j ∈ Finset.range (m+1), K j) * |τ| + 5 ≤ T * h^n := by
    calc
      _ ≤ 3 * ((1 + D) * h^n) * |τ| + 5 * h^n := by
        gcongr
        · rw [add_mul, one_mul]
          exact add_le_add hOne hSum
        · simpa only [mul_one] using mul_le_mul_of_nonneg_left hOne (by norm_num : 0 ≤ (5 : ℝ))
      _ = _ := by dsimp only [T]; ring
  have hSum₀ : 0 ≤ ∑ j ∈ Finset.range (m+1), K j := Finset.sum_nonneg fun j _ => hK.nonneg j
  calc
    _ ≤ (4 * (T * h^n)^3 * Real.exp 2)^m * ‖w‖ := by gcongr
    _ = _ := by
      rw [mul_pow (T : ℝ), ← pow_mul, show 4 * (T^3 * h^(n*3)) * Real.exp 2 =
        (4*T^3*Real.exp 2)*h^(n*3) by ring, mul_pow, ← pow_mul]
      congr 3
      dsimp only [n]
      ring

end QG.Scalar.Integration.RegisteredQuiet
