import QG.Scalar.Laboratory.Communication.Controllers.JointDisplacement
import QG.Scalar.Integration.Propagation.RegisteredJointWeyl

/-! A polynomial label norm prices ordinary displacement on the full joint
graph. The order-two weighted label supplies the first-order domain. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition QG.Spectral
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

private theorem jointLabelWeight_ge_one (n : ℕ) (k : Space3) : 1 ≤ jointLabelWeight n k :=
  one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg k))

private theorem jointLabelWeight_nonneg (n : ℕ) (k : Space3) : 0 ≤ jointLabelWeight n k :=
  zero_le_one.trans (jointLabelWeight_ge_one n k)

private theorem jointLabelWeight_mul_budget {h : ℝ} (hh : 0 < h) {g : Amp} (hg : Amplitude g)
    {j n : ℕ} (hjn : j + 1 ≤ n) (hw : Amplitude (weightAmp (jointLabelWeight n) g)) :
    Amplitude (weightAmp (fun k => (h * ‖k‖ + 1) * jointLabelWeight j k) g) ∧
      normAmp (weightAmp (fun k => (h * ‖k‖ + 1) * jointLabelWeight j k) g) ≤
        (1 + h) * normAmp (weightAmp (jointLabelWeight n) g) := by
  apply weightAmp_budget hg (by unfold jointLabelWeight; fun_prop) hw (by positivity)
  intro k
  have hω : 0 ≤ h * ‖k‖ + 1 := by positivity
  rw [abs_of_nonneg (mul_nonneg hω (jointLabelWeight_nonneg j k)),
    abs_of_nonneg (jointLabelWeight_nonneg n k)]
  calc
    _ ≤ ((1 + h) * (1 + ‖k‖)) * jointLabelWeight j k :=
      mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg k]) (jointLabelWeight_nonneg j k)
    _ = (1 + h) * jointLabelWeight (j + 1) k := by simp only [jointLabelWeight, pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg k)) hjn) (by positivity)

/-- Weyl displacement preserves the original joint graph with degree at
most `2 * m` in the norm of the polynomially weighted label. -/
theorem jointWeyl_power_polynomial {H : Hilbert} (S : Sectors H) {h : ℝ}
    (hh : 0 < h) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {g : Amp}, Amplitude g →
      Amplitude (weightAmp (labelWeight 2) g) →
      Amplitude (weightAmp (jointLabelWeight (m + 2)) g) →
      ∀ {v z : H.E}, Graph ((S.jointEnergy h 1).power m) v z →
        (S.jointEnergy h 1).graphBound m (S.displacement g v)
          ((C * (1 + normAmp (weightAmp (jointLabelWeight (m + 2)) g)) ^ 2) ^ m * ‖z‖) := by
  obtain ⟨D, hD, hPower⟩ := joint_displacement_power S hh m
  let C := 3 + D * (1 + h) + (1 + h)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro g hg hDomain hw v z hz
  let ω (k : Space3) := h * ‖k‖ + 1
  let N := normAmp (weightAmp (jointLabelWeight (m + 2)) g)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  obtain ⟨hg₁, hω, hω₁⟩ := QG.Scalar.Integration.RegisteredQuiet.jointWeights hh hg hDomain
  have hωN : normAmp (weightAmp ω g) ≤ (1 + h) * N := by
    have hb := (jointLabelWeight_mul_budget hh hg (j := 0) (by omega : 0 + 1 ≤ m + 2) hw).2
    simpa only [jointLabelWeight, pow_zero, mul_one, ω, N] using hb
  have hgN : normAmp g ≤ N := by
    have hBudget := weightAmp_budget (w := fun _ => 1) hg measurable_const hw zero_le_one fun k => by
      rw [abs_one, one_mul, abs_of_nonneg (jointLabelWeight_nonneg (m + 2) k)]
      exact jointLabelWeight_ge_one (m + 2) k
    have hEq : weightAmp (fun _ => 1) g = g := by
      funext k i
      simp [weightAmp]
    simpa only [hEq, one_mul, N] using hBudget.2
  have hStone (j : ℕ) (hj : j < m) :
      Amplitude (weightAmp (jointLabelWeight (j + 1)) (Complex.I • weightAmp ω g)) ∧
        normAmp (weightAmp (jointLabelWeight (j + 1)) (Complex.I • weightAmp ω g)) ≤ (1 + h) * N := by
    have hEq : weightAmp (jointLabelWeight (j + 1)) (Complex.I • weightAmp ω g) =
        Complex.I • weightAmp (fun k => ω k * jointLabelWeight (j + 1) k) g := by
      funext k i
      simp only [weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    rw [hEq]
    obtain ⟨hf, hfN⟩ := jointLabelWeight_mul_budget hh hg (by omega : j + 1 + 1 ≤ m + 2) hw
    have hIf := amplitude_smul Complex.I hf
    refine ⟨hIf, ?_⟩
    rw [← ampLp_norm hIf, ampLp_smul _ hf, norm_smul, Complex.norm_I, one_mul, ampLp_norm hf]
    exact hfN
  have hMean : |(pairAmp g (weightAmp ω g)).re| ≤ (1 + h) * N ^ 2 := by
    calc
      _ ≤ ‖pairAmp g (weightAmp ω g)‖ := Complex.abs_re_le_norm _
      _ ≤ normAmp g * normAmp (weightAmp ω g) := pair_bound hg hω
      _ ≤ N * ((1 + h) * N) := mul_le_mul hgN hωN (Real.sqrt_nonneg _) hN
      _ = _ := by ring
  have hB : 0 ≤ (1 + h) * N := by positivity
  obtain ⟨y, hy, hyN⟩ := hPower hg hg₁ hω hω₁ _ hB hStone hz
  refine ⟨y, hy, hyN.trans ?_⟩
  have hBase : 3 + D * ((1 + h) * N) + |(pairAmp g (weightAmp ω g)).re| ≤
      C * (1 + N) ^ 2 := by
    have hN₂ : 0 ≤ N ^ 2 := sq_nonneg N
    have hOne : 1 ≤ (1 + N) ^ 2 := by nlinarith
    have hLinear : N ≤ (1 + N) ^ 2 := by nlinarith
    have hSquared : N ^ 2 ≤ (1 + N) ^ 2 := by nlinarith
    calc
      _ ≤ 3 + D * ((1 + h) * N) + (1 + h) * N ^ 2 := add_le_add le_rfl hMean
      _ = 3 * 1 + (D * (1 + h)) * N + (1 + h) * N ^ 2 := by ring
      _ ≤ 3 * (1 + N) ^ 2 + (D * (1 + h)) * (1 + N) ^ 2 + (1 + h) * (1 + N) ^ 2 :=
        add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left hOne (by norm_num))
            (mul_le_mul_of_nonneg_left hLinear (by positivity)))
          (mul_le_mul_of_nonneg_left hSquared (by positivity))
      _ = C * (1 + N) ^ 2 := by dsimp [C]; ring
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hBase m) (norm_nonneg _)

end QG.Scalar.Measurements.Laboratory
