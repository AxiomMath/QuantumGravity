import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumberDrift

/-! A single weighted label controls Weyl displacement on the joint energy powers. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel Boson QG.Spectral
open private weightAmp_budget labelWeight_nonneg labelWeight_mono labelWeight_ge_one
  from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false

private theorem labelAmplitude_of_le {g : Amp} (hg : Amplitude g) {j n : ℕ}
    (hjn : j ≤ n) (hw : Amplitude (weightAmp (labelWeight n) g)) :
    Amplitude (weightAmp (labelWeight j) g) :=
  (weightAmp_budget hg (LabelBounds.measurable_labelWeight j) hw zero_le_one fun k => by
    rw [abs_of_nonneg (labelWeight_nonneg j k), abs_of_nonneg (labelWeight_nonneg n k), one_mul]
    exact labelWeight_mono hjn k).1

private theorem jointWeight_mul_le {h : ℝ} (hh : 0 < h) {j n : ℕ} (hjn : j + 1 ≤ n)
    (k : Space3) :
    (h * ‖k‖ + 1) * labelWeight j k ≤ (1 + h) * labelWeight n k := by
  calc
    _ ≤ ((1 + h) * (1 + ‖k‖)) * labelWeight j k :=
      mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg k]) (labelWeight_nonneg j k)
    _ = (1 + h) * labelWeight (j + 1) k := by simp only [labelWeight, pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (labelWeight_mono hjn k) (by positivity)

private theorem jointWeight_budget {h : ℝ} (hh : 0 < h) {g : Amp} (hg : Amplitude g)
    {n : ℕ} (hn : 1 ≤ n) (hw : Amplitude (weightAmp (labelWeight n) g)) :
    Amplitude (weightAmp (fun k => h * ‖k‖ + 1) g) ∧
      normAmp (weightAmp (fun k => h * ‖k‖ + 1) g) ≤
        (1 + h) * normAmp (weightAmp (labelWeight n) g) := by
  apply weightAmp_budget hg (by fun_prop) hw (by positivity)
  intro k
  have hω : 0 ≤ h * ‖k‖ + 1 := by positivity
  rw [abs_of_nonneg hω, abs_of_nonneg (labelWeight_nonneg n k)]
  exact (le_mul_of_one_le_right hω (labelWeight_ge_one 0 k)).trans (jointWeight_mul_le hh hn k)

private theorem jointWeight_mul_budget {h : ℝ} (hh : 0 < h) {g : Amp} (hg : Amplitude g)
    {j n : ℕ} (hjn : j + 1 ≤ n) (hw : Amplitude (weightAmp (labelWeight n) g)) :
    Amplitude (weightAmp (fun k => (h * ‖k‖ + 1) * labelWeight j k) g) ∧
      normAmp (weightAmp (fun k => (h * ‖k‖ + 1) * labelWeight j k) g) ≤
        (1 + h) * normAmp (weightAmp (labelWeight n) g) := by
  apply weightAmp_budget hg
    ((show Measurable (fun k : Space3 => h * ‖k‖ + 1) by fun_prop).mul
      (LabelBounds.measurable_labelWeight j)) hw (by positivity)
  intro k
  have hω : 0 ≤ h * ‖k‖ + 1 := by positivity
  change |(h * ‖k‖ + 1) * labelWeight j k| ≤ (1 + h) * |labelWeight n k|
  rw [abs_of_nonneg (mul_nonneg hω (labelWeight_nonneg j k)),
    abs_of_nonneg (labelWeight_nonneg n k)]
  exact jointWeight_mul_le hh hjn k

/-- Order two supplies all three labels needed for the joint energy conjugation. -/
theorem jointWeights {h : ℝ} (hh : 0 < h) {g : Amp}
    (hg : Amplitude g) (hw : Amplitude (weightAmp (labelWeight 2) g)) :
    Amplitude (weightAmp (labelWeight 1) g) ∧
      Amplitude (weightAmp (fun k => h * ‖k‖ + 1) g) ∧
      Amplitude (weightAmp (fun k => h * ‖k‖ + 1) (weightAmp (labelWeight 1) g)) := by
  refine ⟨labelAmplitude_of_le hg (by decide) hw, (jointWeight_budget hh hg (by decide) hw).1, ?_⟩
  have hEq : weightAmp (fun k => h * ‖k‖ + 1) (weightAmp (labelWeight 1) g) =
      weightAmp (fun k => (h * ‖k‖ + 1) * labelWeight 1 k) g := by
    funext k i
    simp [weightAmp, mul_assoc]
  rw [hEq]
  exact (jointWeight_mul_budget hh hg (by decide : 1 + 1 ≤ 2) hw).1

/-- Weyl displacement preserves the original joint graph with degree at most
`2 * m` in the norm of the order-`m + 2` weighted label. -/
theorem jointWeyl_power {H : Hilbert} (S : Sectors H) {h : ℝ}
    (hh : 0 < h) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {g : Amp}, Amplitude g →
      Amplitude (weightAmp (labelWeight (m + 2)) g) →
      ∀ {v z : H.E}, Graph ((S.jointEnergy h 1).power m) v z →
        (S.jointEnergy h 1).graphBound m (S.displacement g v)
          ((C * (1 + normAmp (weightAmp (labelWeight (m + 2)) g)) ^ 2) ^ m * ‖z‖) := by
  obtain ⟨D, hD, hPower⟩ := Fields.rareReturn_reached_displacement_joint_power S hh m
  let C := 3 + D * (1 + h) + (1 + h)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro g hg hw v z hz
  let ω (k : Space3) := h * ‖k‖ + 1
  let N := normAmp (weightAmp (labelWeight (m + 2)) g)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  obtain ⟨hg₁, hω, hω₁⟩ := jointWeights hh hg (labelAmplitude_of_le hg (by omega) hw)
  have hωN : normAmp (weightAmp ω g) ≤ (1 + h) * N :=
    (jointWeight_budget hh hg (by omega) hw).2
  have hgN : normAmp g ≤ N := by
    have hBudget := weightAmp_budget (w := fun _ => 1) hg measurable_const hw zero_le_one fun k => by
      rw [abs_one, one_mul, abs_of_nonneg (labelWeight_nonneg (m + 2) k)]
      exact labelWeight_ge_one (m + 2) k
    have hEq : weightAmp (fun _ => 1) g = g := by
      funext k i
      simp [weightAmp]
    simpa only [hEq, one_mul, N] using hBudget.2
  have hStone (j : ℕ) (hj : j < m) :
      Amplitude (weightAmp (labelWeight (j + 1)) (Complex.I • weightAmp ω g)) ∧
        normAmp (weightAmp (labelWeight (j + 1)) (Complex.I • weightAmp ω g)) ≤ (1 + h) * N := by
    have hEq : weightAmp (labelWeight (j + 1)) (Complex.I • weightAmp ω g) =
        Complex.I • weightAmp (fun k => ω k * labelWeight (j + 1) k) g := by
      funext k i
      simp only [weightAmp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    rw [hEq]
    obtain ⟨hf, hfN⟩ := jointWeight_mul_budget hh hg (by omega : j + 1 + 1 ≤ m + 2) hw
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
      _ ≤ 3 * (1 + N) ^ 2 + (D * (1 + h)) * (1 + N) ^ 2 + (1 + h) * (1 + N) ^ 2 := by
        exact add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left hOne (by norm_num))
            (mul_le_mul_of_nonneg_left hLinear (by positivity)))
          (mul_le_mul_of_nonneg_left hSquared (by positivity))
      _ = C * (1 + N) ^ 2 := by dsimp [C]; ring
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hBase m) (norm_nonneg _)

end QG.Scalar.Integration.RegisteredQuiet
