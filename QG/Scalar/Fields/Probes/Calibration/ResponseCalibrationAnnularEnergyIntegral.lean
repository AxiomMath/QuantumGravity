import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationAnnularGateSum
import QG.Boson.Removal.Modes

/-! Integrate the squared-gate budget on the original momentum lists. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Removal Recognition Canonical.RadialDelay Canonical.CellRegion
open QG.Scalar.Scattering.ParticleCalibration
open private gateValue_measurable from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationMultiplier

/-- Pull out the squared physical gate inside a diagonal sector mass.
The real multiplier is evaluated at each original momentum list. -/
theorem responseCalibration_gated_mass_integral {c : Constants} (x : Realized c)
    (W : Windows) (start D : ℝ) (d n : ℕ) (v : x.H.E) (P : Shell n → ℝ) :
    (∫ z : Modes n, P z.1 * ‖x.F.wave n (gate x W start D d v) z.1 z.2‖^2 ∂dm n) =
      ∫ z : Modes n, (gateValue c W start D d z.1)^2 * P z.1 * ‖x.F.wave n v z.1 z.2‖^2 ∂dm n := by
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (gate_wave x W start D d n v)] with z hz
  change x.F.wave n (gate x W start D d v) z.1 =
    (gateValue c W start D d z.1 : ℂ) • x.F.wave n v z.1 at hz
  rw [hz, Pi.smul_apply, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ac_rfl

theorem responseCalibration_installedAnnularPrice_measurable (c : Constants) (W : Windows)
    (start D : ℝ) (T U : Finset ℤ) (d n : ℕ) :
    Measurable (responseCalibrationInstalledAnnularPrice c W start D T U d : Shell n → ℝ) := by
  let j := W.stage (r d)
  let x (e : ℤ) (k : Shell n) := responseCalibrationAnnularAmplitude k ((2 : ℝ)^e) d
  have hx (e : ℤ) : Measurable (x e) := by
    unfold x responseCalibrationAnnularAmplitude
    exact (Real.continuous_sqrt.measurable.comp (measurable_const.mul
      ((relativeEntry_countBandNumber _ (responseCalibration_physicalAnnulus_measurable _ _)).measurable n))).div_const _
  have ha := Finset.measurable_sum (responseCalibrationRetainedRings j) fun e _ =>
    (measurable_const (a := calibrationAnnulusWeight e)).mul ((hx e).pow_const 2)
  have hc₂ := Finset.measurable_sum (responseCalibrationRetainedRings j) fun e _ =>
    (measurable_const (a := (2 : ℝ)^e * calibrationAnnulusWeight e)).mul ((hx e).pow_const 2)
  have hX := Finset.measurable_sum T fun e _ => hx e
  have hY := Finset.measurable_sum U fun e _ =>
    (measurable_const (a := Real.sqrt ((2 : ℝ)^e))).mul (hx e)
  have hg := gateValue_measurable c W start D d n
  unfold responseCalibrationInstalledAnnularPrice
  refine Measurable.ite (hg (measurableSet_singleton 0)).compl ?_ measurable_const
  exact measurable_const.mul ((((hg.pow_const 2).mul ((ha.pow_const 2).add
    ((measurable_const.mul ha).mul hc₂))).mul (hX.pow_const 2)).mul hY |>.add measurable_const)

/-- The diagonal budget is integrable against the squared sector wave,
or any nonnegative measurable density with finite energy expectation. -/
theorem responseCalibration_installedAnnularPrice_integral (c : Constants) (W : Windows)
    (start D : ℝ) (hD : 0 ≤ D) (T : Finset ℤ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Finset ℕ) (U : ℕ → Finset ℤ) (n : ℕ) (ν : Measure (Shell n))
      (ρ : Shell n → ℝ),
      Measurable ρ → (∀ k, 0 ≤ ρ k) →
      Integrable (fun k => (freeTotal c.hbar k).1 * ρ k) ν →
      (∀ d ∈ A, Late c W d) →
      (∀ d ∈ A, ∀ k : Shell n, gateValue c W start D d k ≠ 0 →
        T ⊆ responseCalibrationRetainedRings (W.stage (r d))) →
      (∀ d ∈ A, ∀ k : Shell n, gateValue c W start D d k ≠ 0 →
        U d ⊆ responseCalibrationRetainedRings (W.stage (r d))) →
      (∀ d ∈ A, ∀ e ∈ U d, (2 : ℝ)^e ≤ K) →
      let P (k : Shell n) := (∑ d ∈ A, responseCalibrationInstalledAnnularPrice c W start D T (U d) d k) * ρ k
      Integrable P ν ∧ (∫ k, P k ∂ν) ≤ C * ∫ k, (freeTotal c.hbar k).1 * ρ k ∂ν := by
  obtain ⟨C, hC, h⟩ := responseCalibration_installedAnnularPrice_sum c W start D hD T hK
  refine ⟨C, hC, ?_⟩
  intro A U n ν ρ hρ hρ₀ hE hLate hT hU hUpper P
  have hP₀ (k : Shell n) : 0 ≤ P k := mul_nonneg (Finset.sum_nonneg fun d _ =>
    responseCalibration_installedAnnularPrice_nonnegative c W start D T (U d) d k) (hρ₀ k)
  have hP : Measurable P := (Finset.measurable_sum A fun d _ =>
    responseCalibration_installedAnnularPrice_measurable c W start D T (U d) d n).mul hρ
  have hBound (k : Shell n) : P k ≤ C * ((freeTotal c.hbar k).1 * ρ k) := by
    exact (mul_le_mul_of_nonneg_right
      (h A U n k hLate (fun d hd => hT d hd k) (fun d hd => hU d hd k) hUpper) (hρ₀ k)).trans_eq
      (mul_assoc C _ _)
  have hInt : Integrable P ν := (hE.const_mul C).mono' hP.aestronglyMeasurable
    (ae_of_all _ fun k => by simpa only [Real.norm_of_nonneg (hP₀ k)] using hBound k)
  refine ⟨hInt, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hInt (hE.const_mul C) hBound

end QG.Scalar.Fields
