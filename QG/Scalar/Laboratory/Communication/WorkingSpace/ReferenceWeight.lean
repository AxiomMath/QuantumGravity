import QG.Scalar.Laboratory.Controls.LowGram
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
import QG.Scalar.Laboratory.Communication.WorkingSpace.AxisLabels

/-! Weighted estimates for the installed low-frequency cutoff in reference coordinates. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Canonical.InstalledSupply QG.Scalar.Laboratory
open private referenceCut referenceCut_valid from QG.Scalar.Laboratory.Controls.LowGram
open private weightAmp_budget labelWeight_nonneg labelWeight_ge_one from
  QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

variable {c : Constants} (x : Realized c)

private def referenceProfile (L : ℝ) (k : Space3) : ℝ :=
  lowCutoff x (c.length * ‖k‖ / max 1 L)

private theorem referenceProfile_measurable (L : ℝ) : Measurable (referenceProfile x L) :=
  ((lowCutoff_spec x).1 0).continuous.measurable.comp
    ((measurable_norm.const_mul c.length).div_const (max 1 L))

private theorem referenceProfile_bounds (L : ℝ) (k : Space3) :
    referenceProfile x L k ∈ Set.Icc 0 1 :=
  (lowCutoff_spec x).2.1 _

theorem referenceCut_amplitude {f : Amp} (hf : Amplitude f) (L : ℝ) :
    Amplitude (referenceCut x L f) := by
  apply referenceCut_valid
  have he : xWeight 0 f = f := by
    funext k
    simp [xWeight, weightedAmp]
  simpa only [X, he] using hf

/-- Reference cutting is a contraction in every prescribed weighted label norm. -/
theorem referenceCut_weight_bound {f : Amp} (hf : Amplitude f)
    (hw : WeightedLabel f) (L : ℝ) (m : ℕ) :
    Amplitude (weightAmp (labelWeight m) (referenceCut x L f)) ∧
      normAmp (weightAmp (labelWeight m) (referenceCut x L f)) ≤
        normAmp (weightAmp (labelWeight m) f) := by
  have he : weightAmp (labelWeight m) (referenceCut x L f) =
      weightAmp (fun k => labelWeight m k * referenceProfile x L k) f := by
    funext k a
    simp only [weightAmp, referenceCut, weightedAmp, referenceProfile, Pi.smul_apply,
      Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
    ring
  rw [he]
  simpa only [one_mul] using
    weightAmp_budget (w := fun k => labelWeight m k * referenceProfile x L k) hf
      ((LabelBounds.measurable_labelWeight m).mul
      (referenceProfile_measurable x L)) (hw m) zero_le_one fun k => by
        rw [abs_mul, abs_of_nonneg (referenceProfile_bounds x L k).1]
        rw [one_mul]
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (referenceProfile_bounds x L k).2 (abs_nonneg (labelWeight m k))

theorem referenceCut_weighted {f : Amp} (hf : Amplitude f)
    (hw : WeightedLabel f) (L : ℝ) : WeightedLabel (referenceCut x L f) :=
  fun m => (referenceCut_weight_bound x hf hw L m).1

/-- The removed tail at reference scale costs exactly one stronger polynomial
weight for each power of the dilation. -/
theorem referenceCut_weight_error {f : Amp} (hf : Amplitude f) (hw : WeightedLabel f)
    {L : ℝ} (hL : 1 ≤ L) (m n : ℕ) :
    Amplitude (weightAmp (labelWeight m) (referenceCut x L f - f)) ∧
      normAmp (weightAmp (labelWeight m) (referenceCut x L f - f)) ≤
        (2 * c.length / lowEdge x) ^ n * (L ^ n)⁻¹ *
          normAmp (weightAmp (labelWeight (m + n)) f) := by
  let A : ℝ := 2 * c.length / lowEdge x
  have hLength : 0 ≤ c.length := Real.sqrt_nonneg _
  have hEdge : 0 < lowEdge x := zero_lt_one.trans_le (le_max_left _ _)
  have hA : 0 ≤ A := div_nonneg (by positivity) hEdge.le
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have he : weightAmp (labelWeight m) (referenceCut x L f - f) =
      weightAmp (fun k => labelWeight m k * (referenceProfile x L k - 1)) f := by
    funext k a
    simp only [weightAmp, referenceCut, weightedAmp, referenceProfile, Pi.smul_apply,
      Pi.sub_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_one]
    ring
  rw [he]
  refine weightAmp_budget hf ((LabelBounds.measurable_labelWeight m).mul
    ((referenceProfile_measurable x L).sub_const 1)) (hw (m+n))
    (by positivity : 0 ≤ A ^ n * (L ^ n)⁻¹) fun k => ?_
  have hl : 0 ≤ labelWeight m k := labelWeight_nonneg _ _
  have hb := referenceProfile_bounds x L k
  have hwEq : labelWeight (m+n) k = labelWeight m k * (1 + ‖k‖) ^ n := by
    simp only [labelWeight, pow_add]
    ring
  rw [abs_mul, abs_of_nonneg hl, abs_of_nonneg (labelWeight_nonneg _ _)]
  by_cases hk : c.length * ‖k‖ / L ≤ lowEdge x / 2
  · have hOne : referenceProfile x L k = 1 := by
      simpa only [referenceProfile, max_eq_right hL] using
        (lowCutoff_spec x).2.2.1 _ hk
    rw [hOne, sub_self, abs_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (pow_nonneg hA _) (inv_nonneg.mpr (pow_nonneg hLp.le _)))
      (labelWeight_nonneg _ _)
  · have htail : (1 : ℝ) ≤ A * (1 + ‖k‖) / L := by
      apply (le_div_iff₀ hLp).2
      rw [one_mul]
      have hk' := (lt_div_iff₀ hLp).mp (lt_of_not_ge hk)
      change L ≤ (2 * c.length / lowEdge x) * (1 + ‖k‖)
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hEdge).2
      nlinarith
    have hd : |referenceProfile x L k - 1| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
    calc
      _ ≤ labelWeight m k * (A * (1 + ‖k‖) / L) ^ n :=
        mul_le_mul_of_nonneg_left (hd.trans (one_le_pow₀ htail)) hl
      _ = _ := by rw [hwEq, div_pow, mul_pow]; simp only [div_eq_mul_inv]; ring

theorem reference_absorb_decay {C L : ℝ} (hL : 1 ≤ L) (hC : C ≤ L) (n : ℕ) :
    C * (L ^ (n + 1))⁻¹ ≤ (L ^ n)⁻¹ := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  calc
    _ ≤ L * (L ^ (n + 1))⁻¹ := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = _ := by rw [pow_succ, mul_inv]; field_simp

/-- With one spare power of the reference label weight, the prefactor can
be absorbed at a fixed dilation threshold. -/
theorem referenceCut_weight_eventually {f : Amp} (hf : Amplitude f)
    (hw : WeightedLabel f) (m n : ℕ) :
    ∀ᶠ L : ℝ in atTop, normAmp (weightAmp (labelWeight m) (referenceCut x L f - f)) ≤
      (L ^ n)⁻¹ := by
  let C := (2 * c.length / lowEdge x) ^ (n+1) *
    normAmp (weightAmp (labelWeight (m + (n+1))) f)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop C] with L hL hC
  have h := (referenceCut_weight_error x hf hw hL m (n+1)).2
  refine h.trans ?_
  convert reference_absorb_decay hL hC n using 1
  dsimp only [C]
  ring

theorem referenceCut_eventually {f : Amp} (hf : Amplitude f)
    (hw : WeightedLabel f) (n : ℕ) :
    ∀ᶠ L : ℝ in atTop, normAmp (referenceCut x L f - f) ≤ (L ^ n)⁻¹ := by
  filter_upwards [referenceCut_weight_eventually x hf hw 0 n] with L hL
  have ha := amplitude_sub (referenceCut_amplitude x hf L) hf
  have hWa := amplitude_sub (referenceCut_weight_bound x hf hw L 0).1 (hw 0)
  have h := (weightAmp_budget (w := fun _ => 1) ha measurable_const
    (by rwa [weightAmp_sub]) zero_le_one fun k => by
      simpa only [abs_one, one_mul, abs_of_nonneg (labelWeight_nonneg 0 k)] using
        labelWeight_ge_one 0 k).2
  have he : weightAmp (fun _ => 1) (referenceCut x L f - f) = referenceCut x L f - f := by
    funext k
    simp [weightAmp]
  rw [he, one_mul] at h
  exact h.trans hL

end QG.Scalar.Measurements.Laboratory
