import QG.Scalar.Geometry.Normalization.CalibrationPhysicalVariance
import QG.Scalar.Geometry.Normalization.CalibrationSoftWick
import QG.Scalar.Geometry.Normalization.CalibrationPreparedPhysicalMean
import QG.Canonical.BlackHoles.Composite

/-! The measured entrance variance on the actual prepared control. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Geometry

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration PriorGaussian

set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 4
set_option synthInstance.maxSize 768

variable {c : Constants} {x : Realized c} {p : Prior} {n : ℕ}

/-- Translating a spectrum by a constant preserves its variance. -/
theorem calibration_variance_translate {μ : Measure ℝ} [IsProbabilityMeasure μ] (s : ℝ) :
    ProbabilityTheory.variance id (μ.map (fun z => z + s)) = ProbabilityTheory.variance id μ := by
  let Y : ℝ → ℝ := fun z => z + s
  have hY : AEMeasurable Y μ := (measurable_id.add_const s).aemeasurable
  rw [variance_map measurable_id.aemeasurable hY]
  exact variance_add_const measurable_id.aestronglyMeasurable s

/-- The measured centred variance converges to the prescribed ordinary
variance for the actual finite-stage control on every annular probe. -/
theorem calibration_prepared_entranceVariance_limit {P : ScalarModel.BH.Shape} {δ J : ℝ}
    {g : ScalarModel.BH.Geometry P δ} {w : Field x} {A : Canonical.BH.Continuation g J} {a : ℝ}
    (E : Shear c) (F : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = E.boundary F b)
    (T : Control p w A a n) (hy : Amplitude (toAmp units (A.y a))) (hv : Amplitude T.velocity)
    (hT : ∀ᶠ R in atTop, prepared T T.diff T.mass T.velocity R) {f : Amp} (hf : Annular f) :
    Tendsto (fun R => centred (controlLaw T R a) f) atTop
      (𝓝 (gaussian p n (A.tangent a p.date) f)) := by
  let y (R : ℝ) := centred (controlLaw T R a) f
  let V := gaussian p n (A.tangent a p.date) f
  let D (R : ℝ) := ((-1 / c.hbar : ℝ) ^ 2) * wickSecondBudget
    (E.form (shift (dilate (length c R) f))) b (whiteCovarianceBound T.diff (length c R))
  have hD : Tendsto D atTop (𝓝 0) := by
    have hℓ : Tendsto (length c) atTop atTop :=
      tendsto_id.atTop_mul_const (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))
    simpa only [D, mul_zero, Function.comp_apply] using
      ((white_prior_soft_wickBudget E b T.diff hf).comp hℓ).const_mul ((-1 / c.hbar : ℝ) ^ 2)
  have hV : 0 ≤ V := by unfold V gaussian; positivity
  have he : ∀ᶠ R in atTop, |Real.sqrt (y R) - Real.sqrt V| ≤ 2 * Real.sqrt (D R) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hT] with R hR hprep
    let L := length c R
    have hL : 0 < L := mul_pos hR (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum))
    obtain ⟨s, _, ρ, hρ, hlaw⟩ := calibration_prepared_unloadedLaw E F b hx T hR hprep hf.1
    let μ := QG.Witness.stateLaw (calibrationTransport x.J ρ) (w.Φ (dilate L f))
    let d := shift (dilate L f)
    let P₀ := E.form d
    let C := whiteCovarianceBound T.diff L
    let m := ∑ l, T.diff.weight l * P₀.B (shift (dilate L (T.diff.dir l)))
      (shift (dilate L (T.diff.dir l)))
    have hyμ : y R = variance id μ := by
      have h : y R = variance id (controlLaw T R a f) := by
        rw [variance_eq_integral measurable_id.aemeasurable]
        rfl
      rw [h]
      unfold controlLaw
      rw [calibration_entranceLaw E F b hx T hR hy hv hf.1, calibration_variance_translate,
        hlaw, calibration_variance_translate]
    obtain ⟨hLp, hm⟩ := calibration_centeredPhysicalMean w E F b hx T.diff ρ hL hρ hf.1
    have hcore := calibration_centeredPhysical_root_moment w E F b hx T.diff ρ hL hρ hf.1
    have hm₀ : (∫ z, z ∂μ) = -m / c.hbar := hm
    have hmB : |m| ≤ ‖P₀.B‖ * (C - 1) := by
      unfold m C whiteCovarianceBound
      rw [add_sub_cancel_left, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [abs_mul]
      let u := shift (dilate L (T.diff.dir l))
      change |T.diff.weight l| * |P₀.B u u| ≤ ‖P₀.B‖ * (|T.diff.weight l| * ‖u‖ ^ 2)
      rw [mul_left_comm ‖P₀.B‖]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        _ = ‖P₀.B u u‖ := rfl
        _ ≤ ‖P₀.B u‖ * ‖u‖ := (P₀.B u).le_opNorm _
        _ ≤ (‖P₀.B‖ * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right (P₀.B.le_opNorm _) (norm_nonneg _)
        _ = _ := by ring
    have hC : 0 ≤ C := whiteCovarianceBound_nonneg _ _
    have hbudget : |m| ^ 2 ≤ wickSecondBudget P₀ b C := by
      unfold wickSecondBudget
      have hmb : |m| ≤ |P₀.r| + ‖P₀.B‖ * (C - 1) :=
        hmB.trans (le_add_of_nonneg_left (abs_nonneg _))
      exact (pow_le_pow_left₀ (abs_nonneg _) hmb 2).trans
        (le_add_of_nonneg_left (add_nonneg (mul_nonneg (by positivity)
          (tsum_nonneg fun _ => sq_nonneg _)) (mul_nonneg hC (sq_nonneg _))))
    have hmean : |∫ z, z ∂μ| ≤ Real.sqrt (D R) := by
      rw [hm₀, ← show (-1 / c.hbar : ℝ) * m = -m / c.hbar by ring,
        abs_mul, ← Real.sqrt_sq (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      apply Real.sqrt_le_sqrt
      change _ ≤ (-1 / c.hbar : ℝ) ^ 2 * wickSecondBudget P₀ b C
      rw [mul_pow, sq_abs (-1 / c.hbar : ℝ)]
      exact mul_le_mul_of_nonneg_left hbudget (sq_nonneg _)
    have hvar : variance id μ = (∫ z, z ^ 2 ∂μ) - (∫ z, z ∂μ) ^ 2 := variance_eq_sub hLp
    have hvar₀ : 0 ≤ variance id μ := variance_nonneg _ _
    have hroot : |Real.sqrt (variance id μ) - Real.sqrt (∫ z, z ^ 2 ∂μ)| ≤ |∫ z, z ∂μ| := by
      let q := ∫ z, z ^ 2 ∂μ
      let z := ∫ z, z ∂μ
      have hq : 0 ≤ q := integral_nonneg fun _ => sq_nonneg _
      have hle : Real.sqrt (variance id μ) ≤ Real.sqrt q := Real.sqrt_le_sqrt (by linarith [sq_nonneg z])
      change |Real.sqrt (variance id μ) - Real.sqrt q| ≤ |z|
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      have hs := Real.sq_sqrt hq
      have ht := Real.sq_sqrt hvar₀
      have hzu : (0 : ℝ) ≤ |z| := abs_nonneg _
      have heq : (Real.sqrt (variance id μ) + |z|) ^ 2 =
          q + 2 * Real.sqrt (variance id μ) * |z| := by nlinarith only [ht, hvar, sq_abs z]
      have hp : Real.sqrt q ≤ Real.sqrt (variance id μ) + |z| := by
        apply le_of_sq_le_sq _ (add_nonneg (Real.sqrt_nonneg _) hzu)
        rw [hs, heq]
        exact le_add_of_nonneg_right (by positivity)
      linarith only [hp]
    rw [hyμ]
    calc
      _ ≤ |Real.sqrt (variance id μ) - Real.sqrt (∫ z, z ^ 2 ∂μ)| +
          |Real.sqrt (∫ z, z ^ 2 ∂μ) - Real.sqrt V| := abs_sub_le _ _ _
      _ ≤ Real.sqrt (D R) + Real.sqrt (D R) := add_le_add (hroot.trans hmean) hcore
      _ = _ := by ring
  have hsqrt : Tendsto (fun R => Real.sqrt (y R)) atTop (𝓝 (Real.sqrt V)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg))
    · simpa only [Real.dist_eq] using he
    · simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero] using
        ((Real.continuous_sqrt.tendsto 0).comp hD).const_mul 2
  have hy₀ (R : ℝ) : 0 ≤ y R := integral_nonneg fun _ => sq_nonneg _
  have hh := hsqrt.pow 2
  simp_rw [Real.sq_sqrt (hy₀ _), Real.sq_sqrt hV] at hh
  exact hh

end QG.Scalar.Geometry
