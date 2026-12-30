import QG.Scalar.Measurements.Stations.Writing.StationRimField
import QG.Scalar.Measurements.Survey.Estimation.PilotChordMomentGaussian

/-! Gaussian clipping error for the stationary generator on a coherent column. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- At each order, a one-scale separation between the Gaussian mean and the
clipping radius bounds the error on the actual spectral graph. -/
theorem stationForceClip (D : QG.Canonical.PilotSettings.Design) :
    ∃ B ≥ (0:ℝ), ∀ {c : Constants} {x : Realized c} (w : Field x) (S : Sectors x.H)
    {g f : Amp}, Amplitude g → Amplitude f →
    Stone (w.freeΦ g) (fun t : ℝ => S.displacement (t • g)) →
    ∀ {d : ℝ}, 1 ≤ d → |2*(pairAmp f g).im| ≤ (D.saturationRadius-1)*d →
    ∀ j : ℕ, let v := S.displacement f S.vac
    ∀ z, Graph (w.freeΦ g).operator v z →
      d^j * ‖z - stationRimField D w d g v‖ ≤
        B * pilotGaussianJet (j+1) * normAmp g^(j+1) := by
  have hSat : Continuous D.saturation := (D.saturationSmooth 0).continuous
  obtain ⟨C, hC⟩ := D.saturationCompact.exists_bound_of_continuous hSat
  have hSatBound (r : ℝ) : |D.saturation r| ≤ C := by
    simpa only [Real.norm_eq_abs] using hC r
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hSatBound 0)
  let B := D.saturationRadius + C
  have hB : 0 ≤ B := add_nonneg (zero_le_one.trans D.saturationLarge) hC₀
  refine ⟨B, hB, ?_⟩
  intro c x w S g f hg hf hStone d hd hMean j v z hz
  let A := w.freeΦ g
  let m := 2 * (pairAmp f g).im
  let σ := normAmp g
  let clip (r : ℝ) : ℂ := (d * D.saturation (r / d) : ℝ)
  let err := freq - clip
  have hdPos : 0 < d := zero_lt_one.trans_le hd
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have hClipBound (r : ℝ) : ‖clip r‖ ≤ d * C := by
    simpa only [clip, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hdPos.le] using
      mul_le_mul_of_nonneg_left (hSatBound (r / d)) hdPos.le
  have hClipBorel : IsBoundedBorel clip := by
    have hc : Continuous clip := Complex.continuous_ofReal.comp
      (continuous_const.mul (hSat.comp (continuous_id.div_const d)))
    exact ⟨hc.measurable, d * C, hClipBound⟩
  have hGraph : Graph (A.mult err) v (z - stationRimField D w d g v) := by
    have hClip : Graph (A.mult clip) v (stationRimField D w d g v) :=
      graphBounded A hClipBorel v
    simpa only [err, sub_eq_add_neg, neg_one_smul] using
      graphAdd freqMeas (hClipBorel.1.const_smul (-1 : ℂ)) hz
        (graphSmul hClipBorel.1 hClip (-1))
  have hPoint (r : ℝ) : d ^ j * ‖err r‖ ≤ B * |r - m| ^ (j + 1) := by
    by_cases hr : |r| ≤ D.saturationRadius * d
    · have hIn : |r / d| ≤ D.saturationRadius := by
        rw [abs_div, abs_of_nonneg hdPos.le, div_le_iff₀ hdPos]
        exact hr
      have hErr : err r = 0 := by
        change (r : ℂ) - ((d * D.saturation (r / d) : ℝ) : ℂ) = 0
        rw [D.saturationIdentity _ hIn, mul_comm d (r / d), div_mul_cancel₀ _ hdPos.ne', sub_self]
      rw [hErr, norm_zero, mul_zero]
      exact mul_nonneg hB (pow_nonneg (abs_nonneg _) _)
    · have hTriangle : |r| ≤ |r - m| + |m| := by
        simpa only [sub_add_cancel] using abs_add_le (r - m) m
      have hGap : d ≤ |r - m| := by
        change |m| ≤ (D.saturationRadius - 1) * d at hMean
        linarith only [hTriangle, hMean, lt_of_not_ge hr]
      have hRadius : |r| ≤ D.saturationRadius * |r - m| := by
        calc
          _ ≤ |r - m| + |m| := hTriangle
          _ ≤ |r - m| + (D.saturationRadius - 1) * |r - m| :=
            add_le_add le_rfl (hMean.trans
              (mul_le_mul_of_nonneg_left hGap (sub_nonneg.mpr D.saturationLarge)))
          _ = _ := by ring
      have hErrBound : ‖err r‖ ≤ B * |r - m| := by
        calc
          _ ≤ ‖freq r‖ + ‖clip r‖ := norm_sub_le _ _
          _ ≤ D.saturationRadius * |r - m| + d * C := by
            rw [freq, Complex.norm_real, Real.norm_eq_abs]
            exact add_le_add hRadius (hClipBound r)
          _ ≤ D.saturationRadius * |r - m| + |r - m| * C :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hGap hC₀)
          _ = _ := by dsimp only [B]; ring
      calc
        _ ≤ |r - m| ^ j * (B * |r - m|) :=
          mul_le_mul (pow_le_pow_left₀ hdPos.le hGap _) hErrBound
            (norm_nonneg _) (pow_nonneg (abs_nonneg _) _)
        _ = _ := by rw [pow_succ]; ring
  have hLaw : A.law v = gaussianReal m (σ ^ 2).toNNReal :=
    Fields.ordinary_displaced_gaussian S hg hf hStone
  have hScale : Measure.map (fun r : ℝ => σ * r) (gaussianReal 0 1) =
      gaussianReal 0 (σ ^ 2).toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _)).symm
  have hMap : Measure.map (fun r : ℝ => σ * r + m) (gaussianReal 0 1) =
      gaussianReal m (σ ^ 2).toNNReal := by
    rw [show (fun r : ℝ => σ * r + m) = (fun r : ℝ => r + m) ∘ (fun r : ℝ => σ * r) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), hScale, gaussianReal_map_add_const, zero_add]
  have hMoment : Integrable (fun r : ℝ => (‖r‖ ^ (j + 1)) ^ 2) (gaussianReal 0 1) := by
    simpa only [← pow_mul, id_eq] using
      (memLp_id_gaussianReal' (μ := 0) (v := 1) (↑((j + 1) * 2) : ℝ≥0∞)
        (ENNReal.natCast_ne_top _)).integrable_norm_pow'
  have hErrMeas : Measurable err := freqMeas.sub hClipBorel.1
  have hJet : 0 ≤ pilotGaussianJet (j + 1) := Real.sqrt_nonneg _
  apply (sq_le_sq₀ (mul_nonneg (pow_nonneg hdPos.le _) (norm_nonneg _))
    (mul_nonneg (mul_nonneg hB hJet) (pow_nonneg hσ _))).mp
  calc
    _ = ∫ r, (d ^ j * ‖err (σ * r + m)‖) ^ 2 ∂gaussianReal 0 1 := by
      rw [mul_pow, graphNorm A hErrMeas hGraph, hLaw, ← hMap,
        integral_map (by fun_prop) (hErrMeas.norm.pow_const 2).aestronglyMeasurable, ← integral_const_mul]
      simp only [mul_pow]
    _ ≤ ∫ r, ((B * σ ^ (j + 1)) * ‖r‖ ^ (j + 1)) ^ 2 ∂gaussianReal 0 1 := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      · simpa only [mul_pow] using hMoment.const_mul (B ^ 2 * (σ ^ (j + 1)) ^ 2)
      · refine ae_of_all _ fun r => pow_le_pow_left₀
          (mul_nonneg (pow_nonneg hdPos.le _) (norm_nonneg _)) ?_ _
        simpa only [add_sub_cancel_right, abs_mul, abs_of_nonneg hσ, mul_pow, ← mul_assoc,
          Real.norm_eq_abs] using hPoint (σ * r + m)
    _ = _ := by
      rw [pilotGaussianJet]
      simp only [mul_pow, integral_const_mul, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
      dsimp only [σ]
      ring

end QG.Scalar.Measurements.Stations
