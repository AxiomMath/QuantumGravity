import QG.Scalar.Integration.Calibration.SelectedReceiverOffScale

/-! An off-aperture estimate for the actual corrected receiver series. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH.Composite Witness Boson Recognition QG.Spectral
open QG.ScalarModel.BH hiding Windows corrected
open QG.Canonical.BH (Windows corrected)
open Canonical.BH.Calibration
open QG.Scalar.Fields QG.Scalar.Geometry QG.Scalar.Geometry.PriorGaussian
open private chiBB from QG.Scalar.Fields.Energy.Traces.CorrectedSeries

variable {H : Hilbert} {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}
  {guard : Guard.Cut x s J}

private theorem receiverMass_pos (c : Constants) : 0 < c.mass :=
  Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)

private theorem project_law (A : Spectrum H) {Q : Set ℝ} (hQ : MeasurableSet Q)
    (y : H.E) : A.law (A.P Q y) = (A.law y).restrict Q := by
  rw [← boundedInd A hQ, graphLaw (indBB hQ).1 (graphBounded A (indBB hQ) y)]
  ext U hU
  rw [Recognition.weight, withDensity_apply _ hU, Measure.restrict_apply hU]
  have h : (fun t : ℝ => ENNReal.ofReal (‖ind Q t‖ ^ 2)) = Q.indicator (fun _ => 1) := by
    funext t
    by_cases ht : t ∈ Q <;> simp [ind, ht]
  rw [h, lintegral_indicator hQ, lintegral_const, Measure.restrict_restrict hQ,
    Measure.restrict_apply_univ, one_mul, inter_comm]

private theorem window_project_eq {A : Spectrum H} {f : ℝ → ℂ} (hf : IsBoundedBorel f)
    {Q : Set ℝ} (hQ : MeasurableSet Q) (hs : ∀ t ∉ Q, f t = 0) (y : H.E) :
    A.bounded f (A.P Q y) = A.bounded f y := by
  rw [← boundedInd A hQ, boundedMul A hf (indBB hQ)]
  congr 2
  funext t
  by_cases ht : t ∈ Q <;> simp [ind, ht, hs]

/-- The physical free-price tail uses the actual free spectral law and
the native conversion from raw energy to mass. -/
def receiverOffScalePrice (x : Realized c) (L a : ℝ) (y : x.H.E) : ℝ :=
  (∫ t, {t : ℝ | t/L ∉ Icc (a/2) (2*a)}.indicator (fun t => t/L) t
      ∂x.F.energy.law y) * (L / c.mass)

/-- Radii outside these bounds put both installed windows outside the
energy aperture. The factor eight accommodates the wide correction. -/
def receiverOffScaleRow (center : ℝ) (j : ℕ) : Prop :=
  r j < center / 8 ∨ 8 * center < r j

instance (center : ℝ) (j : ℕ) : Decidable (receiverOffScaleRow center j) :=
  inferInstanceAs (Decidable (r j < center / 8 ∨ 8 * center < r j))

set_option maxHeartbeats 800000 in
/-- Arbitrary bounded row weights are allowed in the exact native
corrected sum. Both original windows, the fitted clipping, and the
signed wide correction are retained. -/
theorem receiverOffScale_correctedRows (h : Windows guard) (y : x.H.E)
    {L a W : ℝ} (hL : 0 < L) (hW : 0 ≤ W)
    (w : ℕ → ℝ) (hw : ∀ j, |w j| ≤ W)
    (hInt : Integrable ({t : ℝ | t/L ∉ Icc (a/2) (2*a)}.indicator (fun t => t/L))
      (x.F.energy.law y)) :
    let F (j : ℕ) := if s.floor ≤ j ∧ receiverOffScaleRow (L * a / c.mass) j
      then w j * corrected h j y else 0
    Summable (fun j => |F j|) ∧
      (∑' j, |F j|) ≤
        W * (1024 + 16 * correctionRatioSup h * (wideWindowSupNorm h) ^ 2) *
          receiverOffScalePrice x L a y := by
  intro F
  let Q := {t : ℝ | t/L ∉ Icc (a/2) (2*a)}
  let z := x.F.energy.P Q y
  have hQ : MeasurableSet Q := (measurable_id.div_const L measurableSet_Icc).compl
  have hMass := receiverMass_pos c
  have hzLaw : x.F.energy.law z = (x.F.energy.law y).restrict Q := project_law _ hQ _
  have hzI : Integrable (fun t => t) (x.F.energy.law z) := by
    rw [hzLaw]
    have hI : IntegrableOn (fun t => t/L) Q (x.F.energy.law y) := (integrable_indicator_iff hQ).mp hInt
    simpa only [smul_eq_mul, mul_div_cancel₀ _ hL.ne'] using hI.const_mul L
  have hz : z ∈ x.F.energy.root.domain :=
    (rootDom (QG.Boson.freeOrbit x.F c.quantum).positive z).mpr hzI
  have hRead : freePrice x z = receiverOffScalePrice x L a y := by
    unfold freePrice rawMean ScalarModel.firstMoment receiverOffScalePrice
    rw [hzLaw, integral_indicator hQ, integral_div]
    change _ = _ / L * (L / c.mass)
    field_simp [id_eq]
    rfl
  have hOutside (j : ℕ) (hj : receiverOffScaleRow (L * a / c.mass) j)
      (t : ℝ) (ht : t ∉ Q) :
      ¬ (r j / 4 < t / c.mass ∧ t / c.mass < 4 * r j) := by
    intro hband
    have ht' : t/L ∈ Icc (a/2) (2*a) := by simpa [Q] using ht
    have he : t / c.mass = (L / c.mass) * (t/L) := by field_simp
    have htlo := mul_le_mul_of_nonneg_left ht'.1 (div_nonneg hL.le hMass.le)
    have hthi := mul_le_mul_of_nonneg_left ht'.2 (div_nonneg hL.le hMass.le)
    rw [← he, show L / c.mass * (a/2) = (L * a / c.mass) / 2 by ring] at htlo
    rw [← he, show L / c.mass * (2*a) = 2*(L*a/c.mass) by ring] at hthi
    rcases hj with hj | hj <;> linarith [hband.1, hband.2]
  have hEq (j : ℕ) (hj : receiverOffScaleRow (L * a / c.mass) j) :
      corrected h j z = corrected h j y := by
    have hr : 0 < r j := by unfold r; positivity
    have hN : freeWindow x (s.χ j) z = freeWindow x (s.χ j) y := by
      apply window_project_eq (chiBB c s j) hQ _ y
      intro t ht
      apply Complex.ofReal_eq_zero.mpr
      by_contra hn
      have he := (s.support j).2.1 (subset_closure hn)
      exact hOutside j hj t ht ⟨by linarith [he.1], by linarith [he.2]⟩
    have hWide : freeWindow x (fun t => h.ξ (t / r j)) z =
        freeWindow x (fun t => h.ξ (t / r j)) y := by
      apply window_project_eq (wideWindow_borel h j) hQ _ y
      intro t ht
      apply Complex.ofReal_eq_zero.mpr
      by_contra hn
      have he := h.wide.2.1 (subset_closure hn)
      have hlo := (lt_div_iff₀ hr).mp he.1
      have hhi := (div_lt_iff₀ hr).mp he.2
      exact hOutside j hj t ht ⟨by linarith, hhi⟩
    simp only [corrected, hN, hWide]
  obtain ⟨hSum, hBound⟩ := corrected_series_le h hz
  let G (j : ℕ) := |if s.floor ≤ j then corrected h j z else 0|
  have hPoint (j : ℕ) : |F j| ≤ W * G j := by
    by_cases hj : s.floor ≤ j ∧ receiverOffScaleRow (L * a / c.mass) j
    · simp only [F, ite_eq_left hj, G, ite_eq_left hj.1, abs_mul, hEq j hj.2]
      exact mul_le_mul_of_nonneg_right (hw j) (abs_nonneg _)
    · simpa only [F, ite_eq_right hj, abs_zero] using mul_nonneg hW (abs_nonneg _)
  have hS := Summable.of_nonneg_of_le (fun j => abs_nonneg (F j)) hPoint (hSum.mul_left W)
  refine ⟨hS, (hS.tsum_le_tsum hPoint (hSum.mul_left W)).trans ?_⟩
  rw [tsum_mul_left, mul_assoc, ← hRead]
  exact mul_le_mul_of_nonneg_left hBound hW

end QG.Scalar.Integration
