import QG.Scalar.Integration.Calibration.ReceiverFiniteRows

/-! Square-summed graph columns from the sixth centered moment of the
same measured free-energy laws. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Integration

open ScalarModel Recognition QG.Spectral

/-- The third centered column and the two lower centered columns exist
on the same vector as soon as its sixth spectral moment is integrable. -/
theorem receiverCentered_columns {H : Hilbert} (A : Spectrum H) (v : H.E) (L a : ℝ)
    (h₆ : Integrable (fun t => |t / L - a| ^ 6) (A.law v)) :
    let d (t : ℝ) := ((t / L - a : ℝ) : ℂ)
    ∃ u₁ u₂ u₃ : H.E,
      Graph (A.mult d) v u₁ ∧ Graph (A.mult (d ^ 2)) v u₂ ∧ Graph (A.mult (d ^ 3)) v u₃ ∧
      ‖u₃‖ ^ 2 = ∫ t, |t / L - a| ^ 6 ∂A.law v := by
  intro d
  have hd : Measurable d := ((measurable_id.div_const L).sub_const a).complex_ofReal
  let := A.finite v
  have hLower (n : ℕ) (hn : n ≤ 3) :
      Integrable (fun t => ‖(d ^ n) t‖ ^ 2) (A.law v) := by
    refine ((integrable_const (1 : ℝ)).add h₆).mono' ((hd.pow_const n).norm.pow_const _).aestronglyMeasurable
      (.of_forall fun t => ?_)
    simp only [Pi.pow_apply, norm_pow, d, Complex.norm_real, Real.norm_eq_abs, abs_abs,
      ← pow_mul, Pi.add_apply]
    let z := |t / L - a|
    change z ^ (n * 2) ≤ 1 + z ^ 6
    have hz : 0 ≤ z := abs_nonneg _
    by_cases hi : z ≤ 1
    · exact (pow_le_one₀ hz hi).trans (le_add_of_nonneg_right (pow_nonneg hz _))
    · exact (pow_le_pow_right₀ (le_of_lt (lt_of_not_ge hi)) (by omega)).trans
        (le_add_of_nonneg_left zero_le_one)
  have hGraph (n : ℕ) (hn : n ≤ 3) :
      ∃ u, Graph (A.mult (d ^ n)) v u :=
    graphExists.mp ((A.domain _ (hd.pow_const n) v).mpr (hLower n hn))
  obtain ⟨u₁, h₁⟩ := hGraph 1 (by decide)
  obtain ⟨u₂, h₂⟩ := hGraph 2 (by decide)
  obtain ⟨u₃, h₃⟩ := hGraph 3 le_rfl
  refine ⟨u₁, u₂, u₃, by simpa only [pow_one] using h₁, h₂, h₃, ?_⟩
  rw [graphNorm A (hd.pow_const 3) h₃]
  apply integral_congr_ae
  filter_upwards with t
  change ‖(((t / L - a : ℝ) : ℂ) ^ 3)‖ ^ 2 = _
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, ← pow_mul]

/-- Use any positive scale for the third centered insertion while keeping
the free spectral coordinate and the center fixed. -/
theorem receiverCentered_envelope_scaled {H : Hilbert} {ι : Type} (A : Spectrum H) (v : ι → H.E)
    {L D : ℝ} (hD : 0 < D) (a : ℝ) (hv : Summable (fun i => ‖v i‖ ^ 2))
    (hInt : ∀ i, Integrable (fun t => |t / L - a| ^ 6) (A.law (v i)))
    (hSix : Summable (fun i => ∫ t, |t / L - a| ^ 6 ∂A.law (v i))) :
    let d (t : ℝ) := ((t / L - a : ℝ) : ℂ)
    ∃ (u₁ u₂ u₃ : ι → H.E) (g : ι → ℝ), (∀ i, 0 ≤ g i) ∧
      Summable (fun i => g i ^ 2) ∧
      (∀ i, ‖v i‖ ≤ g i ∧ ‖u₃ i‖ ≤ (1 / D) * g i) ∧
      (∀ i, Graph (A.mult d) (v i) (u₁ i) ∧ Graph (A.mult (d ^ 2)) (v i) (u₂ i) ∧
        Graph (A.mult (d ^ 3)) (v i) (u₃ i)) ∧
      (∑' i, g i ^ 2) ≤
        2 * ((∑' i, ‖v i‖ ^ 2) + D ^ 2 * ∑' i, ∫ t, |t / L - a| ^ 6 ∂A.law (v i)) := by
  intro d
  choose u₁ u₂ u₃ h₁ h₂ h₃ hEq using fun i => receiverCentered_columns A (v i) L a (hInt i)
  let g i := ‖v i‖ + D * ‖u₃ i‖
  have hg (i : ι) : 0 ≤ g i := by dsimp [g]; positivity
  have hB (i : ι) : g i ^ 2 ≤ 2 * (‖v i‖ ^ 2 + D ^ 2 * ‖u₃ i‖ ^ 2) := by
    dsimp [g]
    nlinarith only [sq_nonneg (‖v i‖ - D * ‖u₃ i‖)]
  have hu : Summable (fun i => ‖u₃ i‖ ^ 2) := by simpa only [hEq] using hSix
  have hb := (hv.add (hu.mul_left (D ^ 2))).mul_left 2
  have hgs := Summable.of_nonneg_of_le (fun i => sq_nonneg (g i)) hB hb
  refine ⟨u₁, u₂, u₃, g, hg, hgs, fun i => ?_, fun i => ⟨h₁ i, h₂ i, h₃ i⟩, ?_⟩
  · exact ⟨le_add_of_nonneg_right (by positivity), by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (hD)]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans_eq (by rw [mul_comm])⟩
  · have hsum := hgs.tsum_le_tsum hB hb
    rw [tsum_mul_left, hv.tsum_add (hu.mul_left (D ^ 2)), tsum_mul_left] at hsum
    simpa only [hEq] using hsum

/-- An aggregate sixth-moment rate and the square mass of the entered
columns supply the common column envelope used by both physical windows. -/
theorem receiverCentered_envelope {H : Hilbert} {ι : Type} (A : Spectrum H) (v : ι → H.E)
    {L : ℝ} (hL : 0 < L) (a : ℝ) (hv : Summable (fun i => ‖v i‖ ^ 2))
    (hInt : ∀ i, Integrable (fun t => |t / L - a| ^ 6) (A.law (v i)))
    (hSix : Summable (fun i => ∫ t, |t / L - a| ^ 6 ∂A.law (v i))) :
    let d (t : ℝ) := ((t / L - a : ℝ) : ℂ)
    ∃ (u₁ u₂ u₃ : ι → H.E) (g : ι → ℝ), (∀ i, 0 ≤ g i) ∧
      Summable (fun i => g i ^ 2) ∧
      (∀ i, ‖v i‖ ≤ g i ∧ ‖u₃ i‖ ≤ (1 / L ^ 3) * g i) ∧
      (∀ i, Graph (A.mult d) (v i) (u₁ i) ∧ Graph (A.mult (d ^ 2)) (v i) (u₂ i) ∧
        Graph (A.mult (d ^ 3)) (v i) (u₃ i)) ∧
      (∑' i, g i ^ 2) ≤
        2 * ((∑' i, ‖v i‖ ^ 2) + L ^ 6 * ∑' i, ∫ t, |t / L - a| ^ 6 ∂A.law (v i)) := by
  have hD : 0 < L ^ 3 := pow_pos hL 3
  simpa only [← pow_mul] using receiverCentered_envelope_scaled A v hD a hv hInt hSix

end QG.Scalar.Integration
