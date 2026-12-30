import QG.Scalar.Geometry.CalibrationNative.NativeProbeRegularity
import QG.Geometry.Constraints.SignMultiplier

/-! Fourth moments of the actual translated scalar probe overlaps in
physical Lebesgue measure. -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped FourierTransform ComplexConjugate ENNReal

namespace QG.Scalar.Geometry.NativeProbeRegularity
open ScalarModel QG.Boson QG.Canonical.BH.FractionSymbol
open private pair_translate_fourier from QG.Scalar.Geometry.Radial.Mesh.RadialStageTube

private theorem annular_scalar_bound {f : Amp} (hf : Annular f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k, ‖f k sc‖ ≤ B := by
  obtain ⟨a, b, _, _, hs⟩ := hf.2.2
  have hc := (hf.2.1 sc 0).continuous.norm
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Space3) b).image hc).bddAbove
  refine ⟨max 0 C, le_max_left _ _, fun k => ?_⟩
  by_cases hk : ‖k‖ ≤ b
  · exact (hC ⟨k, mem_closedBall_zero_iff.mpr hk, rfl⟩).trans (le_max_right _ _)
  · rw [hs k (fun h => hk h.2)]
    simp

/-- Each annular probe gives a fourth-power integrable overlap with
any one-particle scalar amplitude, even without pointwise bounds on the datum. -/
theorem integrable_scalar_probe_fourth {f z : Amp} (hf : Annular f) (hz : Amplitude z) :
    Integrable (fun y : Space3 => ‖pairAmp f (scalar (DS.translate y z))‖ ^ 4) := by
  let G (k : Space3) := conj (f k sc) * z k sc
  have hSum (k : Space3) : (∑ i : Component, conj (f k i) * scalar z k i) = G k := by
    rw [Finset.sum_eq_single sc]
    · rfl
    · intro i _ hi
      cases i with
      | inl a => simp [scalar]
      | inr a => exact False.elim (hi (by cases a; rfl))
    · simp
  have h₁ : Integrable G := (amplitude_integrable hf.1 (amplitude_scalar_part hz)).congr
    (.of_forall hSum)
  obtain ⟨B, _, hB⟩ := annular_scalar_bound hf
  have hTop : MemLp (fun k => conj (f k sc)) ⊤ volume :=
    memLp_top_of_bound (Complex.continuous_conj.comp (hf.2.1 sc 0).continuous).aestronglyMeasurable
      B (.of_forall fun k => by simpa only [Complex.norm_conj] using hB k)
  have h₂ : MemLp G 2 volume := hTop.mul (hz.1 sc)
  have h4 := (QG.Geometry.fourierInv_memLp_four h₁ h₂).integrable_norm_rpow
    (by norm_num) (by norm_num)
  have hScale : (-(2 * Real.pi)⁻¹ : ℝ) ≠ 0 := by
    exact neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))
  refine (h4.comp_smul hScale).congr (.of_forall fun y => ?_)
  change ‖𝓕⁻ G ((-(2 * Real.pi)⁻¹ : ℝ) • y)‖ ^ (4 : ℝ≥0∞).toReal = _
  rw [show (4 : ℝ≥0∞).toReal = (↑(4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  change _ = ‖pairAmp f (scalar (DS.translate y z))‖ ^ (4 : ℕ)
  rw [scalar_translate, pair_translate_fourier, Real.fourierInv_eq_fourier_neg, neg_smul, neg_neg]
  simp_rw [hSum]

/-- The undeformed outer quartic is always integrable on the original
translation space. This uses the annular probes of the stage itself. -/
theorem integrable_native_probe_square {s : ScalarModel.BH.Schedule} {j : ℕ}
    (S : Stage s j) {z : Amp} (hz : Amplitude z) :
    Integrable (fun y : Space3 => probePower S.probe (DS.translate y z) ^ 2) := by
  let P (i : Fin S.count) (y : Space3) := ‖pairAmp (S.probe i) (scalar (DS.translate y z))‖ ^ 2
  have h₂ (i : Fin S.count) : MemLp (P i) 2 volume := by
    have hc : Continuous (P i) := by
      simp only [P, scalar_translate]
      exact (pair_translate_continuous (S.probes i).1.1 (amplitude_scalar_part hz)).norm.pow 2
    apply (memLp_norm_rpow_iff (p := 2) (q := 2) hc.aestronglyMeasurable
      (by norm_num) (by norm_num)).mp
    simp only [ENNReal.div_self (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    apply memLp_one_iff_integrable.mpr
    convert integrable_scalar_probe_fourth (S.probes i).1 hz using 1
    funext y
    rw [show (2 : ℝ≥0∞).toReal = (↑(2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.norm_of_nonneg (sq_nonneg _), ← pow_mul]
  have hSum : MemLp (fun y => ∑ i, P i y) 2 volume := by
    have he : (fun y => ∑ i, P i y) = ∑ i, P i := by
      funext y
      rw [Finset.sum_apply]
    rw [he]
    exact memLp_finsetSum' Finset.univ fun i _ => h₂ i
  convert hSum.integrable_norm_rpow (by norm_num) (by norm_num) using 1
  funext y
  rw [show (2 : ℝ≥0∞).toReal = (↑(2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  rfl

end QG.Scalar.Geometry.NativeProbeRegularity
