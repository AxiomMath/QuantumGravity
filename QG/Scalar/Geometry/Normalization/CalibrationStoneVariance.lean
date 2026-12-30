import QG.Scalar.Geometry.Normalization.CalibrationStoneMoments
import Mathlib.Analysis.Normed.Lp.lpSpace

/-! The spectral second moment is the squared norm of the Stone
increment on the normal-state columns. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Geometry

open ScalarModel Recognition

set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 4
set_option synthInstance.maxSize 512

private theorem column_squares {H : Hilbert} (ρ : State H) (U V : Unitary H H) :
    Summable (fun j => ‖U (ρ.vec j) - V (ρ.vec j)‖ ^ 2) := by
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (ρ.trace_one.summable.mul_left 4)
  intro j
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (U (ρ.vec j)) (V (ρ.vec j))) 2
  rw [U.norm_map, V.norm_map] at h
  exact h.trans_eq (by ring)

private def incrementColumns {H : Hilbert} (ρ : State H) (U V : Unitary H H) (t : ℝ) :
    lp (fun _ : ℕ => H.E) 2 :=
  ⟨fun j => t⁻¹ • (U (ρ.vec j) - V (ρ.vec j)), by
    apply (memℓp_gen_iff (p := (2 : ENNReal)) (by norm_num)).mpr
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, mul_pow] using
      (column_squares ρ U V).mul_left (‖t⁻¹‖ ^ 2)⟩

private theorem norm_sq_columns {H : Hilbert} (v : lp (fun _ : ℕ => H.E) 2) :
    ‖v‖ ^ 2 = ∑' j, ‖v j‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p := (2 : ENNReal)) (by norm_num) v

/-- The norm of the difference quotient converges to the spectral root
second moment for a normal state with square-integrable frequencies. -/
theorem state_stone_increment_limit {H : Hilbert} (B : Spectrum H) (ρ : State H)
    (U : ℝ → Unitary H H) (hU : Stone B U)
    (h₂ : MemLp id 2 (QG.Witness.stateLaw ρ B)) :
    Tendsto (fun t => Real.sqrt (∑' j, ‖t⁻¹ • (U t (ρ.vec j) - ρ.vec j)‖ ^ 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 (Real.sqrt (∫ x, x ^ 2 ∂QG.Witness.stateLaw ρ B))) := by
  let μ := QG.Witness.stateLaw ρ B
  have hf : MemLp freq 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm freqMeas.aestronglyMeasurable).mpr
    simpa only [freq, Complex.norm_real, Real.norm_eq_abs, sq_abs, id_eq] using h₂.integrable_sq
  have hlimit := (quotientL2 hf).norm
  have hz : ‖sqRep μ (Complex.I • freq)‖ = Real.sqrt (∫ x, x ^ 2 ∂μ) := by
    have he := sqNorm (freqMem.mpr hf)
    simp only [Pi.smul_apply, norm_smul, Complex.norm_I, one_mul, freq, Complex.norm_real,
      Real.norm_eq_abs, sq_abs] at he
    rw [← he, Real.sqrt_sq (norm_nonneg _)]
  rw [hz] at hlimit
  convert hlimit using 2 with t
  have hq (j : ℕ) : ‖t⁻¹ • (U t (ρ.vec j) - ρ.vec j)‖ ^ 2 =
      ∫ x, ‖quotientWave t x‖ ^ 2 ∂B.law (ρ.vec j) := by
    let := B.finite (ρ.vec j)
    rw [quotientVector B hU.1, Represents.vec, LinearIsometry.norm_map]
    exact sqNorm (bbLp (B.law (ρ.vec j)) (quotientBB t))
  have he := sqNorm (bbLp μ (quotientBB t))
  have hi := sqInt (bbLp μ (quotientBB t))
  change Integrable (fun x => ‖quotientWave t x‖ ^ 2) (Measure.sum fun j => B.law (ρ.vec j)) at hi
  rw [show (∫ x, ‖quotientWave t x‖ ^ 2 ∂μ) = _ from integral_sum_measure hi,
    ← tsum_congr hq] at he
  rw [← he, Real.sqrt_sq (norm_nonneg _)]

/-- Comparing two Stone rays on the same normal columns transfers a
quadratic orbit error to a bound on their root second moments. The
second ray can act on the transported representation. -/
theorem state_stone_increment_compare {H K : Hilbert} (ρ : State H) (σ : State K)
    (J : Unitary H K) (hJ : ∀ j, σ.vec j = J (ρ.vec j))
    (B : Spectrum H) (C : Spectrum K) (U : ℝ → Unitary H H) (W : ℝ → Unitary K K)
    (hU : Stone B U) (hW : Stone C W)
    (hB : MemLp id 2 (QG.Witness.stateLaw ρ B)) (hC : MemLp id 2 (QG.Witness.stateLaw σ C))
    {D : ℝ} (h : ∀ᶠ t : ℝ in 𝓝 0,
      (∑' j, ‖J.symm (W t (J (ρ.vec j))) - U t (ρ.vec j)‖ ^ 2) ≤ D * t ^ 2) :
    |Real.sqrt (∫ x, x ^ 2 ∂QG.Witness.stateLaw σ C) -
      Real.sqrt (∫ x, x ^ 2 ∂QG.Witness.stateLaw ρ B)| ≤ Real.sqrt D := by
  have hb := state_stone_increment_limit B ρ U hU hB
  have hc := state_stone_increment_limit C σ W hW hC
  apply le_of_tendsto (hc.sub hb).abs
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht₀
  let V : Unitary H H := (J.trans (W t)).trans J.symm
  let u := incrementColumns ρ (U t) (LinearIsometryEquiv.refl ℂ H.E) t
  let v := incrementColumns ρ V (LinearIsometryEquiv.refl ℂ H.E) t
  let d := incrementColumns ρ V (U t) t
  have hu : Real.sqrt (∑' j, ‖t⁻¹ • (U t (ρ.vec j) - ρ.vec j)‖ ^ 2) = ‖u‖ := by
    change Real.sqrt (∑' j, ‖u j‖ ^ 2) = ‖u‖
    rw [← norm_sq_columns, Real.sqrt_sq (norm_nonneg _)]
  have hv : Real.sqrt (∑' j, ‖t⁻¹ • (W t (σ.vec j) - σ.vec j)‖ ^ 2) = ‖v‖ := by
    rw [← Real.sqrt_sq (norm_nonneg v), norm_sq_columns]
    apply congrArg Real.sqrt (tsum_congr fun j => ?_)
    have hs (z : K.E) : J.symm (t⁻¹ • z) = t⁻¹ • J.symm z :=
      (J.symm.toLinearEquiv.restrictScalars ℝ).map_smul _ _
    rw [hJ, ← J.symm.norm_map (t⁻¹ • (W t (J (ρ.vec j)) - J (ρ.vec j))),
      hs, map_sub, J.symm_apply_apply]
    rfl
  have hd : v - u = d := by
    ext j
    change t⁻¹ • (V (ρ.vec j) - ρ.vec j) - t⁻¹ • (U t (ρ.vec j) - ρ.vec j) =
      t⁻¹ • (V (ρ.vec j) - U t (ρ.vec j))
    rw [← smul_sub, sub_sub_sub_cancel_right]
  have hbound : ‖d‖ ^ 2 ≤ D := by
    rw [norm_sq_columns]
    change (∑' j, ‖t⁻¹ • (J.symm (W t (J (ρ.vec j))) - U t (ρ.vec j))‖ ^ 2) ≤ D
    simp_rw [norm_smul, norm_inv, Real.norm_eq_abs, mul_pow, inv_pow, sq_abs, tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq
      (by rw [mul_left_comm, inv_mul_cancel₀ (pow_ne_zero 2 (show t ≠ 0 from ht₀)), mul_one])
  rw [hu, hv]
  exact (abs_norm_sub_norm_le v u).trans (by
    rw [hd, ← Real.sqrt_sq (norm_nonneg d)]
    exact Real.sqrt_le_sqrt hbound)

end QG.Scalar.Geometry
