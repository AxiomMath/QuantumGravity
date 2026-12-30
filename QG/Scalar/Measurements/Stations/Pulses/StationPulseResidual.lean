import QG.ScalarModel.Shares
import QG.Scalar.Fields.Operators.StrongUnitaryComparison
import Mathlib.Analysis.Real.Pi.Bounds

/-! A bound on the error of a comparison column throughout a compact pulse. -/

noncomputable section

open MeasureTheory
open scoped Interval

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares

set_option autoImplicit false

/-- The integrated pulse majorant bounds each columnwise error. -/
theorem stationPulseResidual {H : Hilbert} {σ : ℝ} {h : ℝ → ℝ} (hp : pulse h σ)
    (U : ℝ → Unitary H H) (G : ℝ → Op H) (v dv : ℝ → H.E)
    (hU : ∀ t ∈ Set.Icc (-σ) σ, ∀ w, HasDerivAt (fun s => U s w) (G t (U t w)) t)
    (h₀ : U (-σ) (v (-σ)) = v (-σ))
    (hv : ∀ t ∈ Set.Icc (-σ) σ, HasDerivAt v (dv t) t)
    {C : ℝ} (hC : 0 ≤ C) (hR : ∀ t ∈ Set.Icc (-σ) σ, ‖dv t - G t (v t)‖ ≤ C*h t) :
    ∀ t ∈ Set.Icc (-σ) σ, ‖U t (v (-σ)) - v t‖ ≤ 15*C := by
  intro t ht
  let q (s : ℝ) := (U s).symm (v s) - v (-σ)
  let r (s : ℝ) := (U s).symm (dv s - G s (v s))
  have hq (s : ℝ) (hs : s ∈ Set.Icc (-σ) σ) : HasDerivAt q (r s) s := by
    have hColumn : HasDerivAt (fun a => U a ((U s).symm (v s))) (G s (v s)) s := by
      simpa only [LinearIsometryEquiv.apply_symm_apply] using
        hU s hs ((U s).symm (v s))
    exact (Fields.inverse_unitary_column_deriv (fun w => (hU s hs w).continuousAt)
      hColumn (hv s hs)).sub_const _
  have hq₀ : q (-σ) = 0 :=
    sub_eq_zero.mpr ((U (-σ)).symm_apply_eq.mpr h₀.symm)

  let B (s : ℝ) := ∫ a in -σ..s, C * h a
  have hh : Continuous h := (hp.2.1 0).continuous
  have hRate : Continuous (fun a => C * h a) := continuous_const.mul hh
  have hB (s : ℝ) : HasDerivAt B (C * h s) s :=
    intervalIntegral.integral_hasDerivAt_right (hRate.intervalIntegrable _ _)
      hRate.stronglyMeasurable.stronglyMeasurableAtFilter hRate.continuousAt
  have hBound : ‖q t‖ ≤ B t :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := q) (f' := r)
      (fun s hs => (hq s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hq s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
      (by simp [B, hq₀]) hB
      (fun s hs => by
        change ‖(U s).symm (dv s - G s (v s))‖ ≤ C * h s
        rw [LinearIsometryEquiv.norm_map]
        exact hR s ⟨hs.1, hs.2.le⟩) ht

  have hFull : (∫ s in -σ..σ, h s) = 9 * Real.pi / 2 := by
    rw [intervalIntegral.integral_of_le (ht.1.trans ht.2), ← integral_Icc_eq_integral_Ioc,
      setIntegral_eq_integral_of_forall_compl_eq_zero, hp.2.2.2.2.2.1]
    intro s hs
    exact image_eq_zero_of_notMem_tsupport (fun hmem => hs (hp.2.2.1 hmem))
  have hPrefix : (∫ s in -σ..t, h s) ≤ 9 * Real.pi / 2 := by
    rw [← hFull]
    exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (ae_of_all _ hp.2.2.2.2.1) (hh.intervalIntegrable _ _)
  have hPi : (9 * Real.pi / 2 : ℝ) ≤ 15 := by linarith [Real.pi_lt_d2]
  calc
    ‖U t (v (-σ)) - v t‖ = ‖q t‖ := by
      change _ = ‖(U t).symm (v t) - v (-σ)‖
      rw [← (U t).norm_map ((U t).symm (v t) - v (-σ)), map_sub,
        LinearIsometryEquiv.apply_symm_apply, norm_sub_rev]
    _ ≤ B t := hBound
    _ = C * (∫ s in -σ..t, h s) := intervalIntegral.integral_const_mul C h
    _ ≤ C * (9 * Real.pi / 2) := mul_le_mul_of_nonneg_left hPrefix hC
    _ ≤ 15*C := by simpa only [mul_comm 15 C] using mul_le_mul_of_nonneg_left hPi hC

end QG.Scalar.Measurements.Stations
