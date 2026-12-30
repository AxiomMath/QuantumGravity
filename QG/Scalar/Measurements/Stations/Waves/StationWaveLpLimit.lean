import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Strong convergence of dominated radial slices in Lebesgue L². -/

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Dominated convergence for explicit representatives on a bounded radial
interval gives convergence of the corresponding L² classes. -/
theorem stationWaveLpLimit {L : Filter ℝ} [L.IsCountablyGenerated]
    {U : ℝ → Lp ℝ 2 (volume : Measure ℝ)} {V : Lp ℝ 2 (volume : Measure ℝ)}
    {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {C R : ℝ}
    (hu : ∀ᶠ s in L, ⇑(U s) =ᵐ[volume] f s) (hv : ⇑V =ᵐ[volume] g)
    (hf : ∀ᶠ s in L, ∀ x, |f s x| ≤ if x ∈ Icc 0 R then C else 0)
    (hg : ∀ x, |g x| ≤ if x ∈ Icc 0 R then C else 0)
    (ht : ∀ᵐ x ∂volume, Tendsto (fun s => f s x) L (𝓝 (g x))) : Tendsto U L (𝓝 V) := by
  let F (s x : ℝ) := (f s x - g x)^2
  let D := (Icc (0:ℝ) R).indicator (fun _ => (2*C)^2)
  have hRep : ∀ᶠ s in L, (fun x => ((U s - V) x)^2) =ᵐ[volume] F s := by
    filter_upwards [hu] with s hs
    filter_upwards [Lp.coeFn_sub (U s) V, hs, hv] with x hx hu' hv'
    simp only [F, hx, Pi.sub_apply, hu', hv']
  have hMeas : ∀ᶠ s in L, AEStronglyMeasurable (F s) (volume : Measure ℝ) :=
    hRep.mono fun s hs => ((Lp.aestronglyMeasurable (U s - V)).pow 2).congr hs
  have hBound : ∀ᶠ s in L, ∀ᵐ x ∂volume, ‖F s x‖ ≤ D x := by
    filter_upwards [hf] with s hs
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hx : x ∈ Icc 0 R
    · rw [show D x = (2*C)^2 from indicator_of_mem hx _]
      rw [← sq_abs (f s x - g x)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have hfx : |f s x| ≤ C := by simpa only [ite_eq_left hx] using hs x
      have hgx : |g x| ≤ C := by simpa only [ite_eq_left hx] using hg x
      calc
        |f s x - g x| ≤ |f s x| + |g x| := by simpa only [Real.norm_eq_abs] using norm_sub_le (f s x) (g x)
        _ ≤ C + C := add_le_add hfx hgx
        _ = 2*C := (two_mul C).symm
    · have hfx : f s x = 0 := abs_eq_zero.mp (le_antisymm
        (by simpa only [ite_eq_right hx] using hs x) (abs_nonneg _))
      have hgx : g x = 0 := abs_eq_zero.mp (le_antisymm
        (by simpa only [ite_eq_right hx] using hg x) (abs_nonneg _))
      rw [show D x = 0 from indicator_of_notMem hx _]
      simp [hfx, hgx]
  have hD : Integrable D (volume : Measure ℝ) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (isCompact_Icc (a := (0:ℝ)) (b := R)).measure_lt_top.ne)
  have hLim : ∀ᵐ x ∂volume, Tendsto (fun s => F s x) L (𝓝 0) := by
    filter_upwards [ht] with x hx
    have hgx : Tendsto (fun _ : ℝ => g x) L (𝓝 (g x)) := tendsto_const_nhds
    simpa only [F, sub_self, zero_pow (by decide : (2:ℕ) ≠ 0)] using (hx.sub hgx).pow 2
  have hIntegral : Tendsto (fun s => ∫ x : ℝ, F s x) L (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (f := fun _ => 0) D hMeas hBound hD hLim
  have hNorm : (fun s => ∫ x : ℝ, F s x) =ᶠ[L] fun s => ‖U s - V‖^2 := by
    filter_upwards [hRep] with s hs
    calc
      (∫ x : ℝ, F s x) = ∫ x : ℝ, ((U s - V) x)^2 := integral_congr_ae hs.symm
      _ = ‖U s - V‖^2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using (hIntegral.congr' hNorm).sqrt


end QG.Scalar.Measurements.Stations
