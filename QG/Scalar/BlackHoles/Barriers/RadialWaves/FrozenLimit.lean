import QG.Scalar.BlackHoles.Barriers.RadialWaves.TaperKernel
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Real-parameter limits of the frozen Volterra exit coefficient. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Barriers

private theorem frozenKernel_apply_tendsto {ι : Type*} {l : Filter ι}
    {V : ι → ℝ → ℝ} {V₀ : ℝ → ℝ} {k : ι → ℝ} {k₀ : ℝ}
    {q : ι → ℂ × ℂ} {q₀ : ℂ × ℂ} {x : ℝ}
    (hV : Tendsto (fun n => V n x) l (𝓝 (V₀ x)))
    (hk : Tendsto k l (𝓝 k₀)) (hk₀ : 0 < k₀)
    (hq : Tendsto q l (𝓝 q₀)) :
    Tendsto (fun n => frozenKernel (V n) (k n) 0 x (q n)) l
      (𝓝 (frozenKernel V₀ k₀ 0 x q₀)) := by
  have hDen : (2 : ℂ) * Complex.I * (k₀ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hk₀.ne')
  have hw := hV.ofReal.div ((tendsto_const_nhds (x := (2 : ℂ) * Complex.I)).mul hk.ofReal) hDen
  have hcis (c : ℝ) :
      Tendsto (fun n => cis (c*k n*x)) l (𝓝 (cis (c*k₀*x))) :=
    (tendsto_const_nhds.mul
      (((tendsto_const_nhds (x := c)).mul hk).mul_const x).ofReal).cexp
  have hq₁ := continuous_fst.continuousAt.tendsto.comp hq
  have hq₂ := continuous_snd.continuousAt.tendsto.comp hq
  exact (hw.mul (hq₁.add ((hcis (-2)).mul hq₂))).prodMk_nhds
    (hw.neg.mul (((hcis 2).mul hq₁).add hq₂))

/-- The frozen exit coefficients converge for pointwise convergent real
potentials and convergent positive frequencies sharing an integrable kernel
majorant. The majorant is required eventually along the parameter filter. -/
theorem frozenExit_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {V : ι → ℝ → ℝ} {V₀ M : ℝ → ℝ} {k : ι → ℝ} {k₀ : ℝ}
    (hM : ∀ᶠ n in l, KernelOn (frozenKernel (V n) (k n)) univ M)
    (hM₀ : KernelOn (frozenKernel V₀ k₀) univ M)
    (hV : ∀ x, Tendsto (fun n => V n x) l (𝓝 (V₀ x)))
    (hk : Tendsto k l (𝓝 k₀)) (hk₀ : 0 < k₀) :
    Tendsto (fun n => frozenExit (V n) (k n)) l (𝓝 (frozenExit V₀ k₀)) := by
  let K n := frozenKernel (V n) (k n)
  let K₀ := frozenKernel V₀ k₀
  have hzero : (0 : ℂ) ∈ (univ : Set ℂ) := mem_univ _
  have hi (j : ℕ) (x : ℝ) :
      Tendsto (fun n => iterateWave (K n) incidentPair j 0 x) l
        (𝓝 (iterateWave K₀ incidentPair j 0 x)) := by
    induction j generalizing x with
    | zero => exact tendsto_const_nhds
    | succ j ih =>
      simp only [iterateWave]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun t => M t * majorant M j t) ?_ ?_
        (majorant_integrable hM₀.cont hM₀.int hM₀.nonneg j).integrableOn ?_
      · exact hM.mono fun n hn => (hn.continuous 0 hzero
          (iterate_continuous hn norm_incidentPair hzero j)).aestronglyMeasurable
      · exact hM.mono fun n hn => .of_forall fun t => (hn.bound 0 hzero t _).trans
          (mul_le_mul_of_nonneg_left (iterate_bound hn norm_incidentPair hzero j t) (hn.nonneg t))
      · exact .of_forall fun t => frozenKernel_apply_tendsto (hV t) hk hk₀ (ih t)
  have hs (x : ℝ) :
      Tendsto (fun n => seriesWave (K n) incidentPair 0 x) l
        (𝓝 (seriesWave K₀ incidentPair 0 x)) := by
    unfold seriesWave
    exact tendsto_tsum_of_dominated_convergence
      (Real.summable_pow_div_factorial (∫ t, M t)) (fun j => hi j x)
      (hM.mono fun n hn j => iterate_uniform hn norm_incidentPair hzero j x)
  have he : Tendsto (fun n => ∫ t, K n 0 t (seriesWave (K n) incidentPair 0 t)) l
      (𝓝 (∫ t, K₀ 0 t (seriesWave K₀ incidentPair 0 t))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => M t * Real.exp (∫ u, M u)) ?_ ?_
      (hM₀.int.mul_const _) ?_
    · exact hM.mono fun n hn => (series_integrable hn norm_incidentPair hzero).aestronglyMeasurable
    · exact hM.mono fun n hn => .of_forall fun t => (hn.bound 0 hzero t _).trans
        (mul_le_mul_of_nonneg_left (series_norm hn norm_incidentPair hzero t) (hn.nonneg t))
    · exact .of_forall fun t => frozenKernel_apply_tendsto (hV t) hk hk₀ (hs t)
  exact he.const_add incidentPair

end QG.Scalar.Barriers
