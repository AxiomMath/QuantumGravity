import QG.Scalar.Fields.Reconstruction.StrongSourceODE
import QG.Boson.Ordinary
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Signed Duhamel comparison of strong unitary evolutions, with a
columnwise residual bound independent of the full generator norms. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Interval InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson

variable {H : Hilbert}

private theorem tendsto_unitary_symm_apply {ι : Type*} {l : Filter ι}
    {U : ι → Unitary H H} {V : Unitary H H}
    (h : ∀ v, Tendsto (fun i => U i v) l (𝓝 (V v))) (v : H.E) :
    Tendsto (fun i => (U i).symm v) l (𝓝 (V.symm v)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hv := tendsto_iff_dist_tendsto_zero.mp (h (V.symm v))
  refine hv.congr ?_
  intro i
  rw [V.apply_symm_apply, dist_comm ((U i) (V.symm v)) v]
  nth_rw 1 [← (U i).apply_symm_apply v]
  exact (U i).dist_map _ _

/-- Differentiating a column in the inverse of a strong unitary evolution
requires only the derivative of the unitary on the fixed pulled-back column. -/
theorem inverse_unitary_column_deriv {U : ℝ → Unitary H H} {v : ℝ → H.E} {t : ℝ}
    {a b : H.E} (hU : ∀ u, ContinuousAt (fun s => U s u) t)
    (h : HasDerivAt (fun s => U s ((U t).symm (v t))) a t)
    (hv : HasDerivAt v b t) :
    HasDerivAt (fun s => (U s).symm (v s)) ((U t).symm (b-a)) t := by
  let w := (U t).symm (v t)
  let q (s : ℝ) := v s - U s w
  have hq : HasDerivAt q (b-a) t := hv.sub h
  have h0 : q t = 0 := by simp [q,w]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hSlope := hq.tendsto_slope_zero
  have hShift (s : H.E) : Tendsto (fun u : ℝ => (U (t+u)).symm s) (𝓝[≠] 0) (𝓝 ((U t).symm s)) := by
    obtain hcont := tendsto_unitary_symm_apply (fun z => (hU z).tendsto) s
    have htime : Tendsto (fun u : ℝ => t+u) (𝓝[≠] 0) (𝓝 t) := by
      have hc : Continuous (fun u : ℝ => t+u) := continuous_const.add continuous_id
      simpa only [add_zero] using (hc.continuousAt (x := 0)).tendsto.mono_left
        (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    exact hcont.comp htime
  refine (unitary_tendsto_apply hShift hSlope).congr ?_
  intro u
  have hEq : (U (t+u)).symm (q (t+u)) =
      (U (t+u)).symm (v (t+u)) - w := by
    simp only [q,map_sub,LinearIsometryEquiv.symm_apply_apply]
  rw [h0,sub_zero,map_real_smul _ (U (t+u)).symm.continuous,hEq]

/-- For signed times, the difference of two matched evolutions is the
transported generator difference on the second evolution's actual column. -/
theorem strong_unitary_comparison {U V : ℝ → Unitary H H}
    {A B : ℝ → Op H} (r t : ℝ) (v : H.E)
    (hU : ∀ s u, HasDerivAt (fun τ => U τ u) (A s (U s u)) s)
    (hV : ∀ s u, HasDerivAt (fun τ => V τ u) (B s (V s u)) s)
    (hr : U r v = V r v)
    (hR : ContinuousOn (fun s => B s (V s v) - A s (V s v)) (uIcc r t)) :
    (U t).symm (V t v) - v =
      ∫ s in r..t, (U s).symm (B s (V s v) - A s (V s v)) := by
  let p (s : ℝ) := (U s).symm (V s v)
  let R (s : ℝ) := (U s).symm (B s (V s v) - A s (V s v))
  have hd (s : ℝ) : HasDerivAt p (R s) s := by
    apply inverse_unitary_column_deriv (fun u => (hU s u).continuousAt) _ (hV s v)
    simpa only [p,LinearIsometryEquiv.apply_symm_apply] using hU s (p s)
  have hc : ContinuousOn R (uIcc r t) := by
    intro s hs
    exact unitary_tendsto_apply
      (tendsto_unitary_symm_apply
        (fun u => (hU s u).continuousAt.continuousWithinAt.tendsto))
      (hR s hs)
  have he : EqOn (deriv p) R (uIcc r t) := fun s _ => (hd s).deriv
  have hi : IntervalIntegrable (deriv p) volume r t := (hc.congr he).intervalIntegrable
  have hs : p t - p r = ∫ s in r..t, R s := by
    rw [← intervalIntegral.integral_deriv_eq_sub (fun s _ => (hd s).differentiableAt) hi]
    exact intervalIntegral.integral_congr he
  simpa only [p,← hr,LinearIsometryEquiv.symm_apply_apply] using hs

/-- A uniform price for the generator difference on the reached column
pays only the absolute time span and incurs no exponential factor. -/
theorem norm_strong_unitary_comparison {U V : ℝ → Unitary H H}
    {A B : ℝ → Op H} (r t : ℝ) (v : H.E) (C : ℝ)
    (hU : ∀ s u, HasDerivAt (fun τ => U τ u) (A s (U s u)) s)
    (hV : ∀ s u, HasDerivAt (fun τ => V τ u) (B s (V s u)) s)
    (hr : U r v = V r v)
    (hR : ContinuousOn (fun s => B s (V s v) - A s (V s v)) (uIcc r t))
    (hC : ∀ s ∈ uIcc r t, ‖B s (V s v) - A s (V s v)‖ ≤ C) :
    ‖V t v - U t v‖ ≤ C * |t-r| := by
  rw [← (U t).symm.norm_map, map_sub, LinearIsometryEquiv.symm_apply_apply,
    strong_unitary_comparison r t v hU hV hr hR]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs => by
    rw [LinearIsometryEquiv.norm_map]
    exact hC s (uIoc_subset_uIcc hs))

end QG.Scalar.Fields
