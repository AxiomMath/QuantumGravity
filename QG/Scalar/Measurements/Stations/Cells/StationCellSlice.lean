import QG.Scalar.BlackHoles.Records.OpticalTransport.CompactSliceDerivative
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Radial Lebesgue `L²` slices of a compactly supported source. -/

open Filter MeasureTheory QG.Scalar.Records Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationCellSlice {f : ℝ × ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ U : ℝ → Lp ℝ 2 (volume : Measure ℝ), Continuous U ∧ HasCompactSupport U ∧
      (∀ t, ⇑(U t) =ᵐ[volume] fun x => f (t,x)) ∧
      ∀ (g : ℝ × ℝ → ℝ) (V : ℝ → Lp ℝ 2 (volume : Measure ℝ)),
        Continuous g → HasCompactSupport g →
        (∀ t, ⇑(V t) =ᵐ[volume] fun x => g (t,x)) →
        (∀ x t, HasDerivAt (fun s => f (s,x)) (g (t,x)) t) →
        ∀ t, HasDerivAt U (V t) t := by
  let S := Prod.snd '' tsupport f
  have hS : IsCompact S := hc.image continuous_snd
  have hzF (t x : ℝ) (hx : x ∉ S) : f (t,x) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx ⟨(t,x), h, rfl⟩
  let U (t : ℝ) := compactSliceLp hS (hf.comp (continuous_const.prodMk continuous_id)) (hzF t)
  have hU (t : ℝ) : ⇑(U t) =ᵐ[volume] fun x => f (t,x) := compactSliceLp_ae _ _ _
  have hContinuous : UniformContinuous U := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    let M := indicatorConstLp (μ := volume) 2 hS.isClosed.measurableSet hS.measure_lt_top.ne (1:ℝ)
    let e := ε / (1 + ‖M‖)
    have hDenom : 0 < 1 + ‖M‖ := by positivity
    have he : 0 < e := div_pos hε hDenom
    obtain ⟨δ, hδ, hOsc⟩ := Metric.uniformContinuous_iff.mp
      (hc.uniformContinuous_of_continuous hf) e he
    refine ⟨δ, hδ, fun {t s} hts => ?_⟩
    have hNorm : ‖U t - U s‖ ≤ e * ‖M‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [Lp.coeFn_sub (U t) (U s), hU t, hU s,
        (show (M : ℝ → ℝ) =ᵐ[volume] S.indicator (fun _ => 1) from indicatorConstLp_coeFn)]
        with x hSub ht hs hM
      rw [hSub, Pi.sub_apply, ht, hs, hM]
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, norm_one, mul_one, ← dist_eq_norm]
        have hDist : dist (t,x) (s,x) < δ := by
          simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hts
        exact (hOsc hDist).le
      · simp [indicator_of_notMem hx, hzF t x hx, hzF s x hx]
    rw [dist_eq_norm]
    calc
      ‖U t - U s‖ ≤ e * ‖M‖ := hNorm
      _ < e * (1 + ‖M‖) := mul_lt_mul_of_pos_left (by linarith) he
      _ = ε := div_mul_cancel₀ ε hDenom.ne'
  have hCompact : HasCompactSupport U := by
    let K := Prod.fst '' tsupport f
    have hK : IsCompact K := hc.image continuous_fst
    refine hK.of_isClosed_subset (isClosed_tsupport U) (closure_minimal (fun t ht => ?_) hK.isClosed)
    by_contra hOutside
    have hZero : (fun x => f (t,x)) =ᵐ[volume] (fun _ => 0) :=
      Eventually.of_forall fun x => image_eq_zero_of_notMem_tsupport fun h => hOutside ⟨(t,x), h, rfl⟩
    exact ht (Lp.ext ((hU t).trans (hZero.trans (Lp.coeFn_zero ℝ 2 volume).symm)))
  refine ⟨U, hContinuous.continuous, hCompact, hU, ?_⟩
  intro g V hg hgCompact hV hd t
  let T := Prod.snd '' tsupport g
  let K := S ∪ T
  have hK : IsCompact K := hS.union (hgCompact.image continuous_snd)
  have hzFK (s x : ℝ) (hx : x ∉ K) : f (s,x) = 0 := hzF s x fun h => hx (Or.inl h)
  have hzGK (s x : ℝ) (hx : x ∉ K) : g (s,x) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (Or.inr ⟨(s,x), h, rfl⟩)
  let W (s : ℝ) := compactSliceLp hK (hf.comp (continuous_const.prodMk continuous_id)) (hzFK s)
  let D := compactSliceLp hK (hg.comp (continuous_const.prodMk continuous_id)) (hzGK t)
  have hW : W = U := funext fun s => Lp.ext ((compactSliceLp_ae _ _ _).trans (hU s).symm)
  have hD : D = V t := Lp.ext ((compactSliceLp_ae _ _ _).trans (hV t).symm)
  have h := compactSliceLp_hasDerivAt hK hf hg hzFK hzGK (fun s x => hd x s) t
  change HasDerivAt W D t at h
  simpa only [hW, hD] using h


end QG.Scalar.Measurements.Stations
