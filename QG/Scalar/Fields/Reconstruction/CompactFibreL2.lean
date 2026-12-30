import QG.Scalar.Geometry.Dirichlet.AuxOrbit
import Mathlib.Analysis.Calculus.MeanValue

/-! Strong differentiability in spatial L² for smooth parameterized
densities with a common compact carrier locally in the parameters. -/

noncomputable section

open Filter MeasureTheory Set Asymptotics
open scoped Topology ENNReal ContDiff

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Approximation

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Each parameter has an open neighborhood on which all spatial sections
vanish outside one compact set. -/
def HasLocallyCompactFibres (f : P × Space3 → ℝ) : Prop :=
  ∀ p : P, ∃ V : Set P, IsOpen V ∧ p ∈ V ∧
    ∃ K : Set Space3, IsCompact K ∧ ∀ q ∈ V, ∀ r ∉ K, f (q,r) = 0

/-- The Lebesgue L² class of a spatial section. -/
def fibreL2 (f : P × Space3 → ℝ) (p : P) : RealL2 := by
  classical
  exact if h : MemLp (fun r => f (p,r)) 2 volume then h.toLp _ else 0

omit [NormedSpace ℝ P] in
theorem fibreL2_ae {f : P × Space3 → ℝ} (hc : Continuous f)
    (hS : HasLocallyCompactFibres f) (p : P) : ⇑(fibreL2 f p) =ᵐ[volume] (fun r => f (p,r)) := by
  obtain ⟨V, _, hp, K, hK, hzero⟩ := hS p
  have hf : MemLp (fun r => f (p,r)) 2 volume :=
    (hc.comp (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport
      (HasCompactSupport.intro hK (hzero p hp))
  rw [fibreL2, dite_eq_left hf]
  exact hf.coeFn_toLp

private def fibreParamDeriv (f : P × Space3 → ℝ) (u : P × Space3) : P →L[ℝ] ℝ :=
  (fderiv ℝ f u).comp (ContinuousLinearMap.inl ℝ P Space3)

private def fibreDirection (f : P × Space3 → ℝ) (v : P) (u : P × Space3) : ℝ :=
  fibreParamDeriv f u v

private theorem fibreParamDeriv_zero {f : P × Space3 → ℝ} {V : Set P} (hV : IsOpen V)
    {K : Set Space3} (hz : ∀ q ∈ V, ∀ r ∉ K, f (q,r) = 0)
    (hD : Differentiable ℝ f) {q : P} (hq : q ∈ V) {r : Space3} (hr : r ∉ K) :
    fibreParamDeriv f (q,r) = 0 := by
  have h : HasFDerivAt (fun p : P => f (p,r)) (fibreParamDeriv f (q,r)) q :=
    ((hD (q,r)).hasFDerivAt.comp q ((hasFDerivAt_id q).prodMk (hasFDerivAt_const r q)))
  have he : (fun p : P => f (p,r)) =ᶠ[𝓝 q] (fun _ => 0) :=
    Filter.mem_of_superset (hV.mem_nhds hq) fun p hp => hz p hp r hr
  exact h.unique ((hasFDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq he)

private theorem HasLocallyCompactFibres.direction {f : P × Space3 → ℝ} (hS : HasLocallyCompactFibres f)
    (hD : Differentiable ℝ f) (v : P) : HasLocallyCompactFibres (fibreDirection f v) := by
  intro p
  obtain ⟨V, hV, hp, K, hK, hz⟩ := hS p
  exact ⟨V, hV, hp, K, hK, fun q hq r hr => by
    simp [fibreDirection, fibreParamDeriv_zero hV hz hD hq hr]⟩

private theorem fibreDirection_contDiff {f : P × Space3 → ℝ} (hf : ContDiff ℝ ∞ f) (v : P) :
    ContDiff ℝ ∞ (fibreDirection f v) := by
  change ContDiff ℝ ∞ (fun u : P × Space3 => fderiv ℝ f u (v, 0))
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

variable [FiniteDimensional ℝ P]

private def fibreL2Derivative (f : P × Space3 → ℝ) (p : P) : P →L[ℝ] RealL2 :=
  let b := Module.finBasis ℝ P
  ∑ i, (b.coord i).toContinuousLinearMap.smulRight (fibreL2 (fibreDirection f (b i)) p)

private theorem fibreL2Derivative_ae {f : P × Space3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hS : HasLocallyCompactFibres f) (p v : P) :
    ⇑(fibreL2Derivative f p v) =ᵐ[volume] fun r => fibreParamDeriv f (p,r) v := by
  let b := Module.finBasis ℝ P
  have hs : ⇑(fibreL2Derivative f p v) =ᵐ[volume]
      fun r => ∑ i, b.repr v i • fibreL2 (fibreDirection f (b i)) p r := by
    simp only [fibreL2Derivative, sum_apply, ContinuousLinearMap.smulRight_apply]
    change ⇑(∑ i, b.repr v i • fibreL2 (fibreDirection f (b i)) p) =ᵐ[volume] _
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have he := eventuallyEq_sum (s := Finset.univ)
      (fun i _ => Lp.coeFn_smul (b.repr v i) (fibreL2 (fibreDirection f (b i)) p))
    filter_upwards [he] with r hr
    simpa only [Finset.sum_apply, Pi.smul_apply] using hr
  have hder : ∀ᵐ r ∂volume, ∀ i,
      fibreL2 (fibreDirection f (b i)) p r = fibreDirection f (b i) (p,r) :=
    ae_all_iff.mpr fun i => fibreL2_ae (fibreDirection_contDiff hf _).continuous
      (hS.direction (hf.differentiable (by simp)) _) p
  refine hs.trans (hder.mono fun r hr => ?_)
  simp only [hr, fibreDirection, ← map_smul, ← map_sum, Module.Basis.sum_repr]

private theorem fibreL2_hasFDerivAt {f : P × Space3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hS : HasLocallyCompactFibres f) (p : P) :
    HasFDerivAt (fibreL2 f) (fibreL2Derivative f p) p := by
  obtain ⟨V, hV, hp, K, hK, hzero⟩ := hS p
  let χ : RealL2 := indicatorConstLp 2 hK.measurableSet hK.measure_lt_top.ne (1 : ℝ)
  have hχ : ⇑χ =ᵐ[volume] K.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
  let D := fibreParamDeriv f
  have hD : Continuous D := (hf.fderiv_right (m := 0) (by simp)).continuous.clm_comp continuous_const
  have hDf (q : P) (r : Space3) : HasFDerivAt (fun v : P => f (v,r)) (D (q,r)) q :=
    ((hf.differentiable (by simp) (q,r)).hasFDerivAt.comp q
      ((hasFDerivAt_id q).prodMk (hasFDerivAt_const r q)))
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro ε hε
  let η := ε / (‖χ‖ + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  let T : Set (P × Space3) := {u | ‖D u - D (p,u.2)‖ < η}
  have hT : IsOpen T :=
    isOpen_lt (hD.sub (hD.comp (continuous_const.prodMk continuous_snd))).norm continuous_const
  have hbase : ({p} : Set P) ×ˢ K ⊆ T := by
    rintro ⟨q,r⟩ ⟨hq,_⟩
    have he : q = p := hq
    subst q
    change ‖D (p,r) - D (p,r)‖ < η
    simpa only [sub_self, norm_zero] using hη
  obtain ⟨U, W, hU, _, hpU, hKW, hUW⟩ :=
    generalized_tube_lemma isCompact_singleton hK hT hbase
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    ((hU.inter hV).mem_nhds ⟨hpU (mem_singleton _), hp⟩)
  have hpoint (v : P) (hv : ‖v‖ < δ) (r : Space3) (hr : r ∈ K) :
      ‖f (p + v,r) - f (p,r) - D (p,r) v‖ ≤ η * ‖v‖ := by
    let F (q : P) := f (q,r) - D (p,r) (q - p)
    have hF (q : P) : HasFDerivAt F (D (q,r) - D (p,r)) q := by
      exact (hDf q r).sub (((D (p,r)).hasFDerivAt.comp q
        ((hasFDerivAt_id q).sub_const p)))
    have hDle (q : P) (hq : q ∈ Metric.ball p δ) : ‖D (q,r) - D (p,r)‖ ≤ η :=
      (hUW (show (q,r) ∈ U ×ˢ W from ⟨(hball hq).1, hKW hr⟩)).le
    have hv' : p + v ∈ Metric.ball p δ := by
      rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    have h := (convex_ball p δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun q _ => (hF q).hasFDerivWithinAt) hDle (Metric.mem_ball_self hδ) hv'
    rw [show f (p + v,r) - f (p,r) - D (p,r) v =
        f (p + v,r) - D (p,r) v - f (p,r) by ring]
    simpa only [F, add_sub_cancel_left, sub_self p, map_zero, sub_zero] using h
  filter_upwards [Metric.ball_mem_nhds (0 : P) hδ] with v hv
  rw [Metric.mem_ball, dist_zero_right] at hv
  have hq : p + v ∈ V := (hball (by rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left])).2
  have hLp : ‖fibreL2 f (p + v) - fibreL2 f p - fibreL2Derivative f p v‖ ≤
      (η * ‖v‖) * ‖χ‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul (g := χ)
    have he := ((Lp.coeFn_sub (fibreL2 f (p + v)) (fibreL2 f p)).trans
      ((fibreL2_ae hf.continuous hS (p + v)).sub (fibreL2_ae hf.continuous hS p)))
    have he' := (Lp.coeFn_sub (fibreL2 f (p + v) - fibreL2 f p) (fibreL2Derivative f p v)).trans
      (he.sub (fibreL2Derivative_ae hf hS p v))
    filter_upwards [he', hχ] with r hr hrχ
    rw [hr, hrχ, Pi.sub_apply, Pi.sub_apply]
    by_cases h : r ∈ K
    · rw [indicator_of_mem h, norm_one, mul_one]
      exact hpoint v hv r h
    · rw [indicator_of_notMem h, hzero _ hq _ h, hzero _ hp _ h,
        fibreParamDeriv_zero hV hzero (hf.differentiable (by simp)) hp h]
      simp
  refine hLp.trans ?_
  have hε' : η * ‖χ‖ ≤ ε := calc
    η * ‖χ‖ ≤ η * (‖χ‖ + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le
    _ = ε := div_mul_cancel₀ _ (by positivity)
  calc
    η * ‖v‖ * ‖χ‖ = (η * ‖χ‖) * ‖v‖ := by ring
    _ ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_right hε' (norm_nonneg _)

/-- The spatial L² classes of a smooth family with locally uniform
compact spatial support depend smoothly on all finite-dimensional
parameters. -/
theorem contDiff_fibreL2 {f : P × Space3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hS : HasLocallyCompactFibres f) : ContDiff ℝ ∞ (fibreL2 f) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing f with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      fun p => (fibreL2_hasFDerivAt hf hS p).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    have h (p : P) := fibreL2_hasFDerivAt hf hS p
    refine ⟨fun p => (h p).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (fibreL2 f) = fibreL2Derivative f from funext fun p => (h p).fderiv]
    unfold fibreL2Derivative
    apply ContDiff.sum
    intro i _
    exact contDiff_const.smulRight
      (ih (fibreDirection_contDiff hf _) (hS.direction (hf.differentiable (by simp)) _))

end QG.Scalar.Fields
