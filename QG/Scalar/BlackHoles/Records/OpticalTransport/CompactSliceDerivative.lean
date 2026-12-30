import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-! Strong differentiation of a continuously differentiable compact
family of slices on the full Lebesgue line. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Records

variable {E : Type*} [NormedAddCommGroup E]

private theorem compact_slice_memLp {S : Set ℝ} (hS : IsCompact S)
    {f : ℝ → E} (hf : Continuous f) (hz : ∀ x ∉ S, f x = 0) :
    MemLp f 2 volume := by
  apply hf.memLp_of_hasCompactSupport
  exact hS.of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx => not_not.mp fun hn => hx (hz x hn)) hS.isClosed)

/-- Place a compactly supported continuous slice in the original
whole-line Lebesgue (L^2) carrier. -/
def compactSliceLp {S : Set ℝ} (hS : IsCompact S)
    {f : ℝ → E} (hf : Continuous f) (hz : ∀ x ∉ S, f x = 0) :
    ℝ →₂[volume] E :=
  (compact_slice_memLp hS hf hz).toLp f

theorem compactSliceLp_ae {S : Set ℝ} (hS : IsCompact S)
    {f : ℝ → E} (hf : Continuous f) (hz : ∀ x ∉ S, f x = 0) :
    (compactSliceLp hS hf hz : ℝ → E) =ᵐ[volume] f :=
  (compact_slice_memLp hS hf hz).coeFn_toLp

variable [NormedSpace ℝ E]

/-- With common compact support in the second variable, a continuous
pointwise time derivative is also the strong derivative in Lebesgue
(L^2). -/
theorem compactSliceLp_hasDerivAt {S : Set ℝ} (hS : IsCompact S)
    {F D : ℝ × ℝ → E} (hF : Continuous F) (hD : Continuous D)
    (hzF : ∀ t x : ℝ, x ∉ S → F (t, x) = 0)
    (hzD : ∀ t x : ℝ, x ∉ S → D (t, x) = 0)
    (hd : ∀ t x : ℝ, HasDerivAt (fun s => F (s, x)) (D (t, x)) t) (t : ℝ) :
    HasDerivAt (fun s : ℝ => compactSliceLp hS (hF.comp ((continuous_const (y := s)).prodMk continuous_id))
      (hzF s)) (compactSliceLp hS (hD.comp ((continuous_const (y := t)).prodMk continuous_id)) (hzD t)) t := by
  let V (s : ℝ) := compactSliceLp hS (hF.comp (continuous_const.prodMk continuous_id)) (hzF s)
  let W := compactSliceLp hS (hD.comp (continuous_const.prodMk continuous_id)) (hzD t)
  change HasDerivAt V W t
  let J := Icc (t - 1) (t + 1)
  have htJ : t ∈ J := ⟨by linarith, by linarith⟩
  have hfinite : (volume : Measure ℝ) S ≠ ∞ := hS.measure_lt_top.ne
  let c : ℝ := (volume : Measure ℝ).real S ^ (1 / (2 : ℝ≥0∞).toReal)
  have hc : 0 ≤ c := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hJ : IsCompact J := isCompact_Icc
  have huc := (hJ.prod hS).uniformContinuousOn_of_continuous hD.continuousOn
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let e := ε / (1 + c)
  have he : 0 < e := div_pos hε (by linarith)
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.mp huc e he
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one hδ)] with u hu
  have hu' : |u| < min 1 δ := by simpa [Real.dist_eq] using hu
  have ht'J : t + u ∈ J := by
    obtain ⟨hl, hr⟩ := abs_lt.mp (hu'.trans_le (min_le_left 1 δ))
    exact ⟨by linarith, by linarith⟩
  have hpoint (x : ℝ) (hx : x ∈ S) :
      ‖F (t + u, x) - F (t, x) - u • D (t, x)‖ ≤ e * ‖u‖ := by
    let g (s : ℝ) := F (s, x) - (s - t) • D (t, x)
    have hg (s : ℝ) : HasDerivAt g (D (s, x) - D (t, x)) s := by
      simpa only [g, Pi.sub_def, one_smul] using ((hd s x).sub (((hasDerivAt_id' s).sub_const t).smul_const (D (t, x))))
    have hb (s : ℝ) (hs : s ∈ uIcc t (t + u)) : ‖D (s, x) - D (t, x)‖ ≤ e := by
      have hsJ : s ∈ J := (uIcc_subset_Icc htJ ht'J) hs
      have hsu : |s - t| ≤ |u| := by
        rcases le_total (0 : ℝ) u with j | j
        · rw [uIcc_of_le (by linarith : t ≤ t + u)] at hs
          rw [abs_of_nonneg j, abs_of_nonneg (sub_nonneg.mpr hs.1)]
          linarith [hs.2]
        · rw [uIcc_of_ge (by linarith : t + u ≤ t)] at hs
          rw [abs_of_nonpos j, abs_of_nonpos (sub_nonpos.mpr hs.2)]
          linarith [hs.1]
      have hd' : dist (s, x) (t, x) < δ := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq]
        exact ⟨hsu.trans_lt (hu'.trans_le (min_le_right 1 δ)), by simpa using hδ⟩
      rw [← dist_eq_norm]
      exact (hU (s, x) ⟨hsJ, hx⟩ (t, x) ⟨htJ, hx⟩ hd').le
    have hm := (convex_uIcc t (t + u)).norm_image_sub_le_of_norm_deriv_le
      (fun s _ => (hg s).differentiableAt)
      (fun s hs => by rw [(hg s).deriv]; exact hb s hs) left_mem_uIcc right_mem_uIcc
    simpa [g, sub_add_cancel_left, sub_right_comm] using hm
  let m := indicatorConstLp (μ := volume) 2 hS.isClosed.measurableSet hfinite (e * ‖u‖)
  have hm : ‖V (t + u) - V t - u • W‖ ≤ ‖m‖ := by
    apply Lp.norm_le_norm_of_ae_le
    have hV (s : ℝ) : (V s : ℝ → E) =ᵐ[volume] fun x => F (s, x) :=
      compactSliceLp_ae _ _ _
    have hW : (W : ℝ → E) =ᵐ[volume] fun x => D (t, x) := compactSliceLp_ae _ _ _
    filter_upwards [Lp.coeFn_sub (V (t + u) - V t) (u • W), Lp.coeFn_sub (V (t + u)) (V t),
      Lp.coeFn_smul u W, hV (t + u), hV t, hW,
      (show (m : ℝ → ℝ) =ᵐ[volume] S.indicator (fun _ => e * ‖u‖) from indicatorConstLp_coeFn)]
      with x h₀ h₁ h₂ h₃ h₄ h₅ h₆
    change ‖(V (t + u) - V t - u • W) x‖ ≤ ‖m x‖
    rw [h₀, Pi.sub_apply, h₁, Pi.sub_apply, h₂, Pi.smul_apply, h₃, h₄, h₅, h₆]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, Real.norm_of_nonneg (mul_nonneg he.le (norm_nonneg u))]
      exact hpoint x hx
    · rw [indicator_of_notMem hx, hzF _ _ hx, hzF _ _ hx, hzD _ _ hx,
        sub_zero, smul_zero, sub_zero, norm_zero, norm_zero]
  have hb : ‖m‖ ≤ (e * ‖u‖) * c := by
    simpa only [m, c, Real.norm_of_nonneg (mul_nonneg he.le (norm_nonneg u))]
      using (norm_indicatorConstLp_le (c := e * ‖u‖) (hμs := hfinite)
        (hs := hS.isClosed.measurableSet) (p := 2))
  have hb' : e * c ≤ ε := by
    have hh : 0 < 1 + c := by linarith
    dsimp only [e]
    rw [div_mul_eq_mul_div, div_le_iff₀ hh]
    nlinarith
  exact hm.trans (hb.trans (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hb' (norm_nonneg u)))

end QG.Scalar.Records
