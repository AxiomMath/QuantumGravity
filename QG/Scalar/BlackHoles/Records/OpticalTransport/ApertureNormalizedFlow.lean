import QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureFlowSmooth
import QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureFlowScaling

/-! The smooth characteristic and its Jacobian on the fixed distance
coordinate used for nonstationary Fourier estimates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
variable {d : Mesh} {R : ℝ}

def normalizedApertureFlow (a : Aperture d R) (p : ℝ × ℝ) : ℝ :=
  a.G (Lw d R * p.1) (Lw d R * p.2) / Lw d R

theorem normalizedApertureFlow_contDiff (a : Aperture d R) (hR : 0 < R) :
    ContDiff ℝ ∞ (normalizedApertureFlow a) := by
  apply contDiff_infty.mpr
  intro n
  have hc : ContDiff ℝ n (fun p : ℝ × ℝ => (Lw d R * p.1, Lw d R * p.2)) := by fun_prop
  exact ((aperture_flow_contDiff a hR n).comp hc).div_const _

theorem normalizedApertureFlow_fixed (a : Aperture d R) (hR : 0 < R) (b x : ℝ)
    (hx : x ∉ Icc (0.6 : ℝ) 5.4) : normalizedApertureFlow a (b, x) = x := by
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  unfold normalizedApertureFlow
  rw [aperture_flow_fixed_off_belt a hR]
  · exact mul_div_cancel_left₀ x hL.ne'
  · intro hy
    exact hx ⟨le_of_mul_le_mul_left (by simpa only [mul_comm] using hy.1) hL,
      le_of_mul_le_mul_left (by simpa only [mul_comm] using hy.2) hL⟩

def normalizedApertureJacobian (a : Aperture d R) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x => normalizedApertureFlow a (p.1, x)) p.2

theorem normalizedApertureJacobian_contDiff (a : Aperture d R) (hR : 0 < R) :
    ContDiff ℝ ∞ (normalizedApertureJacobian a) := by
  have h := normalizedApertureFlow_contDiff a hR
  have hfd : ContDiff ℝ ∞ (fderiv ℝ (normalizedApertureFlow a)) := h.fderiv_right (by simp)
  have he (p : ℝ × ℝ) : normalizedApertureJacobian a p =
      fderiv ℝ (normalizedApertureFlow a) p (0, 1) := by
    have hd : HasDerivAt (fun x : ℝ => (p.1, x)) ((0, 1) : ℝ × ℝ) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
    exact ((h.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2 hd).deriv
  rw [funext he]
  exact hfd.clm_apply contDiff_const

theorem normalizedApertureJacobian_eq (a : Aperture d R) (hR : 0 < R) (b x : ℝ) :
    normalizedApertureJacobian a (b, x) = deriv (a.G (Lw d R * b)) (Lw d R * x) := by
  let L := Lw d R
  have hL : 0 < L := Real.rpow_pos_of_pos hR _
  have hG : HasDerivAt (a.G (L * b)) (deriv (a.G (L * b)) (L * x)) (L * x) :=
    (aperture_flow_hasDerivAt_space a hR _ _).differentiableAt.hasDerivAt
  have hx : HasDerivAt (fun x : ℝ => L * x) L x := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul L
  have hd := ((hG.comp x hx).div_const L).deriv
  change normalizedApertureJacobian a (b, x) = _
  calc
    _ = deriv (a.G (L * b)) (L * x) * L / L := hd
    _ = _ := mul_div_cancel_right₀ _ hL.ne'

theorem normalizedApertureJacobian_pos (a : Aperture d R) (hR : 0 < R) (b x : ℝ) :
    0 < normalizedApertureJacobian a (b, x) := by
  rw [normalizedApertureJacobian_eq a hR]
  exact aperture_flow_jacobian_pos a hR _ _

private theorem normalizedApertureJacobian_zero_time (a : Aperture d R) (hR : 0 < R) (x : ℝ) :
    normalizedApertureJacobian a (0, x) = 1 := by
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  unfold normalizedApertureJacobian normalizedApertureFlow
  simp only [mul_zero, (a.flow _).1, mul_div_cancel_left₀ _ hL.ne']
  exact (hasDerivAt_id' x).deriv

private theorem normalizedApertureJacobian_fixed (a : Aperture d R) (hR : 0 < R) (b x : ℝ)
    (hx : x ∉ Icc (0.6 : ℝ) 5.4) : normalizedApertureJacobian a (b, x) = 1 := by
  have he : (fun y => normalizedApertureFlow a (b, y)) =ᶠ[𝓝 x] id := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
    exact normalizedApertureFlow_fixed a hR b y hy
  exact ((hasDerivAt_id x).congr_of_eventuallyEq he).deriv

/-- The spatial Jacobian is uniformly near one for small scaled time,
on the full line and through either sign of the optical flow. -/
theorem normalizedApertureJacobian_near_one (a : Aperture d R) (hR : 0 < R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ σ > 0, ∀ b : ℝ, |b| ≤ σ → ∀ x : ℝ, |normalizedApertureJacobian a (b, x) - 1| ≤ ε := by
  let K := Icc (-1 : ℝ) 1 ×ˢ Icc (0.6 : ℝ) 5.4
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨s, hs, h⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hK.uniformContinuousOn_of_continuous (normalizedApertureJacobian_contDiff a hR).continuous.continuousOn) ε hε
  refine ⟨min 1 s, lt_min zero_lt_one hs, fun b hb x => ?_⟩
  by_cases hx : x ∈ Icc (0.6 : ℝ) 5.4
  · have hb₁ := hb.trans (min_le_left _ _)
    have h₁ : (b, x) ∈ K := ⟨⟨(abs_le.mp hb₁).1, (abs_le.mp hb₁).2⟩, hx⟩
    have h₀ : ((0 : ℝ), x) ∈ K := ⟨by norm_num, hx⟩
    have hdist : dist ((b, x) : ℝ × ℝ) (0, x) ≤ s := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero]
      exact hb.trans (min_le_right _ _)
    simpa only [Real.dist_eq, normalizedApertureJacobian_zero_time a hR] using h _ h₁ _ h₀ hdist
  · rw [normalizedApertureJacobian_fixed a hR b x hx, sub_self, abs_zero]
    exact hε.le

end QG.Scalar.Records
