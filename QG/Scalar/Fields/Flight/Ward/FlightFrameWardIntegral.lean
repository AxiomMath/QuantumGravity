import QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace QG.Scalar.Fields
open ScalarModel ScalarModel.Null

open private solidIntegral_smooth angularJoint_continuous angularSection_continuous
  from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads

set_option autoImplicit false

private local instance : IsFiniteMeasure solid := by unfold solid; infer_instance
private local instance : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

theorem flight_frame_ward_integral {x : QuotientPoint} {f : QuotientPoint × Space3 → ℝ}
    (hf : ∀ n : Angle, ContDiffAt ℝ ∞ f (x,n.val)) {Y : Function3} (hY : ContDiff ℝ ∞ Y) :
    let F (q : QuotientPoint) := ∫ n : Angle, f (q,n.val) * Y n.val ∂solid
    ContDiffAt ℝ ∞ F x ∧
    ∀ v : QuotientPoint,
      fderiv ℝ F x v =
        ∫ n : Angle, fderiv ℝ f (x,n.val) (v,0) * Y n.val ∂solid := by
  intro F
  let g (p : QuotientPoint × Space3) : ℝ := f p * Y p.2
  have hg (n : Angle) : ContDiffAt ℝ ∞ g (x, n.val) :=
    (hf n).mul (hY.comp contDiff_snd).contDiffAt
  have hTube (k : ℕ) : ∃ U : Set QuotientPoint, IsOpen U ∧ x ∈ U ∧
      ∀ q ∈ U, ∀ n : Angle, ContDiffAt ℝ k g (q, n.val) := by
    have hN : ∀ᶠ q in 𝓝 x, ∀ y ∈ Metric.sphere (0 : Space3) 1,
        ContDiffAt ℝ k g (q, y) :=
      (isCompact_sphere (0 : Space3) 1).eventually_forall_of_forall_eventually
        (fun y hy => ((hg ⟨y, hy⟩).of_le (by simp : (k : ℕ∞ω) ≤ ∞)).eventually (by simp))
    obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp hN
    exact ⟨U, hU, hxU, fun q hq n => hUsub hq n.val n.property⟩
  refine ⟨contDiffAt_infty.mpr fun k => ?_, ?_⟩
  · obtain ⟨U, hU, hxU, hUg⟩ := hTube k
    exact (solidIntegral_smooth k hU hUg).contDiffAt (hU.mem_nhds hxU)
  · obtain ⟨U, hU, hxU, hUg⟩ := hTube 1
    obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
    let K := Metric.closedBall x (ε / 2)
    have hKU : K ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith : ε / 2 < ε)).trans hBall
    have hK : IsCompact K := isCompact_closedBall _ _
    have hNK : K ∈ 𝓝 x := Metric.closedBall_mem_nhds _ (by positivity)
    let J := ContinuousLinearMap.inl ℝ QuotientPoint Space3
    let d (p : QuotientPoint × Space3) := (fderiv ℝ g p).comp J
    have hC (q : QuotientPoint) (hq : q ∈ U) (n : Angle) :
        ContinuousAt g (q, n.val) := (hUg q hq n).continuousAt
    have hd (q : QuotientPoint) (hq : q ∈ U) (n : Angle) :
        ContinuousAt d (q, n.val) :=
      (((hUg q hq n).fderiv_right (m := 0) (by norm_num)).clm_comp contDiffAt_const).continuousAt
    have hDeriv (q : QuotientPoint) (hq : q ∈ U) (n : Angle) :
        HasFDerivAt (fun b => g (b, n.val)) (d (q, n.val)) q := by
      have hF : HasFDerivAt g (fderiv ℝ g (q, n.val)) (q, n.val) :=
        ((hUg q hq n).differentiableAt (by norm_num)).hasFDerivAt
      exact hF.comp q (hasFDerivAt_prodMk_left (𝕜 := ℝ) q n.val)
    obtain ⟨B, hB⟩ :=
      (hK.prod (isCompact_univ : IsCompact (univ : Set Angle))).exists_bound_of_continuousOn
        (angularJoint_continuous fun q hq n => hd q (hKU hq) n)
    have hgInt : Integrable (fun n : Angle => g (x, n.val)) solid :=
      (angularSection_continuous hC hxU).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hdInt : Integrable (fun n : Angle => d (x, n.val)) solid :=
      (angularSection_continuous hd hxU).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hF : HasFDerivAt F (∫ n : Angle, d (x, n.val) ∂solid) x :=
      hasFDerivAt_integral_of_dominated_of_fderiv_le (s := K) (bound := fun _ => B)
        hNK (mem_of_superset hNK fun q hq =>
          (angularSection_continuous hC (hKU hq)).aestronglyMeasurable)
        hgInt hdInt.aestronglyMeasurable (ae_of_all _ fun n q hq => hB (q, n) ⟨hq, mem_univ _⟩)
        (integrable_const B) (ae_of_all _ fun n q hq => hDeriv q (hKU hq) n)
    intro v
    rw [hF.fderiv, ContinuousLinearMap.integral_apply hdInt]
    apply integral_congr_ae
    exact ae_of_all _ fun n => by
      have hSection := ((hf n).differentiableAt (by simp)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) x n.val)
      have hEq := (hDeriv x hxU n).unique (hSection.mul_const (Y n.val))
      simp [hEq, ContinuousLinearMap.comp_apply, smul_eq_mul, mul_comm]

end QG.Scalar.Fields
