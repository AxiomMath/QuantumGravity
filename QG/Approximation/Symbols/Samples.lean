import QG.Approximation.Symbols.Control

/-! Finite sampling of the Fourier unit set on one ball. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace NNReal
namespace QG.Approximation
open ScalarModel

variable {V : Type} [AddCommGroup V] [Module ℝ V] (L : V →ₗ[ℝ] Slice)

theorem spectral_samples (R ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset V, (∀ w ∈ s, control (L w) ≤ 1) ∧ ∀ v, control (L v) ≤ 1 →
      ∃ w ∈ s, ∀ i k, ‖k‖ ≤ R → dist (spectrum i (L v) k) (spectrum i (L w) k) ≤ ε := by
  classical
  let U := {v : V | control (L v) ≤ 1}
  let δ := ε/3
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨t,_,ht,ht'⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_closedBall (0 : Space3) R).totallyBounded δ hδ
  let := ht.fintype
  let F (v : V) (a : Component × t) := spectrum a.1 (L v) a.2.val
  have hb : TotallyBounded (F '' U) := by
    apply (isCompact_closedBall (0 : Component × t → ℂ) 1).totallyBounded.subset
    rintro _ ⟨v,hv,rfl⟩
    rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
    rintro ⟨i,k⟩
    rw [Pi.zero_apply, dist_zero_right]
    exact (le_mul_of_one_le_left (norm_nonneg _)
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))).trans
      ((spectrum_decay (L v) i k.val).trans hv)
  obtain ⟨s,hs,hfin,hs'⟩ := Metric.finite_approx_of_totallyBounded hb δ hδ
  obtain ⟨u,hu,hu',he⟩ := hfin.exists_subset_finite_image_eq hs
  obtain ⟨S,rfl⟩ := hu'.exists_finset_coe
  refine ⟨S,fun w hw => hu hw,fun v hv => ?_⟩
  obtain ⟨x,hx,hvx⟩ := mem_iUnion₂.mp (hs' (mem_image_of_mem F hv))
  rw [← he] at hx
  obtain ⟨w,hw,rfl⟩ := hx
  refine ⟨w,hw,fun i k hk => ?_⟩
  obtain ⟨y,hy,hky⟩ := mem_iUnion₂.mp (ht' (show k ∈ Metric.closedBall (0:Space3) R by
    simpa only [Metric.mem_closedBall, dist_zero_right]))
  have h1 := (spectrum_lipschitz hv i).dist_le_mul k y
  have h2 := (spectrum_lipschitz (hu hw) i).dist_le_mul k y
  rw [NNReal.coe_one, one_mul] at h1 h2
  have h3 : dist (spectrum i (L v) y) (spectrum i (L w) y) < δ :=
    (dist_le_pi_dist (F v) (F w) (i,⟨y,hy⟩)).trans_lt hvx
  apply (dist_triangle4 _ (spectrum i (L v) y) (spectrum i (L w) y) _).trans
  rw [dist_comm (spectrum i (L w) y)]
  change dist k y < δ at hky
  unfold δ at h3 hky
  linarith

theorem band_error {R : ℝ} (hR : 1 ≤ R) {v w z : Slice}
    (hv : control v ≤ 1) (hw : control w ≤ 1)
    (hz : ∀ i, component i z = band R (component i w))
    (he : ∀ i k, ‖k‖ ≤ R → dist (spectrum i v k) (spectrum i w k) ≤ 1/(R^4 * (1+R)^4))
    (i : Component) (k : Space3) :
    R^4 * (1 + ‖k‖)^4 * ‖spectrum i (v-z) k‖ ≤ 2 := by
  have hp : 0 < R := by linarith
  rw [map_sub, sub_apply, band_spectrum i (hz i)]
  rcases le_or_gt ‖k‖ R with hk|hk
  · rw [taper_inside hp hk, one_smul, ← dist_eq_norm]
    have hm := (le_div_iff₀ (by positivity : 0 < R^4 * (1+R)^4)).mp (he i k hk)
    rw [mul_comm] at hm
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (add_le_add_right hk 1) 4) (by positivity)) dist_nonneg) (by linarith)
  have hq : ‖taper R⁻¹ k • spectrum i w k‖ ≤ ‖spectrum i w k‖ := by
    rw [norm_smul, taper, Real.norm_of_nonneg window.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) window.le_one
  have hm : R^4 * (1+‖k‖)^4 ≤ (1+‖k‖)^8 := by
    rw [show (8:ℕ) = 4 + 4 from rfl, pow_add]
    gcongr
    linarith
  apply (mul_le_mul hm ((norm_sub_le _ _).trans
    (add_le_add le_rfl hq)) (norm_nonneg _) (by positivity)).trans
  rw [mul_add]
  exact (add_le_add ((spectrum_decay _ _ _).trans hv)
    ((spectrum_decay _ _ _).trans hw)).trans (by norm_num)

end QG.Approximation
