import QG.Scalar.Geometry.Flow.SignedParameterIntegral
import QG.Scalar.Geometry.Dirichlet.ScalarFourier
import Mathlib.Topology.ContinuousMap.Compact

/-! Smooth parameter dependence in the uniform norm on a compact set. -/

noncomputable section
open Filter Set Asymptotics
open scoped ContDiff Topology

namespace QG.Scalar.Fields
open ScalarModel Geometry.Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {K : Set Space3} [CompactSpace K]

/-- The spatial section of a continuous coefficient, restricted to a compact set. -/
def compactSection (f : P × Space3 → ℝ) (hf : Continuous f) (p : P) : C(K,ℝ) :=
  ⟨fun x => f (p,x), hf.comp (continuous_const.prodMk continuous_subtype_val)⟩

omit [NormedSpace ℝ P] in
private theorem compactSection_uniform {f : P × Space3 → ℝ} (hf : Continuous f)
    (p : P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 p, ∀ x ∈ K, ‖f (q,x) - f (p,x)‖ < ε := by
  let W : Set (P × Space3) := {z | ‖f z - f (p,z.2)‖ < ε}
  have hW : IsOpen W :=
    isOpen_lt (hf.sub (hf.comp (continuous_const.prodMk continuous_snd))).norm continuous_const
  have hbase : ({p} : Set P) ×ˢ K ⊆ W := by
    rintro ⟨q,x⟩ ⟨hq,_⟩
    change q = p at hq
    subst q
    change ‖f (p,x) - f (p,x)‖ < ε
    simpa only [sub_self, norm_zero] using hε
  obtain ⟨U,V,hU,_,hp,hKV,hUV⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_iff_compactSpace.mpr ‹CompactSpace K›) hW hbase
  filter_upwards [hU.mem_nhds (hp (mem_singleton p))] with q hq x hx
  exact hUV ⟨hq,hKV hx⟩

omit [NormedSpace ℝ P] in
private theorem continuous_compactSection {f : P × Space3 → ℝ} (hf : Continuous f) :
    Continuous (compactSection (K := K) f hf) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [compactSection_uniform (K := K) hf p (half_pos hε)] with q hq
  rw [dist_eq_norm]
  apply lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr ?_) (half_lt_self hε)
  intro x
  exact (hq x x.property).le

private theorem compactSection_hasDerivAt {f : P × Space3 → ℝ}
    (hf : ContDiff ℝ ∞ f) (p v : P) :
    let D (z : P × Space3) := fderiv ℝ f z (v,0)
    let hD := ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
    HasDerivAt (fun s : ℝ => compactSection (K := K) f hf.continuous (p + s • v))
      (compactSection D hD p) 0 := by
  dsimp only
  let D (z : P × Space3) := fderiv ℝ f z (v,0)
  have hD : Continuous D := ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hline : Continuous (fun s : ℝ => p + s • v) := continuous_const.add (continuous_id.smul continuous_const)
  have hlim : Tendsto (fun s : ℝ => p + s • v) (𝓝 0) (𝓝 p) := by
    simpa only [zero_smul,add_zero] using (hline.continuousAt (x := (0 : ℝ))).tendsto
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  rw [isLittleO_iff]
  intro ε hε
  have hnear := hlim.eventually (compactSection_uniform (K := K) hD p hε)
  obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp hnear
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg s))).mpr
  intro x
  let G (u : ℝ) := f (p + u • v, x) - u * D (p,x)
  have hG (u : ℝ) : HasDerivAt G (D (p + u • v,x) - D (p,x)) u := by
    have hu : HasDerivAt (fun s : ℝ => (p + s • v, (x : Space3))) (v,0) u := by
      simpa only [one_smul] using
        (((hasDerivAt_id' u).smul_const v).const_add p).prodMk (hasDerivAt_const u (x : Space3))
    have hmul : HasDerivAt (fun s => s * D (p,x)) (D (p,x)) u := by
      simpa only [one_mul] using (hasDerivAt_id' u).mul_const (D (p,x))
    exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u hu).sub hmul
  have hb (u : ℝ) (hu : u ∈ Metric.ball (0 : ℝ) δ) :
      ‖D (p + u • v,x) - D (p,x)‖ ≤ ε := (hball hu x x.property).le
  have hM := (convex_ball (0 : ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := G) (fun u _ => (hG u).hasDerivWithinAt) hb (Metric.mem_ball_self hδ) hs
  rw [zero_add]
  change ‖f (p + s • v, x) - f (p + (0 : ℝ) • v, x) - s * D (p,x)‖ ≤ ε * ‖s‖
  rw [zero_smul, add_zero]
  convert hM using 2
  · simp only [G, zero_smul, add_zero, zero_mul, sub_zero]
    ring
  · simp

/-- Joint smoothness gives all derivatives of the spatial section in the
uniform norm on any compact spatial set. -/
theorem contDiff_compactSection [FiniteDimensional ℝ P] {f : P × Space3 → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (compactSection (K := K) f hf.continuous) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing f with
  | zero => exact contDiff_zero.mpr (continuous_compactSection hf.continuous)
  | succ n ih =>
    apply contDiffOn_univ.mp
    let B := Module.finBasis ℝ P
    refine contDiffOn_of_basis_directions B isOpen_univ (fun i => ?_)
    let D (p : P × Space3) := fderiv ℝ f p (B i,0)
    have hD : ContDiff ℝ ∞ D := (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact ⟨compactSection D hD.continuous, (ih hD).contDiffOn,
      fun p _ => compactSection_hasDerivAt hf p (B i)⟩

end QG.Scalar.Fields
