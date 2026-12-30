import QG.ScalarModel.Observables
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Ascoli

/-! Passing one centre derivative to the pointwise limit. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open QG.ScalarModel (Space3)
open Filter Metric
open scoped ContDiff NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem center_uniform_on_compact {F : Type} [PseudoMetricSpace F]
    (f : ℕ → Space3 → F) (g : Space3 → F) (K : ℝ≥0)
    (hLip : ∀ n, LipschitzWith K (f n))
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) {s : Set Space3}
    (hs : IsCompact s) : TendstoUniformlyOn f g atTop s := by
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  have hRestrict : ∀ n, LipschitzWith K (s.domRestrict (f n)) := fun n => by
    change LipschitzWith K (f n ∘ Subtype.val)
    simpa only [mul_one] using (hLip n).comp (LipschitzWith.subtype_val s)
  have heq : Equicontinuous (fun n => s.domRestrict (f n)) :=
    (LipschitzWith.uniformEquicontinuous _ K hRestrict).equicontinuous
  refine tendstoUniformlyOn_iff_restrict.mpr (UniformFun.tendsto_iff_tendstoUniformly.mp ?_)
  exact (heq.tendsto_uniformFun_iff_pi atTop (s.domRestrict g)).mpr
    (tendsto_pi_nhds.mpr fun x => h x)

/-- Pointwise convergence with uniform first- and second-derivative bounds
gives differentiability of the limit and convergence of the derivatives. -/
theorem center_step {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℕ → Space3 → E) (g : Space3 → E)
    (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (b : ∃ K : ℝ, ∀ n x, ‖fderiv ℝ (f n) x‖ ≤ K)
    (b' : ∃ K : ℝ, ∀ n x, ‖fderiv ℝ (fderiv ℝ (f n)) x‖ ≤ K) :
    Differentiable ℝ g ∧
      ∀ x, Tendsto (fun n => fderiv ℝ (f n) x) atTop (𝓝 (fderiv ℝ g x)) := by
  obtain ⟨K, hK⟩ := b
  obtain ⟨L, hL⟩ := b'
  have hK₀ : 0 ≤ K := (norm_nonneg (fderiv ℝ (f 0) 0)).trans (hK 0 0)
  have hL₀ : 0 ≤ L := (norm_nonneg (fderiv ℝ (fderiv ℝ (f 0)) 0)).trans (hL 0 0)
  let D (n : ℕ) := fderiv ℝ (f n)
  have hd (n : ℕ) : Differentiable ℝ (f n) := (hf n).differentiable (by simp)
  have hdD (n : ℕ) : Differentiable ℝ (D n) :=
    ((hf n).fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have hLip (n : ℕ) : LipschitzWith ⟨K, hK₀⟩ (f n) :=
    lipschitzWith_of_nnnorm_fderiv_le (hd n) (hK n)
  have hLipD (n : ℕ) : LipschitzWith ⟨L, hL₀⟩ (D n) :=
    lipschitzWith_of_nnnorm_fderiv_le (hdD n) (hL n)
  have remainder (n : ℕ) (x y : Space3) :
      ‖f n y - f n x - D n x (y - x)‖ ≤ L * ‖y - x‖ ^ 2 := by
    rw [pow_two, ← mul_assoc]
    refine (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ => hd n z) ?_ (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
    intro z hz
    have hDiff : ‖D n z - D n x‖ ≤ L * ‖z - x‖ := by
      have hDist := (hLipD n).dist_le_mul z x
      change dist (D n z) (D n x) ≤ L * dist z x at hDist
      simpa only [dist_eq_norm] using hDist
    exact hDiff.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) hL₀)
  have hCauchy (x : Space3) : CauchySeq (fun n => D n x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ := (ε / 8) / (L + 1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδL : L * δ ≤ ε / 8 := calc
      L * δ ≤ (L + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε / 8 := by dsimp [δ]; rw [mul_comm, div_mul_cancel₀ _ (by positivity : L + 1 ≠ 0)]
    have hUniform := center_uniform_on_compact f g ⟨K, hK₀⟩ hLip h
      (isCompact_closedBall x δ)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hUniform (ε * δ / 16) (by positivity))
    have hTail (n : ℕ) (hn : N ≤ n) (y : Space3) (hy : y ∈ closedBall x δ) :
        ‖f n y - g y‖ < ε * δ / 16 := by
      simpa only [dist_comm (g y), dist_eq_norm] using hN n hn y hy
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt
      (ContinuousLinearMap.opNorm_le_of_unit_norm (C := ε / 2) (by positivity) ?_)
      (by linarith)
    intro v hv
    let y := x + δ • v
    have hyx : y - x = δ • v := add_sub_cancel_left x _
    have hNorm : ‖y - x‖ = δ := by
      rw [hyx, norm_smul, Real.norm_eq_abs, abs_of_pos hδ, hv, mul_one]
    have hx : x ∈ closedBall x δ := mem_closedBall_self hδ.le
    have hy : y ∈ closedBall x δ := by rw [mem_closedBall, dist_eq_norm, hNorm]
    have hCenter (k : ℕ) (hk : N ≤ k) :
        ‖D k x (δ • v) - (g y - g x)‖ ≤ ε * δ / 4 := by
      have hRemainder : ‖f k y - f k x - D k x (δ • v)‖ ≤ L * δ ^ 2 := by
        simpa only [← hyx, hNorm] using remainder k x y
      have hDifference : ‖f k y - f k x - (g y - g x)‖ ≤ ε * δ / 8 := calc
        _ = ‖(f k y - g y) - (f k x - g x)‖ := by congr 1; abel
        _ ≤ ‖f k y - g y‖ + ‖f k x - g x‖ := norm_sub_le _ _
        _ ≤ _ := by linarith [hTail k hk y hy, hTail k hk x hx]
      calc
        _ = ‖(f k y - f k x - (g y - g x)) - (f k y - f k x - D k x (δ • v))‖ := by
          congr 1
          abel
        _ ≤ ‖f k y - f k x - (g y - g x)‖ + ‖f k y - f k x - D k x (δ • v)‖ :=
          norm_sub_le _ _
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hδL hδ.le]
    have hScaled : ‖(D m x - D n x) (δ • v)‖ ≤ ε * δ / 2 := calc
      _ = ‖(D m x (δ • v) - (g y - g x)) - (D n x (δ • v) - (g y - g x))‖ := by
        rw [sub_apply, sub_sub_sub_cancel_right]
      _ ≤ ‖D m x (δ • v) - (g y - g x)‖ + ‖D n x (δ • v) - (g y - g x)‖ :=
        norm_sub_le _ _
      _ ≤ _ := by linarith [hCenter m hm, hCenter n hn]
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hδ] at hScaled
    apply (mul_le_mul_iff_right₀ hδ).mp
    exact hScaled.trans_eq (by ring)
  choose A hA using fun x => cauchySeq_tendsto_of_complete (hCauchy x)
  have hLim (x : Space3) : HasFDerivAt g (A x) x := by
    have hunif := center_uniform_on_compact D A ⟨L, hL₀⟩ hLipD hA
      (isCompact_closedBall x 1)
    exact hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (hunif.mono ball_subset_closedBall)
      (fun n y _ => (hd n y).hasFDerivAt) (fun y _ => h y) (mem_ball_self zero_lt_one)
  refine ⟨fun x => (hLim x).differentiableAt, fun x => ?_⟩
  rw [(hLim x).fderiv]
  exact hA x

end QG.Scalar.Measurements.Laboratory
