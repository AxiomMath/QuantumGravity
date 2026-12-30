import QG.Approximation.FiniteNets.FrequencyShell

/-! Uniform Fourier weights on a fixed annulus, and uniform tails outside it for totally bounded sets. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson.Labels QG.Boson.LabelBounds

open QG.Boson (labelWeight)

def gate (n : ℕ) (u : FrequencyRow) : FrequencyRow := fun i => restrictShell n (u i)

theorem gate_dist (n : ℕ) (u v : FrequencyRow) : dist (gate n u) (gate n v) ≤ dist u v :=
  (dist_pi_le_iff dist_nonneg).mpr fun i =>
    (restrictShell_dist n _ _).trans (dist_le_pi_dist u v i)

@[simp] theorem gate_zero (n : ℕ) : gate n 0 = 0 := by
  funext i
  apply Lp.ext
  filter_upwards [restrictShell_ae n (0:MomentumLp),Lp.coeFn_zero ℂ 2
    (volume : Measure Space3)] with k ha hb
  change restrictShell n 0 k = (0:MomentumLp) k
  rw [ha]
  by_cases h : k ∈ openRing n
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h,hb]
  rfl

theorem gate_norm (n : ℕ) (u : FrequencyRow) : ‖gate n u‖ ≤ ‖u‖ := by
  simpa using gate_dist n u 0

theorem gate_sub (n : ℕ) (u v : FrequencyRow) : gate n (u-v) = gate n u - gate n v := by
  funext i
  apply Lp.ext
  change restrictShell n (u i - v i) =ᵐ[volume] ⇑(restrictShell n (u i) - restrictShell n (v i))
  filter_upwards [restrictShell_ae n (u i - v i),restrictShell_ae n (u i),
    restrictShell_ae n (v i),Lp.coeFn_sub (u i) (v i),
    Lp.coeFn_sub (restrictShell n (u i)) (restrictShell n (v i))] with k ha hb hc hd he
  rw [ha,he,Pi.sub_apply,hb,hc]
  by_cases h : k ∈ openRing n
  · rw [indicator_of_mem h,indicator_of_mem h,indicator_of_mem h,hd,Pi.sub_apply]
  rw [indicator_of_notMem h,indicator_of_notMem h,indicator_of_notMem h,sub_zero]

theorem gate_tail {K : Set FrequencyRow} (hK : TotallyBounded K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ v ∈ K, ‖v - gate n v‖ ≤ ε := by
  have hp (u : FrequencyRow) : Tendsto (fun n => gate n u) atTop (𝓝 u) :=
    tendsto_pi_nhds.mpr fun i => restrictShell_limit _
  obtain ⟨s,hf,hs⟩ := Metric.totallyBounded_iff.mp hK (ε/3) (by positivity)
  filter_upwards [(eventually_all_finite hf).mpr fun u _ =>
    (hp u).eventually (Metric.ball_mem_nhds u (show 0 < ε/3 by positivity))]
    with n hn v hv
  obtain ⟨u,hu,hd⟩ := mem_iUnion₂.mp (hs hv)
  rw [← dist_eq_norm]
  apply (dist_triangle4 _ u (gate n u) _).trans
  rw [dist_comm u,dist_comm (gate n u) (gate n v)]
  linarith [Metric.mem_ball.mp hd,Metric.mem_ball.mp (hn u hu),gate_dist n v u]

theorem gain_bound (n p : ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ k ∈ openRing n, gain p k ≤ M := by
  have hr := innerRadius_pos n
  have hR : 0 < outerRadius n := by unfold outerRadius; positivity
  refine ⟨1 + ((1 + outerRadius n) ^ p * (1 + innerRadius n ^ (-3/4:ℝ))) *
    max (Real.sqrt (innerRadius n))⁻¹ (1 + outerRadius n),by positivity,?_⟩
  rintro k ⟨hl,hu⟩
  have hw : radialBound k ≤ max (Real.sqrt (innerRadius n))⁻¹ (1+outerRadius n) := by
    rw [radialBound]
    split
    · exact le_max_of_le_left (inv_anti₀ (Real.sqrt_pos.mpr hr) (Real.sqrt_le_sqrt hl.le))
    exact le_max_of_le_right (by gcongr)
  unfold gain labelWeight
  apply add_le_add_right
  refine mul_le_mul ?_ hw (radial_pos _) (by positivity)
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) (by gcongr) _) ?_ (by positivity) (by positivity)
  exact add_le_add_right (Real.rpow_le_rpow_of_nonpos hr hl.le (by norm_num)) _

end QG.Approximation
