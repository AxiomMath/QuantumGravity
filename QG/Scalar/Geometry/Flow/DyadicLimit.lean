import QG.Scalar.Geometry.Flow.ScaleLimit
import Mathlib.Analysis.SpecificLimits.Basic

/-! A uniform limit from summable interscale distances and control within each scale. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2000000

private theorem exists_scale_bracket {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    {N : ℕ} {x : ℝ} (hx : 0 < x) (hN : x ≤ d N) :
    ∃ n ≥ N, d (n + 1) ≤ x ∧ x ≤ d n := by
  have hex : ∃ j : ℕ, d (N + j + 1) ≤ x := by
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (hd.eventually (gt_mem_nhds hx))
    exact ⟨J, (hJ _ (by omega)).le⟩
  let j := Nat.find hex
  refine ⟨N + j, by omega, Nat.find_spec hex, ?_⟩
  by_cases hj : j = 0
  · simpa only [hj, add_zero] using hN
  · have hmin := Nat.find_min hex (show j - 1 < Nat.find hex from by change j - 1 < j; omega)
    rw [show N + (j - 1) + 1 = N + j by omega] at hmin
    exact (lt_of_not_ge hmin).le

private theorem uniformCauchySeqOn_of_geometric {ι E : Type*} [MetricSpace E] [CompleteSpace E]
    {S : Set ι} {u : ℕ → ι → E} {K : ℝ}
    (h : ∀ n i, i ∈ S → dist (u n i) (u (n + 1) i) ≤ K * (1 / 2 : ℝ) ^ n) :
    UniformCauchySeqOn u atTop S := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  have ht : Tendsto (fun n => K * (1 / 2 : ℝ) ^ n / (1 - 1 / 2)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul K).div_const (1 - 1 / 2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N, ?_⟩
  intro n hn j hj i hi
  have hc := cauchySeq_of_le_geometric (1 / 2) K (by norm_num) (fun m => h m i hi)
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hc
  have hdist := dist_le_of_le_geometric_of_tendsto (1 / 2) K (by norm_num) (fun m => h m i hi) hp
  calc
    dist (u n i) (u j i) ≤ dist (u n i) p + dist (u j i) p := dist_triangle_right _ _ _
    _ < ε := by linarith only [(hdist n).trans_lt (hN n hn), (hdist j).trans_lt (hN j hj)]

/-- Geometric control against one representative of each scale band gives a
single smooth amplitude representing the uniform limits in all orders. -/
theorem smooth_limit_of_dyadic_control {ι : Type*} {S : Set ι} {q : ℝ → ι → Amp} {d : ℕ → ℝ}
    (hdpos : ∀ n, 0 < d n) (hdmono : Antitone d) (hd : Tendsto d atTop (𝓝 0))
    (hs : ∀ n i, i ∈ S → SmoothEnergy (q (d n) i))
    (ha : ∀ m, ∃ K : ℝ, ∀ n h, d (n + 1) ≤ |h| → |h| ≤ d n → ∀ i, i ∈ S →
      dist (coordinates m (q h i)) (coordinates m (q (d n) i)) ≤ K * (1 / 2 : ℝ) ^ n) :
    ∃ v : ι → Amp, (∀ i ∈ S, SmoothEnergy (v i)) ∧
      ∀ m, TendstoUniformlyOn (fun h i => coordinates m (q h i)) (coordinates m ∘ v) (𝓝[≠] 0) S := by
  have hc (m : ℕ) : UniformCauchySeqOn (fun n i => coordinates m (q (d n) i)) atTop S := by
    obtain ⟨K, hK⟩ := ha m
    apply uniformCauchySeqOn_of_geometric (K := K)
    intro n i hi
    rw [dist_comm]
    have hb := hK n (d (n + 1))
    rw [abs_of_pos (hdpos _)] at hb
    exact hb le_rfl (hdmono (Nat.le_succ n)) i hi
  classical
  have hpoint (i : ι) : ∃ v : Amp, i ∈ S → SmoothEnergy v ∧
      ∀ m, Tendsto (fun n => coordinates m (q (d n) i)) atTop (𝓝 (coordinates m v)) := by
    by_cases hi : i ∈ S
    · have hunit (m : ℕ) :
          UniformCauchySeqOn (fun n (_ : Unit) => coordinates m (q (d n) i)) atTop univ := by
        apply Metric.uniformCauchySeqOn_iff.mpr
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp (hc m) ε hε
        exact ⟨N, fun n hn j hj _ _ => hN n hn j hj i hi⟩
      obtain ⟨u, hu, hul⟩ := smooth_limit_of_coordinate_cauchy (fun n _ _ => hs n i hi) hunit
      exact ⟨u (), fun _ => ⟨hu () (mem_univ _), fun m => (hul m).tendsto_at (mem_univ ())⟩⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose v hv using hpoint
  have hvd (m : ℕ) :
      TendstoUniformlyOn (fun n i => coordinates m (q (d n) i)) (coordinates m ∘ v) atTop S :=
    (hc m).tendstoUniformlyOn_of_tendsto (fun i hi => (hv i hi).2 m)
  refine ⟨v, fun i hi => (hv i hi).1, ?_⟩
  intro m
  obtain ⟨K, hK⟩ := ha m
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have ht : Tendsto (fun n => K * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul K
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp (hvd m) _ (half_pos hε))
  let n₀ := max N J
  have hsmall : ∀ᶠ h in 𝓝[≠] (0 : ℝ), h ∈ Metric.ball (0 : ℝ) (d n₀) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (hdpos n₀))
  have hnz : ∀ᶠ h in 𝓝[≠] (0 : ℝ), h ∈ ({0} : Set ℝ)ᶜ := self_mem_nhdsWithin
  filter_upwards [hsmall, hnz] with h hsmall hnz
  have hh : |h| < d n₀ := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hsmall
  have hpos : 0 < |h| := abs_pos.mpr hnz
  obtain ⟨n, hn, hl, hu⟩ := exists_scale_bracket hd hpos hh.le
  intro i hi
  have hband := (hK n h hl hu i hi).trans_lt (hN n ((le_max_left N J).trans hn))
  have hsample := hJ n ((le_max_right N J).trans hn) i hi
  change dist (coordinates m (v i)) (coordinates m (q h i)) < ε
  change dist (coordinates m (v i)) (coordinates m (q (d n) i)) < ε / 2 at hsample
  rw [dist_comm] at hband
  exact (dist_triangle _ (coordinates m (q (d n) i)) _).trans_lt
    (by simpa only [add_halves] using add_lt_add hsample hband)

end QG.Scalar.Geometry.Dirichlet
