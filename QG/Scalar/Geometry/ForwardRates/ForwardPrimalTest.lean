import QG.Scalar.Geometry.ForwardRates.ForwardBufferedPrimal
import QG.Scalar.Geometry.Flow.CutFlow

/-! A continuous neighbourhood test on the actual buffered forward path. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry
open scoped ENNReal Topology

set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 4096


private theorem lpNorm_three_sub_tendsto {K : Set ℝ} {t : ℝ} {G : ℝ → Function3} (_ht : t ∈ K)
    {C : ℝ} (_hC : 0 ≤ C)
    (hBound : ∀ u ∈ K, lpNorm (G u - G t) 3 volume ^ (3 : ℕ) ≤ C * |u-t|^2) :
    Tendsto (fun u => lpNorm (G u - G t) 3 volume) (𝓝[K] t) (𝓝 0) := by
  have h : Continuous (fun u : ℝ => C * |u-t|^2) :=
    ((continuous_id.sub (continuous_const (y := t))).abs.pow 2).const_mul C
  have hLim : Tendsto (fun u => C * |u-t|^2) (𝓝[K] t) (𝓝 0) := by
    have ht : Tendsto (fun u => C * |u-t|^2) (𝓝[K] t) (𝓝 (C * |t-t|^2)) :=
      h.continuousWithinAt
    simpa only [sub_self, abs_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using ht
  refine tendsto_order.mpr ⟨fun r hr => .of_forall fun _ => hr.trans_le lpNorm_nonneg,fun r hr => ?_⟩
  filter_upwards [self_mem_nhdsWithin (a := t) (s := K), hLim.eventually_lt_const (pow_pos hr 3)] with u hu hL
  exact lt_of_pow_lt_pow_left₀ 3 hr.le ((hBound u hu).trans_lt hL)

private theorem continuousOn_lpNorm_three_gap {K : Set ℝ} (G W : ℝ → Function3)
    (hG : ∀ t ∈ K, MemLp (G t) 3 volume) (hW : ∀ t ∈ K, MemLp (W t) 3 volume)
    (hDiff : ∀ t ∈ K,
      Tendsto (fun u => lpNorm (G u - G t) 3 volume) (𝓝[K] t) (𝓝 0) ∧
      Tendsto (fun u => lpNorm (W u - W t) 3 volume) (𝓝[K] t) (𝓝 0)) :
    ContinuousOn (fun t => lpNorm (G t-W t) 3 volume) K := by
  intro t ht
  obtain ⟨hGt,hWt⟩ := hDiff t ht
  have hSum : Tendsto (fun u => lpNorm (G u-G t) 3 volume + lpNorm (W u-W t) 3 volume)
      (𝓝[K] t) (𝓝 0) := by simpa only [add_zero] using hGt.add hWt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [self_mem_nhdsWithin (a := t) (s := K),hSum.eventually_lt_const hε] with u hu h
  rw [Real.dist_eq, abs_lt]
  have hI := lpNorm_sub_le (g := W u-W t) ((hG u hu).sub (hG t ht)) (by norm_num : (1:ℝ≥0∞) ≤ 3)
  have hE : (G u-W u)-(G t-W t) = (G u-G t)-(W u-W t) := by abel
  rw [← hE] at hI
  have h₁ := lpNorm_le_lpNorm_add_lpNorm_sub' (f := G u-W u) ((hG t ht).sub (hW t ht))
    (by norm_num : (1:ℝ≥0∞) ≤ 3)
  have h₂ := lpNorm_le_lpNorm_add_lpNorm_sub (f := G t-W t) ((hG u hu).sub (hW u hu))
    (by norm_num : (1:ℝ≥0∞) ≤ 3)
  exact ⟨by linarith,by linarith⟩

private theorem continuousOn_sup_gap {K : Set ℝ} (U V : ℝ → Function3)
    {B C : ℝ} (_hB : 0 ≤ B) (hC : 0 ≤ C)
    (hU : ∀ t ∈ K, ∀ x, ‖U t x‖ ≤ B) (hV : ∀ t ∈ K, ∀ x, ‖V t x‖ ≤ B)
    (hInc : ∀ t ∈ K, ∀ u ∈ K, ∀ x,
      ‖U u x - U t x‖ + ‖V u x - V t x‖ ≤ C * |u-t|) :
    ContinuousOn (fun t => sSup (range fun x => ‖U t x - V t x‖)) K := by
  let F (t : ℝ) (x : Space3) := ‖U t x - V t x‖
  have hbd (t : ℝ) (ht : t ∈ K) : BddAbove (range (F t)) :=
    ⟨2*B, forall_mem_range.mpr fun x => (norm_sub_le _ _).trans
      ((add_le_add (hU t ht x) (hV t ht x)).trans_eq (by ring))⟩
  have hOne (t u : ℝ) (ht : t ∈ K) (hu : u ∈ K) :
      sSup (range (F u)) ≤ sSup (range (F t)) + C * |u-t| := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨x,rfl⟩
    have he : U u x - V u x = (U t x - V t x) + ((U u x - U t x) - (V u x - V t x)) := by ring
    unfold F at *
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (le_csSup (hbd t ht) (mem_range_self x))
      ((norm_sub_le _ _).trans (hInc t ht u hu x)))
  apply (LipschitzOnWith.of_dist_le_mul (K := ⟨C,hC⟩) (s := K) ?_).continuousOn
  intro u hu t ht
  simp only [Real.dist_eq]
  change |sSup (range (F u)) - sSup (range (F t))| ≤ C * |u-t|
  rw [abs_le]
  have h := hOne u t hu ht
  rw [abs_sub_comm t u] at h
  exact ⟨by linarith, by linarith [hOne t u ht hu]⟩

/-- The entrywise sup and L³ parts of the
primal neighbourhood test. -/
def forwardPrimalTest (Y y : Amp) (b a : Aux) : ℝ :=
  (∑ i : Axis, ∑ j : Axis,
    sSup (range (fun x => ‖spatialMetric units Y b x i j - spatialMetric units y a x i j‖))) +
  (∑ k : Axis, ∑ i : Axis, ∑ j : Axis,
    lpNorm (entryD (spatialMetric units Y b) k i j - entryD (spatialMetric units y a) k i j) 3 volume) +
  (∑ i : Axis, ∑ j : Axis,
    lpNorm (fun x => spatialMomentum units Y b x i j - spatialMomentum units y a x i j) 3 volume)

/-- The actual primal part of the order-five acceptance test is continuous
on each compact convex buffered interval. -/
theorem radial_forward_buffered_primal_test_continuous
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) (hc : Convex ℝ K) :
    ∃ ε > (0 : ℝ), ∀ a ∈ K, ∀ z, admissible (A.y a) ε z →
      ContinuousOn (fun t => forwardPrimalTest
        (A.flow a t z) (A.y t) (A.solve t (A.flow a t z)) (A.a t)) K := by
  obtain ⟨ε,hε,hLaunch⟩ := radial_forward_buffered_primal_increments A hK hc
  refine ⟨ε,hε,fun a ha z hz => ?_⟩
  obtain ⟨C,hC,hS,hActual⟩ := hLaunch a ha z hz false
  obtain ⟨D,hD,hS₀,hCentre⟩ := hLaunch a ha z hz true
  let H (t : ℝ) := spatialMetric units (A.flow a t z) (A.solve t (A.flow a t z))
  let H₀ (t : ℝ) := spatialMetric units (A.y t) (A.a t)
  let P (t : ℝ) := spatialMomentum units (A.flow a t z) (A.solve t (A.flow a t z))
  let P₀ (t : ℝ) := spatialMomentum units (A.y t) (A.a t)
  unfold forwardPrimalTest
  refine ((continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_).add
    (continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun j _ => ?_)).add
    (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_)
  · exact continuousOn_sup_gap (fun t x => H t x i j) (fun t x => H₀ t x i j)
      (show 0 ≤ C+D by positivity) (show 0 ≤ C+D by positivity)
      (fun t ht x => ((hS t ht i j).1 x).trans (le_add_of_nonneg_right hD))
      (fun t ht x => ((hS₀ t ht i j).1 x).trans (le_add_of_nonneg_left hC))
      (fun t ht u hu x => (add_le_add ((hActual t ht u hu i j).1 x)
        ((hCentre t ht u hu i j).1 x)).trans_eq (by ring))
  · exact continuousOn_lpNorm_three_gap (fun t => entryD (H t) k i j)
      (fun t => entryD (H₀ t) k i j) (fun t ht => (hS t ht i j).2.1 k)
      (fun t ht => (hS₀ t ht i j).2.1 k)
      (fun t ht => ⟨lpNorm_three_sub_tendsto ht hC (fun u hu => ((hActual t ht u hu i j).2.1 k).2),
        lpNorm_three_sub_tendsto ht hD (fun u hu => ((hCentre t ht u hu i j).2.1 k).2)⟩)
  · exact continuousOn_lpNorm_three_gap (fun t x => P t x i j) (fun t x => P₀ t x i j)
      (fun t ht => (hS t ht i j).2.2) (fun t ht => (hS₀ t ht i j).2.2)
      (fun t ht => ⟨lpNorm_three_sub_tendsto ht hC (fun u hu => (hActual t ht u hu i j).2.2.2),
        lpNorm_three_sub_tendsto ht hD (fun u hu => (hCentre t ht u hu i j).2.2.2)⟩)

end QG.Scalar.Geometry.Dirichlet
