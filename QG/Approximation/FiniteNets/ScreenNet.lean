import QG.Approximation.FiniteNets.WeightedGate
import QG.Approximation.FiniteNets.ActivePlane
import QG.Approximation.Symbols.MetricTests

/-! L² best approximation inside the annulus. The norm for the finite net takes the maximum of the ten L² components. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson.Labels QG.Boson.LabelBounds

variable {n p : ℕ} {x y : Slice} {K : Set Slice} {M ε : ℝ}

theorem gate_plain (n : ℕ) (x : Slice) : ‖gate n (plain x)‖ ≤ ‖inL2 x‖ :=
  (gate_norm _ _).trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (plain_entry _))

theorem ActivePlane.gate_error (V : ActivePlane) (hV : V.space ≤ ringSpace n)
    (x : Slice) (hy : y ∈ V.space) :
    ‖gate n (plain (x - V.project x))‖ ≤ 11 * ‖gate n (plain (x-y))‖ := by
  let z := V.project x - y
  have hz : z ∈ V.space := V.space.sub_mem (V.project_mem _) hy
  have hz' : inRing n z := hV hz
  have he : ‖inL2 z‖^2 = ⟪inL2 z,inL2 (x-y)⟫_ℝ := by
    conv_rhs => rhs; rw [← sub_add_sub_cancel x (V.project x) y,map_add]
    rw [inner_add_right,V.residual _ hz,zero_add,real_inner_self_eq_norm_sq]
  have hb : ‖inL2 z‖ ≤ 10 * ‖gate n (plain (x-y))‖ := by
    by_cases h : ‖inL2 z‖ = 0
    · rw [h]; positivity
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))
    rw [← sq,he,mul_left_comm,← mul_assoc]
    exact hz'.pair (x-y)
  rw [show x - V.project x = x-y-z by unfold z; abel,map_sub,gate_sub]
  exact (norm_sub_le ..).trans ((add_le_add le_rfl ((gate_plain n z).trans hb)).trans_eq (by ring))

theorem screen_net (n p : ℕ) (hK : TotallyBounded (row p '' K)) (hε : 0 < ε) :
    ∃ t : Set Slice, t.Finite ∧ t ⊆ ringSpace n ∧
      ∀ x ∈ K, ∃ y ∈ t, ‖gate n (plain (x-y))‖ ≤ ε := by
  have hg : TotallyBounded ((fun x => gate n (plain x)) '' K) := by
    apply tb_lipschitz hK (show (0:ℝ) < 4 by norm_num)
    intro x _ y _
    rw [dist_eq_norm,dist_eq_norm,← gate_sub,← map_sub,← map_sub]
    exact (gate_plain ..).trans (inL2_row p _)
  obtain ⟨s,hs,hf,hnet⟩ := Metric.finite_approx_of_totallyBounded hg _ (half_pos hε)
  have h : ∀ z ∈ s, ∃ y : Slice, y ∈ ringSpace n ∧ dist (plain y) z ≤ ε/2 := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := hs hz
    have ht : Tendsto (fun m => plain (screened n m x)) atTop (𝓝 (gate n (plain x))) :=
      tendsto_pi_nhds.mpr fun i => screened_limit n x i
    obtain ⟨m,hm⟩ := (ht.eventually (Metric.ball_mem_nhds _ (half_pos hε))).exists
    exact ⟨_,screened_in n m x,(Metric.mem_ball.mp hm).le⟩
  choose! f hf' hb using h
  refine ⟨f '' s,hf.image _,?_,fun x hx => ?_⟩
  · exact image_subset_iff.mpr hf'
  obtain ⟨z,hz,hd⟩ := mem_iUnion₂.mp (hnet (mem_image_of_mem _ hx))
  have hy : inRing n (f z) := hf' _ hz
  refine ⟨_,mem_image_of_mem f hz,?_⟩
  rw [map_sub,gate_sub,hy.plain_fixed,← dist_eq_norm]
  exact (dist_triangle _ z _).trans ((add_le_add (Metric.mem_ball.mp hd).le
    ((dist_comm ..).trans_le (hb z hz))).trans_eq (add_halves _))

end QG.Approximation
