import QG.Approximation.FiniteNets.RadialWindow
import QG.Approximation.FiniteNets.FrequencyShell

/-! Real smooth samples supported in the very same annulus approximate the sharp truncation in L². The width of the transition can be chosen after the annulus. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson.Labels QG.Boson.LabelBounds

def border (n m : ℕ) : ContDiffBump (0:Space3) :=
  ⟨outerRadius n - innerRadius m,outerRadius n,
    sub_pos.mpr ((innerRadius_small m).trans (by unfold outerRadius; linarith [Nat.cast_nonneg (α := ℝ) n])),
    sub_lt_self _ (innerRadius_pos _)⟩

def central (n m : ℕ) : ContDiffBump (0:Space3) :=
  ⟨innerRadius n,innerRadius n + innerRadius m,innerRadius_pos _,lt_add_of_pos_right _ (innerRadius_pos _)⟩

def ringWindow (n m : ℕ) (k : Space3) : ℝ := border n m k * (1 - central n m k)

theorem ringWindow_range (n m : ℕ) (k : Space3) :
    ringWindow n m k ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (border n m).nonneg (sub_nonneg.mpr (central n m).le_one),
    (mul_le_of_le_one_right (border n m).nonneg
      (sub_le_self _ (central n m).nonneg)).trans (border n m).le_one⟩

theorem ringWindow_off {n : ℕ} {k : Space3} (h : k ∉ openRing n) (m : ℕ) :
    ringWindow n m k = 0 := by
  rw [ringWindow]
  by_cases hk : innerRadius n < ‖k‖
  · have ht : (border n m).rOut ≤ dist k 0 := by
      rw [dist_zero_right]
      exact le_of_not_gt fun hu => h ⟨hk,hu⟩
    rw [(border n m).zero_of_le_dist ht,zero_mul]
  have ht : k ∈ Metric.closedBall (0:Space3) (central n m).rIn := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_of_not_gt hk
  rw [(central n m).one_of_mem_closedBall ht,sub_self,mul_zero]

theorem ringWindow_on {n : ℕ} {k : Space3} (h : k ∈ openRing n) :
    ∀ᶠ m in atTop, ringWindow n m k = 1 := by
  filter_upwards [innerRadius_limit.eventually (eventually_lt_nhds (sub_pos.mpr h.1)),
    innerRadius_limit.eventually (eventually_lt_nhds (sub_pos.mpr h.2))] with m hl hu
  have hh : k ∈ Metric.closedBall (0:Space3) (border n m).rIn := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact le_sub_comm.mpr hu.le
  have ht : (central n m).rOut ≤ dist k 0 := by
    rw [dist_zero_right]
    exact (le_sub_iff_add_le'.mp hl.le)
  rw [ringWindow,(border n m).one_of_mem_closedBall hh,
    (central n m).zero_of_le_dist ht,sub_zero,one_mul]

def screened (n m : ℕ) (u : Slice) :=
  radialSlice (border n m) (u - radialSlice (central n m) u)

theorem screened_apply (n m : ℕ) (u : Slice) (i : Component) (k : Space3) :
    spectrum i (screened n m u) k = ringWindow n m k • spectrum i u k := by
  rw [screened,radial_spectrum,map_sub,sub_apply,radial_spectrum,
    ringWindow,mul_smul,sub_smul,one_smul]

def inRing (n : ℕ) (u : Slice) :=
  ∀ i k, k ∉ openRing n → spectrum i u k = 0

theorem screened_in (n m : ℕ) (u : Slice) : inRing n (screened n m u) := by
  intro i k hk
  rw [screened_apply,ringWindow_off hk,zero_smul]

theorem screened_limit (n : ℕ) (u : Slice) (i : Component) :
    Tendsto (fun m => plain (screened n m u) i) atTop (𝓝 (restrictShell n (plain u i))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_eq_norm]
  have he (m) : ∀ᵐ k ∂volume,
      (plain (screened n m u) i - restrictShell n (plain u i)) k =
        ringWindow n m k • plain u i k - (openRing n).indicator (plain u i) k := by
    filter_upwards [Lp.coeFn_sub (plain (screened n m u) i) (restrictShell n (plain u i)),
      restrictShell_ae n (plain u i),plain_ae (screened n m u) i,plain_ae u i] with k ha hb hc hd
    rw [ha,Pi.sub_apply,hb,hc,screened_apply,hd]
  apply momentum_zero (plain u i)
  · intro m
    filter_upwards [he m] with k hk
    rw [hk]
    by_cases h : k ∈ openRing n
    · obtain ⟨hl,hu⟩ := ringWindow_range n m k
      rw [indicator_of_mem h,show ringWindow n m k • plain u i k - plain u i k =
        (ringWindow n m k - 1) • plain u i k by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr hu)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    simp [ringWindow_off h,h]
  filter_upwards [ae_all_iff.mpr he] with k hk
  by_cases h : k ∈ openRing n
  · filter_upwards [ringWindow_on h] with m hm
    rw [hk,hm,one_smul,indicator_of_mem h,sub_self]
  exact .of_forall fun m => by rw [hk,ringWindow_off h,zero_smul,indicator_of_notMem h,sub_self]

end QG.Approximation
