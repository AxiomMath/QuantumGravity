import QG.Approximation.Symbols.Jacobian

/-! Uniform polynomial-growth bounds for the changes and their half
densities. The same proof applies in the inverse direction. -/

noncomputable section
open Set Filter NormedSpace
open scoped ContDiff Topology
namespace QG.Approximation
open ScalarModel

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : Code → Space3 → F} {d : ℕ}

theorem HomogeneousAtInfinity.growth (he : HomogeneousAtInfinity d f) (hs : SmoothFamily f)
    {K : Set Code} (hK : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ K, ∀ x,
      ‖iteratedFDeriv ℝ n (f t) x‖ ≤ C * (1 + ‖x‖) ^ d := by
  obtain ⟨R,hR,h⟩ := he _ hK
  obtain ⟨C,hC⟩ := (hK.prod (isCompact_closedBall (0:Space3) (R+1))).exists_bound_of_continuousOn
    (hs.iterated n).continuous.continuousOn
  refine ⟨max 1 C, le_max_left _ _, fun t ht x => ?_⟩
  have hm : 0 ≤ max 1 C := zero_le_one.trans (le_max_left _ _)
  have hb (z : Space3) (hz : ‖z‖ ≤ R+1) :
      ‖iteratedFDeriv ℝ n (f t) z‖ ≤ max 1 C :=
    (hC (t,z) ⟨ht, by simpa⟩).trans (le_max_right _ _)
  rcases le_or_gt ‖x‖ (R+1) with hx|hx
  · exact (hb x hx).trans (le_mul_of_one_le_right hm (one_le_pow₀ (by simp)))
  have ha : 0 < R+1 := by linarith
  let a := ‖x‖/(R+1)
  have ha' : 1 ≤ a := (one_le_div ha).mpr hx.le
  have hp := zero_lt_one.trans_le ha'
  let z := a⁻¹ • x
  have hz : ‖z‖ = R+1 := by
    have hx0 : 0 < ‖x‖ := ha.trans hx
    rw [norm_smul, Real.norm_of_nonneg (by positivity), show a = ‖x‖/(R+1) from rfl]
    field_simp
  have hr : R < ‖z‖ := by linarith
  have eq : (fun y => f t (a • y)) =ᶠ[𝓝 z] a^d • f t :=
    (continuousAt_id.norm.eventually (eventually_gt_nhds hr)).mono fun y hy => h t ht y hy a ha'
  have hu := (eq.iteratedFDeriv ℝ n).eq_of_nhds
  have hi : ContDiff ℝ (↑n) (f t) := (hs.slice t).of_le (by simp)
  simp only [iteratedFDeriv_comp_const_smul _ hi, iteratedFDeriv_const_smul_apply hi.contDiffAt,
    show a • z = x from smul_inv_smul₀ hp.ne' x] at hu
  have hn := congrArg norm hu
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at hn
  apply le_trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (n := n) ha'))
  rw [hn, mul_comm]
  have hax : a ≤ 1 + ‖x‖ :=
    (div_le_self (norm_nonneg _) (by linarith : 1 ≤ R+1)).trans (by linarith)
  exact mul_le_mul (hb z hz.le) (pow_le_pow_left₀ hp.le hax _) (by positivity) hm

theorem HomogeneousAtInfinity.bounds (he : HomogeneousAtInfinity d f) (hs : SmoothFamily f)
    {K : Set Code} (hK : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ K, ∀ i ≤ n, ∀ x,
      ‖iteratedFDeriv ℝ i (f t) x‖ ≤ C * (1 + ‖x‖) ^ d := by
  induction n with
  | zero =>
    obtain ⟨C,hC,h⟩ := he.growth hs hK 0
    exact ⟨C,hC,fun t ht i hi => (Nat.eq_zero_of_le_zero hi).symm ▸ h t ht⟩
  | succ n ih =>
    obtain ⟨C,hC,h⟩ := ih
    obtain ⟨B,_,hb⟩ := he.growth hs hK (n+1)
    refine ⟨max C B,hC.trans (le_max_left _ _),fun t ht i hi x => ?_⟩
    rcases Nat.lt_or_eq_of_le hi with hl|rfl
    · exact (h t ht i (Nat.le_of_lt_succ hl) x).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact (hb t ht x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem HomogeneousAtInfinity.temperate (he : HomogeneousAtInfinity d f)
    (hs : SmoothFamily f) (t : Code) : Function.HasTemperateGrowth (f t) := by
  refine ⟨hs.slice t,fun n => ?_⟩
  obtain ⟨C,_,h⟩ := he.growth hs (isCompact_singleton (x := t)) n
  exact ⟨d,C,h _ rfl⟩

variable {u v : SpatialFamily}

theorem SpatialChange.loss (h : SpatialChange u v) (i : SpatialChange v u)
    {K : Set Code} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ K, ∀ x, ‖x‖ ≤ C * (1 + ‖u t x‖) := by
  obtain ⟨C,hC,hb⟩ := i.exterior.growth i.smooth hK 0
  refine ⟨C,hC,fun t ht x => ?_⟩
  simpa only [norm_iteratedFDeriv_zero, h.inverse, pow_one] using hb t ht (u t x)

end QG.Approximation
