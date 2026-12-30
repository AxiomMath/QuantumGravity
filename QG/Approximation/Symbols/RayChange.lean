import QG.Approximation.Symbols.ChannelOps

/-! Extend the exterior homogeneous change down every ray. Annular data vanish in the remaining bounded region for all sufficiently large scales, uniformly in the box. -/

noncomputable section
open Set Filter Metric NormedSpace
open scoped Topology
namespace QG.Approximation
open ScalarModel

variable {b : ℕ} (D : Direction)

def rayScale (θ : Shape b) (k : Space3) :=
  Real.exp (logShift D.flow (parameter θ).val (normalize k))

def rayChange (θ : Shape b) (k : Space3) :=
  rayScale D θ k • k

def stretch (b : ℕ) := Real.exp (b + b * Real.exp 1)

theorem stretch_pos (b : ℕ) : 0 < stretch b := Real.exp_pos _

theorem ray_bounds (θ : Shape b) (k : Space3) :
    ‖rayChange D θ k‖ ≤ stretch b * ‖k‖ ∧ ‖k‖ ≤ stretch b * ‖rayChange D θ k‖ := by
  by_cases hk : k = 0
  · simp [hk,rayChange]
  have h := abs_le.mp (logShift_bound D.flow θ (norm_normalize hk))
  rw [rayChange,rayScale,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,
    ← mul_assoc,stretch,← Real.exp_add]
  exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h.2) (norm_nonneg _),
    le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by linarith [h.1]))⟩

theorem exterior_inner_bound (b : ℕ) :
    ∃ C, ∀ (θ : Shape b) (k : Space3), ‖k‖ ≤ outsideRadius b →
      ‖D.flow.change (parameter θ).val k‖ ≤ C := by
  have hc : Continuous (fun x : Shape b × Space3 => D.flow.change (parameter x.1).val x.2) :=
    D.smooth_forward.continuous.comp (((continuous_encode b).comp continuous_fst).prodMk
      continuous_snd)
  obtain ⟨C,hC⟩ := (isCompact_univ.prod (isCompact_closedBall (0:Space3) (outsideRadius b))).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨C,fun θ k hk => hC (θ,k) ⟨mem_univ _,by simpa [mem_closedBall] using hk⟩⟩

theorem exterior_limit (b : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ (θ : Shape b) (k : Space3),
      let y := D.flow.change (parameter θ).val (R • k)
      (R⁻¹ • y = rayChange D θ k ∧
        jacobian D (parameter θ) (R • k) = Real.sqrt (rayScale D θ k ^ 3)) ∨
      (‖R⁻¹ • y‖ ≤ δ ∧ ‖rayChange D θ k‖ ≤ δ) := by
  obtain ⟨C,hC⟩ := exterior_inner_bound D b
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (C / δ),
    eventually_ge_atTop (stretch b * outsideRadius b / δ)] with R hR hc hs
  intro θ k
  dsimp only
  rcases le_or_gt ‖R • k‖ (outsideRadius b) with hk|hk
  · right
    constructor
    · rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hR]
      exact (hC θ _ hk).trans ((div_le_iff₀ hδ).mp hc)
    apply (ray_bounds D θ k).1.trans
    apply le_of_mul_le_mul_left _ hR
    rw [mul_left_comm R]
    rw [norm_smul,Real.norm_of_nonneg hR.le] at hk
    exact (mul_le_mul_of_nonneg_left hk (stretch_pos b).le).trans ((div_le_iff₀ hδ).mp hs)
  left
  rw [jacobian,D.det_exterior θ hk,abs_of_pos (by positivity),D.flow_exterior θ _ hk.le,
    normalize_smul_of_pos hR,smul_comm (R⁻¹),inv_smul_smul₀ hR.ne']
  exact ⟨rfl,rfl⟩

end QG.Approximation
