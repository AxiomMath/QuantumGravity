import QG.Scalar.Scattering.SoftLimits.Packets.Scales

/-! The step, original scalar window and ordered mixed bump of `sp:II:blocks`. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel

def step (t : ℝ) := Real.smoothTransition (t - 1)

theorem step_smooth (n : ℕ) : ContDiff ℝ n step :=
  Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ n (fun t : ℝ => t - 1))

theorem step_mono : Monotone step :=
  fun _ _ h => Real.smoothTransition.monotone (sub_le_sub_right h 1)

theorem step_zero (a : ℝ) (h : a ≤ 1) : step a = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)

theorem step_one (a : ℝ) (h : 2 ≤ a) : step a = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The upper cutoff uses the reciprocal scale, with no division by the soft fraction. -/
def ratio (t ρ : ℝ) := step (ρ / t ^ 6) * (1 - step (2 * ρ / t ^ 4))

theorem ratio_smooth (n : ℕ) :
    ContDiffOn ℝ n (Function.uncurry ratio) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  have hp (k : ℕ) (x : ℝ × ℝ) (hx : x ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :
      x.1 ^ k ≠ 0 := pow_ne_zero _ (show 0 < x.1 from hx.1).ne'
  unfold Function.uncurry ratio
  apply ContDiffOn.mul
  · exact (step_smooth n).comp_contDiffOn
      (contDiffOn_snd.div (contDiffOn_fst.pow 6) (hp 6))
  · exact contDiffOn_const.sub ((step_smooth n).comp_contDiffOn
      ((contDiffOn_const.mul contDiffOn_snd).div (contDiffOn_fst.pow 4) (hp 4)))

theorem ratio_support (t : ℝ) (ht : 0 < t) :
    tsupport (ratio t) ⊆ Set.Icc (t^6) (t^4) := by
  apply closure_minimal _ isClosed_Icc
  intro ρ h
  change ratio t ρ ≠ 0 at h
  constructor
  · by_contra! hr
    have hl := step_zero _ ((div_le_one (pow_pos ht 6)).mpr hr.le)
    exact h (by rw [ratio, hl, zero_mul])
  · by_contra! hr
    have hu := step_one (2 * ρ / t ^ 4) ((le_div_iff₀ (pow_pos ht 4)).mpr (by linarith))
    exact h (by rw [ratio, hu, sub_self, mul_zero])

theorem ratio_one (t : ℝ) (ht : 0 < t) (ρ : ℝ) (h : ρ ∈ Set.Icc (2*t^6) (t^4/2)) :
    ratio t ρ = 1 := by
  rw [ratio, step_one _ ((le_div_iff₀ (pow_pos ht 6)).mpr h.1),
    step_zero _ ((div_le_one (pow_pos ht 4)).mpr (by linarith [h.2]))]
  norm_num

def ceiling (t₀ t : ℝ) := 1 - step (2 * t / t₀)

theorem ceiling_smooth (t₀ : ℝ) (n : ℕ) : ContDiff ℝ n (ceiling t₀) :=
  contDiff_const.sub ((step_smooth n).comp
    (by fun_prop : ContDiff ℝ n (fun t : ℝ => 2 * t / t₀)))

theorem ceiling_near (t₀ : ℝ) (h : 0 < t₀) : ∀ᶠ t in 𝓝[>] 0, ceiling t₀ t = 1 := by
  filter_upwards [Ioo_mem_nhdsGT (half_pos h)] with t ht
  rw [ceiling, step_zero _ ((div_le_one h).mpr (by linarith [ht.2])), sub_zero]

theorem ceiling_zero (t₀ : ℝ) (h : 0 < t₀) (t : ℝ) (ht : t₀ ≤ t) : ceiling t₀ t = 0 := by
  rw [ceiling, step_one _ ((le_div_iff₀ h).mpr (by linarith)), sub_self]

def bump : ContDiffBump (1/2 : ℝ) := ⟨1/16, 1/8, by norm_num, by norm_num⟩

theorem bump_support : tsupport (⇑bump) ⊆ Set.Ioo (1/3 : ℝ) (2/3) := by
  rw [bump.tsupport_eq]
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
  change -(1/8 : ℝ) ≤ x - 1/2 ∧ x - 1/2 ≤ 1/8 at hx
  constructor <;> linarith

theorem bump_ne_zero : (⇑bump) ≠ 0 := by
  have h := bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)
  exact fun e => one_ne_zero (h.symm.trans (congrFun e _))

end QG.Scalar.Scattering
