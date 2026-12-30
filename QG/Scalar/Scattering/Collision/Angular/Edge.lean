import QG.Scalar.Scattering.PhaseSpace.Kinematics

/-! The two signed pair windows and their common hard-interior value. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

def edgeLong (w : ℝ) : ℝ := Real.exp (-(Real.log (1 / w)) ^ 2)

def edgeShort (A : CollisionData) (w : ℝ) : ℝ :=
  let j := Real.log (1 / w)
  Real.exp (-2 * j ^ 2 + j + chiConstant A.χ)

theorem edgeLong_pos (w : ℝ) : 0 < edgeLong w := Real.exp_pos _

theorem edgeShort_pos (A : CollisionData) (w : ℝ) : 0 < edgeShort A w := Real.exp_pos _

theorem edge_lengths_separated (A : CollisionData) {w : ℝ} (hw : w ∈ Set.Ioc 0 A.edge) :
    2 * edgeShort A w < edgeLong w := (A.small.2.2 w hw).1

theorem step_bounds (A : CollisionData) (v : ℝ) : 0 ≤ A.χ v ∧ A.χ v ≤ 1 := by
  constructor
  · calc
      0 = A.χ (min 1 v) := (A.step.2.1 _ (min_le_left _ _)).symm
      _ ≤ A.χ v := A.step.1 (min_le_right _ _)
  · calc
      A.χ v ≤ A.χ (max v 2) := A.step.1 (le_max_left _ _)
      _ = 1 := A.step.2.2 _ (le_max_right _ _)

theorem edgeQ_zero (A : CollisionData) {w v : ℝ} (hw : w ∈ Set.Ioc 0 A.edge)
    (hv : v ≤ edgeShort A w) : edgeQ A.χ w v = 0 := by
  have hlong : v ≤ edgeLong w := by
    linarith [edge_lengths_separated A hw, edgeShort_pos A w]
  change 2 * A.χ (v / edgeLong w) - A.χ (v / edgeShort A w) = 0
  rw [A.step.2.1 _ ((div_le_iff₀ (edgeLong_pos w)).2 (by simpa using hlong)),
      A.step.2.1 _ ((div_le_iff₀ (edgeShort_pos A w)).2 (by simpa using hv))]
  norm_num

theorem edgeQ_neg_one (A : CollisionData) {w v : ℝ}
    (hv : v ∈ Set.Icc (2 * edgeShort A w) (edgeLong w)) : edgeQ A.χ w v = -1 := by
  change 2 * A.χ (v / edgeLong w) - A.χ (v / edgeShort A w) = -1
  rw [A.step.2.1 _ ((div_le_iff₀ (edgeLong_pos w)).2 (by simpa using hv.2)),
      A.step.2.2 _ ((le_div_iff₀ (edgeShort_pos A w)).2 hv.1)]
  norm_num

theorem edgeQ_one (A : CollisionData) {w v : ℝ} (hw : w ∈ Set.Ioc 0 A.edge)
    (hv : 2 * edgeLong w ≤ v) : edgeQ A.χ w v = 1 := by
  have hshort : 2 * edgeShort A w ≤ v := by
    linarith [edge_lengths_separated A hw, edgeLong_pos w]
  change 2 * A.χ (v / edgeLong w) - A.χ (v / edgeShort A w) = 1
  rw [A.step.2.2 _ ((le_div_iff₀ (edgeLong_pos w)).2 hv),
      A.step.2.2 _ ((le_div_iff₀ (edgeShort_pos A w)).2 hshort)]
  norm_num

theorem edgeQ_bound (A : CollisionData) {w : ℝ} (hw : w ∈ Set.Ioc 0 A.edge) (v : ℝ) :
    |edgeQ A.χ w v| ≤ 1 := by
  change |2 * A.χ (v / edgeLong w) - A.χ (v / edgeShort A w)| ≤ 1
  rw [abs_le]
  by_cases hv : v ≤ edgeLong w
  · rw [A.step.2.1 _ ((div_le_iff₀ (edgeLong_pos w)).2 (by simpa using hv))]
    obtain ⟨h0, h1⟩ := step_bounds A (v / edgeShort A w)
    constructor <;> linarith
  · have hshort : 2 * edgeShort A w ≤ v := (edge_lengths_separated A hw).le.trans (le_of_not_ge hv)
    rw [A.step.2.2 _ ((le_div_iff₀ (edgeShort_pos A w)).2 hshort)]
    obtain ⟨h0, h1⟩ := step_bounds A (v / edgeLong w)
    constructor <;> linarith

theorem edgeQ_uniform (A : CollisionData) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ v ≥ δ, edgeQ A.χ w v = 1 := by
  have hlog : Tendsto (fun w : ℝ => Real.log (1 / w)) (𝓝[>] 0) atTop := by
    simp_rw [one_div, Real.log_inv]
    exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hp : Tendsto (fun j : ℝ => j ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  have hlong : Tendsto (fun w : ℝ => 2 * edgeLong w) (𝓝[>] 0) (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hp.comp hlog))
    simpa only [Function.comp_apply, edgeLong, mul_zero] using h.const_mul 2
  filter_upwards [Ioc_mem_nhdsGT A.small.2.1, hlong.eventually (gt_mem_nhds hδ)] with w hw h
  exact fun v hv => edgeQ_one A hw (h.le.trans hv)

theorem measurable_edgeQ (A : CollisionData) : Measurable (Function.uncurry (edgeQ A.χ)) := by
  let j (q : ℝ × ℝ) := Real.log (1 / q.1)
  have hj : Measurable j := Real.measurable_log.comp (measurable_const.div measurable_fst)
  have hχ := (A.smooth 0).continuous.measurable
  have hl : Measurable (fun q => Real.exp (-(j q) ^ 2)) :=
    Real.measurable_exp.comp (hj.pow_const 2).neg
  have hs : Measurable (fun q => Real.exp (-2 * (j q) ^ 2 + j q + chiConstant A.χ)) :=
    Real.measurable_exp.comp (((measurable_const.mul (hj.pow_const 2)).add hj).add measurable_const)
  exact (measurable_const.mul (hχ.comp (measurable_snd.div hl))).sub
    (hχ.comp (measurable_snd.div hs))

theorem contDiffOn_edgeQ (A : CollisionData) (n : ℕ) :
    ContDiffOn ℝ n (Function.uncurry (edgeQ A.χ)) (Set.Ioi 0 ×ˢ Set.univ) := by
  let D : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.univ
  let j (q : ℝ × ℝ) := Real.log (1 / q.1)
  have hj : ContDiffOn ℝ n j D := by
    refine Real.contDiffOn_log.comp (contDiffOn_const.div contDiff_fst.contDiffOn ?_) ?_
    · exact fun q hq => (show 0 < q.1 from hq.1).ne'
    · exact fun q hq => one_div_ne_zero (show 0 < q.1 from hq.1).ne'
  have hl : ContDiffOn ℝ n (fun q => Real.exp (-(j q) ^ 2)) D := (hj.pow 2).neg.exp
  have hs : ContDiffOn ℝ n (fun q => Real.exp (-2 * (j q) ^ 2 + j q + chiConstant A.χ)) D :=
    (((contDiffOn_const.mul (hj.pow 2)).add hj).add contDiffOn_const).exp
  have hv : ContDiffOn ℝ n Prod.snd D := contDiff_snd.contDiffOn
  exact (contDiffOn_const.mul ((A.smooth n).comp_contDiffOn
      (hv.div hl (fun _ _ => Real.exp_ne_zero _)))).sub
    ((A.smooth n).comp_contDiffOn (hv.div hs (fun _ _ => Real.exp_ne_zero _)))

end QG.Scalar.Scattering
