import QG.Scalar.Scattering.PhaseSpace.Kinematics

/-! Small-mass and pair-edge thresholds for the collision cutoffs. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical

theorem exists_smallMass (c : Constants) (T : ℝ) (hT : 0 < T) :
    ∃ M > (0 : ℝ), SmallMass c M ∧ c.G * M ^ 2 / c.hbar < T := by
  let K := max ((1 / c.mass) ^ 4) (c.vertex ^ 4)
  let bound (m : ℝ) := 2 * K * m ^ 3 / c.vertex
  have ht : ∀ᶠ m : ℝ in 𝓝 (0 : ℝ), m / c.mass < 1 / 2 :=
    (show Continuous (fun m : ℝ => m / c.mass) by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by norm_num)
  have hz : ∀ᶠ m : ℝ in 𝓝 (0 : ℝ), c.vertex * m < 1 :=
    (show Continuous (fun m : ℝ => c.vertex * m) by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by norm_num)
  have he : ∀ᶠ m : ℝ in 𝓝 (0 : ℝ), envelope c m < 1 / 4 :=
    (continuous_envelope c).continuousAt.eventually_lt continuousAt_const (by norm_num [envelope])
  have hb : ∀ᶠ m : ℝ in 𝓝 (0 : ℝ), bound m < 1 := by
    have hc : Continuous bound := by
      dsimp [bound]
      fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by norm_num [bound])
  have hξ : ∀ᶠ m : ℝ in 𝓝 (0 : ℝ), c.G * m ^ 2 / c.hbar < T :=
    (show Continuous (fun m : ℝ => c.G * m ^ 2 / c.hbar) by
      fun_prop).continuousAt.eventually_lt continuousAt_const (by simpa using hT)
  have hall : ∀ᶠ m : ℝ in 𝓝 (0 : ℝ), m / c.mass < 1 / 2 ∧
      c.vertex * m < 1 ∧ envelope c m < 1 / 4 ∧ bound m < 1 ∧ c.G * m ^ 2 / c.hbar < T :=
    ht.and (hz.and (he.and (hb.and hξ)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hall
  have hM : (0 : ℝ) < ε / 2 := half_pos hε
  have hnear (m : ℝ) (hm : 0 < m) (hupper : m ≤ ε / 2) : dist m 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hm]
    exact hupper.trans_lt (half_lt_self_iff.2 hε)
  refine ⟨ε / 2, hM, ?_, (hball (hnear _ hM le_rfl)).2.2.2.2⟩
  intro m hm
  obtain ⟨htm, hzm, hem, hbm, _⟩ := hball (hnear m hm.1 hm.2)
  refine ⟨htm, hzm, hem, lt_of_le_of_lt ?_ hbm⟩
  have hvm : 0 < c.vertex * m := mul_pos (vertex_pos c) hm.1
  have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr hvm)
  have henv : 0 ≤ envelope c m := (by positivity : 0 ≤ (m / c.mass) ^ 4).trans (le_max_left _ _)
  have hfactor : envelope c m = K * m ^ 4 := by
    unfold envelope K
    rw [max_mul_of_nonneg _ _ (by positivity), div_pow, div_pow, one_pow, mul_pow]
    congr 1
    ring
  calc
    2 * envelope c m * (1 + Real.log (1 / (c.vertex * m))) ≤
        2 * envelope c m * (1 / (c.vertex * m)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = bound m := by
      rw [hfactor]
      dsimp [bound]
      field_simp [(vertex_pos c).ne', (show 0 < m from hm.1).ne']

theorem exists_edge (χ : ℝ → ℝ) (hχ : ∀ a ≥ 2, χ a = 1) :
    ∃ edge > (0 : ℝ), ∀ w ∈ Set.Ioc 0 edge,
      let j := Real.log (1 / w)
      2 * Real.exp (-2 * j ^ 2 + j + chiConstant χ) < Real.exp (-j ^ 2) ∧
        edgeQ χ w ((1 / 4) / ((3 / 4 : ℝ) ^ (3 / 2 : ℝ))) = 1 := by
  let v : ℝ := (1 / 4) / ((3 / 4 : ℝ) ^ (3 / 2 : ℝ))
  have hv : 0 < v := by
    dsimp [v]
    positivity
  let J := max 2 (max (chiConstant χ + Real.log 2 + 1) (-Real.log (v / 2)))
  refine ⟨Real.exp (-J), Real.exp_pos _, ?_⟩
  intro w hw
  change 0 < w ∧ w ≤ Real.exp (-J) at hw
  let j := Real.log (1 / w)
  change 2 * Real.exp (-2 * j ^ 2 + j + chiConstant χ) < Real.exp (-j ^ 2) ∧ edgeQ χ w v = 1
  have hlog := Real.log_le_log hw.1 hw.2
  rw [Real.log_exp] at hlog
  have hJ : J ≤ j := by
    dsimp [j]
    rw [one_div, Real.log_inv]
    linarith
  have hj : 2 ≤ j := (le_max_left _ _ : 2 ≤ J).trans hJ
  have hjχ : chiConstant χ + Real.log 2 + 1 ≤ j :=
    (le_max_left _ _).trans ((le_max_right _ _ : _ ≤ J).trans hJ)
  have hjv : -Real.log (v / 2) ≤ j :=
    (le_max_right _ _).trans ((le_max_right _ _ : _ ≤ J).trans hJ)
  have hsq : 2 * j ≤ j ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ j by linarith) (sub_nonneg.mpr hj)]
  have hsep : 2 * Real.exp (-2 * j ^ 2 + j + chiConstant χ) < Real.exp (-j ^ 2) := by
    calc
      2 * Real.exp (-2 * j ^ 2 + j + chiConstant χ) =
          Real.exp (Real.log 2 + (-2 * j ^ 2 + j + chiConstant χ)) := by
        rw [Real.exp_add (Real.log 2), Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ < Real.exp (-j ^ 2) := Real.exp_lt_exp.mpr (by linarith)
  have hlong : Real.exp (-j ^ 2) ≤ v / 2 := by
    rw [← Real.exp_log (half_pos hv)]
    exact Real.exp_le_exp.mpr (by linarith)
  have hshort : Real.exp (-2 * j ^ 2 + j + chiConstant χ) ≤ v / 2 := by
    linarith [Real.exp_pos (-2 * j ^ 2 + j + chiConstant χ)]
  refine ⟨hsep, ?_⟩
  change 2 * χ (v / Real.exp (-j ^ 2)) - χ (v / Real.exp (-2 * j ^ 2 + j + chiConstant χ)) = 1
  rw [hχ _ ((le_div_iff₀ (Real.exp_pos _)).2 (by linarith)),
      hχ _ ((le_div_iff₀ (Real.exp_pos _)).2 (by linarith))]
  norm_num

end QG.Scalar.Scattering
