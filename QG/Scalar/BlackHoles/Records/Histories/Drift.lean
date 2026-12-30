import QG.ScalarModel.BlackHoles.Levels
import QG.Scalar.BlackHoles.Barriers.Apertures.Scattering

/-! The thermal series on positive mass intervals. -/

noncomputable section

namespace QG.Scalar.Records

open Filter QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.Scalar.Barriers
open scoped Classical Topology

variable (d : Driven.Mesh) (F : Barrier)

private theorem mesh_delta_pos : 0 < d.δ := d.positive.2.1

private theorem mesh_rate_pos : 0 < d.rate := d.positive.2.2.2.2.2.1

private theorem tau_pos : 0 < τ₀ d := by
  have hδ := mesh_delta_pos d
  have hv := d.positive.2.2.2.2.1.1
  unfold τ₀
  positivity

private def thermalGrid (j : ℕ) : ℝ := ((j : ℝ) + 1) * d.δ

private theorem thermalGrid_pos (j : ℕ) : 0 < thermalGrid d j := by
  have hδ := mesh_delta_pos d
  unfold thermalGrid
  positivity

private theorem thermalDen_pos {x : ℝ} (hx : 0 < x) (j : ℕ) :
    0 < Real.exp (2 * d.rate * x * thermalGrid d j) - 1 := by
  have hr := mesh_rate_pos d
  have hk := thermalGrid_pos d j
  exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))

theorem nThermal_pos {x : ℝ} (hx : 0 < x) (i : ModeIndex) (j : ℕ) :
    0 < nThermal d F x i j :=
  div_pos (transmission_bounds F i.high (mul_pos hx (thermalGrid_pos d j))).1
    (thermalDen_pos d hx j)

theorem nThermal_continuousOn (i : ModeIndex) (j : ℕ) :
    ContinuousOn (fun x => nThermal d F x i j) (Set.Ioi 0) := by
  have hnum : ContinuousOn (fun x => Γ F i.type i.degree (x * thermalGrid d j)) (Set.Ioi 0) :=
    (gamma_smooth F i.high 0).continuousOn.comp (by fun_prop)
      (fun _ hx => mul_pos hx (thermalGrid_pos d j))
  exact hnum.div (by fun_prop) (fun _ hx => (thermalDen_pos d hx j).ne')

private def thermalRatio (x₀ : ℝ) : ℝ := Real.exp (-(2 * d.rate * x₀ * d.δ))

private theorem thermalRatio_mem {x₀ : ℝ} (hx₀ : 0 < x₀) :
    thermalRatio d x₀ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hr := mesh_rate_pos d
  have hδ := mesh_delta_pos d
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))⟩

private theorem nThermal_geometric {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : x₀ ≤ x)
    (i : ModeIndex) (j : ℕ) :
    nThermal d F x i j ≤ (thermalRatio d x₀) ^ (j + 1) / (1 - thermalRatio d x₀) := by
  let q := thermalRatio d x₀
  let u := 2 * d.rate * x * thermalGrid d j
  have hr := mesh_rate_pos d
  have hδ := mesh_delta_pos d
  have hk := thermalGrid_pos d j
  have hq := thermalRatio_mem d hx₀
  have hqden : 0 < 1 - q := sub_pos.mpr hq.2
  have hu : ((j : ℝ) + 1) * (2 * d.rate * x₀ * d.δ) ≤ u := by
    calc
      _ = (2 * d.rate * x₀) * thermalGrid d j := by unfold thermalGrid; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity)) hk.le
  have hrate : Real.exp (-u) ≤ q ^ (j + 1) := by
    rw [show q ^ (j + 1) = Real.exp ((j + 1 : ℕ) * -(2 * d.rate * x₀ * d.δ)) by
      rw [Real.exp_nat_mul]; rfl]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have hbase : Real.exp (-u) ≤ q := hrate.trans (by
    simpa only [pow_succ, one_mul] using
      mul_le_mul_of_nonneg_right (pow_le_one₀ hq.1.le hq.2.le : q ^ j ≤ 1) hq.1.le)
  have hexp : Real.exp (-u) * Real.exp u = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hden : (1 - q) * Real.exp u ≤ Real.exp u - 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hbase (Real.exp_nonneg u)]
  have hΓ := (transmission_bounds F i.high (mul_pos (hx₀.trans_le hx) hk)).2
  calc
    nThermal d F x i j = Γ F i.type i.degree (x * thermalGrid d j) / (Real.exp u - 1) := rfl
    _ ≤ 1 / (Real.exp u - 1) :=
      div_le_div_of_nonneg_right hΓ (thermalDen_pos d (hx₀.trans_le hx) j).le
    _ ≤ 1 / ((1 - q) * Real.exp u) := one_div_le_one_div_of_le (by positivity) hden
    _ = Real.exp (-u) / (1 - q) := by
      rw [Real.exp_neg]
      field_simp [hqden.ne', (Real.exp_pos u).ne']
    _ ≤ q ^ (j + 1) / (1 - q) := div_le_div_of_nonneg_right hrate hqden.le

/-- A single summable bound works for all angular lines on each positive mass half-line. -/
theorem drift_series_uniform {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ (i : ModeIndex) (j : ℕ) {x : ℝ}, x₀ ≤ x →
      ‖((j : ℝ) + 1) * d.δ * nThermal d F x i j‖ ≤ M j := by
  let q := thermalRatio d x₀
  have hq := thermalRatio_mem d hx₀
  have hg := summable_geometric_of_lt_one hq.1.le hq.2
  have hg' := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖q‖ < 1 by rw [Real.norm_eq_abs, abs_of_pos hq.1]; exact hq.2)
  have hsum : Summable (fun j : ℕ => ((j : ℝ) + 1) * q ^ j) := by
    simpa only [add_mul, one_mul, pow_one] using hg'.add hg
  refine ⟨fun j => thermalGrid d j * (q ^ (j + 1) / (1 - q)), ?_, ?_⟩
  · convert hsum.mul_right (d.δ * q / (1 - q)) using 1
    funext j
    unfold thermalGrid
    rw [pow_succ]
    ring
  · intro i j x hx
    have hk := thermalGrid_pos d j
    change ‖thermalGrid d j * nThermal d F x i j‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk.le
      (nThermal_pos d F (hx₀.trans_le hx) i j).le)]
    exact mul_le_mul_of_nonneg_left (nThermal_geometric d F hx₀ hx i j) hk.le

theorem drift_summable {x : ℝ} (hx : 0 < x) (i : ModeIndex) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) * d.δ * nThermal d F x i j) := by
  obtain ⟨_, hsum, hbound⟩ := drift_series_uniform d F hx
  exact hsum.of_norm_bounded (fun j => hbound i j le_rfl)

theorem drift_pos {x : ℝ} (hx : 0 < x) : 0 < drift d F x := by
  have hsum (i : ModeIndex) : 0 < ∑' j : ℕ, thermalGrid d j * nThermal d F x i j :=
    (drift_summable d F hx i).tsum_pos (fun j =>
      (mul_pos (thermalGrid_pos d j) (nThermal_pos d F hx i j)).le) 0
      (mul_pos (thermalGrid_pos d 0) (nThermal_pos d F hx i 0))
  exact div_pos (Finset.sum_pos (fun i _ => hsum i) ⟨monopole, d.positive.1.1⟩) (tau_pos d)

theorem drift_continuousOn : ContinuousOn (drift d F) (Set.Ioi 0) := by
  intro x hx
  have hx₀ : 0 < x / 2 := half_pos hx
  obtain ⟨M, hsum, hbound⟩ := drift_series_uniform d F hx₀
  have hc : ContinuousOn (drift d F) (Set.Ici (x / 2)) := by
    unfold drift
    refine (continuousOn_finsetSum _ (fun i _ => ?_)).div_const _
    refine continuousOn_tsum (fun j => continuousOn_const.mul
      ((nThermal_continuousOn d F i j).mono (fun _ hy => hx₀.trans_le hy))) hsum
      (fun j _ hy => hbound i j hy)
  exact (hc.continuousAt (Ici_mem_nhds (half_lt_self hx))).continuousWithinAt

private theorem boson_pos {r : ℝ} (hr : 0 < r) : 0 < boson r := by
  have hlog : 0 < Real.log (1 + r) := Real.log_pos (by linarith)
  have hinc : Real.log r ≤ Real.log (1 + r) := Real.log_le_log hr (by linarith)
  unfold boson
  nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hinc)]

private theorem boson_le {r : ℝ} (hr : 0 < r) :
    boson r ≤ (1 + r) * r + 2 * Real.sqrt r := by
  let t := Real.sqrt r
  have ht : 0 < t := Real.sqrt_pos.mpr hr
  have hs : t ^ 2 = r := Real.sq_sqrt hr.le
  have hlogr : Real.log r = 2 * Real.log t := by
    rw [← hs, Real.log_pow]
    norm_num
  have hlogt := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at hlogt
  have hmul := mul_le_mul_of_nonneg_left hlogt ht.le
  rw [mul_sub, mul_inv_cancel₀ ht.ne', mul_one] at hmul
  have hweighted := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 2 * t by positivity)
  have hrlog : -r * Real.log r ≤ 2 * t := by
    rw [hlogr, ← hs]
    nlinarith [sq_nonneg t]
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + r by linarith)
  have hu := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 1 + r by linarith)
  unfold boson
  linarith

private theorem boson_continuousOn : ContinuousOn boson (Set.Ioi 0) := by
  have h₁ : ContinuousOn (fun x : ℝ => Real.log (1 + x)) (Set.Ioi 0) :=
    Real.continuousOn_log.comp (by fun_prop) (fun x hx => by
      change 1 + x ≠ 0
      exact (show 0 < 1 + x by linarith [show 0 < x from hx]).ne')
  have h₂ : ContinuousOn Real.log (Set.Ioi 0) :=
    Real.continuousOn_log.mono (fun x hx => (show 0 < x from hx).ne')
  exact ((continuousOn_const.add continuousOn_id).mul h₁).sub (continuousOn_id.mul h₂)

/-- The entropy production series also has a common summable bound away from zero mass. -/
theorem production_series_uniform {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ (i : ModeIndex) (j : ℕ) {x : ℝ}, x₀ ≤ x →
      ‖boson (nThermal d F x i j)‖ ≤ M j := by
  let q := thermalRatio d x₀
  let C := (1 - q)⁻¹
  have hq := thermalRatio_mem d hx₀
  have hC : 0 < C := inv_pos.mpr (sub_pos.mpr hq.2)
  have hqRoot : Real.sqrt q < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hq.1.le hq.2
  have hsum₁ : Summable (fun j : ℕ => ((1 + C) * C) * q ^ (j + 1)) :=
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hq.1.le hq.2)).mul_left _
  have hsum₂ : Summable (fun j : ℕ => (2 * Real.sqrt C) * (Real.sqrt q) ^ (j + 1)) :=
    ((summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (Real.sqrt_nonneg q) hqRoot)).mul_left _
  refine ⟨_, hsum₁.add hsum₂, ?_⟩
  intro i j x hx
  let r := nThermal d F x i j
  have hr : 0 < r := nThermal_pos d F (hx₀.trans_le hx) i j
  have hrc : r ≤ C * q ^ (j + 1) := by
    simpa only [div_eq_mul_inv, mul_comm] using nThermal_geometric d F hx₀ hx i j
  have hrC : r ≤ C := hrc.trans (mul_le_of_le_one_right hC.le (pow_le_one₀ hq.1.le hq.2.le))
  have hsqrtpow (n : ℕ) : Real.sqrt (q ^ n) = (Real.sqrt q) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hq.1.le _), ih, pow_succ]
  have hroot : Real.sqrt r ≤ Real.sqrt C * (Real.sqrt q) ^ (j + 1) := by
    simpa only [Real.sqrt_mul hC.le, hsqrtpow] using Real.sqrt_le_sqrt hrc
  rw [Real.norm_eq_abs, abs_of_pos (boson_pos hr)]
  calc
    _ ≤ (1 + r) * r + 2 * Real.sqrt r := boson_le hr
    _ ≤ (1 + C) * (C * q ^ (j + 1)) + 2 * (Real.sqrt C * (Real.sqrt q) ^ (j + 1)) :=
      add_le_add (mul_le_mul (add_le_add_right hrC 1) hrc hr.le (by positivity))
        (mul_le_mul_of_nonneg_left hroot (by norm_num))
    _ = _ := by ring

theorem production_summable {x : ℝ} (hx : 0 < x) (i : ModeIndex) :
    Summable (fun j : ℕ => boson (nThermal d F x i j)) := by
  obtain ⟨_, hsum, hbound⟩ := production_series_uniform d F hx
  exact hsum.of_norm_bounded (fun j => hbound i j le_rfl)

theorem production_pos {x : ℝ} (hx : 0 < x) : 0 < production d F x := by
  have hpos (i : ModeIndex) (j : ℕ) : 0 < boson (nThermal d F x i j) :=
    boson_pos (nThermal_pos d F hx i j)
  have hsum (i : ModeIndex) : 0 < ∑' j : ℕ, boson (nThermal d F x i j) :=
    (production_summable d F hx i).tsum_pos (fun j => (hpos i j).le) 0 (hpos i 0)
  exact div_pos (Finset.sum_pos (fun i _ => hsum i) ⟨monopole, d.positive.1.1⟩) (tau_pos d)

theorem production_continuousOn : ContinuousOn (production d F) (Set.Ioi 0) := by
  intro x hx
  have hx₀ : 0 < x / 2 := half_pos hx
  obtain ⟨M, hsum, hbound⟩ := production_series_uniform d F hx₀
  have hc : ContinuousOn (production d F) (Set.Ici (x / 2)) := by
    unfold production
    refine (continuousOn_finsetSum _ (fun i _ => ?_)).div_const _
    refine continuousOn_tsum (fun j => boson_continuousOn.comp
      ((nThermal_continuousOn d F i j).mono (fun _ hy => hx₀.trans_le hy))
      (fun _ hy => nThermal_pos d F (hx₀.trans_le hy) i j)) hsum
      (fun j _ hy => hbound i j hy)
  exact (hc.continuousAt (Ici_mem_nhds (half_lt_self hx))).continuousWithinAt

end QG.Scalar.Records
