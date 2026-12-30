import QG.Scalar.BlackHoles.Records.Histories.Schedule

/-! Bounds on the physical thermal flow between any two retained dates. -/

noncomputable section
open Set
open scoped NNReal
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- The physical flow decreases on the interval supplied by the schedule. -/
theorem scheduleFlow_antitoneOn : AntitoneOn t.flow (Icc 120 t.endDate) := by
  let I := Icc (120 : ℝ) t.endDate
  have hd (x : ℝ) (hx : x ∈ I) :
      HasDerivWithinAt t.flow (-drift d F (t.flow x)) I x := (t.solution.2.2.2 x hx).2
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (fun x hx => (hd x hx).continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).mono interior_subset)
    (fun x hx => neg_nonpos.mpr
      (drift_pos d F (d.positive.2.2.2.1.1.trans_le
        (t.solution.2.2.2 x (interior_subset hx)).1)).le)

/-- The image of the physical date interval lies in the positive mass range. -/
theorem scheduleFlow_mem_massInterval {M x : ℝ}
    (hM : massLevel d R s₀ / R ≤ M) (hx : x ∈ Icc 120 t.endDate) :
    t.flow x ∈ Icc d.θ M := by
  refine ⟨(t.solution.2.2.2 x hx).1, ?_⟩
  have ha : (120 : ℝ) ∈ Icc 120 t.endDate := ⟨le_rfl, t.solution.1.le⟩
  exact (scheduleFlow_antitoneOn t ha hx hx.1).trans (t.solution.2.1.trans_le hM)

/-- A uniform drift bound on the positive mass range controls the flow
difference, including at the two physical endpoints. -/
theorem scheduleFlow_abs_sub_le {M C a b : ℝ}
    (hM : massLevel d R s₀ / R ≤ M)
    (hC : ∀ x ∈ Icc d.θ M, |drift d F x| ≤ C)
    (ha : a ∈ Icc 120 t.endDate) (hb : b ∈ Icc 120 t.endDate) :
    |t.flow b - t.flow a| ≤ C * |b - a| := by
  simp only [← Real.norm_eq_abs]
  exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (t.solution.2.2.2 x hx).2)
    (fun x hx => by
      simpa only [norm_neg, Real.norm_eq_abs] using hC (t.flow x) (scheduleFlow_mem_massInterval t hM hx))
    ha hb

/-- For fixed mesh, barrier and upper mass, the flow constant is independent
of the initial level, scale, schedule, and physical dates. -/
theorem scheduleFlow_uniform_bound {M : ℝ} (hM : d.θ ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc d.θ M, |drift d F x| ≤ C := by
  have hθ : 0 < d.θ := d.positive.2.2.2.1.1
  have hcont := (drift_continuousOn d F).mono
    (show Icc d.θ M ⊆ Ioi (0 : ℝ) from fun _ hx => hθ.trans_le hx.1)
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc d.θ M).Nonempty from ⟨d.θ, le_rfl, hM⟩) hcont
  refine ⟨drift d F x, drift_pos d F (hθ.trans_le hx.1), fun y hy => ?_⟩
  rw [abs_of_pos (drift_pos d F (hθ.trans_le hy.1))]
  exact hmax hy

/-- Freezing the drift at the left endpoint gives a quadratic local Euler
remainder on the physical time interval. -/
theorem scheduleFlow_euler_remainder_le {M C a b : ℝ} {L : ℝ≥0}
    (hM : massLevel d R s₀ / R ≤ M)
    (hC : ∀ x ∈ Icc d.θ M, |drift d F x| ≤ C)
    (hL : LipschitzOnWith L (drift d F) (Icc d.θ M))
    (ha : a ∈ Icc 120 t.endDate) (hb : b ∈ Icc 120 t.endDate) (hab : a ≤ b) :
    |t.flow b - t.flow a + (b - a) * drift d F (t.flow a)| ≤
      ((L : ℝ) * C) * (b - a) ^ 2 := by
  let g := fun x => t.flow x + (x - a) * drift d F (t.flow a)
  have hsub : Icc a b ⊆ Icc (120 : ℝ) t.endDate := fun _ hx =>
    ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
  have hd (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivWithinAt g (-drift d F (t.flow x) + drift d F (t.flow a)) (Icc a b) x := by
    have hpart := ((hasDerivAt_id x).sub_const a).mul_const (drift d F (t.flow a))
    simpa only [g, Pi.add_def, id_eq, one_mul] using
      ((t.solution.2.2.2 x (hsub hx)).2.mono hsub).add hpart.hasDerivWithinAt
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC _ (scheduleFlow_mem_massInterval t hM ha))
  have hbound (x : ℝ) (hx : x ∈ Icc a b) :
      ‖-drift d F (t.flow x) + drift d F (t.flow a)‖ ≤ (L : ℝ) * C * (b - a) := by
    have hdh := hL.dist_le_mul _ (scheduleFlow_mem_massInterval t hM ha)
      _ (scheduleFlow_mem_massInterval t hM (hsub hx))
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (t.flow a) (t.flow x)] at hdh
    rw [Real.norm_eq_abs, neg_add_eq_sub]
    refine hdh.trans ?_
    have hf := scheduleFlow_abs_sub_le t hM hC ha (hsub hx)
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at hf
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hf.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 _) hC₀)) L.coe_nonneg
  have he := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at he
  calc
    _ = |g b - g a| := by
      congr 1
      simp only [g, sub_self, zero_mul, add_zero]
      ring
    _ ≤ (L : ℝ) * C * (b - a) * (b - a) := he
    _ = _ := by ring

end QG.Scalar.Records
