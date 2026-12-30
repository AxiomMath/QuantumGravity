import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureStages
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureFade

/-! Smooth opening of the new multiplets and eventual angular exhaustion. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.Aperture (massRange)
open scoped Classical Topology

namespace QG.Scalar.Barriers

def apertureTurn (c : ℝ) (i : Multiplet) : ℝ :=
  if validMode i.1 i.2 then
    match i.2 with
    | 0 => Real.pi / 2
    | n + 1 => (Real.pi / 2) *
        apertureStep (Real.log (apertureJoin n)) (Real.log (apertureStart (n + 1))) (Real.log c)
  else 0

private theorem apertureTurn_zero_degree {c : ℝ} {i : Multiplet}
    (hv : validMode i.1 i.2) (hd : i.2 = 0) : apertureTurn c i = Real.pi / 2 := by
  rw [apertureTurn, ite_eq_left hv, hd]

private theorem apertureTurn_succ_degree {c : ℝ} {i : Multiplet} {n : ℕ}
    (hv : validMode i.1 i.2) (hd : i.2 = n + 1) :
    apertureTurn c i = (Real.pi / 2) *
      apertureStep (Real.log (apertureJoin n)) (Real.log (apertureStart (n + 1))) (Real.log c) := by
  rw [apertureTurn, ite_eq_left hv, hd]

private theorem apertureTurn_step (n : ℕ) :
    step (apertureStep (Real.log (apertureJoin n)) (Real.log (apertureStart (n + 1))))
      (Real.log (apertureJoin n)) (Real.log (apertureStart (n + 1))) :=
  apertureStep_spec (Real.log_lt_log (apertureJoin_pos n) (apertureDates_ordered n).2.2)

theorem apertureTurn_spec (c : ℝ) (i : Multiplet) :
    apertureTurn c i ∈ Icc 0 (Real.pi / 2) ∧ (i ∉ apertureList c → apertureTurn c i = 0) := by
  have hpi : 0 ≤ Real.pi / 2 := by positivity
  by_cases hv : validMode i.1 i.2
  · cases hd : i.2 with
    | zero =>
        rw [apertureTurn_zero_degree hv hd]
        refine ⟨⟨hpi, le_rfl⟩, fun hi => (hi (mem_apertureLists.mpr ⟨hv, ?_⟩)).elim⟩
        simp only [hd, Nat.zero_le]
    | succ n =>
        rw [apertureTurn_succ_degree hv hd]
        refine ⟨⟨mul_nonneg hpi (Real.smoothTransition.nonneg _), ?_⟩, ?_⟩
        · exact mul_le_of_le_one_right hpi (Real.smoothTransition.le_one _)
        · intro hi
          have hp : 0 < i.2 := hd.symm ▸ Nat.succ_pos n
          have hlog : Real.log c ≤ Real.log (apertureJoin n) := by
            rw [apertureJoin, Real.log_exp]
            have hn := fun h => hi ((mem_apertureList_of_pos_degree hp).mpr ⟨hv, h⟩)
            push_cast [hd] at hn
            exact (lt_of_not_ge hn).le
          rw [(apertureTurn_step n).2.2.2.1 _ hlog, mul_zero]
  · simp only [apertureTurn, ite_eq_right hv, mem_Icc, le_refl, hpi, and_self, implies_true]

theorem apertureTurn_full {c : ℝ} {i : Multiplet} (hv : validMode i.1 i.2)
    (hc : apertureStart i.2 ≤ c) : apertureTurn c i = Real.pi / 2 := by
  cases hd : i.2 with
  | zero => exact apertureTurn_zero_degree hv hd
  | succ n =>
      rw [apertureTurn_succ_degree hv hd]
      rw [hd] at hc
      rw [(apertureTurn_step n).2.2.2.2 _ (Real.log_le_log (apertureStart_pos _) hc), mul_one]

theorem apertureStart_monotone : Monotone apertureStart := by
  intro m n hmn
  rw [apertureStart, apertureStart, Real.exp_le_exp]
  gcongr

theorem apertureStages_after (n : ℕ) (c : ℝ)
    (hc : c ∈ Ico (apertureJoin n) (apertureStart (n + 1))) :
    apertureList c = apertureLists (n + 1) ∧
      ∀ i ∈ apertureLists n, apertureTurn c i = Real.pi / 2 := by
  refine ⟨apertureList_after n c hc, ?_⟩
  intro i hi
  obtain ⟨hv, hd⟩ := mem_apertureLists.mp hi
  exact apertureTurn_full hv
    ((apertureStart_monotone hd).trans ((apertureDates_ordered n).2.1.le.trans hc.1))

theorem apertureStages_introduce (n : ℕ) (i : Multiplet)
    (hi : i ∈ apertureLists (n + 1) \ apertureLists n) :
    step (fun x => (2 / Real.pi) * apertureTurn (Real.exp x) i)
      (Real.log (apertureJoin n)) (Real.log (apertureStart (n + 1))) := by
  obtain ⟨hn, ho⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨hv, hd⟩ := mem_apertureLists.mp hn
  have hdegree : i.2 = n + 1 := by
    have hlt : n < i.2 := lt_of_not_ge (fun h => ho (mem_apertureLists.mpr ⟨hv, h⟩))
    exact le_antisymm hd hlt
  have hscale : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
  have hf : (fun x => (2 / Real.pi) * apertureTurn (Real.exp x) i) =
      apertureStep (Real.log (apertureJoin n)) (Real.log (apertureStart (n + 1))) := by
    funext x
    rw [apertureTurn_succ_degree hv hdegree, Real.log_exp, ← mul_assoc, hscale, one_mul]
  rw [hf]
  exact apertureTurn_step n

theorem apertureTurn_smooth (n : ℕ) (i : Multiplet) :
    ContDiff ℝ n (fun x => apertureTurn (Real.exp x) i) := by
  by_cases hv : validMode i.1 i.2
  · cases hd : i.2 with
    | zero =>
        simp only [apertureTurn_zero_degree hv hd]
        exact contDiff_const
    | succ k =>
        simp only [apertureTurn_succ_degree hv hd, Real.log_exp]
        exact contDiff_const.mul ((apertureTurn_step k).2.1 n)
  · simp only [apertureTurn, ite_eq_right hv]
    exact contDiff_const

theorem apertureTurn_exhaustion (i : Multiplet) (hv : validMode i.1 i.2) :
    ∀ᶠ c in atTop, i ∈ apertureList c ∧ apertureTurn c i = Real.pi / 2 := by
  filter_upwards [eventually_ge_atTop (apertureStart i.2)] with c hc
  refine ⟨?_, apertureTurn_full hv hc⟩
  cases hd : i.2 with
  | zero => exact mem_apertureLists.mpr ⟨hv, hd.symm ▸ Nat.zero_le _⟩
  | succ n =>
      have hl := Real.log_le_log (apertureStart_pos _) hc
      rw [apertureStart, Real.log_exp] at hl
      apply (mem_apertureList_of_pos_degree (hd.symm ▸ Nat.succ_pos n)).mpr
      refine ⟨hv, ?_⟩
      nlinarith [Nat.cast_nonneg (α := ℝ) i.2]

/-- The angular margin holds eventually, uniformly over each full dyadic mass interval. -/
theorem aperture_angular_margins :
    ∀ᶠ j : ℕ in atTop, ∀ c ∈ massRange j,
      spin monopole ∈ apertureList c ∧
        ∀ i ∈ apertureList c, (i.2 : ℝ) < Real.sqrt (Real.log (r j)) := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hl := Real.tendsto_log_atTop.comp hr
  filter_upwards [hl.eventually_ge_atTop 1] with j hj
  change 1 ≤ Real.log (r j) at hj
  intro c hc
  refine ⟨apertureList_monopole c, ?_⟩
  intro i hi
  have hr₀ : 0 < r j := by unfold r; positivity
  have hc₀ : 0 < c := (show 0 < 0.45 * r j by positivity).trans_le hc.1
  have hb := Real.log_le_log hc₀ hc.2
  rw [Real.log_mul (by norm_num) hr₀.ne'] at hb
  have hconst := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2.1)
  have hlog : (Real.log c - 1) / 4 < Real.log (r j) := by linarith
  exact (mem_apertureList.mp hi).2.trans_lt
    ((Real.sqrt_lt_sqrt_iff_of_pos (by linarith)).mpr hlog)

end QG.Scalar.Barriers
