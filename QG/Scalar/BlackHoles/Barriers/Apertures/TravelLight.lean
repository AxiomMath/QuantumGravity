import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureEvolution
import QG.Scalar.BlackHoles.Barriers.Apertures.LightKernel
import QG.Canonical.BlackHoles.Exterior

/-! Radiated mass and support of the actual optical source. The inactive
part of the partition can contribute near the bottom dyadic block, so
its complementary weight must be retained in the exact identity. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel.BH
open QG.Canonical.Aperture (Family Travel lightSource massRange)

namespace QG.Scalar.Barriers

theorem accepted_nonneg (d : Taper) {ρ : ℝ} (hρ : 0 < ρ) : 0 ≤ accepted d ρ := by
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hρ)
  rw [accepted_rescale d hρ]
  exact Finset.sum_nonneg fun _ hi => mul_nonneg (Nat.cast_nonneg _)
    (integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioi).mono
      fun _ hz => (apertureWeightedChannel_bounds d hi ρ hz).1))

variable {F : Barrier} {E : Family F} {s : Schedule}

theorem label_factors {l : Tag} (hl : QG.Canonical.BH.valid s l) :
    0 < total l ∧ 0 ≤ prompt l ∧ 0 < M l ∧ 0 < K l := by
  have hr : 0 < r l.1 := by unfold r; positivity
  have he : 0 < total l := (show 0 < 0.45 * r l.1 by positivity).trans_le hl.2.1.1
  have hp : prompt l ≤ 1/16 := min_le_right _ _
  exact ⟨he, le_min hl.2.2.1 (by norm_num), mul_pos he (by linarith), Real.sqrt_pos.mpr hr⟩

theorem travel_weight (b : Travel E s) {e : ℝ} (he : 0 < e) :
    b.weightedRate e = fun y =>
      (1-s.lowχ e ^ 2) * accepted (E.design e) (b.density e y) := by
  funext y
  exact ((s.inactive.2.2.2.2 e he.le).mul_right _).tsum_eq

theorem travel_weight_mem (s : Schedule) {e : ℝ} (he : 0 < e) :
    1 - s.lowχ e ^ 2 ∈ Icc (0:ℝ) 1 := by
  refine ⟨?_, sub_le_self _ (sq_nonneg _)⟩
  rw [← (s.inactive.2.2.2.2 e he.le).tsum_eq]
  exact tsum_nonneg fun _ => sq_nonneg _

theorem weightedRate_mass (b : Travel E s) {j : ℕ} (hj : s.floor ≤ j)
    {e : ℝ} (he : e ∈ massRange j)
    (hb : ∀ y ∈ Icc (0:ℝ) 200, b.density e y ∈ Ioo (0.97:ℝ) 1.01) :
    ContinuousOn (b.weightedRate e) (Icc 0 200) ∧
    (∀ y ∈ Icc (0:ℝ) 200, 0 ≤ b.weightedRate e y) ∧
    (∫ y in (0:ℝ)..200, b.weightedRate e y) =
      (1-s.lowχ e ^ 2) * (1-b.density e 200) := by
  have hr : 0 < r j := by unfold r; positivity
  have he₀ : 0 < e := (show 0 < 0.45*r j by positivity).trans_le he.1
  have hm : MapsTo (b.density e) (Icc 0 200) (Ioi 0) :=
    fun _ hy => lt_trans (by norm_num) (hb _ hy).1
  obtain ⟨h₀, hd⟩ := b.evolution j hj e he
  have hc : ContinuousOn (b.density e) (Icc 0 200) :=
    fun _ hy => (hd _ hy).continuousAt.continuousWithinAt
  have ha : ContinuousOn (fun y => accepted (E.design e) (b.density e y)) (Icc 0 200) :=
    (accepted_continuous _).comp hc hm
  rw [travel_weight b he₀]
  refine ⟨continuousOn_const.mul ha, fun y hy =>
    mul_nonneg (travel_weight_mem s he₀).1 (accepted_nonneg _ (hm hy)), ?_⟩
  have ht : (∫ y in (0:ℝ)..200, -accepted (E.design e) (b.density e y)) =
      b.density e 200 - b.density e 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 200)]; exact hd)
      (ha.neg.intervalIntegrable_of_Icc (by norm_num))
  rw [h₀, intervalIntegral.integral_neg] at ht
  rw [intervalIntegral.integral_const_mul]
  rw [neg_eq_iff_eq_neg.mp ht, neg_sub]

/-- All label-dependent premises of the kernel estimate, with the sharper
mass bound coming from the remaining material at time 200. -/
theorem travel_light (b : Travel E s)
    {l : Tag} (hl : QG.Canonical.BH.valid s l)
    (hd : ∀ y ∈ Icc (0:ℝ) 200, b.density (total l) y ∈ Ioo (0.97:ℝ) 1.01) :
    let f := lightSource b (total l) (prompt l)
    (∀ q, 0 ≤ f q) ∧ Integrable f ∧
      (∫ q, f q) ≤ total l / M l - 0.97 ∧
      tsupport f ⊆ Icc (-Real.sqrt (M l)) (200*M l^2 + Real.sqrt (M l)) := by
  obtain ⟨he, hz, hm, _⟩ := label_factors hl
  obtain ⟨hw, hp, hint⟩ := weightedRate_mass b hl.1 hl.2.1 hd
  obtain ⟨hn, hi, hmass, hs⟩ :=
    aperture_lightSource_mass b (e := total l) (z := prompt l) hm (mul_nonneg he.le hz) hw hp
  refine ⟨hn, hi, ?_, hs⟩
  have hw' := travel_weight_mem s he
  have hlast := (hd 200 ⟨by norm_num, le_rfl⟩).1
  have hsmall : (1-s.lowχ (total l)^2)*(1-b.density (total l) 200) ≤ 0.03 :=
    (mul_le_mul_of_nonneg_left (show 1-b.density (total l) 200 ≤ 0.03 by linarith)
      hw'.1).trans (by linarith only [hw'.2])
  have heq : total l * prompt l / M l = total l / M l - 1 := by
    rw [← div_self hm.ne', ← sub_div]
    unfold M
    ring
  rw [hint] at hmass
  exact hmass.trans_le (by change total l * prompt l / M l + _ ≤ _; linarith only [hsmall, heq])

end QG.Scalar.Barriers
