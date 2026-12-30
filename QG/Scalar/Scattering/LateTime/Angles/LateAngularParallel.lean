import QG.Scalar.Scattering.LateTime.Groups.LateGroupLine

/-! Parallel angular secants for a regular grouped phase. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

private theorem norm_parallelogram_bound (x a b : Space3) {ε : ℝ}
    (hε : 0 < ε) (hx : ε ≤ ‖x‖) :
    |(‖x‖ - ‖x-a‖) - (‖x-b‖ - ‖x-b-a‖)| ≤ 4*‖a‖*‖b‖/ε := by
  let f := ‖x‖ - ‖x-a‖
  let g := ‖x-b‖ - ‖x-b-a‖
  let s := ‖x‖ + ‖x-a‖
  let t := ‖x-b‖ + ‖x-b-a‖
  have hs : ε ≤ s := hx.trans (le_add_of_nonneg_right (norm_nonneg _))
  have hg : |g| ≤ ‖a‖ := by
    simpa only [g, sub_sub_cancel] using abs_norm_sub_norm_le (x-b) (x-b-a)
  have hts : |t-s| ≤ 2*‖b‖ := by
    have h₁ : |‖x-b‖ - ‖x‖| ≤ ‖b‖ := by
      simpa only [sub_sub_cancel, abs_sub_comm] using abs_norm_sub_norm_le x (x-b)
    have h₂ : |‖x-b-a‖ - ‖x-a‖| ≤ ‖b‖ := by
      rw [show x-b-a = (x-a)-b by abel]
      simpa only [sub_sub_cancel, abs_sub_comm] using abs_norm_sub_norm_le (x-a) (x-a-b)
    change |‖x-b‖ + ‖x-b-a‖ - (‖x‖ + ‖x-a‖)| ≤ _
    rw [show ‖x-b‖ + ‖x-b-a‖ - (‖x‖ + ‖x-a‖) =
      (‖x-b‖ - ‖x‖) + (‖x-b-a‖ - ‖x-a‖) by ring, two_mul]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
  have hsq : ‖x‖^2 - ‖x-a‖^2 - (‖x-b‖^2 - ‖x-b-a‖^2) = 2*⟪b,a⟫_ℝ := by
    rw [norm_sub_sq_real x a, norm_sub_sq_real (x-b) a, inner_sub_left]
    ring
  have hprod : (f-g)*s = 2*⟪b,a⟫_ℝ + g*(t-s) := by
    calc
      _ = (‖x‖^2 - ‖x-a‖^2 - (‖x-b‖^2 - ‖x-b-a‖^2)) + g*(t-s) := by
        dsimp only [f, g, s, t]
        ring
      _ = _ := by rw [hsq]
  change |f-g| ≤ _
  apply (le_div_iff₀ hε).mpr
  calc
    |f-g| * ε ≤ |f-g| * s := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    _ = |(f-g)*s| := by rw [abs_mul, abs_of_nonneg (hε.le.trans hs)]
    _ ≤ |2*⟪b,a⟫_ℝ| + |g*(t-s)| := by rw [hprod]; exact abs_add_le _ _
    _ ≤ 2*(‖b‖*‖a‖) + ‖a‖*(2*‖b‖) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num))
        (mul_le_mul hg hts (abs_nonneg _) (norm_nonneg _))
    _ = _ := by ring

private theorem norm_parallel_bound (x y x' y' : Space3) {ε : ℝ}
    (hε : 0 < ε) (hx : ε ≤ ‖x‖) :
    |(‖x‖-‖y‖) - (‖x'‖-‖y'‖)| ≤
      4*‖x-y‖*‖y-y'‖/ε + ‖(x-y)-(x'-y')‖ := by
  have h := norm_parallelogram_bound x (x-y) (y-y') hε hx
  rw [sub_sub_cancel, show x-(y-y')-(x-y) = y' by abel] at h
  have h' := abs_norm_sub_norm_le (x-(y-y')) x'
  rw [show x-(y-y')-x' = (x-y)-(x'-y') by abel] at h'
  rw [show (‖x‖-‖y‖) - (‖x'‖-‖y'‖) =
    ((‖x‖-‖y‖) - (‖x-(y-y')‖-‖y'‖)) + (‖x-(y-y')‖-‖x'‖) by ring]
  exact (abs_add_le _ _).trans (add_le_add h h')

private theorem group_vector_sub {r : ℕ} (B : Finset (Fin r)) (u v : Shell r) :
    lateGroupVector B (u-v) = lateGroupVector B u - lateGroupVector B v := by
  simp [lateGroupVector, Finset.sum_sub_distrib]

private theorem group_vector_bound {r : ℕ} (B : Finset (Fin r)) (u : Shell r) :
    ‖lateGroupVector B u‖ ≤ (r : ℝ)*‖u‖ := by
  have hcard : (B.card : ℝ) ≤ r := by
    exact_mod_cast (by simpa only [Fintype.card_fin] using B.card_le_univ : B.card ≤ r)
  calc
    _ ≤ ∑ i ∈ B, ‖u i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ B, ‖u‖ := Finset.sum_le_sum fun i _ => norm_le_pi_norm u i
    _ = (B.card : ℝ)*‖u‖ := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (norm_nonneg _)

theorem late_angular_parallel (r : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ {ε ρ R : ℝ} {π : SignedPhasePartition r} {u v u' v' : Shell r},
      ε ∈ Ioc (0:ℝ) 1 → 0 ≤ ρ → 0 ≤ R → FieldMany π → LateGroupRegular ε u →
      ‖u-v‖ ≤ ρ → ‖v-v'‖ ≤ R → ‖(u-v)-(u'-v')‖ ≤ ρ*R →
      |(lateGroupFrequency π u - lateGroupFrequency π v) -
        (lateGroupFrequency π u' - lateGroupFrequency π v')| ≤ C/ε*ρ*R := by
  let N := (Fintype.card (Finset (Fin r) × Bool) : ℝ)
  let B := 4*(r : ℝ)^2 + r
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨1 + N*B, le_add_of_nonneg_right (mul_nonneg hN hB), ?_⟩
  intro ε ρ R π u v u' v' hε hρ hR hπ hu huv hv hdiff
  obtain ⟨_, hBlocks, _, _⟩ := hπ
  have hcard : (π.card : ℝ) ≤ N := by
    dsimp only [N]
    exact_mod_cast π.card_le_univ
  have hlinear : (r : ℝ)*(ρ*R) ≤ (r : ℝ)*(ρ*R)/ε :=
    (le_div_iff₀ hε.1).mpr (mul_le_of_le_one_right (by positivity) hε.2)
  have hblock (A : Finset (Fin r) × Bool) (hA : A ∈ π) :
      |(‖lateGroupVector A.1 u‖ - ‖lateGroupVector A.1 v‖) -
        (‖lateGroupVector A.1 u'‖ - ‖lateGroupVector A.1 v'‖)| ≤ B/ε*ρ*R := by
    have h := norm_parallel_bound (lateGroupVector A.1 u) (lateGroupVector A.1 v)
      (lateGroupVector A.1 u') (lateGroupVector A.1 v') hε.1 (hu.1 _ (hBlocks.1.1 A hA))
    simp only [← group_vector_sub] at h
    have ha := (group_vector_bound A.1 (u-v)).trans (mul_le_mul_of_nonneg_left huv (by positivity))
    have hb := (group_vector_bound A.1 (v-v')).trans (mul_le_mul_of_nonneg_left hv (by positivity))
    have hd := (group_vector_bound A.1 ((u-v)-(u'-v'))).trans
      (mul_le_mul_of_nonneg_left hdiff (by positivity))
    refine h.trans ?_
    calc
      _ ≤ 4*((r : ℝ)*ρ)*((r : ℝ)*R)/ε + (r : ℝ)*(ρ*R) :=
        add_le_add (div_le_div_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hb (norm_nonneg _) (by positivity))
          hε.1.le) hd
      _ ≤ 4*((r : ℝ)*ρ)*((r : ℝ)*R)/ε + (r : ℝ)*(ρ*R)/ε := add_le_add le_rfl hlinear
      _ = _ := by dsimp only [B]; ring
  unfold lateGroupFrequency
  simp only [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ A ∈ π, |(‖lateGroupVector A.1 u‖ - ‖lateGroupVector A.1 v‖) -
        (‖lateGroupVector A.1 u'‖ - ‖lateGroupVector A.1 v'‖)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _A ∈ π, B/ε*ρ*R := Finset.sum_le_sum hblock
    _ = (π.card : ℝ)*(B/ε*ρ*R) := by simp [nsmul_eq_mul]
    _ ≤ N*(B/ε*ρ*R) := mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (mul_nonneg (div_nonneg hB hε.1.le) hρ) hR)
    _ = (N*B)/ε*ρ*R := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hε.1.le) hρ) hR

end QG.Scalar.Scattering
