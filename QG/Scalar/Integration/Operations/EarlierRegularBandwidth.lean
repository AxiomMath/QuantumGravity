import QG.Scalar.Integration.Operations.RegisteredBaseClock
import QG.Scalar.Integration.Operations.ScheduledReferenceActivation
import QG.Scalar.Geometry.Radial.Mesh.RadialNativeMesh

/-! Volume IV, `sp:IV:stress:sec:fast`. The earlier bandwidth uses its own dyadic plateaux
and is fixed before the later clock starts are chosen. -/

noncomputable section

open Filter

namespace QG.Scalar.Integration

open ScalarModel hiding sq
open ScalarModel.BH
open private radialDyad_tendsto StageSchedule.dyadicDepth_eventually
  from QG.Scalar.Integration.Operations.DyadicClockMesh
open private depth_four_le from QG.Scalar.Integration.Operations.ScheduledReferenceActivation
open private active_index_le_add_four from QG.Scalar.Geometry.Radial.Mesh.RadialActivationDates

variable {A : ScheduleInputs} (S : StageSchedule A)

private theorem bandwidth_floor (q : ℕ) (hq : 10 ≤ q) :
    100 + (q + 1) ^ 2 ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q _ ih =>
    rw [pow_succ 2 q]
    nlinarith

/-- An explicit initial aperture followed by the undisturbed integer
bandwidth of the regular symbol. -/
def StageSchedule.regularBand (j : ℕ) : ℝ :=
  max (registeredClockGrowth j) ((2 : ℝ) ^ (j / S.dyadicDepth j))

private theorem StageSchedule.depth_square_le :
    ∀ᶠ j in atTop, 10 ≤ S.dyadicDepth j ∧ S.dyadicDepth j ^ 2 ≤ j := by
  filter_upwards [StageSchedule.dyadicDepth_eventually S, radialDyad_tendsto.eventually S.indexEventually,
    (S.indexTop.comp radialDyad_tendsto).eventually_ge_atTop 10] with j hDepth h hTen
  rw [hDepth]
  refine ⟨hTen, ?_⟩
  let m := S.index (r j)
  have h₂ : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m from le_trans (by decide) hTen)
  have hCap : (2 : ℝ) ≤ r j ^ ScheduleInputs.exponent m := h₂.trans h.2.2.2.2
  have hp : (2 : ℝ) ^ ((m + 16)^2) ≤ r j := by
    refine (pow_le_pow_left₀ (by norm_num) hCap ((m + 16)^2)).trans_eq ?_
    rw [← Real.rpow_mul_natCast (by unfold r; positivity)]
    push_cast
    rw [ScheduleInputs.exponent, one_div, inv_mul_cancel₀ (by positivity), Real.rpow_one]
  have hh := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hp
  change m ^ 2 ≤ j
  exact (Nat.pow_le_pow_left (Nat.le_add_right m 16) 2).trans hh

theorem StageSchedule.regularBand_eventually :
    ∀ᶠ j in atTop, S.regularBand j = (2 : ℝ) ^ (j / S.dyadicDepth j) := by
  filter_upwards [S.depth_square_le] with j h
  let m := S.dyadicDepth j
  let q := j / m
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 10) h.1
  have hmq : m ≤ q := (Nat.le_div_iff_mul_le hm).mpr (by simpa only [sq] using h.2)
  have hj : j < (q + 1) * m := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self q)
  have hb : 100 + j ≤ 2 ^ q := by
    apply le_trans _ (bandwidth_floor q (h.1.trans hmq))
    exact Nat.add_le_add_left (hj.le.trans (by rw [sq]; exact Nat.mul_le_mul_left _ (by omega))) _
  apply max_eq_right
  unfold registeredClockGrowth
  exact_mod_cast hb

theorem StageSchedule.regularBand_aperture (j : ℕ) :
    1 + Real.log (r j) ≤ S.regularBand j :=
  (registeredClockGrowth_aperture j).trans (le_max_left _ _)

theorem StageSchedule.regularBand_slow :
    Tendsto S.regularBand atTop atTop ∧ subpower atTop r S.regularBand 0 ∧
      ∀ j, 0 < S.regularBand j := by
  have hpos (j : ℕ) : 0 < S.regularBand j :=
    (registeredClockGrowth_slow.2.2 j).trans_le (le_max_left _ _)
  refine ⟨tendsto_atTop_mono (fun _ => le_max_left _ _) registeredClockGrowth_slow.1, ?_, hpos⟩
  intro ε hε
  filter_upwards [S.regularBand_eventually,
    S.dyadicDepth_spec.1.eventually_ge_atTop ε⁻¹] with j he hεm
  have hm : 0 < (S.dyadicDepth j : ℝ) := S.dyadicDepth_spec.2.2 j
  have hq : ((j / S.dyadicDepth j : ℕ) : ℝ) ≤ (j : ℝ) / S.dyadicDepth j :=
    (le_div_iff₀ hm).mpr (by exact_mod_cast Nat.div_mul_le_self j (S.dyadicDepth j))
  have hi : (S.dyadicDepth j : ℝ)⁻¹ ≤ ε := (inv_le_comm₀ hm hε).mpr hεm
  rw [abs_of_pos (hpos j), he, zero_add, r, ← Real.rpow_natCast,
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact hq.trans (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hi (by positivity))

private theorem bandIndex_nearby {j k m n : ℕ}
    (hj : j ≤ k + 4) (hm : 10 ≤ m) (hn : 10 ≤ n) (hnk : n ^ 2 ≤ k)
    (hstep : n ≤ m + 1) : j / m ≤ (k / n) * 3 := by
  have hm' : 0 < m := by omega
  have hn' : 0 < n := by omega
  let q := k / n
  have hq : n ≤ q := (Nat.le_div_iff_mul_le hn').mpr (by rwa [← sq])
  have hk : k < (q + 1) * n := (Nat.div_lt_iff_lt_mul hn').mp (Nat.lt_succ_self q)
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul hm').mpr
  change j < (q * 3 + 1) * m
  have h₁ := Nat.mul_le_mul_left (q + 1) hstep
  nlinarith [Nat.mul_le_mul_left q hm]

/-- The two sides of a bandwidth jump obey the cubic comparison on
the enlarged active windows of the same real radius. -/
theorem StageSchedule.regularBand_active (p : ℕ → ℕ) (hStart : ∀ n, S.start n = r (p n))
    (hGap : ∀ n, p n + 12 ≤ p (n + 1)) :
    ∀ᶠ R : ℝ in atTop, ∀ j, active R j → ∀ k, active R k →
      S.regularBand j ≤ (S.regularBand k) ^ 3 := by
  have hMono : Monotone S.dyadicDepth := by
    apply monotone_nat_of_le_succ
    intro j
    rcases (S.dyadicDepth_spacing p hStart hGap).1 j with h | h <;> omega
  have h := S.dyadicDepth_spacing p hStart hGap
  have hLarge := QG.Scalar.Geometry.eventually_active_stage_of_eventually
    ((S.regularBand_eventually.and S.depth_square_le).mono fun j hj _ _ => hj)
  filter_upwards [hLarge] with R hR j hj k hk
  obtain ⟨hj', hm, _⟩ := hR j hj
  obtain ⟨hk', hn, hnk⟩ := hR k hk
  have hs := (hMono (active_index_le_add_four hj hk)).trans (depth_four_le h.1 h.2 j)
  rw [hj', hk', ← pow_mul]
  exact pow_le_pow_right₀ (by norm_num)
    (bandIndex_nearby (active_index_le_add_four hk hj) hm hn hnk hs)

end QG.Scalar.Integration
