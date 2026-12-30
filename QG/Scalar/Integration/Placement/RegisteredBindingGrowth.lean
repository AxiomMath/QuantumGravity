import QG.Scalar.Integration.Placement.RegisteredVacancyGrowth
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingReserveGraph

/-! Propagation by the physical binding. The fourth-power block scale
is comparable to the chosen strip, even at either end of a block.
The head lowers the kinetic scale, the adjoint raises it once. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
namespace QG.Scalar.Integration.CutGrowth

open ScalarModel ScalarModel.BH Canonical.BindingRanges
open QG.Scalar.Binding QG.Scalar.Binding.BindingChainAssembly QG.Scalar.Binding.MovingShiftGraph
open QG.Scalar.Binding.GlobalTableSpectrum (floor)
open private mass_pos level_zero_of_head_zero from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private strip_project from QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly
open private strip_zero_or_overlap overlap_bounds fixedRow_band
  from QG.Scalar.BlackHoles.Binding.Vacancies.BindingCompletionGraph
open private first_read assigned_read from QG.Scalar.BlackHoles.Binding.Vacancies.BindingReserveGraph

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b} {n : ℕ}
  {G : FixedCompression.Inputs p x n} (A : Inputs G)

private abbrev W (m : ℕ) := (scale m) ^ (5 / 3 : ℝ)
private abbrev K (p : Body.Calibration b) := p.κ ^ (-8 / 3 : ℝ)

private theorem W_nonneg (m : ℕ) : 0 ≤ W m :=
  Real.rpow_nonneg (by unfold scale; positivity) _

private theorem rows {m : ℕ} (hm : floor n ≤ m) (v : x.H.E) :
    x.F.energy.P (kineticBand c (K p / 4) (2 * K p) (W m)) (G.fixedRow m v) =
      G.fixedRow m v := by
  refine fixedRow_band G hm measurableSet_Icc ?_ v
  intro e he
  change K p * W m / 4 ≤ e ∧ e ≤ 2 * K p * W m at he
  rw [mul_assoc, mul_assoc c.mass (2 * K p)]
  rw [show K p / 4 * W m = K p * W m / 4 by ring]
  exact ⟨mul_le_mul_of_nonneg_left he.1 mass_pos.le, mul_le_mul_of_nonneg_left he.2 mass_pos.le⟩

private theorem first : ShiftGrowth x.F.energy A.first.shift := by
  have hk : 0 < K p := Real.rpow_pos_of_pos p.price.1 _
  let head : HeadBand x (fun j v => A.first.level 0 j v) W :=
    ⟨K p / 4, 2 * K p, by positivity, by linarith, fun j v => by
      rw [first_head A]
      by_cases hj : floor n ≤ j
      · exact rows hj v
      · rw [BindingCopySupport.fixedRow_beforeFloor G (lt_of_not_ge hj), zero_apply, map_zero]⟩
  obtain ⟨lo, hi, hlo, _, hw⟩ := BindingHeadSupport.firstWeight
  refine vacancy_shifts A.first W_nonneg head BindingHeadSupport.firstStrip
    (fun m d v => ⟨BindingVacancyBanks.firstVacancy x m d, first_read A m d v⟩)
    (hi := hi) hlo ?_
  intro m
  by_cases hm : floor n ≤ m
  · exact Or.inr (hw m ((by decide : 1 ≤ 1024).trans ((le_max_left _ _).trans hm)))
  · left
    have h : A.first.level 0 m = 0 :=
      (first_head A m).trans (BindingCopySupport.fixedRow_beforeFloor G (lt_of_not_ge hm))
    exact level_zero_of_head_zero (A.first.chain A.firstIntertwining) m h

private theorem assigned : ShiftGrowth x.F.energy A.assigned.shift := by
  have hm : 0 < c.mass := mass_pos
  refine shifts A.assigned x.F.energy (show 1 ≤ 1 + c.mass from le_add_of_nonneg_right hm.le) ?_
  rintro ⟨m, i⟩
  refine ⟨c.mass * i, c.mass * ((i : ℝ) + 1), by positivity, ?_, ?_⟩
  · rw [Real.rpow_one]
    nlinarith only [mul_nonneg hm.le (mul_nonneg hm.le (Nat.cast_nonneg i))]
  intro d v
  refine PhysicalBindingShiftGraph.vacancy_fixes_energy _ measurableSet_Icc ?_ (assigned_read A m i d v)
  exact fun _ he => ⟨mul_le_mul_of_nonneg_left he.1 hm.le, mul_le_mul_of_nonneg_left he.2.le hm.le⟩

private theorem head : CutGrowth x.F.energy A.head 1 ∧ CutGrowth x.F.energy A.head.adjoint (5/3) := by
  have hc : 0 < c.mass := mass_pos
  have hk : 0 < K p := Real.rpow_pos_of_pos p.price.1 _
  let a := c.mass * min (K p / 4) (1/4)
  let u := c.mass * max (2 * K p) 5
  have ha : 0 < a := mul_pos hc (lt_min (by positivity) (by norm_num))
  have hu : 0 < u := mul_pos hc ((by norm_num : (0 : ℝ) < 5).trans_le (le_max_right _ _))
  refine paired x.F.energy A.head G.fixed (completionData A).project (completionData A).headFixed
    (fun z : ℕ × ℕ => stripProjection G z.1 z.2) (fun z => strip_project z.1 z.2)
    (BindingCompletionGraph.strip_sum G) ha hu.le ?_
  rintro ⟨m, i⟩
  rcases strip_zero_or_overlap G m i with hz | ⟨hm, hi⟩
  · exact Or.inl hz
  have hm' : 1024 ≤ m := (le_max_left 1024 n).trans hm
  have hs : 1 ≤ scale m := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ m))
  have hs₀ := zero_le_one.trans hs
  have hW : scale m ≤ W m := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hs (by norm_num : (1 : ℝ) ≤ 5/3)
  refine Or.inr ⟨scale m, hs₀, ?_, ?_⟩
  · have hI : MeasurableSet (stripWindow i) := measurableSet_Ico
    have hcomm := (FixedCompression.blockSpectral G m hI).eq
    apply ContinuousLinearMap.ext
    intro v
    simp only [stripProjection, ← hcomm, mul_apply_eq_comp]
    exact widen measurableSet_Icc measurableSet_Icc (Icc_subset_Icc
      ((mul_le_mul_of_nonneg_left hW ha.le).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hc.le) (W_nonneg m)))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hc.le) (W_nonneg m)))
      (rows (G := G) hm _)
  · apply ContinuousLinearMap.ext
    intro v
    obtain ⟨w, hw⟩ : (A.head * stripProjection G m i) v ∈ Set.range (A.assigned.level 0 (m, i)) := by
      rw [A.assignedHeadRange]
      exact ⟨v, rfl⟩
    rw [mul_apply_eq_comp, ← hw]
    refine PhysicalBindingShiftGraph.vacancy_fixes_energy _ measurableSet_Icc ?_
      (assigned_read A m i 0 w)
    intro e he
    obtain ⟨hmi, hiu, hil⟩ := overlap_bounds hm' hi
    have hi₁ : 1 ≤ (i : ℝ) := by exact_mod_cast (by omega : 1 ≤ i)
    have h₁ : 1 / 4 * scale m ≤ (i : ℝ) := by linarith
    have h₂ : (i : ℝ) + 1 ≤ 5 * scale m := by linarith
    unfold a u
    rw [mul_assoc, mul_assoc c.mass (max _ _)]
    exact ⟨mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) hs₀).trans (h₁.trans he.1)) hc.le,
      mul_le_mul_of_nonneg_left
        (he.2.le.trans (h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs₀))) hc.le⟩

theorem binding : CompletionGrowth x.F.energy (completionData A) :=
  ⟨(head A).1, (head A).2, first A, assigned A⟩

end QG.Scalar.Integration.CutGrowth
