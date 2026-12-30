import QG.Canonical.BlackHoles.ClockMargins
import QG.Canonical.BlackHoles.FractionSymbol

/-! The fixed-width enlargement of the active dyads still moves to infinity.
The adjacent schedule-height bound controls the activation date there. -/

noncomputable section
open Filter Set
namespace QG.Scalar.Geometry.NeighbouringActivation
open ScalarModel ScalarModel.BH
open QG.Canonical.ClockMargins

private theorem radius_mono : Monotone r :=
  fun _ _ h => pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h

private theorem radius_add (j k : ℕ) : r (j+k) = r j * r k := pow_add 2 j k

private theorem radius_pos (j : ℕ) : 0 < r j := by unfold r; positivity

theorem neighbouring_radius {width j : ℕ} {R : ℝ} (hj : neighbouring width R j) :
    R / (4*r width) ≤ r j ∧ r j ≤ (4*r width)*R := by
  obtain ⟨k, hk, hjk, hkj⟩ := hj
  have h₁ := hk.1.trans (radius_mono hkj)
  have h₂ := (radius_mono hjk).trans_eq (radius_add k width)
  rw [radius_add j width] at h₁
  have hpos := radius_pos width
  constructor
  · rw [div_le_iff₀ (by positivity)]
    linarith only [h₁]
  · calc
      r j ≤ r k * r width := h₂
      _ ≤ (4*R)*r width := mul_le_mul_of_nonneg_right hk.2 hpos.le
      _ = (4*r width)*R := by ring

theorem eventually_neighbouring_stage {P : ℕ → Prop} (hP : ∀ᶠ j in atTop, P j)
    (width : ℕ) : ∀ᶠ R : ℝ in atTop, ∀ j, neighbouring width R j → P j := by
  obtain ⟨start, hstart⟩ := eventually_atTop.1 hP
  filter_upwards [eventually_gt_atTop ((4*r width)*r start)] with R hR j hj
  apply hstart j
  by_contra! h
  have hr := (neighbouring_radius hj).1.trans (radius_mono h.le)
  rw [div_le_iff₀ (show 0 < 4*r width by positivity [radius_pos width])] at hr
  linarith only [hR, hr]

private theorem height_pos (s : Schedule) (j : ℕ) : 0 < s.h j :=
  (s.slow s.h (by simp)).2.2 j

private theorem height_step (s : Schedule) (j : ℕ) :
    s.h j ≤ s.h (j+1) ∧ s.h (j+1) ≤ 1.02 * s.h j :=
  ⟨by simpa using (le_div_iff₀ (height_pos s j)).1 (s.adjacent j).1,
    (div_le_iff₀ (height_pos s j)).1 (s.adjacent j).2⟩

private theorem height_mono (s : Schedule) : Monotone s.h :=
  monotone_nat_of_le_succ fun j => (height_step s j).1

private theorem height_add_upper (s : Schedule) (k width : ℕ) :
    s.h (k+width) ≤ (1.02 : ℝ)^width * s.h k := by
  induction width with
  | zero => simp
  | succ width ih =>
      calc
        s.h (k + (width + 1)) ≤ 1.02 * s.h (k + width) := (height_step s _).2
        _ ≤ 1.02 * ((1.02 : ℝ)^width * s.h k) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1.02 : ℝ)^(width+1) * s.h k := by rw [pow_succ]; ring

private theorem active_finite (R : ℝ) : {j | active R j}.Finite := by
  have ht : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually_gt_atTop (4*R))
  refine (finite_Iio N).subset ?_
  intro j hj
  change j < N
  apply not_le.mp
  intro h
  exact (not_lt_of_ge (show r j ≤ 4*R from hj.2)) (hN j h)

/-- The activation date controls the stage height uniformly over the entire
fixed-width neighbouring list. -/
theorem neighbouring_height_le_activation {R : ℝ} (hR : 0 < R) (s : Schedule)
    {width j : ℕ} (hj : neighbouring width R j) :
    100 * R * s.h j ≤ (1.02 : ℝ)^width * activation s R := by
  obtain ⟨k, hk, hjk, _⟩ := hj
  have hkSup : s.h k ≤ sSup (s.h '' {j | active R j}) :=
    le_csSup ((active_finite R).image s.h).bddAbove ⟨k, hk, rfl⟩
  have hp : 0 ≤ (1.02 : ℝ)^width := pow_nonneg (by norm_num) _
  have height : s.h j ≤ (1.02 : ℝ)^width * sSup (s.h '' {j | active R j}) :=
    ((height_mono s hjk).trans (height_add_upper s k width)).trans
      (mul_le_mul_of_nonneg_left hkSup hp)
  calc
    _ ≤ 100 * R * ((1.02 : ℝ)^width * sSup (s.h '' {j | active R j})) :=
      mul_le_mul_of_nonneg_left height (by positivity)
    _ = _ := by unfold activation; ring

/-- The last plateau time of a neighbouring stage is bounded by the
actual activation date, with an explicit factor for the chosen width. -/
theorem neighbouring_plateau_end_le {R : ℝ} (hR : 0 < R) (s : Schedule)
    {width j : ℕ} (hj : neighbouring width R j) :
    14*r j*s.h j ≤ ((56/100 : ℝ) * r width * (1.02 : ℝ)^width) * activation s R := by
  have hr := (neighbouring_radius hj).2
  have hh := neighbouring_height_le_activation hR s hj
  calc
    14*r j*s.h j ≤ (14*((4*r width)*R))*s.h j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by norm_num))
        (height_pos s j).le
    _ = ((56/100 : ℝ)*r width) * (100*R*s.h j) := by ring
    _ ≤ ((56/100 : ℝ)*r width) * ((1.02 : ℝ)^width * activation s R) :=
      mul_le_mul_of_nonneg_left hh (by positivity [radius_pos width])
    _ = _ := by ring

/-- Both dates and their intervening plateau interval for adjacent stages
fit inside the existing outer activation interval. -/
theorem adjacent_plateauTimes_subset {R : ℝ} (hR : 0 < R) (s : Schedule)
    {j k : ℕ} (hj : neighbouring 1 R j) (hk : neighbouring 1 R k) :
    plateauTimes s j k ⊆ Set.Icc 0 (2 * activation s R) := by
  have hjUp := neighbouring_plateau_end_le hR s hj
  have hkUp := neighbouring_plateau_end_le hR s hk
  norm_num [show r 1 = 2 by norm_num [r]] at hjUp hkUp
  have hEndpoint (i : ℕ) : 0 ≤ QG.Canonical.BH.endpoint s i ∧
      QG.Canonical.BH.endpoint s i ≤ 14*r i*s.h i := by
    unfold QG.Canonical.BH.endpoint
    constructor
    · positivity [radius_pos i, height_pos s i]
    · nlinarith only [mul_nonneg (radius_pos i).le (height_pos s i).le]
  have hAct : 0 ≤ activation s R := by
    have hp : 0 ≤ 14*r j*s.h j := by positivity [radius_pos j, height_pos s j]
    linarith only [hp, hjUp]
  have hjEnd : 14*r j*s.h j ≤ 2 * activation s R := by linarith only [hjUp, hAct]
  have hkEnd : 14*r k*s.h k ≤ 2 * activation s R := by linarith only [hkUp, hAct]
  have hjE : QG.Canonical.BH.endpoint s j ∈ Set.Icc 0 (2 * activation s R) :=
    ⟨(hEndpoint j).1, (hEndpoint j).2.trans hjEnd⟩
  have hkE : QG.Canonical.BH.endpoint s k ∈ Set.Icc 0 (2 * activation s R) :=
    ⟨(hEndpoint k).1, (hEndpoint k).2.trans hkEnd⟩
  intro t ht
  rcases ht with ht | ht
  · exact Set.uIcc_subset_Icc hjE hkE ht
  · exact ⟨hjE.1.trans ht.1, ht.2.trans hjEnd⟩

open QG.Canonical.BH.FractionSymbol in
private def emptyTubeStage {s : Schedule} {j : ℕ} (S : Stage s j) : Stage s j :=
  { S with tube := ∅, localSymbol := fun _ => 0 }

open QG.Canonical.BH.FractionSymbol in
private theorem emptyTubeStage_valid {s : Schedule} {j : ℕ} (S : Stage s j) :
    (emptyTubeStage S).valid :=
  ⟨fun _ _ => rfl, 1, zero_lt_one, 1, zero_lt_one,
    fun z hz => False.elim (Set.notMem_empty z hz)⟩

open QG.Canonical.BH.FractionSymbol in
/-- Complete the finite initial prefix with empty tubes. The mesh stays
fixed and the stages agree throughout the neighbouring list eventually. -/
theorem valid_stage_family_of_eventually_valid {s : Schedule} (S : ∀ j, Stage s j)
    (h : ∀ᶠ j in atTop, (S j).valid) :
    ∃ T : ∀ j, Stage s j, (∀ j, (T j).valid) ∧ (∀ j z, (T j).project z = (S j).project z) ∧
      ∀ width, ∀ᶠ R : ℝ in atTop, ∀ j, neighbouring width R j → T j = S j := by
  obtain ⟨first, hFirst⟩ := eventually_atTop.1 h
  let T : ∀ j, Stage s j := fun j => if first ≤ j then S j else emptyTubeStage (S j)
  have hEq : ∀ j ≥ first, T j = S j := fun j hj => ite_eq_left hj
  refine ⟨T, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : first ≤ j
    · rw [hEq j hj]
      exact hFirst j hj
    · simpa only [T, ite_eq_right hj] using emptyTubeStage_valid (S j)
  · intro j z
    by_cases hj : first ≤ j
    · rw [hEq j hj]
    · rw [show T j = emptyTubeStage (S j) from ite_eq_right hj]
      rfl
  · intro width
    exact eventually_neighbouring_stage (eventually_atTop.2 ⟨first, hEq⟩) width

end QG.Scalar.Geometry.NeighbouringActivation
