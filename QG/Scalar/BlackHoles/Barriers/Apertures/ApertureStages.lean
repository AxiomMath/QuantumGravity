import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureDates

/-! The complete angular lists at the successive aperture stages. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open scoped Classical Topology

namespace QG.Scalar.Barriers

private def apertureSpecies : Finset Species := {.scalar, .odd, .polar}

def apertureLists (n : ℕ) : Finset Multiplet :=
  (apertureSpecies ×ˢ Finset.range (n + 1)).filter (fun i => validMode i.1 i.2)

theorem mem_apertureLists {n : ℕ} {i : Multiplet} :
    i ∈ apertureLists n ↔ validMode i.1 i.2 ∧ i.2 ≤ n := by
  have hs : i.1 ∈ apertureSpecies := by cases i.1 <;> simp [apertureSpecies]
  simp only [apertureLists, Finset.mem_filter, Finset.mem_product, hs, true_and,
    Finset.mem_range, Nat.lt_succ_iff, and_comm]

theorem apertureLists_valid (n : ℕ) (i : Multiplet) (hi : i ∈ apertureLists n) :
    validMode i.1 i.2 :=
  (mem_apertureLists.mp hi).1

theorem apertureLists_nested : Monotone apertureLists := by
  intro m n h i hi
  obtain ⟨hv, hd⟩ := mem_apertureLists.mp hi
  exact mem_apertureLists.mpr ⟨hv, hd.trans h⟩

def apertureList (c : ℝ) : Finset Multiplet :=
  apertureLists ⌊Real.sqrt ((Real.log c - 1) / 4)⌋₊

theorem apertureList_valid (c : ℝ) (i : Multiplet) (hi : i ∈ apertureList c) :
    validMode i.1 i.2 :=
  apertureLists_valid _ i hi

theorem mem_apertureList {c : ℝ} {i : Multiplet} :
    i ∈ apertureList c ↔ validMode i.1 i.2 ∧ (i.2 : ℝ) ≤ Real.sqrt ((Real.log c - 1) / 4) := by
  rw [apertureList, mem_apertureLists, Nat.le_floor_iff (Real.sqrt_nonneg _)]

theorem mem_apertureList_of_pos_degree {c : ℝ} {i : Multiplet} (hi : 0 < i.2) :
    i ∈ apertureList c ↔ validMode i.1 i.2 ∧ 4 * (i.2 : ℝ)^2 + 1 ≤ Real.log c := by
  rw [mem_apertureList, Real.le_sqrt' (by exact_mod_cast hi)]
  constructor <;> rintro ⟨hv, hd⟩ <;> exact ⟨hv, by linarith⟩

theorem apertureStart_pos (n : ℕ) : 0 < apertureStart n := Real.exp_pos _

theorem apertureJoin_pos (n : ℕ) : 0 < apertureJoin n := Real.exp_pos _

theorem apertureDates_ordered (n : ℕ) :
    0 < apertureStart n ∧ apertureStart n < apertureJoin n ∧
      apertureJoin n < apertureStart (n + 1) := by
  refine ⟨apertureStart_pos n, ?_, ?_⟩
  · rw [apertureStart, apertureJoin, Real.exp_lt_exp]
    linarith
  · rw [apertureJoin, apertureStart, Real.exp_lt_exp, Nat.cast_add, Nat.cast_one]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem apertureStart_ends : Tendsto apertureStart atTop atTop := by
  refine Real.tendsto_exp_atTop.comp (tendsto_atTop_mono ?_ tendsto_natCast_atTop_atTop)
  intro n
  change (n : ℝ) ≤ 4 * ((n : ℝ) + 1)^2
  nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n : ℝ)]

private theorem apertureList_eq_of_log_bounds {c : ℝ} {n : ℕ}
    (hl : (n : ℝ)^2 ≤ (Real.log c - 1) / 4)
    (hu : (Real.log c - 1) / 4 < ((n : ℝ) + 1)^2) :
    apertureList c = apertureLists n := by
  unfold apertureList
  congr 1
  exact (Nat.floor_eq_iff (Real.sqrt_nonneg _)).mpr
    ⟨Real.le_sqrt_of_sq_le hl, (Real.sqrt_lt' (by positivity)).mpr hu⟩

theorem apertureList_before (n : ℕ) (c : ℝ) (hc : c ∈ Ico (apertureStart n) (apertureJoin n)) :
    apertureList c = apertureLists n := by
  have hl := Real.log_le_log (apertureStart_pos n) hc.1
  have hu := Real.log_lt_log ((apertureStart_pos n).trans_le hc.1) hc.2
  rw [apertureStart, Real.log_exp] at hl
  rw [apertureJoin, Real.log_exp] at hu
  exact apertureList_eq_of_log_bounds
    (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)

theorem apertureList_after (n : ℕ) (c : ℝ)
    (hc : c ∈ Ico (apertureJoin n) (apertureStart (n + 1))) :
    apertureList c = apertureLists (n + 1) := by
  have hl := Real.log_le_log (apertureJoin_pos n) hc.1
  have hu := Real.log_lt_log ((apertureJoin_pos n).trans_le hc.1) hc.2
  rw [apertureJoin, Real.log_exp] at hl
  rw [apertureStart, Real.log_exp] at hu
  push_cast at hu
  apply apertureList_eq_of_log_bounds <;> push_cast <;> linarith

theorem apertureList_monopole (c : ℝ) : spin monopole ∈ apertureList c := by
  exact mem_apertureLists.mpr ⟨fun h => (h rfl).elim, Nat.zero_le _⟩

end QG.Scalar.Barriers
