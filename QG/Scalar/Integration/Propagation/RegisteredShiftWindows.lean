import QG.Scalar.Integration.Propagation.RegisteredShiftRows
import QG.Scalar.Integration.Propagation.RegisteredShiftDyad
import QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
import QG.Scalar.Dynamics.Radiation.Shifts.ClosingListShiftOverlap

/-! The ordinary price and the retained price in `sp:II:price-conditions`. Convert the
Planck energy to the physical spectral coordinate only after choosing the common dyad.
Finite initial rows use the low cap. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Integration.RegisteredShift

open ScalarModel ScalarModel.BH Fields
open Canonical.BodyPlacement (Supported)
open Canonical.BindingRanges (Vacancy)
open QG.Scalar.Dynamics.Radiation (ShiftRows ShiftLowTest)
open private mass_pos freeTotal_eq_mass_mul from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {a b C R₀ K B : ℝ}

private theorem lower_bound (ha : 0 < a) (hB : (c.mass * a)⁻¹ ≤ B)
    {j n : ℕ} {k : Shell n} (hD : a * r j ≤ Body.energy c k) :
    r j ≤ B * (1 + (freeTotal c.hbar k).1) := by
  have hm : 0 < c.mass := mass_pos
  have hma := mul_pos hm ha
  have hB₀ := (inv_pos.mpr hma).le.trans hB
  have hR : 0 ≤ r j := by unfold r; positivity
  rw [freeTotal_eq_mass_mul]
  calc
    r j = (c.mass * a)⁻¹ * ((c.mass * a) * r j) := (inv_mul_cancel_left₀ hma.ne' _).symm
    _ ≤ B * ((c.mass * a) * r j) := mul_le_mul_of_nonneg_right hB (mul_nonneg hma.le hR)
    _ ≤ _ := by
      rw [mul_assoc c.mass]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hD hm.le).trans (le_add_of_nonneg_left zero_le_one)) hB₀

theorem ordinary_window (c : Constants) (ha : 0 < a) (b : ℝ) :
    ∀ᶠ B : ℝ in atTop, ∀ (R : ShiftRows c) (j : ℕ) {n : ℕ} {k : Shell n} {σ : Spins n},
      Body.energy c k ∈ Icc (a * r j) (b * r j) →
      R.low n k σ → R.Window B j n k σ := by
  filter_upwards [eventually_ge_atTop (c.mass * a)⁻¹,
    eventually_ge_atTop (c.mass * b)] with B hlo hhi R j n k σ hD hLow
  refine ⟨lower_bound ha hlo hD.1, Or.inl ⟨hLow, ?_⟩⟩
  rw [freeTotal_eq_mass_mul]
  have hm : 0 < c.mass := mass_pos
  refine (mul_le_mul_of_nonneg_left hD.2 hm.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hhi (by unfold r; positivity)

/-- Pay the elevated weight on a single retained row with exactly the
original index. Below either threshold use the ordinary energy. -/
theorem old_window (c : Constants) (ha : 0 < a) (hb : 0 < b)
    (hR : Real.exp 1 ≤ R₀) (top late : ℝ) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ B : ℝ in atTop,
    ∀ {C : ℝ} (hC : 1 ≤ C) (order : ResponseRetainedRow ≃ ℕ) (w : ℝ → ℝ)
      (j : ℕ) {n : ℕ} {k : Shell n} {σ : Spins n},
      Body.energy c k ∈ Icc (a * r j ^ (5/3 : ℝ)) (b * r j ^ (5/3 : ℝ)) →
      (late ≤ r j → ∃ i : ResponseRetainedRow, i.2.1 = j ∧
        responseRetainedTest c C R₀ (patch c C) i k σ) →
      (rows c hC hR top order K w).Window B j n k σ := by
  have hm : 0 < c.mass := mass_pos
  filter_upwards [eventually_ge_atTop (b * late ^ (5/3 : ℝ)),
    eventually_ge_atTop (top / c.mass)] with K hlate htop
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (c.mass * a)⁻¹,
    eventually_ge_atTop (c.mass * K)] with B hB hlo hK C hC order w j n k σ hD retain
  have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have hr' : r j ≤ r j ^ (5/3 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (1:ℝ) ≤ 5/3)
  have hOrd := (mul_le_mul_of_nonneg_left hr' ha.le).trans hD.1
  refine ⟨lower_bound ha hlo hOrd, ?_⟩
  by_cases high : late ≤ r j ∧ top < (freeTotal c.hbar k).1
  · obtain ⟨i, idx, test⟩ := retain high.1
    have h := le_mul_of_one_le_left (zero_le_one.trans hr) hB
    exact Or.inr ⟨i, ⟨high.2, test⟩, by rw [idx]; exact h, by rw [idx]; exact h⟩
  have cap : Body.energy c k ≤ K := by
    by_cases hi : late ≤ r j
    · have hd : (freeTotal c.hbar k).1 ≤ top := le_of_not_gt fun ht => high ⟨hi, ht⟩
      rw [freeTotal_eq_mass_mul, mul_comm] at hd
      exact ((le_div_iff₀ hm).mpr hd).trans htop
    · exact hD.2.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (zero_le_one.trans hr) (le_of_not_ge hi) (by norm_num)) hb.le).trans hlate)
  refine Or.inl ⟨Or.inl cap, ?_⟩
  rw [freeTotal_eq_mass_mul]
  exact (mul_le_mul_of_nonneg_left cap hm.le).trans
    (hK.trans (le_mul_of_one_le_right (zero_le_one.trans hB) hr))

private theorem vacancy_energy {x : Realized c} {I : Set ℝ} {V : Vacancy x I}
    {v : x.H.E} (h : V.reads v) : Supported x v (fun _ k _ => Body.energy c k ∈ I) := by
  intro n
  by_cases h₅ : n = 5
  · subst n
    exact h.2.1.mono fun _ hk σ hσ => (hk σ hσ).1
  by_cases h₆ : n = 6
  · subst n
    exact h.2.2.mono fun _ hk σ hσ => (hk σ hσ).1
  filter_upwards [h.1 n h₅ h₆] with k hk σ hσ
  exact (hσ (congrFun hk σ)).elim

/-- The price window for every old and every complementary vacancy,
uniform in the depth, slot and ordinary scale. -/
theorem vacancy_windows (c : Constants) (ha : 0 < a) (hb : 0 < b)
    (hR : Real.exp 1 ≤ R₀) (top : ℝ) (order : ResponseRetainedRow ≃ ℕ) (w : ℝ → ℝ) :
    ∀ᶠ C : ℝ in atTop, ∀ hC : 1 ≤ C, ∀ᶠ K : ℝ in atTop, ∀ᶠ B : ℝ in atTop,
      let R := rows c hC hR top order K w
      ∀ {x : Realized c} {I : Set ℝ} {V : Vacancy x I} {v : x.H.E} (j : ℕ), V.reads v →
        (OnSide V True → I ⊆ Icc (a * r j ^ (5/3 : ℝ)) (b * r j ^ (5/3 : ℝ)) →
          Supported x v (R.Window B j)) ∧
        (OnSide V False → I ⊆ Icc (a * r j) (b * r j) →
          Supported x v (R.Window B j)) := by
  obtain ⟨C₀, _, dyad⟩ := exists_vacancy_dyad ha hb
  filter_upwards [eventually_ge_atTop C₀] with C h₀ hC
  filter_upwards [old_window c ha hb hR top R₀, eventually_ge_atTop (100:ℝ)] with K old hK
  filter_upwards [old, ordinary_window c ha b] with B high low R x I V v j reads
  have hE := vacancy_energy reads
  constructor
  · intro side price n
    obtain ⟨i, row, idx, lo, hi, window⟩ := dyad C h₀ j
    have test : ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
        R₀ ≤ r j → responseRetainedTest c C R₀ (patch c C) i k σ := by
      by_cases late : R₀ ≤ r j
      · have read := side.retained reads i (by rw [row]; decide)
          (idx.symm ▸ late) hC (idx.symm ▸ lo) (idx.symm ▸ hi) (fun _ h => window _ (price h))
        exact (read n).mono fun _ hk σ hσ _ => hk σ hσ
      · exact Eventually.of_forall fun _ _ _ hr => (late hr).elim
    filter_upwards [hE n, test] with k hk ht σ hσ
    exact high hC order w j (price (hk σ hσ)) (fun hr => ⟨i, idx, ht σ hσ hr⟩)
  · intro side price n
    filter_upwards [hE n, side.low reads hK w C n] with k hk ht σ hσ
    exact low R j (price (hk σ hσ)) (ht σ hσ)

end QG.Scalar.Integration.RegisteredShift
