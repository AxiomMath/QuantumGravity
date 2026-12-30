import QG.Scalar.Integration.Propagation.RegisteredShiftSides
import QG.Scalar.Integration.Propagation.RegisteredShiftScalar
import QG.Scalar.Integration.Propagation.RegisteredShiftPatch
import QG.Scalar.Dynamics.Radiation.Shifts.LargeShiftLow

/-! On a scalar vacancy an accepted hard group contains every leg.
Consequently the old patch survives removal of spectators, whereas
the low copies miss *all* retained rows at their original input. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredShift

open ScalarModel ScalarModel.BH Fields
open Canonical.BodyPlacement (Supported)
open Canonical.BindingRanges (Vacancy scalarLegs shape)
open QG.Scalar.Binding (vacancyFrameFive vacancyFrameSix vacancyShape_perm)
open QG.Scalar.Dynamics.Radiation (ShiftLowTest)
open private frequency_nonneg from QG.Scalar.Fields.Occupation.Rounding

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {c : Constants} {x : Realized c} {I : Set ℝ} {V : Vacancy x I}
    {v : x.H.E} {K C R₀ T : ℝ}

private theorem extracted_shape {n m : ℕ} {F : QG.Scalar.Binding.VacancyOrbitFamily m}
    {k : Shell n} {σ : Spins n} (hD : 0 < Body.energy c k) (legs : scalarLegs c k σ)
    (h : extract c T (retainedShapes F) k) :
    ∃ eq : n = m, shape (eq ▸ k) ∈ retainedShapes F := by
  obtain ⟨e, exactLegs, energy, hs⟩ := h
  have sub : Body.energy c (k ∘ e) ≤ Body.energy c k := by
    calc
      _ = ∑ i ∈ Finset.univ.map e, frequency c (k i) := (Finset.sum_map ..).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => frequency_nonneg _ _)
  have onto : Function.Surjective e := by
    intro i
    apply (exactLegs i).mp
    have hi := (lt_div_iff₀ hD).mp (legs i).2.1
    linarith only [hi, energy, sub]
  let π := Equiv.ofBijective e ⟨e.injective, onto⟩
  have eq : m = n := by simpa only [Fintype.card_fin] using Fintype.card_congr π
  subst m
  refine ⟨rfl, ?_⟩
  change shape (k ∘ π) ∈ retainedShapes F at hs
  rw [vacancyShape_perm] at hs
  exact (retainedShapes_isometry F (LinearIsometryEquiv.refl ℝ _) π (shape k)).mp hs

private theorem low_of_missing {n : ℕ} [Nonempty (Fin n)]
    (hK : 100 ≤ K) (w : ℝ → ℝ) {k : Shell n} {σ : Spins n}
    (legs : scalarLegs c k σ)
    (miss : 0 < Body.energy c k → ∀ i, ¬ (patch c C).value k σ i) :
    ShiftLowTest c K w (patch c C) n k σ := by
  by_cases hd : Body.energy c k ≤ K
  · exact Or.inl hd
  have pos : 0 < K := (by norm_num : (0:ℝ) < 100).trans_le hK
  have hD := pos.trans (lt_of_not_ge hd)
  obtain ⟨i⟩ : Nonempty (Fin n) := inferInstance
  have hard : Body.energy c k / K < frequency c (k i) :=
    calc
      _ ≤ Body.energy c k / 100 := div_le_div_of_nonneg_left hD.le (by norm_num) hK
      _ < _ := by linarith only [hD, (lt_div_iff₀ hD).mp (legs i).2.1]
  exact .inr (.inr (.inr (.inr (.inr (.inl ⟨⟨i, hard⟩, miss hD⟩)))))

/-- A second-chain, spare or equipment vacancy cannot be a retained
patch at any ordinary dyad. This uses the full reflected shape set. -/
theorem OnSide.low (side : OnSide V False) (reads : V.reads v)
    (hK : 100 ≤ K) (w : ℝ → ℝ) (C : ℝ) :
    Supported x v (ShiftLowTest c K w (patch c C)) := by
  intro n
  by_cases five : n = 5
  · subst n
    filter_upwards [reads.2.1] with k hk σ hσ
    obtain ⟨_, _, shape₀, legs⟩ := hk σ hσ
    apply low_of_missing hK w legs
    intro hD i hi
    rcases hi with h | h
    · obtain ⟨_, hShape⟩ := extracted_shape hD legs h
      exact (side.1 _ shape₀).mp hShape
    · obtain ⟨eq, _⟩ := extracted_shape hD legs h
      cases eq
  by_cases six : n = 6
  · subst n
    filter_upwards [reads.2.2] with k hk σ hσ
    obtain ⟨_, _, shape₀, legs⟩ := hk σ hσ
    apply low_of_missing hK w legs
    intro hD i hi
    rcases hi with h | h
    · obtain ⟨eq, _⟩ := extracted_shape hD legs h
      cases eq
    · obtain ⟨_, hShape⟩ := extracted_shape hD legs h
      exact (side.2 _ shape₀).mp hShape
  filter_upwards [reads.1 n five six] with k hk σ hσ
  exact (hσ (congrFun hk σ)).elim

/-- The original sectors on the first or old chain supply the
retained test on the whole wave, with the same ordinary dyad. -/
theorem OnSide.retained (side : OnSide V True) (reads : V.reads v)
    (i : ResponseRetainedRow) (hi : i.1 ≠ 2) (hr : R₀ ≤ r i.2.1) (hC : 1 ≤ C)
    (hlo : (2 : ℝ)^i.2.2 / C ≤ r i.2.1 ^ (5/3 : ℝ))
    (hhi : r i.2.1 ^ (5/3 : ℝ) ≤ C * (2 : ℝ)^i.2.2)
    (window : I ⊆ Icc ((2 : ℝ)^i.2.2 / C) (C * (2 : ℝ)^i.2.2)) :
    Supported x v (fun _ k σ => responseRetainedTest c C R₀ (patch c C) i k σ) := by
  have hd := zpow_pos (by norm_num : (0 : ℝ) < 2) i.2.2
  intro n
  by_cases five : n = 5
  · subst n
    filter_upwards [reads.2.1] with k hk σ hσ
    obtain ⟨energy, _, shape₀, legs⟩ := hk σ hσ
    exact scalar_retained _ i hi hr hC hlo hhi (.inl rfl) (window energy) legs
      (Or.inl (scalar_extract hC hd (window energy).1 legs ((side.1 _ shape₀).mpr trivial)))
  by_cases six : n = 6
  · subst n
    filter_upwards [reads.2.2] with k hk σ hσ
    obtain ⟨energy, _, shape₀, legs⟩ := hk σ hσ
    exact scalar_retained _ i hi hr hC hlo hhi (.inr rfl) (window energy) legs
      (Or.inr (scalar_extract hC hd (window energy).1 legs ((side.2 _ shape₀).mpr trivial)))
  filter_upwards [reads.1 n five six] with k hk σ hσ
  exact (hσ (congrFun hk σ)).elim

end QG.Scalar.Integration.RegisteredShift
