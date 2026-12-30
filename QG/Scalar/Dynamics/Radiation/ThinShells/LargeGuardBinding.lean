import QG.Scalar.Fields.Returns.Sharp.SharpReturnAnnularTable
import QG.Scalar.Fields.Returns.Sharp.SharpVacancyChains
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedHard
import QG.Scalar.Fields.Occupation.SpatialEnergy

/-! Large annular packets avoid the binding vacancies and hard late heads. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Fields Canonical.BindingRanges

set_option autoImplicit false

theorem sharp_guard_binding {c : Constants} {x : Realized c} {f : Factors x}
    {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
    (A : Binding M) {Q : ℕ → Op x.H}
    {O : Canonical.LateRanges.OldImage M Q} (D : Moving O)
    (hQ : ∀ j, Body.project (Q j)) (hApart : Pairwise (fun i j => Q i * Q j = 0))
    (hHard : ∀ j v, QG.Scalar.Binding.OccupiedHard.HardFraction x (1/20) (Q j v)) :
    ∀ δ > (0:ℝ), ∃ N : ℝ, ∀ v : x.H.E,
      (∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
        N ≤ (n:ℝ) ∧ (∃ j, δ ≤ frequency c (k j)) ∧
        (∀ j, frequency c (k j) ≤ 1) ∧ 20*c.mass < (freeTotal c.hbar k).1) →
      (∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 → 6 < n) ∧
      (∀ j, Q j v = 0) ∧ f.binding v = v ∧ f.occupied v = v := by
  intro δ hδ
  obtain ⟨N, hTable⟩ := sharpReturn_annularTable_annihilation M (e := 1) hδ
  refine ⟨max N 7, ?_⟩
  intro v hv
  have hCount : ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 → 6 < n := by
    intro n
    filter_upwards [hv n] with k hk σ hσ
    have hSeven : (7 : ℝ) ≤ n := (le_max_right _ _).trans (hk σ hσ).1
    have hSevenNat : 7 ≤ n := by exact_mod_cast hSeven
    exact hSevenNat
  have hP : ∀ side, M.P side v = 0 := by
    apply hTable
    intro n
    filter_upwards [hv n] with k hk σ hσ
    obtain ⟨hLarge, ⟨i, hi⟩, hUpper, _⟩ := hk σ hσ
    exact ⟨(le_max_left _ _).trans hLarge, ⟨i, hi, hUpper i⟩⟩
  have hVacancy {I : Set ℝ} {V : Vacancy x I} {u : x.H.E} (hu : V.reads u) : ⟪v,u⟫_ℂ = 0 :=
    inner_eq_zero_of_vacancy_count hCount hu
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hLate (j : ℕ) : Q j v = 0 := by
    apply projection_annihilates_of_inner (hQ j)
    apply inner_eq_zero_of_wave_disjoint
    intro n
    filter_upwards [hv n, hHard j v n] with k hk hh σ hσ
    by_contra hNonzero
    obtain ⟨i, hi⟩ := hh σ hNonzero
    obtain ⟨_, _, hUpper, hEnergy⟩ := hk σ hσ
    have hUnits : (freeTotal c.hbar k).1 / c.mass = Body.energy c k := freeTotal_div_mass c k
    have hBody : 20 < Body.energy c k := hUnits ▸ (lt_div_iff₀ hMass).2 hEnergy
    linarith only [hBody, hi, hUpper i]
  exact ⟨hCount, hLate, (binding_fixed_of_table_vacancy A hP hVacancy).1,
    (occupied_fixed_of_table_vacancy D (hP true) hVacancy hQ hApart hLate).1⟩

end QG.Scalar.Dynamics.Radiation
