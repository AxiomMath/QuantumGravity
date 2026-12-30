import QG.Oscillator.Insertion
import QG.Oscillator.BandFloor
import QG.Oscillator.Smooth
import QG.Spectral.ShiftedWeights

/-! Regularized inputs and finite-band vectors on all integer number graphs. -/

noncomputable section

namespace QG.Oscillator

open ScalarModel Spectral

variable {H : Hilbert} {n : ℕ} {hbar : ℝ}
variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

theorem shiftLevel_spectrum :
    weightSpectrum (occupationBasis hh U) shiftLevel = number hh U := by
  have he : (fun j : Occupation n => shiftLevel j - 1) = fun j => (level j : ℝ) :=
    funext fun _ => add_sub_cancel_left _ _
  rw [weightSpectrum, he, number]

theorem regularizer_number {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : H.E,
      (number hh U).graphBound k (regularizer hh U a x) (C * ‖x‖) := by
  obtain ⟨D, hD, hd⟩ := growth_absorb (n := n) ha k
  have hcomp := weightEstimate (p := 1) (q := (k : ℝ)) (occupationBasis hh U)
    (growth_one ha.le) shiftLevel_one hD.le (fun j => by
      simpa only [Real.rpow_natCast, Real.rpow_one, growth, zero_mul, Real.exp_zero, mul_one]
        using hd j)
  rw [shiftLevel_spectrum hh U] at hcomp
  refine ⟨D * Real.exp a, mul_pos hD (Real.exp_pos _), fun x => ?_⟩
  obtain ⟨u, hu, hub⟩ := regularizer_growth_bound hh U ha.le x
  obtain ⟨y, hy, hyb⟩ := hcomp _ _ hu
  exact ⟨y, hy, hyb.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hub hD.le)⟩

variable {X : Type} [TopologicalSpace X]

theorem regularizer_smooth {a : ℝ} (ha : 0 < a) (x : H.E) :
    SmoothFamily hh U (fun _ : X => regularizer hh U a x) := by
  intro k
  obtain ⟨_, _, hb⟩ := regularizer_number hh U ha k
  obtain ⟨y, hy, _⟩ := hb x
  exact ⟨fun _ => y, continuous_const, fun _ => hy⟩

theorem bandVector_smooth (r : ℕ) (f : Occupation n → ℂ) :
    SmoothFamily hh U (fun _ : X => bandVector (occupationBasis hh U) r f) := by
  intro k
  have hg := weightSum (occupationBasis hh U) shiftLevel (k : ℝ) (lowBand n r) f
  rw [shiftLevel_spectrum hh U] at hg
  exact ⟨fun _ => _, continuous_const, fun _ => hg⟩

end QG.Oscillator
