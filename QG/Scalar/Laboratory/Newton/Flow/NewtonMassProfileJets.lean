import QG.Scalar.Laboratory.Newton.Flow.NewtonMassCut
import QG.Scalar.Laboratory.Newton.Flow.NewtonJets
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Strong scalar jets of the physical cutoff and its energy derivatives. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Laboratory

open ScalarModel

set_option autoImplicit false

private theorem mass_profile_smooth (c : Constants) (a : ℝ) (j : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv j (newtonMassCut c a)) := by
  rw [iteratedDeriv_eq_iterate]
  exact ContDiff.iterate_deriv j (contDiff_infty.mpr (newton_mass_cut_smooth c a))

/-- The order-zero jet of each energy derivative keeps its scale power. -/
theorem newton_mass_profile_zero (c : Constants) (j : ℕ) :
    ∃ P > (0 : ℝ), ∀ {a : ℝ}, 0 < a → ∀ e : ℝ,
      NewtonJets 0 e (iteratedDeriv j (newtonMassCut c a)) (P / a^(j+2)) := by
  obtain ⟨P, hP, hBound⟩ := newton_mass_cut_jet_bound c j
  refine ⟨P, hP, fun {a} ha e => ⟨mass_profile_smooth c a j, fun i hi => ?_⟩⟩
  rw [Nat.eq_zero_of_le_zero hi, norm_iteratedFDeriv_zero]
  exact hBound a ha e

/-- At a fixed positive scale, one bound controls the strong jets of all
energy derivatives up to a fixed order, uniformly over real energy. -/
theorem newton_mass_profile_jets (c : Constants) {a : ℝ} (ha : 0 < a) (k J : ℕ) :
    ∃ P > (0 : ℝ), ∀ j ≤ J, ∀ e : ℝ,
      NewtonJets k e (iteratedDeriv j (newtonMassCut c a)) P := by
  choose C hC hBound using newton_mass_cut_jet_bound c
  let Q (n : ℕ) := C n / a^(n+2)
  have hQ (n : ℕ) : 0 ≤ Q n := by
    dsimp only [Q]
    exact (div_pos (hC n) (pow_pos ha _)).le
  let S := Finset.range (k+J+1)
  have hSum : 0 ≤ ∑ n ∈ S, Q n := Finset.sum_nonneg fun n _ => hQ n
  refine ⟨1 + ∑ n ∈ S, Q n, by linarith, fun j hj e => ⟨mass_profile_smooth c a j, ?_⟩⟩
  intro i hi
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
    iteratedDeriv_eq_iterate, ← Function.iterate_add_apply, ← iteratedDeriv_eq_iterate]
  have hMem : i+j ∈ S := Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.add_le_add hi hj))
  calc
    _ ≤ Q (i+j) := hBound (i+j) a ha e
    _ ≤ ∑ n ∈ S, Q n := Finset.single_le_sum (fun n _ => hQ n) hMem
    _ ≤ _ := by linarith

end QG.Scalar.Laboratory
