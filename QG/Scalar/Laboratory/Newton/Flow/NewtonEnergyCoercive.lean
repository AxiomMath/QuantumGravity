import QG.Scalar.Laboratory.Newton.Flow.NewtonWordEnergy
import QG.Scalar.Geometry.Flow.WordNorm

/-! Comparison of the physical Sobolev energy with the squared weighted
Fourier norm. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering QG.Scalar.Geometry Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- The comparison constant depends only on the order, uniformly over
smooth data and interactions with a unit weak Hessian bound. -/
theorem newton_sobolev_coercive (m : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ {f : E → ℝ} {A B : ℝ} {y : Amp},
      SmoothEnergy y → NewtonKernelJets 0 (newtonPoint y) f A B 1 →
      xNorm m y ^ 2 ≤ C * newtonSobolevEnergy f m y ∧
        newtonSobolevEnergy f m y ≤ C * xNorm m y ^ 2 := by
  classical
  let count := ∑ n ∈ Finset.range (m + 1), ∑ _ : Fin n → Axis, (3 : ℝ)
  let C := max (1 : ℝ) (max (((4 : ℝ) ^ m) ^ 2) count)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro f A B y hy h
  have hw (n : ℕ) (a : Fin n → Axis) := newton_word_energy_bounds hy h a
  have hw₀ (n : ℕ) (a : Fin n → Axis) : 0 ≤ newtonWordEnergy f a y :=
    (sq_nonneg _).trans (hw n a).1
  have hwX (n : ℕ) (a : Fin n → Axis) :
      X 0 (spatialWord a y) ∧ normAmp (spatialWord a y) ≤ xNorm n y := by
    simpa only [xNorm_zero_eq_normAmp, zero_add] using
      spatialWord_bound 0 a (hy (0 + n))
  have hE₀ : 0 ≤ newtonSobolevEnergy f m y :=
    Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun a _ => hw₀ n a
  have hwE (n : ℕ) (hn : n ≤ m) (a : Fin n → Axis) :
      newtonWordEnergy f a y ≤ newtonSobolevEnergy f m y := by
    have hinner : newtonWordEnergy f a y ≤ ∑ b : Fin n → Axis, newtonWordEnergy f b y :=
      Finset.single_le_sum (fun b _ => hw₀ n b) (Finset.mem_univ a)
    unfold newtonSobolevEnergy
    exact hinner.trans (Finset.single_le_sum (f := fun k => ∑ b : Fin k → Axis, newtonWordEnergy f b y)
      (fun k _ => Finset.sum_nonneg fun b _ => hw₀ k b) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  obtain ⟨_, hnorm⟩ := xNorm_bound_of_spatialWord m (M := Real.sqrt (newtonSobolevEnergy f m y))
    (fun n hn a => ⟨(hwX n a).1, Real.le_sqrt_of_sq_le ((hw n a).1.trans (hwE n hn a))⟩)
  have hC₁ : ((4 : ℝ) ^ m) ^ 2 ≤ C := le_max_of_le_right (le_max_left _ _)
  have hC₂ : count ≤ C := le_max_of_le_right (le_max_right _ _)
  constructor
  · have hb := pow_le_pow_left₀ (xNorm_nonneg _ _) hnorm 2
    rw [mul_pow, Real.sq_sqrt hE₀] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right hC₁ hE₀)
  · have hterm (n : ℕ) (hn : n ∈ Finset.range (m + 1)) (a : Fin n → Axis) :
        newtonWordEnergy f a y ≤ 3 * xNorm m y ^ 2 := by
      have hle : n ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      have hb := (hwX n a).2.trans (lower_X hle (hy m)).2
      exact (hw n a).2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2) (by norm_num))
    have hb : newtonSobolevEnergy f m y ≤ count * xNorm m y ^ 2 := by
      simp only [newtonSobolevEnergy, count, Finset.sum_mul]
      exact Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun a _ => hterm n hn a
    exact hb.trans (mul_le_mul_of_nonneg_right hC₂ (sq_nonneg _))

end QG.Scalar.Laboratory
