import QG.Scalar.Laboratory.Resets.CubicGaussianFinite
import Mathlib.Analysis.Distribution.TemperateGrowth

/-! Derivatives and Gaussian gradient mass of a finite symmetric Wick cubic. -/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Laboratory
open Boson Recognition

variable {n : ℕ}

private def wickPair (j k : Fin n) (x : Fin n → ℝ) : ℝ :=
  x j * x k - if j = k then 1 else 0

private theorem wickPair_comm (j k : Fin n) (x : Fin n → ℝ) :
    wickPair j k x = wickPair k j x := by
  simp [wickPair, mul_comm, eq_comm]

private theorem wickCubicEntry_derivative (i j k : Fin n) (x d : Fin n → ℝ) :
    HasDerivAt (fun s : ℝ => wickCubicEntry i j k (x + s • d))
      (d i * wickPair j k x + d j * wickPair i k x + d k * wickPair i j x) 0 := by
  have h (a : Fin n) : HasDerivAt (fun s : ℝ => x a + s * d a) (d a) 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const (d a)).const_add (x a)
  have hsub (a b c : Fin n) :
      HasDerivAt (fun s : ℝ => if a = b then x c + s * d c else 0)
        ((if a = b then 1 else 0) * d c) 0 := by
    by_cases he : a = b
    · simpa [he] using h c
    · simpa [he] using hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ))
  convert (((((h i).mul (h j)).mul (h k)).sub (hsub i j k)).sub (hsub i k j)).sub
    (hsub j k i) using 1
  · rfl
  · simp only [Pi.mul_apply, zero_mul, add_zero, wickPair]
    ring

private theorem wickCubic_derivative_mass (B : Fin n → Fin n → Fin n → ℝ)
    (hs : CubicSymmetric B) (x d : Fin n → ℝ) :
    (∑ i, ∑ j, ∑ k, B i j k *
      (d i * wickPair j k x + d j * wickPair i k x + d k * wickPair i j x)) =
      3 * ∑ i, d i * wickQuad (B i) x := by
  let term (i j k : Fin n) := B i j k * (d i * wickPair j k x)
  have h₁ (i j k : Fin n) : B i j k * (d j * wickPair i k x) = term j i k := by
    dsimp [term]
    rw [hs.1 i j k]
  have h₂ (i j k : Fin n) : B i j k * (d k * wickPair i j x) = term k j i := by
    dsimp [term]
    rw [wickPair_comm j i, ← hs.1 j k i, ← hs.2 j i k, ← hs.1 i j k]
  have swap₁ : (∑ i, ∑ j, ∑ k, term j i k) = ∑ i, ∑ j, ∑ k, term i j k := Finset.sum_comm
  have swap₂ : (∑ i, ∑ j, ∑ k, term k j i) = ∑ i, ∑ j, ∑ k, term i j k := by
    rw [show (∑ i, ∑ j, ∑ k, term k j i) = ∑ i, ∑ k, ∑ j, term k j i from
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm), Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  have main : (∑ i, ∑ j, ∑ k, term i j k) = ∑ i, d i * wickQuad (B i) x := by
    simp only [term, wickQuad, wickPair, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have h₀ (i j k : Fin n) : B i j k * (d i * wickPair j k x) = term i j k := rfl
  simp only [mul_add, Finset.sum_add_distrib, h₀, h₁, h₂, swap₁, swap₂, main]
  ring

/-- The derivative along a line is the contraction of its direction with three Wick slices. -/
theorem wickCubic_hasDerivAt (B : Fin n → Fin n → Fin n → ℝ)
    (hs : CubicSymmetric B) (x d : Fin n → ℝ) :
    HasDerivAt (fun s : ℝ => wickCubic B (x + s • d))
      (3 * ∑ i, d i * wickQuad (B i) x) 0 := by
  rw [← wickCubic_derivative_mass B hs x d]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    HasDerivAt.fun_sum fun k _ => (wickCubicEntry_derivative i j k x d).const_mul (B i j k)

/-- In the variance-one product Gaussian, the sum of squared partial derivatives is
eighteen times the squared Euclidean mass of the ordered coefficient array. -/
theorem wickCubic_gradient_sq (B : Fin n → Fin n → Fin n → ℝ) (hs : CubicSymmetric B) :
    (∑ i, ∫ x, (3 * wickQuad (B i) x) ^ 2 ∂gaussLaw 0) =
      18 * ∑ i, ∑ j, ∑ k, B i j k ^ 2 := by
  simp only [mul_pow, integral_const_mul, wickQuad_sq _ (hs.2 _), ← mul_assoc, ← Finset.mul_sum]
  norm_num

end QG.Scalar.Laboratory
