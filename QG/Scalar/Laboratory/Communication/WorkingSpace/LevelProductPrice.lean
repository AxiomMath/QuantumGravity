import QG.Scalar.Laboratory.Communication.WorkingSpace.LevelRisePrice
import QG.Scalar.Laboratory.Communication.WorkingSpace.LevelProduct

/-! Multiplication of row prices along the supplied axis lists. -/

noncomputable section
open scoped BigOperators

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Oscillator Fields
open QG.Scalar.Binding.ReceiptPrecursorSwapComparison (vacuumProjection)

variable {H : Hilbert} {ι : Type} {E : Spectrum H} {m : ℕ} {M : ℝ}

theorem RowPrice.list_prod (hE : E.nonnegative) (R : ι → Op H)
    (hR : ∀ i, RowPrice E m m M (R i)) (axes : List ι) :
    RowPrice E m m (M ^ axes.length) (axes.map R).prod := by
  induction axes with
  | nil =>
    simpa only [List.map_nil, List.prod_nil, List.length_nil, pow_zero] using
      (RowPrice.one hE (le_refl m) (le_refl 1))
  | cons i axes ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact (hR i).mul ih

theorem RowPrice.list_prod_adjoint (hE : E.nonnegative) (R : ι → Op H)
    (hR : ∀ i, RowPrice E m m M (R i).adjoint) (axes : List ι) :
    RowPrice E m m (M ^ axes.length) (axes.map R).prod.adjoint := by
  induction axes with
  | nil =>
    simpa only [List.map_nil, List.prod_nil, List.length_nil, pow_zero,
      ← ContinuousLinearMap.star_eq_adjoint, star_one] using
      (RowPrice.one hE (le_refl m) (le_refl 1))
  | cons i axes ih =>
    have he : (R i * (axes.map R).prod).adjoint = (axes.map R).prod.adjoint * (R i).adjoint :=
      ContinuousLinearMap.adjoint_comp _ _
    rw [List.map_cons, List.prod_cons, he, List.length_cons, pow_succ]
    exact ih.mul (hR i)

theorem levelRiseProduct_rowPrice [Fintype ι] (hE : E.nonnegative) (hM : 0 ≤ M)
    (A : ι → PlaneAction H (1 + 0)) (B : Resolution 1 0) (d : ℕ)
    (hR : ∀ i (n : ℕ),
      RowPrice E m m (M * (1 + (n : ℝ)) ^ (d + 1)) (levelRise (A i) B n) ∧
      RowPrice E m m (M * (1 + (n : ℝ)) ^ (d + 1)) (levelRise (A i) B n).adjoint)
    (axes : List ι) (a : ι → ℕ) :
    RowPrice E m m (M ^ axes.length * (1 + ∑ i, (a i : ℝ)) ^ ((d + 1) * axes.length))
        (levelRiseProduct A B axes a) ∧
      RowPrice E m m (M ^ axes.length * (1 + ∑ i, (a i : ℝ)) ^ ((d + 1) * axes.length))
        (levelRiseProduct A B axes a).adjoint := by
  have hBound (i : ι) :
      M * (1 + (a i : ℝ)) ^ (d + 1) ≤ M * (1 + ∑ j, (a j : ℝ)) ^ (d + 1) := by
    have hCount : (a i : ℝ) ≤ ∑ j, (a j : ℝ) :=
      Finset.single_le_sum (fun j _ => Nat.cast_nonneg (a j)) (Finset.mem_univ i)
    have hTotal : 1 + (a i : ℝ) ≤ 1 + ∑ j, (a j : ℝ) := by linarith only [hCount]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hTotal _) hM
  constructor
  · simpa only [levelRiseProduct, mul_pow, ← pow_mul] using
      RowPrice.list_prod hE (fun i => levelRise (A i) B (a i))
        (fun i => (hR i (a i)).1.mono_const (hBound i)) axes
  · simpa only [levelRiseProduct, mul_pow, ← pow_mul] using
      RowPrice.list_prod_adjoint hE (fun i => levelRise (A i) B (a i))
        (fun i => (hR i (a i)).2.mono_const (hBound i)) axes

theorem levelVacuumProduct_rowPrice (hE : E.nonnegative) (A : ι → PlaneAction H (1 + 0))
    (hR : ∀ i, RowPrice E m m M (vacuumProjection (A i))) (axes : List ι) :
    RowPrice E m m (M ^ axes.length) (levelVacuumProduct A axes) :=
  RowPrice.list_prod hE _ hR axes

end QG.Scalar.Measurements.Laboratory
