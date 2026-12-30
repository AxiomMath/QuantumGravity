import QG.Scalar.Measurements.Stations.AngularModes.StationAngularMix
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularEntries

/-! Weighted bounds for rotated odd-column reads of a finite mixture. -/

open QG.ScalarModel QG.ScalarModel.Null
open scoped BigOperators

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open scoped Matrix.Norms.L2Operator in
theorem stationAzimuth_mix {c s : ℕ}
    (g : Fin c × Fin s → Function3) (hg : ∀ i, Continuous (g i))
    (B : Matrix (Fin c × Fin s) (Fin c × Fin s) ℝ)
    (H : Harmonics) (m : ModeIndex)
    (R : Matrix (Fin (2*m.degree+1)) (Fin (2*m.degree+1)) ℝ)
    (i : Fin (2*m.degree+1)) (j : Fin c × Fin s) {w N δ K ε C D : ℝ}
    (hw : 0 ≤ w) (hN : 0 < N) (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : ‖B‖ ≤ K)
    (hOff : ∀ a : Fin c × Fin s, a.2 ≠ j.2 → |B a j| ≤ ε)
    (hc : (c:ℝ)*s ≤ δ*N^2) :
    let z := fun (f : Function3) l => stationOddColumn H f {m with component := l}
    (∀ a : Fin c × Fin s, a.2 = j.2 → N^2 * w * |R.mulVec (z (g a)) i| ≤ C) →
    (∀ a : Fin c × Fin s, ε * (N^2 * w * |R.mulVec (z (g a)) i|) ≤ D) →
    w * |R.mulVec (z (stationAngularMix g B j)) i| ≤ δ * (K*C + D) := by
  intro z hDiagonal hSmall
  let V (a : Fin c × Fin s) := R.mulVec (z (g a)) i
  have hRead : R.mulVec (z (stationAngularMix g B j)) i = ∑ a, B a j * V a := by
    simp only [V, z, Matrix.mulVec, dotProduct, stationAngularMix_read g B H hg j, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hK : 0 ≤ K := (norm_nonneg B).trans hB
  have hWeight (a : Fin c × Fin s) : 0 ≤ N^2 * w * |V a| :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hw) (abs_nonneg _)
  have hTerm (a : Fin c × Fin s) : |B a j| * (N^2 * w * |V a|) ≤ K*C + D := by
    by_cases ha : a.2 = j.2
    · exact (mul_le_mul ((stationAngularEntry B a j).trans hB)
        (hDiagonal a ha) (hWeight a) hK).trans (le_add_of_nonneg_right hD)
    · exact ((mul_le_mul_of_nonneg_right (hOff a ha) (hWeight a)).trans (hSmall a)).trans
        (le_add_of_nonneg_left (mul_nonneg hK hC))
  rw [hRead, ← mul_le_mul_iff_right₀ (pow_pos hN 2)]
  calc
    _ ≤ N^2 * (w * ∑ a, |B a j * V a|) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hw) (sq_nonneg _)
    _ = ∑ a, |B a j| * (N^2 * w * |V a|) := by
      simp only [Finset.mul_sum, abs_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    _ ≤ ∑ _ : Fin c × Fin s, (K*C + D) := Finset.sum_le_sum fun a _ => hTerm a
    _ = ((c:ℝ)*s) * (K*C + D) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Nat.cast_mul, nsmul_eq_mul]
    _ ≤ (δ*N^2) * (K*C + D) :=
      mul_le_mul_of_nonneg_right hc (add_nonneg (mul_nonneg hK hC) hD)
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
