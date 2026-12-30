import QG.Scalar.Measurements.Stations.AngularModes.StationAngularEntries
import QG.Scalar.Measurements.Stations.AngularModes.StationAngularMix

/-! Weighted read bounds after mixing station angular columns. -/

open QG.ScalarModel QG.ScalarModel.Null
open scoped BigOperators Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The bound on the number of columns cancels the inverse-square scale
in the estimate for each raw column. -/
theorem stationAngularMix_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : ι → Function3) (hg : ∀ i, Continuous (g i)) (R : Matrix ι ι ℝ)
    (H : Harmonics) (m : ModeIndex) {w N δ K C : ℝ}
    (hw : 0 ≤ w) (hN : 0 < N) (hC : 0 ≤ C) (hR : ‖R‖ ≤ K)
    (hc : (Fintype.card ι:ℝ) ≤ δ*N^2)
    (h : ∀ i, N^2 * w * |stationOddColumn H (g i) m| ≤ C) (j : ι) :
    w * |stationOddColumn H (stationAngularMix g R j) m| ≤ δ*K*C := by
  let a (i : ι) := stationOddColumn H (g i) m
  have hK : 0 ≤ K := (norm_nonneg _).trans hR
  have hRaw (i : ι) : w * |a i| ≤ C/N^2 := by
    apply (le_div_iff₀ (pow_pos hN _)).mpr
    calc
      _ = N^2 * w * |a i| := by ring
      _ ≤ C := h i
  rw [stationAngularMix_read g R H hg j m]
  change w * |∑ i, R i j * a i| ≤ δ*K*C
  calc
    _ ≤ w * ∑ i, |R i j * a i| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hw
    _ = ∑ i, |R i j| * (w * |a i|) := by
      rw [Finset.mul_sum]
      simp only [abs_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ _ : ι, K * (C/N^2) :=
      Finset.sum_le_sum fun i _ => mul_le_mul ((stationAngularEntry R i j).trans hR)
        (hRaw i) (mul_nonneg hw (abs_nonneg _)) hK
    _ = (Fintype.card ι:ℝ) * (K * (C/N^2)) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (δ*N^2) * (K * (C/N^2)) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg hK (div_nonneg hC (sq_nonneg N)))
    _ = δ*K*C := by field_simp [hN.ne']


end QG.Scalar.Measurements.Stations
