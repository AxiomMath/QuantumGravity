import QG.Boson.Coordinates
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A Hilbert norm bound from finite domination on every spin coordinate. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition

set_option autoImplicit false

/-- A finite sum that dominates the modulus in each spin coordinate controls
the full Fock norm by the number of summands times their common norm bound. -/
theorem newton_wave_sum {H : Hilbert} (S : Sectors H) {ι : Type} [Fintype ι]
    {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) {u : H.E} {v : ι → H.E}
    (hv : ∀ i, ‖v i‖ ≤ B)
    (hw : ∀ n, ∀ᵐ k ∂volume, ∀ σ, ‖S.wave n u k σ‖ ≤ K * ∑ i, ‖S.wave n (v i) k σ‖) :
    ‖u‖ ≤ K * (Fintype.card ι : ℝ) * B := by
  have hCoordinate (j : WaveIndex) (z : H.E) :
      ‖S.coordinate j z‖ ^ 2 = ∫ k, ‖S.wave j.1 z k j.2‖ ^ 2 ∂waveMeasure j :=
    sqNorm ((S.valid j.1 z).1 j.2)
  have hIntegrable (j : WaveIndex) (z : H.E) :
      Integrable (fun k => ‖S.wave j.1 z k j.2‖ ^ 2) (waveMeasure j) :=
    ((S.valid j.1 z).1 j.2).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hPoint (j : WaveIndex) : ‖S.coordinate j u‖ ^ 2 ≤
      (K ^ 2 * (Fintype.card ι : ℝ)) * ∑ i, ‖S.coordinate j (v i)‖ ^ 2 := by
    simp only [hCoordinate]
    rw [← integral_finsetSum _ (fun i _ => hIntegrable j (v i)), ← integral_const_mul]
    refine integral_mono_ae (hIntegrable j u)
      ((integrable_finsetSum _ (fun i _ => hIntegrable j (v i))).const_mul _) ?_
    filter_upwards [hw j.1] with k hk
    have hCauchy : (∑ i, ‖S.wave j.1 (v i) k j.2‖) ^ 2 ≤
        (Fintype.card ι : ℝ) * ∑ i, ‖S.wave j.1 (v i) k j.2‖ ^ 2 := by
      simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun _ : ι => (1 : ℝ)) (fun i => ‖S.wave j.1 (v i) k j.2‖))
    calc
      ‖S.wave j.1 u k j.2‖ ^ 2 ≤ (K * ∑ i, ‖S.wave j.1 (v i) k j.2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hk j.2) 2
      _ = K ^ 2 * (∑ i, ‖S.wave j.1 (v i) k j.2‖) ^ 2 := by rw [mul_pow]
      _ ≤ K ^ 2 * ((Fintype.card ι : ℝ) * ∑ i, ‖S.wave j.1 (v i) k j.2‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hCauchy (sq_nonneg _)
      _ = _ := by rw [mul_assoc]
  have hSummed : HasSum (fun j : WaveIndex => ∑ i, ‖S.coordinate j (v i)‖ ^ 2)
      (∑ i, ‖v i‖ ^ 2) := hasSum_sum (s := Finset.univ) (fun i _ => S.coordinate_sum (v i))
  have hScaled := hSummed.mul_left (K ^ 2 * (Fintype.card ι : ℝ))
  have hBound := (S.coordinate_sum u).summable.tsum_le_tsum hPoint hScaled.summable
  rw [(S.coordinate_sum u).tsum_eq, hScaled.tsum_eq] at hBound
  have hFinite : (∑ i, ‖v i‖ ^ 2) ≤ (Fintype.card ι : ℝ) * B ^ 2 := calc
    _ ≤ ∑ _i : ι, B ^ 2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hv i) 2
    _ = _ := by simp [nsmul_eq_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hK (Nat.cast_nonneg _)) hB)).mp
  calc
    ‖u‖ ^ 2 ≤ (K ^ 2 * (Fintype.card ι : ℝ)) * ∑ i, ‖v i‖ ^ 2 := hBound
    _ ≤ (K ^ 2 * (Fintype.card ι : ℝ)) * ((Fintype.card ι : ℝ) * B ^ 2) :=
      mul_le_mul_of_nonneg_left hFinite (by positivity)
    _ = _ := by ring

end QG.Scalar.Fields
