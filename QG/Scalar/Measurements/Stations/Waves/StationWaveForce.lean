import Mathlib.Data.Nat.Choose.Bounds
import QG.Scalar.Measurements.Stations.Waves.StationWaveCurrent

/-! The lower time jets control the forcing in the differentiated wave equation. -/

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

/-- The forcing from differentiating the potential costs two powers of
the degree in the lower energies, with a constant depending only on the
coefficient bounds and differentiation order. -/
theorem stationWaveForce {B : ℝ} (hB : 1 ≤ B) (d : ℕ) :
    ∃ C > (0:ℝ), ∀ {D : ℝ}, 1 ≤ D →
    ∀ (W : ℝ × ℝ → ℝ) (V : ℕ → ℝ) (Y : ℕ → ℝ × ℝ → ℝ) (p : ℝ × ℝ),
      1 ≤ W p → D^2 ≤ B * W p → |W p - V 0| ≤ B →
      (∀ i, 0 < i → i ≤ d → |V i| ≤ B * D^2) →
      ∀ j ≤ d, stationWaveResidual W (Y j) p =
        (W p - V 0)*Y j p - ∑ i ∈ Finset.range j, (j.choose i:ℝ) * (V (j-i)*Y i p) →
        (stationWaveResidual W (Y j) p)^2 ≤ C *
          (stationWaveDensity W (Y j) p +
            D^2 * ∑ i ∈ Finset.range j, stationWaveDensity W (Y i) p) := by
  let L := (2:ℝ)^d
  let H := (d:ℝ) * L^2 * B^3
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  refine ⟨max (2*B^2) (2*H), (by positivity : 0 < 2*B^2).trans_le (le_max_left _ _), ?_⟩
  intro D hD W V Y p hW hScale hMain hV j hj hResidual
  let E (i : ℕ) := stationWaveDensity W (Y i) p
  let U (i : ℕ) := Y i p
  let c (i : ℕ) := (j.choose i:ℝ) * V (j-i)
  have hEnergy (i : ℕ) : W p * (U i)^2 ≤ E i := by
    unfold E U stationWaveDensity
    linarith only [sq_nonneg (angularSliceDeriv (Y i) p), sq_nonneg (radialSliceDeriv (Y i) p)]
  have hValue (i : ℕ) : (U i)^2 ≤ E i := by
    calc
      _ = 1 * (U i)^2 := (one_mul _).symm
      _ ≤ W p * (U i)^2 := mul_le_mul_of_nonneg_right hW (sq_nonneg _)
      _ ≤ E i := hEnergy i
  have hE (i : ℕ) : 0 ≤ E i := (sq_nonneg _).trans (hValue i)
  have hLeading : ((W p - V 0)*U j)^2 ≤ B^2 * E j := by
    rw [mul_pow]
    have hSq : (W p - V 0)^2 ≤ B^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hMain 2
    exact mul_le_mul hSq (hValue j) (sq_nonneg _) (sq_nonneg _)
  have hCoeff (i : ℕ) (hi : i ∈ Finset.range j) : |c i| ≤ L * (B * D^2) := by
    have hiLt := Finset.mem_range.mp hi
    have hChoose : (j.choose i:ℝ) ≤ L := by
      dsimp only [L]
      exact_mod_cast (Nat.choose_le_two_pow j i).trans (Nat.pow_le_pow_right (by decide) hj)
    have hVBound := hV (j-i) (Nat.sub_pos_of_lt hiLt) ((Nat.sub_le j i).trans hj)
    dsimp only [c]
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul hChoose hVBound (abs_nonneg _) (by positivity)
  have hCoeffSum :
      (∑ i ∈ Finset.range j, (c i)^2) ≤ (d:ℝ) * (L * (B * D^2))^2 := by
    calc
      _ ≤ ∑ _i ∈ Finset.range j, (L * (B * D^2))^2 :=
        Finset.sum_le_sum fun i hi => by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hCoeff i hi) 2
      _ = (j:ℝ) * (L * (B * D^2))^2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (sq_nonneg _)
  have hTransfer : D^2 * (∑ i ∈ Finset.range j, (U i)^2) ≤
      B * ∑ i ∈ Finset.range j, E i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      _ ≤ (B * W p) * (U i)^2 := mul_le_mul_of_nonneg_right hScale (sq_nonneg _)
      _ = B * (W p * (U i)^2) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hEnergy i) hB₀
  have hForce :
      (∑ i ∈ Finset.range j, (j.choose i:ℝ) * (V (j-i)*Y i p))^2 ≤
        H * (D^2 * ∑ i ∈ Finset.range j, E i) := by
    calc
      _ = (∑ i ∈ Finset.range j, c i * U i)^2 := by simp only [c, U, mul_assoc]
      _ ≤ (∑ i ∈ Finset.range j, (c i)^2) * ∑ i ∈ Finset.range j, (U i)^2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (d:ℝ) * (L * (B * D^2))^2 * ∑ i ∈ Finset.range j, (U i)^2 :=
        mul_le_mul_of_nonneg_right hCoeffSum (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (d:ℝ) * L^2 * B^2 * D^2 * (D^2 * ∑ i ∈ Finset.range j, (U i)^2) := by ring
      _ ≤ (d:ℝ) * L^2 * B^2 * D^2 * (B * ∑ i ∈ Finset.range j, E i) :=
        mul_le_mul_of_nonneg_left hTransfer (by positivity)
      _ = _ := by dsimp only [H]; ring
  rw [hResidual]
  change (((W p - V 0)*U j) - ∑ i ∈ Finset.range j, (j.choose i:ℝ) * (V (j-i)*Y i p))^2 ≤
    max (2*B^2) (2*H) * (E j + D^2 * ∑ i ∈ Finset.range j, E i)
  calc
    _ ≤ 2 * ((W p - V 0)*U j)^2 +
        2 * (∑ i ∈ Finset.range j, (j.choose i:ℝ) * (V (j-i)*Y i p))^2 := by
      nlinarith only [sq_nonneg ((W p - V 0)*U j +
        ∑ i ∈ Finset.range j, (j.choose i:ℝ) * (V (j-i)*Y i p))]
    _ ≤ 2 * (B^2 * E j) + 2 * (H * (D^2 * ∑ i ∈ Finset.range j, E i)) :=
      add_le_add (mul_le_mul_of_nonneg_left hLeading (by norm_num))
        (mul_le_mul_of_nonneg_left hForce (by norm_num))
    _ = (2*B^2) * E j + (2*H) * (D^2 * ∑ i ∈ Finset.range j, E i) := by ring
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (hE j))
        (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => hE i)))

end QG.Scalar.Measurements.Stations
