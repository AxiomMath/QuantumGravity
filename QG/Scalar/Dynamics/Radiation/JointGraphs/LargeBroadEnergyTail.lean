import QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowCompatibility
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight

/-! An energy-tail estimate from polynomial bounds on compressed inputs. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition QG.Spectral
open QG.Scalar.Fields
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
open private softFlight_high_tail from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight

set_option autoImplicit false

/-- A uniform degree-`k` bound on capped inputs controls the discarded
tail on every graph of order strictly greater than `k`. -/
theorem broad_energy_tail {H : Hilbert} (E : Spectrum H) {k m : ℕ} (hkm : k < m)
    {B : ℝ} (hB : 1 ≤ B) (T : Op H)
    (hT : ∀ A ≥ B, ∀ u, E.P (Iic A) u = u → ‖T u‖ ≤ A^k * ‖u‖)
    {v z : H.E} (hv : Graph (E.power m) v z) :
    ‖T v - T (E.P (Iic B) v)‖ ≤ (2 : ℝ)^(k+1) * B^k * (B^m)⁻¹ * ‖z‖ := by
  let A (n : ℕ) := (2 : ℝ)^n * B
  let F (n : ℕ) := T (E.P (Iic (A n)) v)
  let K := (2 : ℝ)^k * B^k * (B^m)⁻¹ * ‖z‖
  have hB₀ := zero_lt_one.trans_le hB
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hA (n : ℕ) : B ≤ A n := le_mul_of_one_le_left hB₀.le (one_le_pow₀ (by norm_num))
  have hA₀ (n : ℕ) : 0 < A n := hB₀.trans_le (hA n)
  have hNext (n : ℕ) : A (n+1) = 2 * A n := by
    dsimp only [A]
    rw [pow_succ]
    ring
  have hMono (n : ℕ) : A n ≤ A (n+1) := by
    rw [hNext]
    exact le_mul_of_one_le_left (hA₀ n).le (by norm_num)
  have hSplit (n : ℕ) : v - E.P (Iic (A n)) v = E.P (Ioi (A n)) v := by
    have h := outer_projection_compl E (measurableSet_Iic (a := A n)) v
    rw [compl_Iic] at h
    exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using h.symm)
  have hTail (n : ℕ) : ‖E.P (Ioi (A n)) v‖ ≤ (A n)^(-(m : ℝ)) * ‖z‖ :=
    (softFlight_high_tail E (Nat.cast_nonneg m) (hA₀ n).le hv).trans
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (hA₀ n) (le_add_of_nonneg_left zero_le_one)
          (neg_nonpos.mpr (Nat.cast_nonneg m))) (norm_nonneg _))
  have hGeom (n : ℕ) : ((2 : ℝ)^n)^k * (((2 : ℝ)^n)^m)⁻¹ ≤ (1/2 : ℝ)^n := by
    let x := (2 : ℝ)^n
    have hx : 0 < x := by dsimp only [x]; positivity
    have hx₁ : 1 ≤ x := one_le_pow₀ (by norm_num)
    calc
      _ ≤ x^k * (x^(k+1))⁻¹ :=
        mul_le_mul_of_nonneg_left
          (inv_anti₀ (pow_pos hx _) (pow_le_pow_right₀ hx₁ (Nat.succ_le_of_lt hkm)))
          (pow_nonneg hx.le _)
      _ = x⁻¹ := by rw [pow_succ, mul_inv_rev, ← mul_assoc, mul_right_comm,
        mul_inv_cancel₀ (pow_ne_zero _ hx.ne'), one_mul]
      _ = _ := by dsimp only [x]; rw [← inv_pow, one_div]
  have hStep (n : ℕ) : ‖F (n+1) - F n‖ ≤ K * (1/2 : ℝ)^n := by
    let w := E.P (Ioi (A n)) v
    let P := E.P (Iic (A (n+1)))
    have hAbsorb : P (E.P (Iic (A n)) v) = E.P (Iic (A n)) v :=
      DFunLike.congr_fun (wickVertexDyadic_windowAbsorb E (hMono n)).1 v
    have hFix : P (P w) = P w :=
      DFunLike.congr_fun (wickVertexDyadic_windowAbsorb E (le_refl (A (n+1)))).1 w
    have hDiff : F (n+1) - F n = T (P w) := by
      dsimp only [F, w]
      rw [← hSplit, map_sub, hAbsorb, map_sub]
    have hContract : ‖P w‖ ≤ ‖w‖ := (fromSpectral E).toEvents.contract measurableSet_Iic w
    calc
      _ ≤ A (n+1)^k * ‖P w‖ := by rw [hDiff]; exact hT _ (hA (n+1)) _ hFix
      _ ≤ A (n+1)^k * ((A n)^(-(m : ℝ)) * ‖z‖) :=
        mul_le_mul_of_nonneg_left (hContract.trans (hTail n)) (pow_nonneg (hA₀ _).le _)
      _ = K * (((2 : ℝ)^n)^k * (((2 : ℝ)^n)^m)⁻¹) := by
        rw [Real.rpow_neg (hA₀ n).le, Real.rpow_natCast, hNext, mul_pow]
        simp only [A, K, mul_pow, mul_inv_rev]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hGeom n) hK
  have hUniform (n : ℕ) : ‖F n - F 0‖ ≤ 2*K := by
    have hDist := dist_le_range_sum_of_dist_le (f := F) n
      (d := fun j => K * (1/2 : ℝ)^j) (fun {j} _ => by rw [dist_comm, dist_eq_norm]; exact hStep j)
    rw [dist_comm, dist_eq_norm, ← Finset.mul_sum] at hDist
    exact hDist.trans ((mul_le_mul_of_nonneg_left (sum_geometric_two_le n) hK).trans_eq (mul_comm _ _))
  have hAt : Tendsto A atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const hB₀
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr ((Nat.zero_le k).trans_lt hkm)
  have hDecay : Tendsto (fun n => (A n)^(-(m : ℝ)) * ‖z‖) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_mul] using
      ((tendsto_rpow_neg_atTop hm).comp hAt).mul_const ‖z‖
  have hConv : Tendsto (fun n => E.P (Iic (A n)) v) atTop (𝓝 v) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hDecay
    rw [dist_comm, dist_eq_norm, hSplit]
    exact hTail n
  have hF : Tendsto F atTop (𝓝 (T v)) := (T.continuous.tendsto v).comp hConv
  have hLimit : ‖T v - F 0‖ ≤ 2*K := le_of_tendsto' (hF.sub tendsto_const_nhds).norm hUniform
  have hF₀ : F 0 = T (E.P (Iic B) v) := by simp only [F, A, pow_zero, one_mul]
  calc
    _ = ‖T v - F 0‖ := by rw [hF₀]
    _ ≤ 2*K := hLimit
    _ = _ := by dsimp only [K]; rw [pow_succ]; ring

end QG.Scalar.Dynamics.Radiation
