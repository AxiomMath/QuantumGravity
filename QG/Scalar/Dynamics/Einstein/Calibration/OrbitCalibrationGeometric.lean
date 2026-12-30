import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationDyadicSum
import Mathlib.Data.Int.Log

/-! A uniform geometric sum over a shifted dyadic grid. -/

noncomputable section

open scoped BigOperators Classical

namespace QG.Scalar.Dynamics.Einstein

open Fields
open private calibrationGeometricWeight_summable from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationDyadicSum

set_option autoImplicit false

/-- The dyadic weight decays on both sides of unit scale. -/
def orbitGeometricPrice (B : ℝ) : ℝ :=
  min (Real.sqrt B) (Real.sqrt B)⁻¹

theorem orbit_geometric_price_nonneg (B : ℝ) : 0 ≤ orbitGeometricPrice B :=
  le_min (Real.sqrt_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))

private theorem geometric_price_grid (e : ℤ) :
    orbitGeometricPrice ((2 : ℝ)^e) = responseCalibrationGeometricWeight e := by
  let s := (2 : ℝ)^e
  change min (Real.sqrt s) (Real.sqrt s)⁻¹ = Real.sqrt (min s s⁻¹)
  by_cases h : s ≤ s⁻¹
  · have hRoot := Real.sqrt_le_sqrt h
    rw [Real.sqrt_inv] at hRoot
    rw [min_eq_left hRoot, min_eq_left h]
  · have h' : s⁻¹ ≤ s := le_of_not_ge h
    have hRoot := Real.sqrt_le_sqrt h'
    rw [Real.sqrt_inv] at hRoot
    rw [min_eq_right hRoot, min_eq_right h', Real.sqrt_inv]

private theorem geometric_price_shift {R s : ℝ} (hR₀ : 1 ≤ R) (hR₁ : R ≤ 2) :
    orbitGeometricPrice (R * s) ≤ 2 * orbitGeometricPrice s := by
  have hR : 0 ≤ R := zero_le_one.trans hR₀
  have hRoot : Real.sqrt R ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, hR₁.trans (by norm_num)⟩
  have hInv : (Real.sqrt R)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hR₀)
  rw [orbitGeometricPrice, Real.sqrt_mul hR, mul_inv_rev, orbitGeometricPrice,
    mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  refine le_min ((min_le_left _ _).trans (mul_le_mul_of_nonneg_right hRoot (Real.sqrt_nonneg _))) ?_
  refine (min_le_right _ _).trans ?_
  rw [mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (hInv.trans (by norm_num : (1 : ℝ) ≤ 2))
    (inv_nonneg.mpr (Real.sqrt_nonneg s))

/-- A direct bound by the summable price on the unit dyadic grid. -/
theorem orbit_geometric_price_int_sum_le {L : ℝ} (hL : 0 < L) (D : Finset ℤ) :
    (∑ e ∈ D, orbitGeometricPrice (L * (2 : ℝ)^e)) ≤
      2 * ∑' e : ℤ, responseCalibrationGeometricWeight e := by
  let k := Int.log 2 L
  let R := L / (2 : ℝ)^k
  have hTwo : (2 : ℝ) ≠ 0 := by norm_num
  have hPow : 0 < (2 : ℝ)^k := by positivity
  have hk₀ : (2 : ℝ)^k ≤ L := by
    simpa only [k, Nat.cast_ofNat] using Int.zpow_log_le_self (b := 2) (by decide) hL
  have hk₁ : L < (2 : ℝ)^(k+1) := by
    simpa only [k, Nat.cast_ofNat] using Int.lt_zpow_succ_log_self (b := 2) (by decide) L
  have hR₀ : 1 ≤ R := (le_div_iff₀ hPow).mpr (by simpa only [one_mul] using hk₀)
  have hR₁ : R ≤ 2 := by
    apply (div_le_iff₀ hPow).mpr
    rw [mul_comm (2 : ℝ), ← zpow_add_one₀ hTwo]
    exact hk₁.le
  let shift (e : ℤ) := k + e
  have hInj : Function.Injective shift := by
    intro a b hab
    exact add_left_cancel hab
  have hGrid (e : ℤ) : L * (2 : ℝ)^e = R * (2 : ℝ)^shift e := by
    calc
      _ = (L / (2 : ℝ)^k * (2 : ℝ)^k) * (2 : ℝ)^e := by rw [div_mul_cancel₀ _ hPow.ne']
      _ = _ := by rw [show shift e = k + e from rfl, zpow_add₀ hTwo, ← mul_assoc]
  calc
    _ ≤ ∑ e ∈ D, 2 * responseCalibrationGeometricWeight (shift e) := by
      apply Finset.sum_le_sum
      intro e _
      rw [hGrid, ← geometric_price_grid]
      exact geometric_price_shift hR₀ hR₁
    _ = 2 * ∑ e ∈ D.image shift, responseCalibrationGeometricWeight e := by
      rw [Finset.sum_image hInj.injOn, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (calibrationGeometricWeight_summable.sum_le_tsum _ (fun e _ => Real.sqrt_nonneg _)) (by norm_num)

theorem orbit_geometric_price_int_sum :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ}, 0 < L → ∀ D : Finset ℤ,
      (∑ e ∈ D, orbitGeometricPrice (L * (2 : ℝ)^e)) ≤ C := by
  refine ⟨2 * ∑' e : ℤ, responseCalibrationGeometricWeight e, ?_, ?_⟩
  · exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => Real.sqrt_nonneg _)
  · intro L hL D
    exact orbit_geometric_price_int_sum_le hL D

theorem orbit_geometric_price_nat_sum :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ}, 0 < L → ∀ D : Finset ℕ,
      (∑ d ∈ D, orbitGeometricPrice (L / (2 : ℝ)^d)) ≤ C := by
  obtain ⟨C, hC, hBound⟩ := orbit_geometric_price_int_sum
  refine ⟨C, hC, ?_⟩
  intro L hL D
  let e (d : ℕ) : ℤ := -(d : ℤ)
  have he : Function.Injective e := by
    intro a b h
    dsimp only [e] at h
    omega
  have hGrid := hBound hL (D.image e)
  rw [Finset.sum_image he.injOn] at hGrid
  simpa only [e, zpow_neg, zpow_natCast, div_eq_mul_inv] using hGrid

end QG.Scalar.Dynamics.Einstein
