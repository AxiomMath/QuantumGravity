import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationBankMask
import QG.Scalar.Laboratory.Newton.Shear.NewtonShearPlateau

/-! Domination of the finite bank mask by the dyadic partition of unity. -/

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open Canonical.RadialDelay (Windows)
open private radius rho_zero from QG.Boson.Dyadic
open private radius_smul_of_nonneg from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearCutJets

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem orbit_bank_mem_iff {W : Windows} {first i d : ℕ} {l : ℝ} :
    d ∈ orbitCalibrationBank W first i l ↔
      d ≤ ⌊l^2⌋₊ ∧ first ≤ d ∧ Nat.sqrt d % 2 = i ∧ orbitCalibrationRange W l d := by
  simp only [orbitCalibrationBank, Finset.mem_filter, Finset.mem_Iic]

private theorem orbit_bank_mask_sum_union (W : Windows) (first : ℕ) (l : ℝ) (k : Shell 3) :
    orbitBankMask W first 0 l k + orbitBankMask W first 1 l k =
      ∑ d ∈ orbitCalibrationBank W first 0 l ∪ orbitCalibrationBank W first 1 l,
        orbitUnitMask (W.stage (2^d)) ((l/(2:ℝ)^d)⁻¹ • k) := by
  have hDisjoint : Disjoint (orbitCalibrationBank W first 0 l) (orbitCalibrationBank W first 1 l) := by
    refine Finset.disjoint_left.mpr fun d h0 h1 => ?_
    have h := ((orbit_bank_mem_iff.mp h0).2.2.1).symm.trans (orbit_bank_mem_iff.mp h1).2.2.1
    omega
  rw [Finset.sum_union hDisjoint]
  rfl

private theorem orbit_bank_radius (k : Shell 3) {l : ℝ} (hl : 0 < l) (d : ℕ) :
    radius ((l/(2:ℝ)^d)⁻¹ • k) = (2:ℝ)^(d:ℤ) * (radius k / l) := by
  rw [radius_smul_of_nonneg _ (by positivity), inv_div, zpow_natCast]
  ring

private theorem orbit_bank_term_le (W : Windows) (k : Shell 3) {l : ℝ} (hl : 0 < l) (d : ℕ) :
    orbitUnitMask (W.stage (2^d)) ((l/(2:ℝ)^d)⁻¹ • k) ≤
      (dyadicCut 0).rho ((2:ℝ)^(d:ℤ) * (radius k / l)) := by
  have h := (orbit_unit_mask_le_rho (W.stage (2^d)) ((l/(2:ℝ)^d)⁻¹ • k)).2
  change _ ≤ (dyadicCut 0).rho (radius ((l/(2:ℝ)^d)⁻¹ • k)) at h
  rwa [orbit_bank_radius k hl d] at h

private theorem orbit_bank_radial_sum_le_one (S : Finset ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∑ d ∈ S, (dyadicCut 0).rho ((2:ℝ)^(d:ℤ) * t)) ≤ 1 := by
  rcases eq_or_lt_of_le ht with hz | hp
  · subst t
    simp only [mul_zero, rho_zero, Finset.sum_const_zero, zero_le_one]
  · let e : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩
    have hPart := (dyadicCut 0).partition t hp
    calc
      _ = ∑ d ∈ S.map e, (dyadicCut 0).rho ((2:ℝ)^d * t) := by rw [Finset.sum_map]; rfl
      _ ≤ 1 := by
        rw [← hPart.tsum_eq]
        exact hPart.summable.sum_le_tsum _ fun d _ => (dyadicCut 0).positive ((2:ℝ)^d * t)

theorem orbit_bank_mask_bounds (W : Windows) (first i : ℕ) {l : ℝ} (hl : 0 < l) (k : Shell 3) :
    orbitBankMask W first i l k ∈ Icc 0 1 := by
  refine ⟨orbit_bank_mask_nonneg W first i l k, ?_⟩
  exact (Finset.sum_le_sum fun d _ => orbit_bank_term_le W k hl d).trans
    (orbit_bank_radial_sum_le_one _ (div_nonneg (Real.sqrt_nonneg _) hl.le))

theorem orbit_bank_mask_two_le_one (W : Windows) (first : ℕ) {l : ℝ} (hl : 0 < l) (k : Shell 3) :
    orbitBankMask W first 0 l k + orbitBankMask W first 1 l k ≤ 1 := by
  rw [orbit_bank_mask_sum_union]
  exact (Finset.sum_le_sum fun d _ => orbit_bank_term_le W k hl d).trans
    (orbit_bank_radial_sum_le_one _ (div_nonneg (Real.sqrt_nonneg _) hl.le))

end QG.Scalar.Dynamics.Einstein
