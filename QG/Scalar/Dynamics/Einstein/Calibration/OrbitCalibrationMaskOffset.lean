import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationBankPlateau
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Topology.Algebra.Order.Floor

/-! Integer offsets about the dyadic scale of the physical length. -/

noncomputable section

open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open Canonical.RadialDelay (Windows)
open private radius rho_mem from QG.Boson.Dyadic
open private orbit_bank_term_le from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationBankPartition

set_option autoImplicit false
set_option maxHeartbeats 1000000

private def orbitOffsetFloor (l : ℝ) : ℤ := ⌊Real.logb 2 l⌋

private def orbitOffsetScale (l : ℝ) : ℝ := l / (2 : ℝ)^orbitOffsetFloor l

private def orbitOffsetDyad (l : ℝ) (z : ℤ) : ℕ := (orbitOffsetFloor l + z).toNat

private def orbitOffsetIndex (l : ℝ) : ℕ ↪ ℤ :=
  ⟨fun d => (d : ℤ) - orbitOffsetFloor l, fun d e h => by
    change (d : ℤ) - orbitOffsetFloor l = (e : ℤ) - orbitOffsetFloor l at h
    omega⟩

private def orbitOffsetBit (W : Windows) (first i : ℕ) (l : ℝ) (z : ℤ) : ℝ :=
  if z ∈ (orbitCalibrationBank W first i l).map (orbitOffsetIndex l) then 1 else 0

private def orbitOffsetTerm (W : Windows) (first i : ℕ) (l : ℝ) (k : Shell 3) (z : ℤ) : ℝ :=
  orbitOffsetBit W first i l z *
    orbitUnitMask (W.stage (2^orbitOffsetDyad l z)) ((l/(2:ℝ)^orbitOffsetDyad l z)⁻¹ • k)

private theorem orbit_offset_scale_mem {l : ℝ} (hl : 0 < l) : orbitOffsetScale l ∈ Icc 1 2 := by
  have hTwo : (1 : ℝ) < 2 := by norm_num
  have hLow : (2 : ℝ)^orbitOffsetFloor l ≤ l := by
    rw [← Real.rpow_intCast]
    exact (Real.le_logb_iff_rpow_le hTwo hl).mp (Int.floor_le _)
  have hHigh : l < (2 : ℝ)^(orbitOffsetFloor l + 1) := by
    rw [← Real.rpow_intCast, Int.cast_add, Int.cast_one]
    exact (Real.logb_lt_iff_lt_rpow hTwo hl).mp (Int.lt_floor_add_one _)
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one] at hHigh
  have hPos : 0 < (2 : ℝ)^orbitOffsetFloor l := by positivity
  exact ⟨(le_div_iff₀ hPos).mpr (by simpa only [one_mul] using hLow),
    (div_le_iff₀ hPos).mpr (by simpa only [mul_comm] using hHigh.le)⟩

private theorem orbit_offset_floor_tendsto : Tendsto orbitOffsetFloor atTop atTop :=
  tendsto_floor_atTop.comp (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2))

private theorem orbit_offset_stage_tendsto (W : Windows) (z : ℤ) :
    Tendsto (fun l => W.stage (2^orbitOffsetDyad l z)) atTop atTop := by
  have hDyad : Tendsto (fun l => orbitOffsetDyad l z) atTop atTop := by
    refine tendsto_atTop.2 fun d => ?_
    filter_upwards [orbit_offset_floor_tendsto.eventually_ge_atTop ((d : ℤ) - z)] with l hl
    change d ≤ (orbitOffsetFloor l + z).toNat
    omega
  exact W.unbounded.comp ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp hDyad)

private theorem orbit_offset_dyad_index (l : ℝ) (d : ℕ) :
    orbitOffsetDyad l (orbitOffsetIndex l d) = d := by
  change (orbitOffsetFloor l + ((d : ℤ) - orbitOffsetFloor l)).toNat = d
  rw [show orbitOffsetFloor l + ((d : ℤ) - orbitOffsetFloor l) = (d : ℤ) by omega]
  exact Int.toNat_natCast d

private theorem orbit_offset_scale_eq {l : ℝ} {z : ℤ} (hz : 0 ≤ orbitOffsetFloor l + z) :
    l / (2 : ℝ)^orbitOffsetDyad l z = orbitOffsetScale l / (2 : ℝ)^z := by
  rw [← zpow_natCast, show (orbitOffsetDyad l z : ℤ) = orbitOffsetFloor l + z from Int.toNat_of_nonneg hz,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), orbitOffsetScale, div_div]

private theorem orbit_offset_radius_eq {l : ℝ} (hl : 0 < l) (r : ℝ) (d : ℕ) :
    (2 : ℝ)^(d : ℤ) * (r / l) = (2 : ℝ)^(orbitOffsetIndex l d) * (r / orbitOffsetScale l) := by
  have hPos : (2 : ℝ)^orbitOffsetFloor l ≠ 0 := by positivity
  change _ = (2 : ℝ)^((d : ℤ) - orbitOffsetFloor l) * (r / (l / (2 : ℝ)^orbitOffsetFloor l))
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), div_div_eq_mul_div]
  field_simp

private theorem orbit_offset_radial_support {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset ℤ, ∀ {B : ℝ}, B ∈ Icc 1 2 → ∀ z ∉ s,
      (dyadicCut 0).rho ((2 : ℝ)^z * (r / B)) = 0 := by
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (max (2 * r) (4 / r)) (by norm_num : (1:ℝ) < 2)
  have haLow : 2 * r ≤ (2 : ℝ)^a := (le_max_left _ _).trans ha.le
  have haHigh : 4 / r ≤ (2 : ℝ)^a := (le_max_right _ _).trans ha.le
  refine ⟨Finset.Icc (-(a : ℤ)) (a : ℤ), ?_⟩
  intro B hB z hz
  have hBPos : 0 < B := zero_lt_one.trans_le hB.1
  by_contra hRho
  have hSupp := rho_mem (dyadicCut 0) hRho
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hz
  rcases hz with hlo | hhi
  · have hp : (2 : ℝ)^z ≤ ((2 : ℝ)^a)⁻¹ := by
      rw [← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ (by norm_num) hlo.le
    have hSmall : (2 : ℝ)^z * (r / B) ≤ 1 / 2 := calc
      _ ≤ ((2 : ℝ)^a)⁻¹ * (r / B) := mul_le_mul_of_nonneg_right hp (by positivity)
      _ ≤ ((2 : ℝ)^a)⁻¹ * r := by
        exact mul_le_mul_of_nonneg_left (div_le_self hr.le hB.1) (by positivity)
      _ = r / (2 : ℝ)^a := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    exact (not_lt_of_ge hSmall) hSupp.1
  · have hp : (2 : ℝ)^a ≤ (2 : ℝ)^z := by
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) hhi.le
    have hBig : 2 ≤ (2 : ℝ)^z * (r / B) := calc
      _ ≤ (2 : ℝ)^a * (r / 2) := by
        rw [← mul_div_assoc]
        exact (le_div_iff₀ (by norm_num)).mpr (by linarith [(div_le_iff₀ hr).mp haHigh])
      _ ≤ (2 : ℝ)^a * (r / B) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hr.le hBPos hB.2) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)
    exact (not_lt_of_ge hBig) hSupp.2

private theorem orbit_bank_mask_offset_sum (W : Windows) (first i : ℕ) {l : ℝ} (hl : 0 < l)
    (k : Shell 3) (s : Finset ℤ)
    (hs : ∀ z ∉ s, (dyadicCut 0).rho ((2 : ℝ)^z * (radius k / orbitOffsetScale l)) = 0) :
    orbitBankMask W first i l k = ∑ z ∈ s, orbitOffsetTerm W first i l k z := by
  let S := (orbitCalibrationBank W first i l).map (orbitOffsetIndex l)
  have hMem (d : ℕ) (hd : d ∈ orbitCalibrationBank W first i l) :
      orbitOffsetIndex l d ∈ (orbitCalibrationBank W first i l).map (orbitOffsetIndex l) :=
    Finset.mem_map.mpr ⟨d, hd, rfl⟩
  have hTerm (d : ℕ) (hd : d ∈ orbitCalibrationBank W first i l) :
      orbitOffsetTerm W first i l k (orbitOffsetIndex l d) =
        orbitUnitMask (W.stage (2^d)) ((l/(2:ℝ)^d)⁻¹ • k) := by
    simp only [orbitOffsetTerm, orbitOffsetBit, hMem d hd, ite_true,
      orbit_offset_dyad_index, one_mul]
  calc
    _ = ∑ z ∈ S, orbitOffsetTerm W first i l k z := by
      unfold orbitBankMask
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun d hd => (hTerm d hd).symm
    _ = ∑ z ∈ S ∩ s, orbitOffsetTerm W first i l k z := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro z hz hzInter
      have hzOutside : z ∉ s := fun h => hzInter (Finset.mem_inter.mpr ⟨hz, h⟩)
      obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hz
      rw [hTerm d hd]
      refine le_antisymm ?_ (orbit_unit_mask_bounds _ _).1
      rw [← hs _ hzOutside]
      exact (orbit_bank_term_le W k hl d).trans_eq (congrArg (dyadicCut 0).rho (orbit_offset_radius_eq hl _ d))
    _ = ∑ z ∈ s, orbitOffsetTerm W first i l k z := by
      apply Finset.sum_subset Finset.inter_subset_right
      intro z hz hzInter
      have hz' : z ∉ S := fun h => hzInter (Finset.mem_inter.mpr ⟨h, hz⟩)
      simp only [orbitOffsetTerm, orbitOffsetBit, S] at hz' ⊢
      rw [ite_eq_right hz', zero_mul]

end QG.Scalar.Dynamics.Einstein
