import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationBankPartition

/-! Eventual equality of the two-colour bank mask with the full dyadic partition. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open Canonical.RadialDelay (Windows)
open Scattering (step step_one)
open Scattering.ParticleCalibration (unitBand width)
open private radius rho_mem from QG.Boson.Dyadic
open private norm_leg_le_radius from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearCutJets
open private orbit_bank_mem_iff orbit_bank_radius orbit_bank_mask_sum_union orbit_bank_term_le
  from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationBankPartition

set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem orbit_unit_mask_compact_scale (k : Shell 3) (hk : ∀ i, k i ≠ 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∀ᶠ j : ℕ in atTop, ∀ q ∈ Icc a b,
      orbitUnitMask j (q⁻¹ • k) = (dyadicCut 0).rho (radius (q⁻¹ • k)) ∧
      q ∈ Icc (((j:ℝ)^34)⁻¹) ((j:ℝ)^34) := by
  have hPow (m : ℕ) (hm : m ≠ 0) : Tendsto (fun j : ℕ => (j:ℝ)^m) atTop atTop :=
    (tendsto_pow_atTop hm).comp tendsto_natCast_atTop_atTop
  have hWidth : Tendsto width atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) (hPow 128 (by decide))
    unfold width
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (j^128)
  have hLeg (i : Fin 3) : 0 < ‖k i‖ := norm_pos_iff.mpr (hk i)
  filter_upwards [eventually_all.mpr (fun i : Fin 3 =>
      (hWidth.eventually_ge_atTop (b / ‖k i‖)).and (hWidth.eventually_gt_atTop (‖k i‖ / a))),
    eventually_all.mpr (fun i : Fin 3 => (hPow 100 (by decide)).eventually_ge_atTop (2*b / ‖k i‖)),
    (hPow 34 (by decide)).eventually_ge_atTop a⁻¹, (hPow 34 (by decide)).eventually_ge_atTop b]
    with j hjWidth hjStep hjLow hjHigh q hq
  have hqPos : 0 < q := ha.trans_le hq.1
  have hNorm (i : Fin 3) : ‖(q⁻¹ • k) i‖ = ‖k i‖ / q := by
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqPos.le),
      div_eq_mul_inv, mul_comm]
  have hBand (i : Fin 3) : (q⁻¹ • k) i ∈ unitBand j := by
    change ‖(q⁻¹ • k) i‖ ∈ Ico (width j)⁻¹ (width j)
    rw [hNorm]
    exact ⟨((inv_anti₀ (div_pos hb (hLeg i)) (hjWidth i).1).trans_eq (inv_div _ _)).trans
        (div_le_div_of_nonneg_left (hLeg i).le hqPos hq.2),
      (div_le_div_of_nonneg_left (hLeg i).le ha hq.1).trans_lt (hjWidth i).2⟩
  have hStep (i : Fin 3) : step ((j:ℝ)^100 * ‖(q⁻¹ • k) i‖) = 1 := by
    apply step_one
    rw [hNorm, ← mul_div_assoc]
    exact (le_div_iff₀ hqPos).mpr ((mul_le_mul_of_nonneg_left hq.2 (by norm_num)).trans
      ((div_le_iff₀ (hLeg i)).mp (hjStep i)))
  refine ⟨?_, ((inv_anti₀ (inv_pos.mpr ha) hjLow).trans_eq (inv_inv _)).trans hq.1, hq.2.trans hjHigh⟩
  simp only [orbit_unit_mask_formula, ite_eq_left hBand, hStep, Finset.prod_const_one, mul_one, radius]

theorem orbit_bank_mask_eventually_one (W : Windows) (first : ℕ) (k : Shell 3)
    (hk : ∀ i, k i ≠ 0) : ∀ᶠ l : ℝ in atTop,
      orbitBankMask W first 0 l k + orbitBankMask W first 1 l k = 1 := by
  let R := radius k
  have hR : 0 < R := (norm_pos_iff.mpr (hk 0)).trans_le (norm_leg_le_radius k 0)
  have hStage : Tendsto (fun d : ℕ => W.stage (2^d)) atTop atTop :=
    W.unbounded.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.mp (hStage.eventually
    (orbit_unit_mask_compact_scale k hk (a := R/2) (b := 2*R) (by positivity) (by positivity)))
  let n := max first d₀
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (2 * ((2:ℝ)^n * R)),
    eventually_ge_atTop (2 / R)] with l hl hStart hLarge
  let S := orbitCalibrationBank W first 0 l ∪ orbitCalibrationBank W first 1 l
  let f (z : ℤ) := (dyadicCut 0).rho ((2:ℝ)^z * (R / l))
  have hActive (z : ℤ) (hz : f z ≠ 0) : ∃ d ∈ S, (d:ℤ) = z ∧
      orbitUnitMask (W.stage (2^d)) ((l/(2:ℝ)^d)⁻¹ • k) = f z := by
    have hSupport : (2:ℝ)^z * (R/l) ∈ Ioo (1/2 : ℝ) 2 := rho_mem (dyadicCut 0) hz
    have hnz : (n:ℤ) ≤ z := by
      by_contra! hzn
      have hPow : (2:ℝ)^z ≤ (2:ℝ)^n := by
        rw [← zpow_natCast]
        exact zpow_le_zpow_right₀ (by norm_num) hzn.le
      have hSmall : (2:ℝ)^n * (R/l) ≤ 1/2 := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hl).mpr
        linarith
      exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hPow (div_nonneg hR.le hl.le)).trans hSmall))
        hSupport.1
    let d := z.toNat
    have hCast : (d:ℤ) = z := Int.toNat_of_nonneg (le_trans (by exact_mod_cast Nat.zero_le n) hnz)
    have hnd : n ≤ d := by exact_mod_cast (show (n:ℤ) ≤ (d:ℤ) by rw [hCast]; exact hnz)
    let q := l/(2:ℝ)^d
    have hTwo : 0 < (2:ℝ)^d := by positivity
    have hqPos : 0 < q := div_pos hl hTwo
    have hArg : (2:ℝ)^z * (R/l) = R/q := by
      rw [← hCast, zpow_natCast, show q = l/(2:ℝ)^d from rfl, div_div_eq_mul_div]
      ring
    rw [hArg] at hSupport
    have hq : q ∈ Icc (R/2) (2*R) := by
      refine ⟨(div_le_iff₀ (by norm_num)).mpr ?_, ?_⟩
      · simpa only [mul_comm q 2] using (div_le_iff₀ hqPos).mp hSupport.2.le
      · have h := (le_div_iff₀ hqPos).mp hSupport.1.le
        linarith
    obtain ⟨hPlateau, hRange⟩ := hd₀ d ((le_max_right first d₀).trans hnd) q hq
    have hScale : R/2 * (2:ℝ)^d ≤ l := (le_div_iff₀ hTwo).mp hq.1
    have hOne : 1 ≤ R/2 * l := by
      have h := (div_le_iff₀ hR).mp hLarge
      linarith
    have hPowLe : (2:ℝ)^d ≤ l^2 := calc
      _ ≤ (R/2*l) * (2:ℝ)^d := le_mul_of_one_le_left hTwo.le hOne
      _ = l * (R/2 * (2:ℝ)^d) := by ring
      _ ≤ l^2 := (mul_le_mul_of_nonneg_left hScale hl.le).trans_eq (pow_two l).symm
    have hFloor : d ≤ ⌊l^2⌋₊ := (Nat.le_floor_iff (sq_nonneg l)).mpr
      ((show (d:ℝ) ≤ (2:ℝ)^d by exact_mod_cast (show d < 2^d from Nat.lt_two_pow_self).le).trans hPowLe)
    have hFirst : first ≤ d := (le_max_left first d₀).trans hnd
    have hColor : Nat.sqrt d % 2 = 0 ∨ Nat.sqrt d % 2 = 1 := by omega
    have hMem : d ∈ S := Finset.mem_union.mpr (hColor.imp
      (fun h => orbit_bank_mem_iff.mpr ⟨hFloor, hFirst, h, hRange⟩)
      (fun h => orbit_bank_mem_iff.mpr ⟨hFloor, hFirst, h, hRange⟩))
    refine ⟨d, hMem, hCast, hPlateau.trans ?_⟩
    rw [orbit_bank_radius k hl d, hCast]
  let e : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩
  have hSum : HasSum f (∑ z ∈ S.map e, f z) := by
    refine hasSum_sum_of_ne_finset_zero fun z hz => ?_
    by_contra hNonzero
    obtain ⟨d, hd, hCast, _⟩ := hActive z hNonzero
    exact hz (Finset.mem_map.mpr ⟨d, hd, hCast⟩)
  have hTotal : (∑ z ∈ S.map e, f z) = 1 := hSum.unique ((dyadicCut 0).partition (R/l) (div_pos hR hl))
  rw [orbit_bank_mask_sum_union]
  change (∑ d ∈ S, orbitUnitMask (W.stage (2^d)) ((l/(2:ℝ)^d)⁻¹ • k)) = 1
  rw [← hTotal, Finset.sum_map]
  refine Finset.sum_congr rfl fun d _ => ?_
  change _ = f (d:ℤ)
  by_cases hd : f (d:ℤ) = 0
  · rw [hd]
    exact le_antisymm ((orbit_bank_term_le W k hl d).trans_eq hd)
      (orbit_unit_mask_le_rho (W.stage (2^d)) ((l/(2:ℝ)^d)⁻¹ • k)).1
  · obtain ⟨m, _, hCast, hValue⟩ := hActive (d:ℤ) hd
    simpa only [Int.ofNat.inj hCast] using hValue

end QG.Scalar.Dynamics.Einstein
