import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationBank
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationGraph
import QG.Scalar.Dynamics.Einstein.Fluctuations.JointFree
import QG.Scalar.Dynamics.Einstein.Fluctuations.RapidJoint
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

/-! The finite calibration sum transfers from rapidly approximating energy cuts. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Scattering QG.Spectral
open Canonical.RadialDelay (Windows)
open Scattering.ParticleCalibration (Calibration Table)
open Scattering.RadialRegistration (base)
open private reached_wait_capped_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

/-- The calibration identity on capped approximants gives every inverse-power
bound on the discrepancy for the original columns. -/
theorem orbit_calibration_transfer {c : Constants} {W : Windows} {start D : ℝ}
    {first : ℕ} {F : Table c} (cal : Calibration c W start D first F) (i : ℕ)
    {L : ℕ → ℝ} {u : ℕ → completedHilbert.E} (hL : Tendsto L atTop atTop)
    (hu : PolynomialColumn (completedSectors.jointEnergy c.hbar 1) L u)
    (hCut : ∀ p > (0:ℝ), ∀ᶠ n in atTop, ∃ z : completedHilbert.E, ‖u n-z‖ ≤ (L n)^(-p) ∧
      boundedEnergy (base c) (2*L n) z ∧
      Graph (cal.colour i).spectrum.operator z (orbitCalibrationSum c W start D first F i (L n) z))
    {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop, ∃ y : completedHilbert.E, Graph (cal.colour i).spectrum.operator (u n) y ∧
      ‖y - orbitCalibrationSum c W start D first F i (L n) (u n)‖ ≤ (L n)^(-p) := by
  obtain ⟨C, hC, hColour⟩ := orbit_calibration_graph cal i
  obtain ⟨a, hHigh⟩ := hu 36
  let E : Spectrum completedHilbert := (base c).F.energy
  have hE : E.nonnegative := (completedSectors.energyScale c.quantum).nonnegative
  let A := max a 0
  have hA : 0 ≤ A := le_max_right _ _
  let K : ℝ := 1 + 2*(3:ℝ)^(36:ℝ)
  let b := A+37
  let q := 2*(p+1)+b
  have hq : 0 < q := by dsimp only [q,b]; positivity
  filter_upwards [hHigh, hCut q hq, hL.eventually_ge_atTop (2:ℝ),
    hL.eventually_ge_atTop K, hL.eventually_ge_atTop (C+1)]
    with n hHigh hCut hTwo hK hTotal
  let l := L n
  have hl : 1 ≤ l := (by norm_num : (1:ℝ) ≤ 2).trans hTwo
  have hl₀ := zero_lt_one.trans_le hl
  obtain ⟨w, hw, hwN⟩ := hHigh
  obtain ⟨v, hv, hvN⟩ := free_of_joint_graph completedSectors c.quantum 36 hw
  obtain ⟨z, hNear, hCap, hCutGraph⟩ := hCut
  obtain ⟨vCut, hvCut, hvCutN⟩ := reached_wait_capped_power E hE
    (show 0 ≤ 2*l by positivity) (show (0:ℝ) ≤ 36 by norm_num) hCap
  have huN : ‖v‖ ≤ l^A := hvN.trans (hwN.trans
    (Real.rpow_le_rpow_of_exponent_le hl (le_max_left _ _)))
  have hzN : ‖z‖ ≤ 2*l^A := calc
    ‖z‖ = ‖u n - (u n-z)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖u n‖ + ‖u n-z‖ := norm_sub_le _ _
    _ ≤ l^A + l^A := add_le_add
      ((powerExpansive hE (by norm_num) hv).trans huN)
      (hNear.trans ((Real.rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr hq.le)).trans
        (Real.one_le_rpow hl hA)))
    _ = 2*l^A := (two_mul _).symm
  have hCutN : ‖vCut‖ ≤ (2*(3:ℝ)^(36:ℝ)) * l^(A+36) := calc
    _ ≤ (1+2*l)^(36:ℝ) * ‖z‖ := hvCutN
    _ ≤ (3*l)^(36:ℝ) * (2*l^A) := mul_le_mul
      (Real.rpow_le_rpow (by positivity) (by linarith only [hl]) (by norm_num))
      hzN (norm_nonneg _) (by positivity)
    _ = (2*(3:ℝ)^(36:ℝ)) * (l^A * l^(36:ℝ)) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hl₀.le]
      ring
    _ = _ := by rw [Real.rpow_add hl₀]
  have hDiffN : ‖v-vCut‖ ≤ l^b := calc
    _ ≤ l^A + (2*(3:ℝ)^(36:ℝ)) * l^(A+36) := (norm_sub_le _ _).trans (add_le_add huN hCutN)
    _ ≤ l^(A+36) + (2*(3:ℝ)^(36:ℝ)) * l^(A+36) := add_le_add
      (Real.rpow_le_rpow_of_exponent_le hl (show A ≤ A+36 by linarith)) le_rfl
    _ = K * l^(A+36) := by dsimp only [K]; ring
    _ ≤ l * l^(A+36) := mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hl₀.le _)
    _ = l^(1:ℝ) * l^(A+36) := by rw [Real.rpow_one]
    _ = l^b := by rw [← Real.rpow_add hl₀]; congr 1; dsimp only [b]; ring
  have hZero : Graph (E.power 0) (u n-z) (u n-z) := (powerZero E _ _).mpr rfl
  obtain ⟨e, he, heN⟩ := powerMidpoint hE (by norm_num : (0:ℝ) ≤ 36) hZero (graphSub hv hvCut)
  rw [show (0+36)/2 = (18:ℝ) by norm_num] at he
  have hMidN : ‖e‖ ≤ l^(-(p+1)) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.rpow_nonneg hl₀.le _)).mp
    refine heN.trans ((mul_le_mul hNear hDiffN (norm_nonneg _) (Real.rpow_nonneg hl₀.le _)).trans_eq ?_)
    rw [← Real.rpow_add hl₀, ← Real.rpow_mul_natCast hl₀.le]
    congr 1
    dsimp only [q]
    push_cast
    ring
  obtain ⟨out, hd, hdN⟩ := hColour he
  let d : completedHilbert.E := out
  change Graph (cal.colour i).spectrum.operator (u n-z) d at hd
  change ‖d‖ ≤ C*‖e‖ at hdN
  let T := orbitCalibrationSum c W start D first F i l
  have hGraph := graphMem.mpr ((cal.colour i).spectrum.operator.graph.add_mem
    (graphMem.mp hd) (graphMem.mp hCutGraph))
  change Graph (cal.colour i).spectrum.operator (u n-z+z) (d+T z) at hGraph
  rw [sub_add_cancel] at hGraph
  refine ⟨d+T z, hGraph, ?_⟩
  change ‖d+T z-T (u n)‖ ≤ l^(-p)
  rw [add_sub_assoc, ← map_sub]
  have hBank : ‖T (z-u n)‖ ≤ l^(-(p+1)) := calc
    _ ≤ ‖T‖ * ‖z-u n‖ := T.le_opNorm _
    _ ≤ l^9 * l^(-q) := mul_le_mul (orbitCalibrationSum.norm cal i hTwo)
      ((norm_sub_rev z (u n)).trans_le hNear) (norm_nonneg _) (by positivity)
    _ = l^(9-q) := by
      rw [← Real.rpow_natCast l 9, ← Real.rpow_add hl₀, sub_eq_add_neg]
      simp only [Nat.cast_ofNat]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl (by dsimp only [q,b]; linarith only [hp,hA])
  calc
    _ ≤ C*l^(-(p+1)) + l^(-(p+1)) := (norm_add_le _ _).trans
      (add_le_add (hdN.trans (mul_le_mul_of_nonneg_left hMidN hC)) hBank)
    _ = (C+1)*l^(-(p+1)) := by ring
    _ ≤ l*l^(-(p+1)) := mul_le_mul_of_nonneg_right hTotal (Real.rpow_nonneg hl₀.le _)
    _ = l^(1:ℝ) * l^(-(p+1)) := by rw [Real.rpow_one]
    _ = l^(-p) := by rw [← Real.rpow_add hl₀]; congr 1; ring

end QG.Scalar.Dynamics.Einstein
