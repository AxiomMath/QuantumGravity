import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadSequence
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadTransfer
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftScale

/-! One-leg exclusion on broad inputs after displacement and dilation. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields

open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private softFlight_high_tail from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight
open private softLabel_unscaled from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel
open private radialSubpower_const from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private amp_real_smul from QG.Scalar.Fields.Operators.Continuity
open private normAmp_smul_eq from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

theorem BroadInputs.legs {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {L R D : ℕ → ℝ} {v : ℕ → x.H.E} {a : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (ha : BroadCentre c L a) (h : BroadInputs x L R D v)
    (p : ℝ) (hp : 0 < p) :
    ∀ᶠ n in atTop, ∃ u : x.H.E, ‖pulseLabFrame x S (L n) (a n) (v n) - u‖ ≤ (L n)^(-p)*D n ∧
      ‖u‖ ≤ D n ∧ RareReturnLegCap x ((L n)^(-(57/100) : ℝ)) u := by
  obtain ⟨k,hk⟩ := exists_nat_ge (50*(p+1))
  obtain ⟨j,hj⟩ := exists_nat_ge (p+1)
  have hk₀ : 0 ≤ (k : ℝ) := by linarith
  obtain ⟨M,hM,hCentre⟩ := ha
  let A (m : ℕ) (_ : ℝ) := (2 : ℝ)^m*M m
  have hA (m : ℕ) : subpower atTop id (A m) 0 := radialSubpower_const _
  have hLeg := softLeg_highLeg S hF (by norm_num : (0 : ℝ) < 43/100) A hA j
  filter_upwards [hL.eventually_ge_atTop 3, h.1, h.2 k, hCentre 1 zero_lt_one,
    hL.eventually hLeg] with n hn hInput hGraph hCentre hLeg
  obtain ⟨hR,hRmax,hNorm⟩ := hInput
  obtain ⟨y,hy,hyM,hAmp,_,haEq⟩ := hCentre
  obtain ⟨z,hz,hzN⟩ := hGraph
  let l := L n
  let B := l^(43/100 : ℝ)
  let E := x.F.energy
  let vCut := E.P (Iic B) (v n)
  have hl : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 3).trans hn
  have hlpos := zero_lt_one.trans_le hl
  have hBpos : 0 < B := Real.rpow_pos_of_pos hlpos _
  have hD₀ := (norm_nonneg (v n)).trans hNorm
  have hR₀ := zero_le_one.trans hR
  have hCap : boundedEnergy x B vCut := by
    change (E.P (Iic B) * E.P (Iic B)) (v n) = vCut
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hCutNorm : ‖vCut‖ ≤ D n :=
    (response_projection_contract E measurableSet_Iic _).trans hNorm
  have hSplit : v n - vCut = E.P (Ioi B) (v n) := by
    apply sub_eq_iff_eq_add.2
    simpa only [vCut, E, compl_Iic, add_comm] using
      (response_projection_complement (x := x) (Iic B) measurableSet_Iic (v n)).symm
  have hFactor : B^(-(k : ℝ))*(l^(41/100 : ℝ))^k = l^(-(k : ℝ)/50) := by
    dsimp only [B]
    rw [← Real.rpow_natCast (l^(41/100 : ℝ)) k, ← Real.rpow_mul hlpos.le,
      ← Real.rpow_mul hlpos.le, ← Real.rpow_add hlpos]
    congr 1
    ring
  have hTail : ‖v n - vCut‖ ≤ (2*l^(-(p+1)))*D n := by
    rw [hSplit]
    refine (softFlight_high_tail E hk₀ hBpos.le hz).trans ?_
    calc
      _ ≤ B^(-(k : ℝ))*(2*D n*(l^(41/100 : ℝ))^k) := by
        apply mul_le_mul (Real.rpow_le_rpow_of_nonpos hBpos (by linarith) (neg_nonpos.mpr hk₀))
          _ (norm_nonneg _) (Real.rpow_nonneg hBpos.le _)
        exact hzN.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₀ hRmax k) (by positivity))
      _ = (2*l^(-(k : ℝ)/50))*D n := by rw [← hFactor]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl (by linarith)) (by norm_num)) hD₀
  have hSize : l^2 ≤ l^(3 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have hWeights (m : ℕ) :
      Amplitude (weightAmp (softConcentrationWeight c m) (a n)) ∧
      normAmp (weightAmp (softConcentrationWeight c m) (a n)) ≤ Real.sqrt (l^2)*A m l := by
    obtain ⟨hw,hwN⟩ := softLabel_unscaled c hy m
    rw [haEq, weightAmp_real_smul]
    refine ⟨line_valid hw l,?_⟩
    rw [amp_real_smul, normAmp_smul_eq hw, Complex.norm_real, Real.norm_of_nonneg hlpos.le,
      Real.sqrt_sq hlpos.le]
    exact mul_le_mul_of_nonneg_left (hwN.trans (mul_le_mul_of_nonneg_left (hyM m) (by positivity)))
      hlpos.le
  obtain ⟨w,hwDist,hwNorm,hwLeg⟩ :=
    hLeg (B := B) (d := l^2) le_rfl hSize (haEq ▸ line_valid hAmp l) hWeights hCap
  have hLegScale : B/l = l^(-(57/100) : ℝ) := by
    dsimp only [B]
    rw [← Real.rpow_sub_one hlpos.ne']
    norm_num
  have hScaled := softLeg_scale hlpos hwLeg
  rw [hLegScale] at hScaled
  refine ⟨x.F.scaling l w, ?_, by simpa only [LinearIsometryEquiv.norm_map, hwNorm] using hCutNorm, hScaled⟩
  change ‖x.F.scaling l (S.displacement (a n) (v n)) - x.F.scaling l w‖ ≤ _
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  have hLegPrice : ‖S.displacement (a n) vCut - w‖ ≤ l^(-(p+1))*D n :=
    hwDist.trans (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hl (neg_le_neg hj)) hCutNorm
      (norm_nonneg _) (Real.rpow_nonneg hlpos.le _))
  have hAbsorb : 3*l^(-(p+1)) ≤ l^(-p) := calc
    _ ≤ l*l^(-(p+1)) := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hlpos.le _)
    _ = _ := by
      nth_rw 1 [← Real.rpow_one l]
      rw [← Real.rpow_add hlpos]
      congr 1
      ring
  calc
    _ ≤ ‖S.displacement (a n) (v n) - S.displacement (a n) vCut‖ +
        ‖S.displacement (a n) vCut - w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (2*l^(-(p+1)))*D n + l^(-(p+1))*D n := by
      rw [← map_sub, LinearIsometryEquiv.norm_map]
      exact add_le_add hTail hLegPrice
    _ = (3*l^(-(p+1)))*D n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hAbsorb hD₀

end QG.Scalar.Dynamics.Radiation
