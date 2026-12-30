import QG.Scalar.Dynamics.Einstein.Transport.OrbitLabels
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadHigh

/-! Rapid approximation of a displaced orbit column with a cap on its high-frequency energy. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition QG.Spectral Fields Removal Scattering Radiation Canonical.BodyPlacement

open private broadHigh_displacement_price broadHigh_displacement_cap from
  QG.Scalar.Dynamics.Radiation.Shares.LargeBroadHigh
open private softLegModes from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLegPrice
open private softFlight_high_tail from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight
open private softLabel_unscaled from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private amp_real_smul from QG.Scalar.Fields.Operators.Continuity
open private normAmp_smul_eq from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {c : Constants}

/-- Truncate the incident energy and the displacement independently. The low
part of the displacement preserves the total energy in modes above its cutoff. -/
theorem OrbitLabels.high {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {L R D : ℕ → ℝ} {v : ℕ → x.H.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : OrbitLabels c L y) (h : BroadInputs x L R D v)
    {δ ξ p : ℝ} (hδ : 0 < δ) (hξ : 0 < ξ) (hp : 0 < p) :
    ∀ᶠ n in atTop, ∃ u : x.H.E,
      ‖S.displacement (L n • toAmp c (y n)) (v n) - u‖ ≤ (L n)^(-p)*D n ∧
      ‖u‖ ≤ D n ∧ BroadHighCap x ((L n)^δ) ((L n)^ξ * R n) u := by
  obtain ⟨k,hk⟩ := exists_nat_ge ((p+2)/ξ)
  have hk₀ : 0 ≤ (k : ℝ) := (div_nonneg (add_nonneg hp.le (by norm_num)) hξ.le).trans hk
  have hkPrice := (div_le_iff₀ hξ).mp hk
  obtain ⟨N,hN⟩ := exists_nat_ge ((p+ξ+4)/δ)
  have hNPrice := (div_le_iff₀ hδ).mp hN
  obtain ⟨M,hM,hMoment⟩ := hy.bounded
  obtain ⟨K,hK,hPrice⟩ := broadHigh_displacement_price (c := c) S N
  let C := (2 : ℝ)^(N+1)*M (N+1)
  have hC : 0 ≤ C := mul_nonneg (by positivity) (hM _)
  filter_upwards [hL.eventually_ge_atTop 2, hL.eventually_ge_atTop (K*C), h.1, h.2 k,
    hy.smooth, hMoment] with n hn hLarge hInput hGraph hSmooth hyM
  obtain ⟨hR,hRmax,hNorm⟩ := hInput
  obtain ⟨z,hz,hzN⟩ := hGraph
  obtain ⟨hySmooth,hyAmp⟩ := hSmooth
  let l := L n
  let g := l • toAmp c (y n)
  let A := l^ξ * R n
  let B := l^δ
  let E := x.F.energy
  let vCut := E.P (Iic A) (v n)
  have hl : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 2).trans hn
  have hlpos := zero_lt_one.trans_le hl
  have hRpos := zero_lt_one.trans_le hR
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hl hξ.le) hR
  have hB : 1 ≤ B := Real.one_le_rpow hl hδ.le
  have hApos := zero_lt_one.trans_le hA
  have hBpos := zero_lt_one.trans_le hB
  have hD : 0 ≤ D n := (norm_nonneg _).trans hNorm
  have hCap : boundedEnergy x A vCut := by
    change (E.P (Iic A) * E.P (Iic A)) (v n) = vCut
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hCutNorm : ‖vCut‖ ≤ D n :=
    (response_projection_contract E measurableSet_Iic _).trans hNorm
  have hSplit : v n - vCut = E.P (Ioi A) (v n) := by
    apply sub_eq_iff_eq_add.2
    simpa only [vCut, E, compl_Iic, add_comm] using
      (response_projection_complement (x := x) (Iic A) measurableSet_Iic (v n)).symm
  have hTailFactor : A^(-(k : ℝ))*(R n)^k = l^(-(ξ*(k : ℝ))) := by
    dsimp only [A]
    rw [Real.mul_rpow (Real.rpow_nonneg hlpos.le _) hRpos.le, ← Real.rpow_mul hlpos.le,
      Real.rpow_neg hRpos.le, Real.rpow_natCast, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hRpos.ne'),
      mul_one, mul_neg]
  have hTail : ‖v n - vCut‖ ≤ l^(-(p+1))*D n := by
    rw [hSplit]
    refine (softFlight_high_tail E hk₀ hApos.le hz).trans ?_
    calc
      _ ≤ A^(-(k : ℝ))*(2*D n*(R n)^k) := mul_le_mul
        (Real.rpow_le_rpow_of_nonpos hApos (by linarith) (neg_nonpos.mpr hk₀))
        hzN (norm_nonneg _) (Real.rpow_nonneg hApos.le _)
      _ = 2*l^(-(ξ*(k : ℝ)))*D n := by rw [← hTailFactor]; ring
      _ ≤ l*l^(-(ξ*(k : ℝ)))*D n := by gcongr
      _ = l^(1-ξ*(k : ℝ))*D n := by
        nth_rw 1 [← Real.rpow_one l]
        rw [← Real.rpow_add hlpos, sub_eq_add_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hl (by linarith)) hD
  have hg : Amplitude g := line_valid hyAmp l
  have hWeight : Amplitude (weightAmp (softConcentrationWeight c (N+1)) g) ∧
      normAmp (weightAmp (softConcentrationWeight c (N+1)) g) ≤ l*C := by
    obtain ⟨hw,hwN⟩ := softLabel_unscaled c hySmooth (N+1)
    dsimp only [g]
    rw [weightAmp_real_smul]
    refine ⟨line_valid hw l,?_⟩
    rw [amp_real_smul, normAmp_smul_eq hw, Complex.norm_real, Real.norm_of_nonneg hlpos.le]
    exact mul_le_mul_of_nonneg_left
      (hwN.trans (mul_le_mul_of_nonneg_left (hyM _) (by positivity))) hlpos.le
  have hAmax : A ≤ l^(ξ+1) := calc
    _ ≤ l^ξ * l^1 := mul_le_mul_of_nonneg_left
      (hRmax.trans (Real.rpow_le_rpow_of_exponent_le hl (by norm_num))) (Real.rpow_nonneg hlpos.le _)
    _ = _ := (Real.rpow_add hlpos _ _).symm
  have hCut : (S.fock c.hbar).energy.P (Iic A) vCut = vCut := by
    simpa only [boundedEnergy, hF] using hCap
  let u := S.displacement ((softLegModes c B).indicator g) vCut
  have hDisp : ‖S.displacement g vCut - u‖ ≤ l^(-(p+1))*D n := by
    refine (hPrice hA hB hg hWeight.1 hCut).trans ?_
    calc
      _ ≤ (K*l^(ξ+1)/B^(N+1))*(l*C)*D n := by
        have hKN : 0 ≤ K*l^(ξ+1)/B^(N+1) := by positivity
        exact mul_le_mul
          (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hAmax hK.le)
            (by positivity)) hWeight.2 (Real.sqrt_nonneg _) hKN)
          hCutNorm (norm_nonneg _) (mul_nonneg hKN (mul_nonneg hlpos.le hC))
      _ = (K*C)*(l^(ξ+1)*l/B^(N+1))*D n := by ring
      _ ≤ l*(l^(ξ+1)*l/B^(N+1))*D n := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hLarge (by positivity)) hD
      _ = l^(ξ+3-δ*(N+1))*D n := by
        have hBPow : B^(N+1) = l^(δ*((N : ℝ)+1)) := by
          rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
          exact (Real.rpow_mul hlpos.le _ _).symm
        have hNum : l*(l^(ξ+1)*l) = l^(ξ+3) := calc
          _ = l^(1 : ℝ)*(l^(ξ+1)*l^(1 : ℝ)) := by rw [Real.rpow_one]
          _ = l^(1+(ξ+1+1)) := by rw [← Real.rpow_add hlpos, ← Real.rpow_add hlpos]
          _ = _ := by congr 1; ring
        rw [← mul_div_assoc, hNum, hBPow, ← Real.rpow_sub hlpos]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hl (by nlinarith)) hD
  refine ⟨u,?_,by simpa only [u, LinearIsometryEquiv.norm_map] using hCutNorm,
    broadHigh_displacement_cap S hF hg hCap⟩
  have hAbsorb : 2*l^(-(p+1)) ≤ l^(-p) := calc
    _ ≤ l*l^(-(p+1)) := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hlpos.le _)
    _ = _ := by
      nth_rw 1 [← Real.rpow_one l]
      rw [← Real.rpow_add hlpos]
      congr 1
      ring
  calc
    _ ≤ ‖S.displacement g (v n) - S.displacement g vCut‖ +
        ‖S.displacement g vCut - u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ l^(-(p+1))*D n + l^(-(p+1))*D n := by
      rw [← map_sub, LinearIsometryEquiv.norm_map]
      exact add_le_add hTail hDisp
    _ = (2*l^(-(p+1)))*D n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hAbsorb hD

end QG.Scalar.Dynamics.Einstein
