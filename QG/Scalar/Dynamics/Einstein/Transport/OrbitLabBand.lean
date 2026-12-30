import QG.Scalar.Dynamics.Einstein.Transport.OrbitLabels
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadLabBand

/-! Energy localization in both displaced frames for bounded orbit labels. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Radiation QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open private softLabel_size from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel
open private softFlight_high_tail from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private amp_indicator_norm_le weightAmp_indicator
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingInfraredCut

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- The displaced column lies within rapid norm error of the closed
comoving energy band about its exact centre. -/
theorem orbit_comoving_band {c : Constants} {L R D : ℕ → ℝ}
    {v : ℕ → completedHilbert.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : OrbitLabels c L y)
    (h : BroadInputs (base c) L R D v) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop, ∀ {U : Set Space3}, MeasurableSet U →
      let g := L n • U.indicator (toAmp c (y n))
      let a := (pairAmp g (weightAmp (fun k => c.hbar*‖k‖) g)).re
      ∃ z : completedHilbert.E, ‖completedSectors.displacement g (v n)-z‖ ≤ L n^(-p)*D n ∧
        ‖z‖ ≤ D n ∧
        (base c).F.energy.P (Icc (a-(L n)^(19/10:ℝ)) (a+(L n)^(19/10:ℝ))) z = z := by
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * (p + 1))
  obtain ⟨M, hM, hProfile⟩ := hy.bounded
  obtain ⟨A, _, hA, hWeight⟩ := softLabel_effectiveSize c M hM
  filter_upwards [hL.eventually_ge_atTop 3, hy.smooth, hProfile, h.1, h.2 m,
    hL.eventually (broad_displaced_energy completedSectors (c := c) A hA m)]
    with n hn hSmooth hProfile hInput hMoment hBand
  intro U hU g a
  obtain ⟨hSmooth, hAmp⟩ := hSmooth
  obtain ⟨hR, hRmax, hNorm⟩ := hInput
  let l := L n
  let B := l^(91/100:ℝ)
  let I := Icc (a-l^(19/10:ℝ)) (a+l^(19/10:ℝ))
  let E := (completedSectors.fock c.hbar).energy
  let w := E.P (Iic B) (v n)
  let V := completedSectors.displacement g
  let u := V (v n)
  let u₀ := V w
  let z := E.P I u₀
  have hl : 1 ≤ l := (by norm_num : (1:ℝ) ≤ 3).trans hn
  have hl₀ := zero_lt_one.trans_le hl
  have hB : 0 < B := Real.rpow_pos_of_pos hl₀ _
  have hD := (norm_nonneg _).trans hNorm
  have hI : MeasurableSet I := measurableSet_Icc
  have hwFixed : E.P (Iic B) w = w := by
    change (E.P (Iic B) * E.P (Iic B)) (v n) = E.P (Iic B) (v n)
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hwNorm : ‖w‖ ≤ D n :=
    (response_projection_contract (x := base c) E measurableSet_Iic _).trans hNorm
  have hwSplit : v n - w = E.P (Ioi B) (v n) := by
    apply sub_eq_iff_eq_add.2
    rw [add_comm]
    have hComplement := response_projection_complement (x := base c) (Iic B) measurableSet_Iic (v n)
    rw [compl_Iic] at hComplement
    exact hComplement.symm
  have hFirstTail : ‖u-u₀‖ ≤ 2*l^(-(m:ℝ)/2)*D n := by
    change ‖V (v n) - V w‖ ≤ _
    rw [← map_sub, LinearIsometryEquiv.norm_map, hwSplit]
    obtain ⟨q, hq, hqNorm⟩ := hMoment
    have hMomentNorm : ‖q‖ ≤ 2*D n*(l^(41/100:ℝ))^m := hqNorm.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hR) hRmax m) (by positivity))
    have hFactor : B^(-(m:ℝ)) * (l^(41/100:ℝ))^m = l^(-(m:ℝ)/2) := by
      dsimp only [B]
      rw [← Real.rpow_natCast (l^(41/100:ℝ)) m, ← Real.rpow_mul hl₀.le,
        ← Real.rpow_mul hl₀.le, ← Real.rpow_add hl₀]
      congr 1
      ring
    refine (softFlight_high_tail E (Nat.cast_nonneg m) hB.le hq).trans ?_
    calc
      _ ≤ B^(-(m:ℝ)) * (2*D n*(l^(41/100:ℝ))^m) :=
        mul_le_mul (Real.rpow_le_rpow_of_nonpos hB (by linarith)
          (neg_nonpos.mpr (Nat.cast_nonneg m))) hMomentNorm (norm_nonneg _) (by positivity)
      _ = _ := by rw [← hFactor]; ring
  have hSecondTail : ‖u₀-z‖ ≤ l^(-(m:ℝ)/2)*D n := by
    have hGap (e : ℝ) (he : e ∈ Iᶜ) : l^(19/10:ℝ) ≤ |e-a| := by
      apply le_of_not_gt
      intro hNear
      have hNear' := abs_lt.mp hNear
      apply he
      exact ⟨by linarith only [hNear'.1], by linarith only [hNear'.2]⟩
    have hRestricted (j : ℕ) :
        Amplitude (weightAmp (softConcentrationWeight c j) (U.indicator (toAmp c (y n)))) ∧
          normAmp (weightAmp (softConcentrationWeight c j) (U.indicator (toAmp c (y n)))) ≤ A j l := by
      have hW := (hWeight l hl (y n) hSmooth hProfile hAmp).2.1 j
      rw [weightAmp_indicator]
      exact ⟨amplitude_indicator hW.1 hU, (amp_indicator_norm_le hW.1 hU).trans hW.2.2.1⟩
    have hTail : ‖E.P Iᶜ u₀‖ ≤ l^(-(m:ℝ))*‖w‖ :=
      hBand (amplitude_indicator hAmp hU) hRestricted hwFixed hI.compl hGap
    have hzSplit : u₀-z = E.P Iᶜ u₀ := by
      apply sub_eq_iff_eq_add.2
      rw [add_comm]
      exact (response_projection_complement (x := base c) I hI u₀).symm
    rw [hzSplit]
    exact hTail.trans (mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le hl (by linarith [Nat.cast_nonneg (α := ℝ) m]))
      hwNorm (norm_nonneg _) (by positivity))
  have hzNorm : ‖z‖ ≤ D n := by
    refine (response_projection_contract (x := base c) E hI u₀).trans ?_
    change ‖V w‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact hwNorm
  have hzFixed : E.P I z = z := by
    change (E.P I * E.P I) u₀ = E.P I u₀
    rw [← E.inter _ _ hI hI, inter_self]
  refine ⟨z, ?_, hzNorm, hzFixed⟩
  change ‖u-z‖ ≤ _
  calc
    _ ≤ ‖u-u₀‖ + ‖u₀-z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2*l^(-(m:ℝ)/2)*D n + l^(-(m:ℝ)/2)*D n := add_le_add hFirstTail hSecondTail
    _ = 3*l^(-(m:ℝ)/2)*D n := by ring
    _ ≤ l*l^(-(m:ℝ)/2)*D n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by positivity)) hD
    _ = l^(1-(m:ℝ)/2)*D n := by
      nth_rw 1 [← Real.rpow_one l]
      rw [← Real.rpow_add hl₀]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hl (by linarith only [hm])) hD

/-- After the physical dilation the broad input is rapidly approximated in
norm by a column supported on the closed band about its laboratory centre. -/
theorem orbit_lab_band {c : Constants} {L R D : ℕ → ℝ} {v : ℕ → completedHilbert.E}
    {y : ℕ → Amp} (hL : Tendsto L atTop atTop) (hy : OrbitLabels c L y)
    (h : BroadInputs (base c) L R D v) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop,
      let u : completedHilbert.E := pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      let d := L n * xNorm 0 (y n)^2
      ∃ z : completedHilbert.E, ‖u-z‖ ≤ L n^(-p)*D n ∧ ‖z‖ ≤ D n ∧
        (base c).F.energy.P (Icc (d-(L n)^(9/10:ℝ)) (d+(L n)^(9/10:ℝ))) z = z := by
  filter_upwards [orbit_comoving_band hL hy h hp, hy.smooth, hL.eventually_gt_atTop 0]
    with n hBand hSmooth hl
  intro u d
  let l := L n
  have hl₀ : 0 < l := hl
  let g := l • toAmp c (y n)
  let a := (pairAmp g (weightAmp (fun k => c.hbar * ‖k‖) g)).re
  let E := (completedSectors.fock c.hbar).energy
  let V := completedSectors.scaling l
  obtain ⟨w, hClose, hNorm, hFixed⟩ := hBand (U := univ) MeasurableSet.univ
  simp only [indicator_univ] at hClose hFixed
  change E.P (Icc (a-l^(19/10:ℝ)) (a+l^(19/10:ℝ))) w = w at hFixed
  refine ⟨V w, ?_, ?_, ?_⟩
  · change ‖V (completedSectors.displacement g (v n)) - V w‖ ≤ _
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact hClose
  · rwa [LinearIsometryEquiv.norm_map]
  · have hCentre : a = l^2 * xNorm 0 (y n)^2 := by
      have hSize := softLabel_size c hSmooth.1 hl.le
      change 1 + a = 1 + l^2 * normAmp (y n)^2 at hSize
      rw [xNorm_zero_eq_normAmp]
      exact add_left_cancel hSize
    have hCentreMul : d * l = a := by
      rw [hCentre]
      dsimp only [d, l]
      ring
    have hWidth : l^(9/10:ℝ) * l = l^(19/10:ℝ) := by
      rw [← Real.rpow_add_one hl₀.ne']
      norm_num
    have hLo : (d-l^(9/10:ℝ)) * l = a-l^(19/10:ℝ) := by rw [sub_mul, hCentreMul, hWidth]
    have hHi : (d+l^(9/10:ℝ)) * l = a+l^(19/10:ℝ) := by rw [add_mul, hCentreMul, hWidth]
    let J := Icc (d-l^(9/10:ℝ)) (d+l^(9/10:ℝ))
    have hJ : MeasurableSet J := measurableSet_Icc
    have hSymbol : (fun t : ℝ => ind J (t/l)) = ind (Icc (a-l^(19/10:ℝ)) (a+l^(19/10:ℝ))) := by
      funext t
      simp only [J, ind, indicator, mem_Icc, le_div_iff₀ hl₀, div_le_iff₀ hl₀, Pi.one_apply, hLo, hHi]
    have hGate := moving_free_energy_gate_dilation c completedSectors hl (indBB hJ) w
    change E.bounded (ind J) (V w) = V (E.bounded (fun t => ind J (t/l)) w) at hGate
    rw [hSymbol, boundedInd E hJ, boundedInd E measurableSet_Icc, hFixed] at hGate
    exact hGate

end QG.Scalar.Dynamics.Einstein
