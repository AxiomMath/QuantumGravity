import QG.Scalar.Dynamics.Einstein.Opening.OpeningRadius
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleClockLoss
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadLabels
import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerSquare

/-! Rapid laboratory square-count tails for incident response columns. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields QG.Spectral Radiation
open Scattering.RadialRegistration (base)
open private pulse_square_cut from QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerSquare
open private softFlight_high_tail from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

/-- The opening-radius square-count threshold leaves a rapid tail on the
displaced laboratory column throughout the response scale band. -/
theorem response_square_tail {c : Constants} (W : Canonical.RadialDelay.Windows)
    {A : ℝ} (hA : 0 ≤ A) {s : ResponseScale} {y : ℕ → Amp} {v : ℕ → completedHilbert.E}
    (hy : BroadLabels c s.L y) (h : ScaleColumn (base c).F.energy s 1 v)
    (hSmall : ∀ᶠ n in atTop, xNorm 1 (y n) ≤ A * openingRadius W 1 (s.L n))
    {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop,
      let J := (2*c.hbar*(A^2+1))/(1+(W.stage (s.L n^5):ℝ))
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (s.L n) (s.L n • toAmp c (y n)) (v n)
      ‖((relativeEntry_countSquareEnergy c.hbar).spectral completedSectors).P (Ici J) u‖ ≤
        (s.L n)^(-p) := by
  obtain ⟨m, hm⟩ := exists_nat_ge (5 * (p + 2))
  have hmCut : p + 2 ≤ (m : ℝ) :=
    (le_mul_of_one_le_left (add_nonneg hp.le (by norm_num)) (by norm_num)).trans hm
  obtain ⟨M, hM, hProfile⟩ := hy.bounded
  obtain ⟨K, _, hK, hWeight⟩ := softLabel_effectiveSize c M hM
  filter_upwards [s.large.eventually_ge_atTop (2 : ℝ), hy.smooth, hSmall,
    opening_radius_slow W zero_lt_one s.large (3/80) (by norm_num),
    ((tendsto_rpow_atTop (by norm_num : 0 < (3/40:ℝ))).comp s.large).eventually_ge_atTop c.hbar,
    hProfile, s.band, h.unit_bound m zero_lt_one,
    s.large.eventually (softSquare_rapidTail_variable (c := c) completedSectors K hK m)]
    with n hn hSmooth hSmall hSlow hLarge hProfile hBand hInput hSquare
  intro J u
  let l := s.L n
  have hl : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 2).trans hn
  have hl₀ := zero_lt_one.trans_le hl
  let stageSize : ℝ := 1 + (W.stage (l^5) : ℝ)
  have hStageSize : 0 < stageSize := by dsimp only [stageSize]; positivity
  have hbar := c.quantum
  have hRadius := opening_radius_pos W zero_lt_one l
  rw [abs_of_pos (inv_pos.mpr hRadius), zero_add] at hSlow
  have hStage : stageSize ≤ l^(3/40:ℝ) := calc
    _ = ((openingRadius W 1 l)⁻¹)^2 := by
      change stageSize = ((1 / Real.sqrt stageSize)⁻¹)^2
      rw [one_div, inv_inv, Real.sq_sqrt hStageSize.le]
    _ ≤ (l^(3/80:ℝ))^2 := pow_le_pow_left₀ (inv_nonneg.mpr hRadius.le) hSlow 2
    _ = _ := by rw [← Real.rpow_mul_natCast hl₀.le]; norm_num
  have hThreshold : J/c.hbar^2 = 2*(A^2+1)/(c.hbar*stageSize) := by
    change (2*c.hbar*(A^2+1)/stageSize)/c.hbar^2 = _
    field_simp [hbar.ne', hStageSize.ne']
  have hFloor : l^(-3/20:ℝ) ≤ J/c.hbar^2 := by
    rw [hThreshold, le_div_iff₀ (mul_pos hbar hStageSize)]
    calc
      _ ≤ l^(-3/20:ℝ) * (l^(3/40:ℝ) * l^(3/40:ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hLarge hStage hStageSize.le (Real.rpow_nonneg hl₀.le _))
          (Real.rpow_nonneg hl₀.le _)
      _ = 1 := by rw [← Real.rpow_add hl₀, ← Real.rpow_add hl₀]; norm_num
      _ ≤ _ := by linarith only [sq_nonneg A]
  have hNormSquare : (xNorm 1 (y n))^2 ≤ A^2/stageSize := calc
    _ ≤ (A * openingRadius W 1 l)^2 :=
      (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hA hRadius.le)).mpr hSmall
    _ = _ := by
      change (A * (1 / Real.sqrt stageSize))^2 = _
      rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hStageSize.le, div_eq_mul_inv]
  have hCenter : responseCoherentSquareCenter (toAmp c (y n)) ≤ (J/c.hbar^2)/2 := calc
    _ ≤ (xNorm 1 (y n))^2 / c.hbar := softLabel_squareCenter c (hSmooth.1 1)
    _ ≤ (A^2/stageSize)/c.hbar := div_le_div_of_nonneg_right hNormSquare hbar.le
    _ = A^2/(c.hbar*stageSize) := by rw [div_div, mul_comm stageSize]
    _ ≤ (A^2+1)/(c.hbar*stageSize) := div_le_div_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (mul_nonneg hbar.le hStageSize.le)
    _ = _ := by rw [hThreshold]; ring
  let B := l^(91/100 : ℝ)
  let E := (completedSectors.fock c.hbar).energy
  let w := E.P (Iic B) (v n)
  let U : Unitary completedHilbert completedHilbert :=
    pulseLabFrame (base c) completedSectors l (l • toAmp c (y n))
  let P := (responseSquareObservable.spectral completedSectors).P (Ici (J/c.hbar^2))
  have hB : 0 < B := Real.rpow_pos_of_pos hl₀ _
  have hNorm : ‖v n‖ ≤ l := by
    have hvNorm := hInput.1
    rw [Real.rpow_one] at hvNorm
    exact hvNorm
  have hwFixed : E.P (Iic B) w = w := by
    change (E.P (Iic B) * E.P (Iic B)) (v n) = E.P (Iic B) (v n)
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hwNorm : ‖w‖ ≤ l :=
    (response_projection_contract (x := base c) E measurableSet_Iic _).trans hNorm
  have hSplit : v n - w = E.P (Ioi B) (v n) := by
    apply sub_eq_iff_eq_add.2
    rw [add_comm]
    have hComplement := response_projection_complement (x := base c) (Iic B) measurableSet_Iic (v n)
    rw [compl_Iic] at hComplement
    exact hComplement.symm
  have hm₀ := Nat.cast_nonneg (α := ℝ) m
  have hIncident : ‖u - U w‖ ≤ l^(-p-1) := by
    change ‖U (v n) - U w‖ ≤ _
    rw [← map_sub, LinearIsometryEquiv.norm_map, hSplit]
    obtain ⟨z, hz, hzNorm⟩ := hInput.2
    have hzNorm' : ‖z‖ ≤ l * (l^(2/3 : ℝ))^m := by
      refine (by simpa only [Real.rpow_one] using hzNorm : ‖z‖ ≤ l * (s.R n)^m).trans ?_
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans hBand.1) hBand.2 m) hl₀.le
    refine (softFlight_high_tail E hm₀ hB.le hz).trans ?_
    calc
      _ ≤ B^(-(m:ℝ)) * (l * (l^(2/3 : ℝ))^m) :=
        mul_le_mul (Real.rpow_le_rpow_of_nonpos hB (le_add_of_nonneg_left zero_le_one)
          (neg_nonpos.mpr hm₀)) hzNorm' (norm_nonneg _) (by positivity)
      _ = l^((91/100 : ℝ) * -(m:ℝ) + (2/3 : ℝ) * (m:ℝ)) * l := by
        dsimp only [B]
        rw [← Real.rpow_mul hl₀.le, ← Real.rpow_natCast (l^(2/3 : ℝ)) m,
          ← Real.rpow_mul hl₀.le, Real.rpow_add hl₀]
        ring
      _ = l^((91/100 : ℝ) * -(m:ℝ) + (2/3 : ℝ) * (m:ℝ) + 1) := by
        conv_rhs => rw [Real.rpow_add hl₀, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl (by linarith only [hm, hm₀])
  have hCut : ‖P (U w)‖ ≤ l^(-p-1) := by
    have hW := (hWeight l hl (y n) hSmooth.1 hProfile hSmooth.2).2.1
    have hBound : ‖P (U w)‖ ≤ l^(-(m:ℝ)) * ‖w‖ :=
      hSquare hFloor hSmooth.2 hCenter (fun j => ⟨(hW j).1, (hW j).2.2.1⟩) hwFixed
    calc
      _ ≤ l^(-(m:ℝ)) * l := hBound.trans
        (mul_le_mul_of_nonneg_left hwNorm (Real.rpow_nonneg hl₀.le _))
      _ = l^(-(m:ℝ)+1) := by rw [Real.rpow_add hl₀, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl (by linarith only [hmCut])
  rw [pulse_square_cut completedSectors c J u]
  change ‖P u‖ ≤ _
  have hContract : ‖P (u - U w)‖ ≤ ‖u - U w‖ :=
    response_projection_contract (x := base c) (responseSquareObservable.spectral completedSectors)
      measurableSet_Ici _
  calc
    ‖P u‖ = ‖P (u - U w) + P (U w)‖ := by rw [← map_add, sub_add_cancel]
    _ ≤ ‖P (u - U w)‖ + ‖P (U w)‖ := norm_add_le _ _
    _ ≤ l^(-p-1) + l^(-p-1) := add_le_add (hContract.trans hIncident) hCut
    _ = 2 * l^(-p-1) := by ring
    _ ≤ l * l^(-p-1) := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hl₀.le _)
    _ = l^(-p) := by
      nth_rw 1 [← Real.rpow_one l]
      rw [← Real.rpow_add hl₀, show (1 : ℝ) + (-p-1) = -p by ring]

end QG.Scalar.Dynamics.Einstein
