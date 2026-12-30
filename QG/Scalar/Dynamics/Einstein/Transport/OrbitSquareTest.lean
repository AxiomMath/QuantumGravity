import QG.Scalar.Dynamics.Einstein.Transport.OrbitLabels
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadSquare

/-! Approximation by a strict square cap in the displaced laboratory frame. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Radiation QG.Spectral
open Scattering.RadialRegistration (base)
open private softFlight_high_tail from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftFlight
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private response_square_enclosure from QG.Scalar.Fields.Probes.Moments.ResponseWeakPlacement

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- The growing incident graph bounds give a rapid approximation with strict
square support for every cap above the label's coherent centre by the stated gap. -/
theorem OrbitLabels.square {c : Constants} {L R D : ℕ → ℝ}
    {v : ℕ → completedHilbert.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : OrbitLabels c L y)
    (h : BroadInputs (base c) L R D v) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop, ∀ {J : ℝ}, L n^(-3/20 : ℝ) ≤ J →
      responseCoherentSquareCenter (toAmp c (y n)) ≤ J/2 →
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      ∃ z : completedHilbert.E, ‖u-z‖ ≤ L n^(-p)*D n ∧
        ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
          responseSquareObservable.value m k < J := by
  classical
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * (p + 1))
  obtain ⟨M, hM, hProfile⟩ := hy.bounded
  obtain ⟨A, _, hA, hWeight⟩ := softLabel_effectiveSize c M hM
  filter_upwards [hL.eventually_ge_atTop 3, hy.smooth, hProfile, h.1, h.2 m,
    hL.eventually (softSquare_rapidTail_variable (c := c) completedSectors A hA m)]
    with n hn hSmooth hProfile hInput hMoment hSquare
  intro J hJ hCentre
  obtain ⟨hSmooth, hAmp⟩ := hSmooth
  obtain ⟨hR, hRmax, hNorm⟩ := hInput
  let l := L n
  let B := l^(91/100 : ℝ)
  let E := (completedSectors.fock c.hbar).energy
  let w := E.P (Iic B) (v n)
  let U : Unitary completedHilbert completedHilbert :=
    pulseLabFrame (base c) completedSectors l (l • toAmp c (y n))
  let u : completedHilbert.E := U (v n)
  let u₀ : completedHilbert.E := U w
  let z := (responseSquareObservable.spectral completedSectors).P (Iio J) u₀
  have hl : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 3).trans hn
  have hl₀ := zero_lt_one.trans_le hl
  have hB : 0 < B := Real.rpow_pos_of_pos hl₀ _
  have hD := (norm_nonneg _).trans hNorm
  have hwFixed : E.P (Iic B) w = w := by
    change (E.P (Iic B) * E.P (Iic B)) (v n) = E.P (Iic B) (v n)
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hwNorm : ‖w‖ ≤ D n :=
    (response_projection_contract (x := base c) E measurableSet_Iic _).trans hNorm
  have hSplit : v n - w = E.P (Ioi B) (v n) := by
    apply sub_eq_iff_eq_add.2
    rw [add_comm]
    have hComplement := response_projection_complement (x := base c) (Iic B) measurableSet_Iic (v n)
    rw [compl_Iic] at hComplement
    exact hComplement.symm
  have hFirstTail : ‖u-u₀‖ ≤ 2 * l^(-(m : ℝ)/2) * D n := by
    change ‖U (v n) - U w‖ ≤ _
    rw [← map_sub, LinearIsometryEquiv.norm_map, hSplit]
    obtain ⟨a, ha, haNorm⟩ := hMoment
    have haNorm' : ‖a‖ ≤ 2 * D n * (l^(41/100 : ℝ))^m := haNorm.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hR) hRmax m) (by positivity))
    have hFactor : B^(-(m : ℝ)) * (l^(41/100 : ℝ))^m = l^(-(m : ℝ)/2) := by
      dsimp only [B]
      rw [← Real.rpow_natCast (l^(41/100 : ℝ)) m, ← Real.rpow_mul hl₀.le,
        ← Real.rpow_mul hl₀.le, ← Real.rpow_add hl₀]
      congr 1
      ring
    refine (softFlight_high_tail E (Nat.cast_nonneg m) hB.le ha).trans ?_
    calc
      _ ≤ B^(-(m : ℝ)) * (2 * D n * (l^(41/100 : ℝ))^m) :=
        mul_le_mul (Real.rpow_le_rpow_of_nonpos hB (by linarith)
          (neg_nonpos.mpr (Nat.cast_nonneg m))) haNorm' (norm_nonneg _) (by positivity)
      _ = _ := by rw [← hFactor]; ring
  have hSquareSplit : u₀ - z = responseSquareCut completedSectors J u₀ := by
    apply sub_eq_iff_eq_add.2
    rw [add_comm]
    exact (response_square_enclosure completedSectors J u₀).symm
  have hSecondTail : ‖u₀-z‖ ≤ l^(-(m : ℝ)/2) * D n := by
    rw [hSquareSplit]
    have hW := (hWeight l hl (y n) hSmooth hProfile hAmp).2.1
    have hBound : ‖responseSquareCut completedSectors J u₀‖ ≤ l^(-(m : ℝ))*‖w‖ :=
      hSquare hJ hAmp hCentre (fun j => ⟨(hW j).1, (hW j).2.2.1⟩) hwFixed
    exact hBound.trans (mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le hl (by linarith [Nat.cast_nonneg (α := ℝ) m]))
      hwNorm (norm_nonneg _) (by positivity))
  refine ⟨z, ?_, ?_⟩
  · calc
      _ ≤ ‖u-u₀‖ + ‖u₀-z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2*l^(-(m : ℝ)/2)*D n + l^(-(m : ℝ)/2)*D n := add_le_add hFirstTail hSecondTail
      _ = 3*l^(-(m : ℝ)/2)*D n := by ring
      _ ≤ l*l^(-(m : ℝ)/2)*D n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by positivity)) hD
      _ = l^(1-(m : ℝ)/2)*D n := by
        nth_rw 1 [← Real.rpow_one l]
        rw [← Real.rpow_add hl₀]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hl (by linarith only [hm])) hD
  · intro j
    filter_upwards [responseSquareObservable.spectral_event completedSectors (Iio J) measurableSet_Iio j u₀]
      with k hk hNZ
    by_contra hOutside
    apply hNZ
    change completedSectors.wave j
      ((responseSquareObservable.spectral completedSectors).P (Iio J) u₀) k = 0
    rw [hk, ite_eq_right (show responseSquareObservable.value j k ∉ Iio J from hOutside)]

end QG.Scalar.Dynamics.Einstein
