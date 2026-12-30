import QG.Scalar.Fields.Flight.Columns.FlightFrameLeftForm
import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentPosition
import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentGain
import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentAlgebra
import QG.Scalar.Fields.Flight.Columns.FlightFrameCoefficientMoments
import QG.Scalar.Fields.Flight.Columns.FlightFrameMapAlgebra

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}

theorem FlightFrameAtInfinity.moment {f : E → Function3} {c : ℝ}
    (hf : FlightFrameAtInfinity I f c) (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I) (m : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ t ∈ K, ∀ {l : ℝ}, 2 ≤ l → ∀ {p : Space3} {u : FourierLp} {B : ℝ},
      FlightFrameMoment l p m u B →
      FlightFrameMoment l p m (flightFramePositionOp (fun x => (f t x : ℂ)) u) (C*B) := by
  let g (t : E) (x : Space3) := f t x - c
  have hg : FlightFrameCoefficient I g := hf
  obtain ⟨D, hD, hSpectrum⟩ := hg.moments hI hK hKI m
  obtain ⟨_, _, hMultiplier⟩ := (FlightFrameAtInfinity.vanishing hg).multiplier hI hK hKI
  refine ⟨‖(c : ℂ)‖ + ‖radialAngularFactor‖ * D,
    add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) hD), ?_⟩
  intro t ht l hl p u B hu
  obtain ⟨d, hd, hi, he, hw, hBound⟩ := hSpectrum t ht
  obtain ⟨_, hMeas, hSize, _⟩ := hMultiplier t ht
  have hl₁ : 1 ≤ l := (by norm_num : (1 : ℝ) ≤ 2).trans hl
  have hDecay := (hu.position hl₁ hMeas hSize hd hi he hw).mono
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBound (norm_nonneg _)) hu.nonneg)
  have hSplit : (fun x => (f t x : ℂ)) =
      (fun _ : Space3 => (c : ℂ)) + (fun x => (g t x : ℂ)) := by
    funext x
    simp only [Pi.add_apply, g, Complex.ofReal_sub]
    ring
  rw [hSplit, flight_frame_position_add measurable_const (fun _ => le_rfl) hMeas hSize,
    add_apply, flight_frame_position_const, smul_apply, ContinuousLinearMap.id_apply, add_mul]
  exact (hu.smul (c : ℂ)).add hDecay

theorem FlightFrameLeftForm.moment {A : E → ℝ → Op} (h : FlightFrameLeftForm I K A)
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I) (m : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ t ∈ K, ∀ {l : ℝ}, 2 ≤ l → ∀ {p : Space3} {u : FourierLp} {B : ℝ},
      FlightFrameMoment l p m u B → FlightFrameMoment l p m (A t l u) (C*B) := by
  classical
  obtain ⟨ι, hι, q, c, a, b, hq, ha, hSupport, hb, hA⟩ := h
  choose C hC hPosition using fun i => (hq i).moment hI hK hKI m
  choose D hD hMomentum using fun i => flight_frame_scaled_multiplier (ha i) (hSupport i)
  refine ⟨∑ i, C i * D i, Finset.sum_nonneg fun i _ => mul_nonneg (hC i) (hD i), ?_⟩
  intro t ht l hl p u B hu
  rw [hA t ht l hl, sum_apply]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Finset.sum_mul]
  refine FlightFrameMoment.sum Finset.univ fun i _ => ?_
  obtain ⟨hMeas, hSize, _, _⟩ := hMomentum i (l^2)⁻¹
  have hRow := hPosition i t ht hl (hu.momentum hMeas hSize)
  rw [mul_assoc]
  exact (hRow.smul (b i l)).mono
    (mul_le_of_le_one_left (mul_nonneg (hC i) (mul_nonneg (hD i) hu.nonneg)) (hb i l hl))

end QG.Scalar.Fields
