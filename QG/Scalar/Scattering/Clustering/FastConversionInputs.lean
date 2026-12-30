import QG.Scalar.Scattering.Clustering.FastConversionTimed
import QG.Scalar.Scattering.Clustering.FastShiftChannels
import QG.Scalar.Scattering.Clustering.FastShiftTrial
import QG.Scalar.Integration.Calibration.CalibrationOccupationScaling
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount

/-! Energy, occupation and spin properties of the scaled conversion inputs. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition

open private conversion_scaling_wave from QG.Scalar.Scattering.Clustering.FastConversionTimed
open private dilatedSector from QG.Scalar.Scattering.SoftLimits.Packets.Dilation
open private spinTensorCount from QG.Scalar.Scattering.PairComparison.PairShiftProject
open private fastShift_trial_projection_zero from QG.Scalar.Scattering.Clustering.FastShiftTrial

variable {c : Constants} {x : Realized c}

/-- The projection onto exactly two scalar slots annihilates a sharply
occupied column whose occupied wave has only tensor spins. -/
theorem fastConversion_tensor_projection_zero {n : ℕ} {v : x.H.E}
    (hn : x.F.number.P {(n : ℝ)} v = v)
    (ht : ∀ᵐ k ∂volume, ∀ i, x.F.wave n v k i ≠ 0 → ∀ l, i l ≠ sc) :
    fastTwoScalars x v = 0 := by
  apply wave_extensionality x.F
  intro m
  have hZero : x.F.wave m (0 : x.H.E) =ᵐ[volume] 0 :=
    Fields.wave_zero ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩ m
  refine EventuallyEq.trans ?_ hZero.symm
  by_cases hm : m = n
  · subst m
    filter_upwards [fastTwoScalars_wave x n v, ht] with k hk hSpin
    rw [hk]
    funext i
    by_cases hZero : x.F.wave n v k i = 0
    · simp [hZero]
    · have hCount : spinTensorCount i = n := by
        simp [spinTensorCount, hSpin i hZero]
      have hNe : spinTensorCount i + 2 ≠ n := by omega
      simp [hNe]
  · exact fastShift_trial_projection_zero (fastSharp_other hn hm)

/-- Positive dilation rescales the input energy ceilings and keeps the
occupation and spin projections. The tensor spin support also persists
through arbitrary free flight of the scaled input. -/
theorem fastConversion_inputs (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (n : ℕ)
    {a D : ℝ} (ha : 0 < a) {u v : x.H.E} (hu : boundedEnergy x D u) (hv : boundedEnergy x D v)
    (hnu : x.F.number.P {((2+n : ℕ) : ℝ)} u = u)
    (hnv : x.F.number.P {((2+n : ℕ) : ℝ)} v = v)
    (hsc : fastTwoScalars x u = u)
    (htt : ∀ᵐ k ∂volume, ∀ i, x.F.wave (2+n) v k i ≠ 0 → ∀ j, i j ≠ sc) :
    let U := x.F.scaling a⁻¹ u
    let V := x.F.scaling a⁻¹ v
    boundedEnergy x (a*D) U ∧ boundedEnergy x (a*D) V ∧
      x.F.number.P {((2+n : ℕ) : ℝ)} U = U ∧ x.F.number.P {((2+n : ℕ) : ℝ)} V = V ∧
      fastTwoScalars x U = U ∧ fastTwoScalars x V = 0 ∧
      ∀ t : ℝ, ∀ᵐ k ∂volume, ∀ i, x.F.wave (2+n) (x.F.free t V) k i ≠ 0 → ∀ j, i j ≠ sc := by
  intro U V
  have haInv : 0 < a⁻¹ := inv_pos.mpr ha
  have hCap {z : x.H.E} (hz : boundedEnergy x D z) :
      boundedEnergy x (a*D) (x.F.scaling a⁻¹ z) := by
    have h := Fields.rareReturn_reached_comoving_cap S hF haInv D (x.F.scaling a⁻¹ z)
    rw [LinearIsometryEquiv.symm_apply_apply, show x.F.energy.P (Iic D) z = z from hz,
      div_eq_mul_inv, inv_inv, mul_comm D a] at h
    exact h.symm
  have hNumber {z : x.H.E} (hz : x.F.number.P {((2+n : ℕ) : ℝ)} z = z) :
      x.F.number.P {((2+n : ℕ) : ℝ)} (x.F.scaling a⁻¹ z) = x.F.scaling a⁻¹ z := by
    rw [QG.Scalar.Integration.fock_number_scaling x.F haInv (measurableSet_singleton _), hz]
  have hPull (m : ℕ) := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell m))
    (inv_ne_zero ha.ne')
  have hScalar : fastTwoScalars x U = U := by
    apply wave_extensionality x.F
    intro m
    have hMask := fastTwoScalars_wave x m u
    rw [hsc] at hMask
    filter_upwards [fastTwoScalars_wave x m U, conversion_scaling_wave ha m u,
      (hPull m).ae hMask] with k hk hScale hInput
    change x.F.wave m U k = _ at hScale
    rw [hk, hScale]
    funext i
    by_cases hi : spinTensorCount i + 2 = m
    · simp [hi]
    · have hZero : x.F.wave m u (a⁻¹ • k) i = 0 := by
        simpa only [ite_eq_right hi] using congrFun hInput i
      simp [hi, dilatedSector, hZero]
  have hTensor : ∀ᵐ k ∂volume, ∀ i, x.F.wave (2+n) V k i ≠ 0 → ∀ j, i j ≠ sc := by
    filter_upwards [conversion_scaling_wave ha (2+n) v, (hPull (2+n)).ae htt] with k hScale hInput
    intro i hi
    apply hInput i
    intro hZero
    apply hi
    change x.F.wave (2+n) V k = _ at hScale
    rw [hScale]
    simp [dilatedSector, hZero]
  refine ⟨hCap hu, hCap hv, hNumber hnu, hNumber hnv, hScalar,
    fastConversion_tensor_projection_zero (hNumber hnv) hTensor, ?_⟩
  intro t
  filter_upwards [fock_energy_bounded_wave x.F (forwardBB c.hbar t) (2+n) V, hTensor] with k hFree hSpin
  intro i hi
  apply hSpin i
  intro hZero
  apply hi
  change x.F.wave (2+n) (x.F.free t V) k = _ at hFree
  rw [hFree, Pi.smul_apply, hZero, smul_zero]

end QG.Scalar.Scattering
