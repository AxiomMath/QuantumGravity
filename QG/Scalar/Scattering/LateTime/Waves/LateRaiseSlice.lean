import QG.Scalar.Scattering.LateTime.Waves.LateSliceWave
import QG.Scalar.Scattering.Radial.RadialShiftMotionSumLinear
import QG.Scalar.Scattering.Shifts.HardShiftSectionAction
import QG.Scalar.Scattering.Radial.FockRadialAssembly

/-! Extract the scalar spectator weight through the symmetric raising map. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private fastRadial_lab_phase from QG.Scalar.Scattering.Radial.FastRadialFixed
open private raise_smul from QG.Scalar.Scattering.Radial.RadialShiftMotionSumLinear
open private sectorMeasure_ac_volume cartesian_smul_sector
  from QG.Scalar.Scattering.Shifts.HardShiftLiftAlgebra
open private hardShift_cartesian_congr from QG.Scalar.Scattering.Shifts.HardShiftDomain

private theorem lateRaiseSlice_norm_smul {r : ℕ} (b : ℂ) (v : Sector r) :
    normSector (b • v) = ‖b‖ * normSector v := by
  simp only [normSector, sectorInner_diag_re, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
    ← Finset.mul_sum, integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg ‖b‖), Real.sqrt_sq (norm_nonneg b)]

/-- On the dilated free trial, the norm of the symmetric active raise
has exactly the absolute spectator weight of its physical slice. -/
theorem late_raise_slice {c : Constants} {x : Realized c} (p : Packets x)
    {B : ℝ} (d : Canonical.HardShift.Data c B)
    {n : ℕ} {u : Sector (2+n)} (hu : Ordered (cartesian c u))
    {a : ℝ} (ha : 0 < a) (t : ℝ) (j : Spins n) :
    ∀ᵐ z : Shell n ∂volume,
      normSector (cartesian c (Canonical.HardShift.raise d
        (spectator x (x.F.free t (p.trial a u)) ((c.hbar⁻¹*a) • z) j))) =
      ‖lateSliceWeight c a t z‖ * normSector (cartesian c (Canonical.HardShift.raise d
        (hardShiftFreeMultiply c t (rescalePacket a (lateSlice (symmetrize u) z j))))) := by
  filter_upwards [late_slice_wave p hu ha t j] with z hz
  let w := lateSliceWeight c a t z
  let U := lateSlice (symmetrize u) z j
  let V := hardShiftFreeMultiply c t (rescalePacket a U)
  have hTime : lateTimed c a t U = V := by
    funext q i
    simp only [lateTimed, labTimedSector, V, hardShiftFreeMultiply]
    rw [← fastRadial_lab_phase c, mul_comm c.hbar, div_mul_cancel₀ _ c.quantum.ne']
  have hWave :
      spectator (r := 2) x (x.F.free t (p.trial a u)) ((c.hbar⁻¹*a) • z) j
        =ᵐ[sectorMeasure 2] w • V := by
    rw [← hTime]
    exact (sectorMeasure_ac_volume 2).ae_le hz
  have hRaise := hardShift_cartesian_congr c (Canonical.HardShift.raise_congr d hWave)
  rw [raise_smul, cartesian_smul_sector] at hRaise
  change normSector (cartesian c (raise d
    (spectator x (x.F.free t (p.trial a u)) ((c.hbar⁻¹*a) • z) j))) =
    ‖w‖ * normSector (cartesian c (raise d V))
  calc
    _ = normSector (w • cartesian c (raise d V)) := by
      unfold normSector
      rw [Boson.sectorInner_congr hRaise hRaise]
    _ = _ := lateRaiseSlice_norm_smul w _

end QG.Scalar.Scattering
