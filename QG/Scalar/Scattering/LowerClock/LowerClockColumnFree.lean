import QG.Scalar.Scattering.LowerClock.LowerClockSlotForm

/-! Free covariance of the exact active and spectator columns in the cut form. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.LogMass

variable {c : Constants} {x : Realized c}

open private LowerClockCartesian lowerClock_cartesianMeasure lowerClock_cartesianReturn_memLp
  from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private lowerClock_rawColumn lowerClock_conjugateColumn
  from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private append_swap_volume_preserving from QG.Scalar.Scattering.Radial.RadialSpectator
open private lowerClock_cartesianReturn lowerClock_cartesianReturnLp from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private cartesian_spectator_eq from QG.Scalar.Scattering.LowerClock.LowerClockMarkedSections
open private lowerClock_restInputCLM from QG.Scalar.Scattering.LowerClock.LowerClockRestInput
open private lowerClock_screenedConjugate from QG.Scalar.Scattering.LowerClock.LowerClockRestConjugate
open private lowerClock_restInput_return lowerClock_conjugate_return from QG.Scalar.Scattering.LowerClock.LowerClockCartesianConjugate
open private lowerClock_freeTotal_append from QG.Scalar.Scattering.LowerClock.LowerClockConjugatePhase
open private lowerClock_physicalPhase from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private delay_forward_cancel from QG.Scalar.Scattering.Delay.DelayStarCovariance

private theorem lowerClock_rawColumn_ae (ϑ : Cutoff) (m n : ℕ) (a : Spins n) (i : Spins (2+m)) (u : x.H.E) :
    lowerClock_rawColumn ϑ m n a i u =ᵐ[lowerClock_cartesianMeasure m n]
      fun z => cartesian c (spectator x u z.1 a) z.2 i := by
  let U := lowerClock_restInputCLM ϑ m n a u
  change lowerClock_cartesianReturnLp c ϑ m n U.val U.property i =ᵐ[_] _
  refine (lowerClock_cartesianReturn_memLp c ϑ m n U.val U.property i).coeFn_toLp.trans ?_
  filter_upwards [lowerClock_restInput_return ϑ m n u a] with z hz
  exact congrArg (fun q : Spins (2+m) → ℂ => q i / (jac c (c.hbar • z.2) : ℂ)) hz

private theorem lowerClock_conjugateColumn_ae (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w))
    (m n : ℕ) (a : Spins n) (i : Spins (2+m)) (u : x.H.E) (t : ℝ) :
    lowerClock_conjugateColumn ϑ w m n a i t u =ᵐ[lowerClock_cartesianMeasure m n] fun z =>
      lowerClock_physicalPhase c (-t) z *
        cartesian c (transform ϑ (some w) (spectator x (x.F.free t u) z.1 a)) z.2 i := by
  let U := lowerClock_screenedConjugate c ϑ w m n t (lowerClock_restInputCLM ϑ m n a u)
  change lowerClock_cartesianReturnLp c ϑ m n U.val U.property i =ᵐ[_] _
  refine (lowerClock_cartesianReturn_memLp c ϑ m n U.val U.property i).coeFn_toLp.trans ?_
  filter_upwards [lowerClock_conjugate_return ϑ hw m n u a t] with z hz
  rw [lowerClock_cartesianReturn, lowerClock_physicalPhase, cartesian, ← mul_div_assoc]
  exact congrArg (fun q : Spins (2+m) → ℂ => q i / (jac c (c.hbar • z.2) : ℂ)) hz

private theorem lowerClock_free_zero : x.F.free (0 : ℝ) = 1 := by
  ext v
  simp only [Fock.free, forwardWave, neg_zero, zero_div, waveZero, boundedOne]
  rfl

private theorem lowerClock_physicalPhase_zero {m n : ℕ} (z : LowerClockCartesian m n) :
    lowerClock_physicalPhase c 0 z = 1 := by
  simp only [lowerClock_physicalPhase, forwardWave, neg_zero, zero_div, waveZero, Pi.one_apply]

private theorem lowerClock_pvColumn_ae (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w))
    (m n : ℕ) (a : Spins n) (i : Spins (2+m)) (u : x.H.E) :
    lowerClock_conjugateColumn ϑ w m n a i 0 u =ᵐ[lowerClock_cartesianMeasure m n]
      fun z => cartesian c (transform ϑ (some w) (spectator x u z.1 a)) z.2 i := by
  simpa only [neg_zero, lowerClock_free_zero, mul_one, one_apply_eq_self, lowerClock_physicalPhase_zero, one_mul] using
    lowerClock_conjugateColumn_ae ϑ hw m n a i u 0

private theorem lowerClock_rawColumn_free (ϑ : Cutoff) (m n : ℕ) (a : Spins n) (i : Spins (2+m))
    (u : x.H.E) (t : ℝ) :
    lowerClock_rawColumn ϑ m n a i (x.F.free t u) =ᵐ[lowerClock_cartesianMeasure m n]
      fun z => lowerClock_physicalPhase c t z * lowerClock_rawColumn ϑ m n a i u z := by
  have hw := (append_swap_volume_preserving (2+m) n).quasiMeasurePreserving.ae
    (fock_energy_bounded_wave x.F (forwardBB c.hbar t) (2+m+n) u)
  have ha := cartesian_spectator_eq (r := 2+m) (n := n) (x := x) (x.F.free t u) a
  have hb := cartesian_spectator_eq (r := 2+m) (n := n) (x := x) u a
  filter_upwards [hw, ha, hb, lowerClock_rawColumn_ae ϑ m n a i (x.F.free t u), lowerClock_rawColumn_ae ϑ m n a i u]
    with z hz ha hb h₁ h₂
  have he : freeTotal c.hbar (Fin.append z.2 z.1) = total (c.hbar • z.2) + freeTotal c.hbar z.1 := by
    simpa only [inv_smul_smul₀ c.quantum.ne'] using lowerClock_freeTotal_append c (c.hbar • z.2) z.1
  rw [h₁, h₂, congrFun ha i, congrFun hb i]
  change x.F.wave (2+m+n) ((x.F.energy.bounded (forward c.hbar t)) u) _ _ = _
  rw [congrFun hz (Fin.append i a), he]
  rfl

private theorem lowerClock_pvColumn_free (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w))
    (m n : ℕ) (a : Spins n) (i : Spins (2+m)) (u : x.H.E) (t : ℝ) :
    lowerClock_conjugateColumn ϑ w m n a i 0 (x.F.free t u) =ᵐ[lowerClock_cartesianMeasure m n]
      fun z => lowerClock_physicalPhase c t z * lowerClock_conjugateColumn ϑ w m n a i t u z := by
  filter_upwards [lowerClock_pvColumn_ae ϑ hw m n a i (x.F.free t u),
    lowerClock_conjugateColumn_ae ϑ hw m n a i u t] with z hz ht
  rw [hz, ht, ← mul_assoc, lowerClock_physicalPhase, lowerClock_physicalPhase, delay_forward_cancel, one_mul]

end QG.Scalar.Scattering
