import QG.Scalar.Scattering.LateTime.Angles.LateAngularRest
import QG.Scalar.Scattering.LateTime.Waves.LateWave
import QG.Scalar.Scattering.LateTime.Groups.LateSlotEstimate
import QG.Scalar.Scattering.LowerClock.LowerClockMarkedSections
import QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds

/-! Evaluate the Cartesian slot operator on a physical input wave.
Below the common cap its active energy indicator can be removed before
differentiating the row. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

open private append_swap_volume_preserving from QG.Scalar.Scattering.Radial.RadialSpectator
open private lowerClock_rawColumn from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_rawColumn_ae from QG.Scalar.Scattering.LowerClock.LowerClockColumnFree
open private cartesian_spectator_eq from QG.Scalar.Scattering.LowerClock.LowerClockMarkedSections
open private lowerClock_cutKernel from QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds
open private LowerClockSlotBound from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm
open private total_le_freeTotal_append from QG.Scalar.Scattering.LowerClock.LiftIntegrability

variable {c : Constants} {x : Realized c} {m l n L : ℕ} {B E μ D : ℝ}

def lateSlotInput (U : Sector (2+m+n)) (a : Spins n) (i : Spins (2+m))
    (z : Shell n × Shell (2+m)) : ℂ :=
  U (Fin.append z.2 z.1) (Fin.append i a)

theorem LateWaveJet.measurable_input {U : Sector (2+m+n)} (h : LateWaveJet c U E μ D)
    (a : Spins n) (i : Spins (2+m)) : Measurable (lateSlotInput U a i) :=
  (h.smooth (Fin.append i a)).continuous.measurable.comp
    (append_swap_volume_preserving (2+m) n).measurable

theorem late_raw_input (ϑ : Cutoff) {u : x.H.E} {U : Sector (2+m+n)}
    (hu : x.F.wave (2+m+n) u =ᵐ[volume] U) (a : Spins n) (i : Spins (2+m)) :
    ⇑(lowerClock_rawColumn ϑ m n a i u) =ᵐ[(volume : Measure (Shell n)).prod volume]
      lateSlotInput U a i := by
  have hs := (append_swap_volume_preserving (2+m) n).quasiMeasurePreserving.ae hu
  filter_upwards [lowerClock_rawColumn_ae ϑ m n a i u, cartesian_spectator_eq (r := 2+m) u a,
    hs] with z hz hc he
  exact hz.trans ((congrFun hc i).trans (congrFun he (Fin.append i a)))

theorem late_gate_cap (hB : B ≤ c.mass * Real.exp (-((L : ℝ)^2))) (hn : n+2 ≤ L) :
    gateActiveCap c B n = B := by
  have hlo : (n : ℝ)+2 ≤ L := by exact_mod_cast hn
  exact min_eq_left (hB.trans (mul_le_mul_of_nonneg_left
    (Real.exp_monotone (neg_le_neg (pow_le_pow_left₀ (by positivity) hlo _))) (planck_pos c).le))

theorem late_cut_angular_input (p : Packets x) (ϑ : Cutoff) {K : KernelRS (2+m) (2+l)}
    {u : x.H.E} {U : Sector (2+m+n)}
    (hu : x.F.wave (2+m+n) u =ᵐ[volume] U) (hj : LateWaveJet c U E μ D) (he : E ≤ B)
    (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l)) {C : ℝ}
    (hc : LowerClockSlotBound p (lowerClock_cutKernel B K) n i j C)
    (hk : Measurable (fun z : Shell (2+m) × Shell (2+l) => K z.1 z.2 i j)) :
    ⇑(fieldSlotOperator p (lowerClock_cutKernel B K) n i j hc
      (lowerClock_rawColumn ϑ m n a i u)) =ᵐ[(volume : Measure (Shell n)).prod volume]
      lateAngularRow c K i j (lateSlotInput U a i) := by
  have hcut : Measurable (fun z : Shell (2+m) × Shell (2+l) =>
      lowerClock_cutKernel B K z.1 z.2 i j) := by
    refine Measurable.ite (measurableSet_le ?_ measurable_const) hk measurable_const
    unfold total nullVec
    fun_prop
  refine (late_angular_row p _ n i j hc hcut (hj.measurable_input a i)
    (late_raw_input ϑ hu a i)).trans ?_
  refine Eventually.of_forall fun z => ?_
  dsimp only [lateAngularRow]
  apply congrArg (· / (jac c (c.hbar • z.2) : ℂ))
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  by_cases hw : (total w).1 ≤ B
  · simp only [lowerClock_cutKernel,ite_eq_left hw]
  have hz : U (Fin.append (c.hbar⁻¹ • w) z.1) = 0 := by
    by_contra hn
    exact hw ((total_le_freeTotal_append w z.1).trans ((hj.support _ hn).2.1.trans he))
  simp only [lateSlotInput,hz,Pi.zero_apply,mul_zero]

end QG.Scalar.Scattering
