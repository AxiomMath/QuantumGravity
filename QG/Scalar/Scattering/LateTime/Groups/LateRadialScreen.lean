import QG.Scalar.Scattering.LateTime.Groups.LateRadialProduct
import QG.Scalar.Scattering.LowerClock.LowerClockColumnFree

/-! The late radial symbol on the actual screened columns, with its physical Cartesian return. -/

noncomputable section
open MeasureTheory Filter ContinuousLinearMap
namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.LogMass

open private RestBase SpectatorRest restBaseVolume spectatorRestVolume
  from QG.Scalar.Scattering.Radial.RadialSpectator
open private LowerClockRestScreened lowerClock_screenedColumns lowerClock_cartesianMeasure
  lowerClock_cartesianReturnLp lowerClock_cartesianReturn_memLp lowerClock_cartesianReturn
  lowerClock_restCoordinates lowerClock_restCoordinates_quasi
  from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private lowerClock_cartesianRow from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_restInputCLM from QG.Scalar.Scattering.LowerClock.LowerClockRestInput
open private lowerClock_restInput_return lowerClock_cartesian_massShell
  from QG.Scalar.Scattering.LowerClock.LowerClockCartesianConjugate
open private radialReconstruct_pointwise_smul from QG.Scalar.Scattering.Radial.OccupationRadialValid

/-- The scalar symbol acts equally on every spin component of the screened column. -/
def lateRadialScreen (c : Constants) (ϑ : Cutoff) (w : ℝ) (m n : ℕ) (t : ℝ) :
    lowerClock_screenedColumns m n →L[ℂ] lowerClock_screenedColumns m n := by
  let h := (measurable_fst.comp measurable_snd :
    Measurable (fun b : Shell n × RestBase m => b.2.1))
  let T := lateRadialProduct (μ := (volume : Measure (Shell n)).prod (restBaseVolume m))
    ϑ h w (t / c.hbar)
  let F := LinearMap.pi fun i : Spins (2+m) => T.toLinearMap.comp
    ((LinearMap.proj i).comp (lowerClock_screenedColumns m n).subtype)
  have hF (u : lowerClock_screenedColumns m n) : F u ∈ lowerClock_screenedColumns m n := by
    change LowerClockRestScreened m n (F u)
    unfold LowerClockRestScreened
    filter_upwards [u.property, ae_all_iff.mpr fun i =>
      lateRadialProduct_ae ϑ h w (t / c.hbar) (u.val i)] with z hz hm
    change SpinScreened z.1.2.2 (fun i => T (u.val i) z)
    rw [funext hm]
    exact spinScreened_const_mul _ hz
  refine (F.codRestrict _ hF).mkContinuous ‖T‖ ?_
  intro u
  change ‖fun i => T (u.val i)‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
  intro i
  exact (T.le_opNorm (u.val i)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (f := u.val) i) (norm_nonneg _))

theorem lateRadialScreen_apply (c : Constants) (ϑ : Cutoff) (w : ℝ) (m n : ℕ) (t : ℝ)
    (u : lowerClock_screenedColumns m n) (i : Spins (2+m)) :
    (lateRadialScreen c ϑ w m n t u).val i =
      lateRadialProduct ϑ (measurable_fst.comp measurable_snd :
        Measurable (fun b : Shell n × RestBase m => b.2.1)) w (t/c.hbar) (u.val i) :=
  rfl

variable {c : Constants} {x : Realized c}

/-- On the physical return the phase slope is the invariant mass squared
divided by the total energy of the active momentum. -/
theorem lateRadialScreen_return (ϑ : Cutoff) (w : ℝ) (m n : ℕ) (a : Spins n) (i : Spins (2+m))
    (u : x.H.E) (t : ℝ) :
    lowerClock_cartesianRow c ϑ m n i (lateRadialScreen c ϑ w m n t
      (lowerClock_restInputCLM ϑ m n a u)) =ᵐ[lowerClock_cartesianMeasure m n] fun z =>
        let P := total (c.hbar • z.2)
        lateRadialSymbol ϑ w (t/c.hbar) (invariantMass P ^ 2 / P.1) *
          cartesian c (spectator x u z.1 a) z.2 i := by
  let U := lowerClock_restInputCLM ϑ m n a u
  let V := lateRadialScreen c ϑ w m n t U
  change lowerClock_cartesianReturnLp c ϑ m n V.val V.property i =ᵐ[_] _
  refine (lowerClock_cartesianReturn_memLp c ϑ m n V.val V.property i).coeFn_toLp.trans ?_
  have hMul : ∀ᵐ y : SpectatorRest m n ∂spectatorRestVolume m n, ∀ j,
      V.val j y = lateRadialSymbol ϑ w (t / c.hbar)
          (energyJacobian ϑ y.1.2.1 y.2) * U.val j y := by
    refine ae_all_iff.mpr fun j => ?_
    change V.val j =ᵐ[_] _
    rw [show V.val j = _ from lateRadialScreen_apply c ϑ w m n t U j]
    exact lateRadialProduct_ae ϑ
      (measurable_fst.comp measurable_snd :
        Measurable (fun b : Shell n × RestBase m => b.2.1)) w (t / c.hbar) (U.val j)
  filter_upwards [(lowerClock_restCoordinates_quasi c ϑ m n).ae hMul,
    lowerClock_restInput_return ϑ m n u a, lowerClock_cartesian_massShell c m n] with z hz hInput hp
  let q := c.hbar • z.2
  let P := total q
  let y := lowerClock_restCoordinates c ϑ m n z
  have hP := momentumAt_logCoordinate ϑ P (future_total_of_massShell hp)
  have hMass : massAt ϑ (logCoordinate ϑ P) = invariantMass P := by
    rw [← invariantMass_momentumAt ϑ P.2 (logCoordinate ϑ P), hP]
  have hJ : energyJacobian ϑ y.1.2.1 y.2 = invariantMass P ^ 2 / P.1 := by
    change energyJacobian ϑ P.2 (logCoordinate ϑ P) = _
    rw [energyJacobian, hP, hMass]
  let s := lateRadialSymbol ϑ w (t / c.hbar) (invariantMass P ^ 2 / P.1)
  have hSpin : (fun j => V.val j y) = s • (fun j => U.val j y) := by
    funext j
    have hj := hz j
    change V.val j y = lateRadialSymbol ϑ w (t / c.hbar)
      (energyJacobian ϑ y.1.2.1 y.2) * U.val j y at hj
    rw [hJ] at hj
    exact hj
  have hReconstruct : radialReconstruct q (fun j => U.val j y) =
      spectator x u z.1 a q := hInput
  change radialReconstruct q (fun j => V.val j y) i / (jac c q : ℂ) =
    s * (spectator x u z.1 a q i / (jac c q : ℂ))
  rw [hSpin, radialReconstruct_pointwise_smul, hReconstruct, mul_div_assoc]

end QG.Scalar.Scattering
