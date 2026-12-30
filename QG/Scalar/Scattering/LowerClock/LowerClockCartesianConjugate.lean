import QG.Scalar.Scattering.LowerClock.LowerClockConjugatePhase
import QG.Scalar.Scattering.Delay.DelayStarCovariance
import QG.Scalar.Scattering.LowerClock.LowerClockMarkedSections

/-! The active free conjugates return to the actual Cartesian columns at each arity. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.LogMass

variable {c : Constants} {x : Realized c}

open private SpectatorRest spectatorRestVolume restBaseVolume spectatorRestWave memLp_spectatorRestWave
  append_swap_volume_preserving append_update_left from QG.Scalar.Scattering.Radial.RadialSpectator
open private LowerClockCartesian lowerClock_cartesianMeasure lowerClock_restCoordinates
  lowerClock_restCoordinates_quasi lowerClock_cartesianReturn lowerClock_cartesianReturn_memLp
  lowerClock_cartesianReturnCLM lowerClock_screenedColumns from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn
open private lowerClock_restInputLp lowerClock_restInputCLM from QG.Scalar.Scattering.LowerClock.LowerClockRestInput
open private lowerClock_screenedConjugate from QG.Scalar.Scattering.LowerClock.LowerClockRestConjugate
open private lowerClock_rest_conjugate_ae lowerClock_freeTotal_append
  from QG.Scalar.Scattering.LowerClock.LowerClockConjugatePhase
open private radialReconstruct_pointwise_smul from QG.Scalar.Scattering.Radial.OccupationRadialValid
open private delay_forward_cancel from QG.Scalar.Scattering.Delay.DelayStarCovariance

set_option maxHeartbeats 950000

private theorem lowerClock_spectator_physical_screen (m n : ℕ)
    (v : x.H.E) (a : Spins n) :
    ∀ᵐ z : LowerClockCartesian m n ∂lowerClock_cartesianMeasure m n,
      SpinScreened (c.hbar • z.2) (spectator x v z.1 a (c.hbar • z.2)) := by
  have ha := (append_swap_volume_preserving (2+m) n).quasiMeasurePreserving.ae (x.F.valid (2+m+n) v).2.2
  filter_upwards [ha] with z hz
  have hh : SpinScreened z.2
      (fun i => x.F.wave (2+m+n) v (Fin.append z.2 z.1) (Fin.append i a)) := by
    intro j i
    have h := hz (Fin.append i a) (Fin.castAdd n j)
    simpa only [Fin.append_left, append_update_left] using h
  have hsc := (spinScreened_smul_momenta_iff c.quantum.ne').mpr hh
  have ht : spectator x v z.1 a (c.hbar • z.2) = fun i =>
      (jac c (c.hbar • z.2) : ℂ) * x.F.wave (2+m+n) v (Fin.append z.2 z.1) (Fin.append i a) := by
    funext i
    simp only [spectator, invariant, inv_smul_smul₀ c.quantum.ne']
  rw [ht]
  exact spinScreened_const_mul _ hsc

private theorem lowerClock_cartesian_massShell (c : Constants) (m n : ℕ) :
    ∀ᵐ z : LowerClockCartesian m n ∂lowerClock_cartesianMeasure m n, massShell (c.hbar • z.2) :=
  quasiMeasurePreserving_snd.ae
    ((quasiMeasurePreserving_smul (volume : Measure (Shell (2+m))) c.quantum.ne').ae
      (ae_shell_massShell c (n := 2+m) (by omega)))

private theorem lowerClock_restInput_return (ϑ : Cutoff) (m n : ℕ)
    (v : x.H.E) (a : Spins n) :
    ∀ᵐ z : LowerClockCartesian m n ∂lowerClock_cartesianMeasure m n,
      radialReconstruct (c.hbar • z.2)
        (fun i => lowerClock_restInputLp ϑ m n v a i (lowerClock_restCoordinates c ϑ m n z)) =
      spectator x v z.1 a (c.hbar • z.2) := by
  let f := lowerClock_restInputLp ϑ m n v a
  have hf : ∀ᵐ z ∂spectatorRestVolume m n, ∀ i : Spins (2+m),
      f i z = spectatorRestWave ϑ m n v a z i :=
    ae_all_iff.mpr fun i => (memLp_spectatorRestWave ϑ m n v a i).coeFn_toLp
  filter_upwards [(lowerClock_restCoordinates_quasi c ϑ m n).ae hf, lowerClock_cartesian_massShell c m n,
    lowerClock_spectator_physical_screen m n v a] with z hz hp hs
  change radialReconstruct (c.hbar • z.2) (fun i => f i (lowerClock_restCoordinates c ϑ m n z)) = _
  rw [funext hz]
  exact radialReconstruct_restWave_at_total ϑ hp _ hs

private theorem lowerClock_restOp_return (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w)) (m n : ℕ)
    (v : x.H.E) (a : Spins n) :
    let μ := (volume : Measure (Shell n)).prod (restBaseVolume m)
    ∀ᵐ z : LowerClockCartesian m n ∂lowerClock_cartesianMeasure m n,
      radialReconstruct (c.hbar • z.2) (fun i =>
        radialProductOperator μ (radialFourierOperator ϑ w) (lowerClock_restInputLp ϑ m n v a i)
          (lowerClock_restCoordinates c ϑ m n z)) =
      transform ϑ (some w) (spectator x v z.1 a) (c.hbar • z.2) := by
  let μ := (volume : Measure (Shell n)).prod (restBaseVolume m)
  let F (i : Spins (2+m)) := radialProductOperator μ (radialFourierOperator ϑ w) (lowerClock_restInputLp ϑ m n v a i)
  have hexc : ∀ᵐ y ∂spectatorRestVolume m n, ∀ i : Spins (2+m),
      Tendsto (fun ε => productExcision ϑ (some w) (fun z => spectatorRestWave ϑ m n v a z i) ε y)
        (𝓝[>] 0) (𝓝 (F i y)) := by
    rw [ae_all_iff]
    intro i
    exact (ae_productExcision ϑ hw
      (memLp_spectatorRestWave ϑ m n v a i)).mono fun _ h => h.2
  filter_upwards [(lowerClock_restCoordinates_quasi c ϑ m n).ae hexc, lowerClock_cartesian_massShell c m n]
    with z hz hp
  exact (transform_eq_radialReconstruct ϑ (some w) ⟨by omega, hp⟩ (spectator x v z.1 a)
    (fun i => F i (lowerClock_restCoordinates c ϑ m n z)) hz).1.symm

private def lowerClock_restEvolution (ϑ : Cutoff) (w : ℝ) (m n : ℕ) (v : x.H.E)
    (a : Spins n) (t : ℝ) (i : Spins (2+m)) : Lp ℂ 2 (spectatorRestVolume m n) :=
  (lowerClock_screenedConjugate c ϑ w m n t (lowerClock_restInputCLM ϑ m n a v)).val i

private theorem lowerClock_conjugate_return (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w)) (m n : ℕ)
    (v : x.H.E) (a : Spins n) (t : ℝ) :
    ∀ᵐ z : LowerClockCartesian m n ∂lowerClock_cartesianMeasure m n,
      radialReconstruct (c.hbar • z.2)
        (fun i => lowerClock_restEvolution ϑ w m n v a t i (lowerClock_restCoordinates c ϑ m n z)) =
        forward c.hbar (-t) (total (c.hbar • z.2) + freeTotal c.hbar z.1).1 •
          transform ϑ (some w) (spectator x (x.F.free t v) z.1 a) (c.hbar • z.2) := by
  have he := ae_all_iff.mpr fun i : Spins (2+m) => lowerClock_rest_conjugate_ae ϑ w m n v a i t
  filter_upwards [(lowerClock_restCoordinates_quasi c ϑ m n).ae he,
    lowerClock_restOp_return ϑ hw m n (x.F.free t v) a, lowerClock_cartesian_massShell c m n] with z hz ho hp
  let q := c.hbar • z.2
  have hm : momentumAt ϑ (total q).2 (logCoordinate ϑ (total q)) = total q :=
    momentumAt_logCoordinate ϑ (total q) (future_total_of_massShell hp)
  let μ := (volume : Measure (Shell n)).prod (restBaseVolume m)
  let u (i : Spins (2+m)) := radialProductOperator μ (radialFourierOperator ϑ w)
    (lowerClock_restInputLp ϑ m n (x.F.free t v) a i) (lowerClock_restCoordinates c ϑ m n z)
  have hcol (i : Spins (2+m)) : lowerClock_restEvolution ϑ w m n v a t i (lowerClock_restCoordinates c ϑ m n z) =
      forward c.hbar (-t) (total q + freeTotal c.hbar z.1).1 * u i := by
    specialize hz i
    change lowerClock_restEvolution ϑ w m n v a t i (lowerClock_restCoordinates c ϑ m n z) =
      forward c.hbar (-t)
        ((momentumAt ϑ (total q).2 (logCoordinate ϑ (total q))).1 + (freeTotal c.hbar z.1).1) * u i at hz
    rwa [hm] at hz
  rw [funext hcol]
  funext i
  rw [show radialReconstruct q (fun j => forward c.hbar (-t)
      (total q + freeTotal c.hbar z.1).1 * u j) i =
      forward c.hbar (-t) (total q + freeTotal c.hbar z.1).1 * radialReconstruct q u i from
    radialReconstruct_pointwise_smul _ _ _ _]
  exact congrArg (_ * ·) (congrFun ho i)

end QG.Scalar.Scattering
