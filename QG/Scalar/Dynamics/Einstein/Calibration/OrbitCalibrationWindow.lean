import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationBandKernel
import QG.Scalar.Fields.Newton.Spin.NewtonSpinSeries

/-! The sharp calibration count switch identifies the ordered row and its adjoint with the spin series. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Scattering Scattering.ParticleCalibration
open private width_pos from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds
open private newton_cartesian_spin_slice newton_spin_block_adjoint from QG.Scalar.Fields.Newton.Spin.NewtonSpinWindow
open private trialCartesianAnnularRow trialCartesianAnnularRow_bound
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockSeries
open private trialAnnularSlice_adjoint from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularSeries

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private theorem calibration_window_of_hasSum {c : Constants} {H : Hilbert} {h : ℝ} (F : Fock H h)
    {V : Set Space3} (hV : MeasurableSet V) (j : ℕ) {r : ℝ} (hr : 1 ≤ r)
    {l k : ℕ} (U : NewtonSpin k →L[ℂ] NewtonSpin l) (β : ℂ) {A : ℕ × ℕ → Op H}
    (hA : ∀ z, A z = if (z.1 : ℝ) ≤ allowance c j * r^2
      then β • newtonSpinBlock F hV U z.1 z.2 else 0)
    {v w y : H.E} (hCartesian : HasSum (fun z => A z v) w)
    (hSpin : HasSum (fun z : ℕ × ℕ => newtonSpinBlock F hV U z.1 z.2 v) y) :
    trialAnnularCountWindow F hV (countSwitch c j) r w =
      trialAnnularCountWindow F hV (countSwitch c j) r (β • y) := by
  let W := trialAnnularCountWindow F hV (countSwitch c j) r
  refine (hCartesian.mapL W).unique (((hSpin.const_smul β).mapL W).congr_fun ?_)
  intro z
  change W (A z v) = W (β • newtonSpinBlock F hV U z.1 z.2 v)
  rw [hA]
  by_cases hz : (z.1 : ℝ) ≤ allowance c j * r^2
  · rw [ite_eq_left hz, smul_apply]
  · rw [ite_eq_right hz, zero_apply, map_zero, map_smul]
    have hs : allowance c j < ((z.1+l : ℕ) : ℝ) / r^2 := by
      have hr₂ : 0 < r^2 := pow_pos (zero_lt_one.trans_le hr) _
      refine (lt_div_iff₀ hr₂).2 ((lt_of_not_ge hz).trans_le ?_)
      exact_mod_cast Nat.le_add_right z.1 l
    have hZero : W (newtonSpinBlock F hV U z.1 z.2 v) = 0 := by
      calc
        _ = W (trialAnnularProjection F hV (z.1+l) z.2 (newtonSpinBlock F hV U z.1 z.2 v)) :=
          congrArg W (newtonSpinBlock_output F hV U z.1 z.2 v).symm
        _ = 0 := by
          dsimp only [W]
          rw [trialAnnularCountWindow_projection F hV (countSwitch c j) r (countSwitch_le c j),
            countSwitch_zero c j _ hs, Complex.ofReal_zero, zero_smul]
    rw [hZero, smul_zero]

/-- The calibration switch removes the Cartesian cutoff on unchanged legs,
leaving the two measured spin rows with their seven-leg scaling. -/
theorem orbit_calibration_window {c : Constants} {j : ℕ} (x : Realized c)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (P : BandKernel c j) (d : ℕ) :
    let r := (2:ℝ)^d
    let hV := unitBand_measurable j
    let T := trialCartesianFockSeries x.F hV c (width_pos j).le P.measurable P.bound P.radius
      (scale_ge_one d) (allowance_nonneg c j) 0
    let U := newtonSpinRow c (width_pos j).le P.measurable P.bound P.radius
    let W := trialAnnularCountWindow x.F hV (countSwitch c j) r
    let β := ((r:ℂ)⁻¹)^7
    ∀ {t : ℝ} (ht : 0 < t) (v : movingEnergyCore (S.jointEnergy t 1)),
      W ((T+T.adjoint) v.val) = W (β • (newtonSpinSeries S c.hbar ht hV U v +
        newtonSpinSeries S c.hbar ht hV U.adjoint v)) := by
  intro r hV T U W β t ht v
  let A := trialCartesianAnnularRow hV c (width_pos j).le P.measurable P.bound P.radius 0
  let A' : TrialAnnularRowFamily (unitBand j) (P.i+2) (P.o+2) := fun s e => (A s e).adjoint
  have hPrice := trialCartesianSpinPrice_nonneg P.o P.i (width j) P.C
  have hBound := trialCartesianAnnularRow_bound hV c (width_pos j).le P.measurable P.bound P.radius 0
  have hBound' (s e : ℕ) : ‖A' s e‖ ≤ trialCartesianSpinPrice P.o P.i (width j) P.C := by
    simpa only [A', A, ContinuousLinearMap.adjoint.norm_map] using hBound s e
  have hDegree : (P.o+2)+(P.i+2) = 7 := by have := P.degree; omega
  have hSlice (s e : ℕ) : trialAnnularFockSlice x.F hV (P.o+2) (P.i+2) s e r (A s e) =
      β • newtonSpinBlock x.F hV U s e := by
    simpa only [r, A, U, β, hDegree] using
      newton_cartesian_spin_slice x hV (width_pos j).le P.measurable P.bound P.radius r s e
  let y := newtonSpinSeries S c.hbar ht hV U v
  let y' := newtonSpinSeries S c.hbar ht hV U.adjoint v
  have hSum : HasSum (fun z : ℕ × ℕ => newtonSpinBlock x.F hV U z.1 z.2 v.val) y := by
    rw [hF]
    exact newtonSpinSeries_hasSum S c.hbar ht hV U v
  have hSum' : HasSum (fun z : ℕ × ℕ => newtonSpinBlock x.F hV U.adjoint z.1 z.2 v.val) y' := by
    rw [hF]
    exact newtonSpinSeries_hasSum S c.hbar ht hV U.adjoint v
  have hWin : W (T v.val) = W (β • y) := by
    refine calibration_window_of_hasSum x.F hV j (r := r) (scale_ge_one d) U β ?_
      (trialAnnularSeries_hasSum x.F hV (P.o+2) (P.i+2) (r := r)
        (scale_ge_one d) (allowance_nonneg c j) hPrice A hBound v.val) hSum
    intro z
    simp only [trialAnnularCutSlice, hSlice]
  have hAdj : T.adjoint = trialAnnularSeries x.F hV (P.i+2) (P.o+2) (scale_ge_one d)
      (allowance_nonneg c j) hPrice A' hBound' :=
    trialAnnularSeries_adjoint x.F hV (P.o+2) (P.i+2) (scale_ge_one d) (allowance_nonneg c j)
      hPrice A hBound A' hPrice hBound' (fun _ _ => rfl)
  have hWin' : W (T.adjoint v.val) = W (β • y') := by
    rw [hAdj]
    refine calibration_window_of_hasSum x.F hV j (r := r) (scale_ge_one d) U.adjoint β ?_
      (trialAnnularSeries_hasSum x.F hV (P.i+2) (P.o+2) (r := r)
        (scale_ge_one d) (allowance_nonneg c j) hPrice A' hBound' v.val) hSum'
    intro z
    rw [← trialAnnularSlice_adjoint x.F hV (P.o+2) (P.i+2) A z A' (fun _ _ => rfl)]
    by_cases hz : (z.1 : ℝ) ≤ allowance c j*r^2
    · simp only [trialAnnularCutSlice, ite_eq_left hz, hSlice, map_smulₛₗ, β, map_pow, map_inv₀,
        Complex.conj_ofReal, newton_spin_block_adjoint]
    · simp only [trialAnnularCutSlice, ite_eq_right hz, map_zero]
  change W ((T+T.adjoint) v.val) = W (β • (y+y'))
  rw [add_apply, map_add, smul_add, map_add, hWin, hWin']

end QG.Scalar.Dynamics.Einstein
