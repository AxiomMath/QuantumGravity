import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsGeometry
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsMiddle
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourFinite

/-! The visible common row inherits the total-energy power commutator
on the laboratory energy interval. -/

noncomputable section

open Filter MeasureTheory Set QG.Spectral
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newtonColourVisible)
open private impulseActiveObservable impulseActiveWeight
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalGraph
open private shellSubtractionWeight_borel from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionTail
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private radialDyad_strictMono from QG.Scalar.Integration.Operations.DyadicStageSelection

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

/-- On the full momentum space the active observable reads the total
free energy on every shell, so their bounded calculi agree. -/
theorem impulseActiveEnergy_univ_bounded {H : Hilbert} (S : Sectors H) (hbar : ℝ)
    {g : ℝ → ℂ} (hg : IsBoundedBorel g) :
    (impulseActiveEnergy S hbar (V := univ) MeasurableSet.univ).bounded g =
      (S.fock hbar).energy.bounded g := by
  let A := impulseActiveObservable hbar (V := univ) MeasurableSet.univ
  have hLabel {n : ℕ} (k : Shell n) : A.value n k = (freeTotal hbar k).1 := by
    rw [freeTotal_time]
    change (∑ i, impulseActiveWeight hbar univ (k i)) = _
    simp only [impulseActiveWeight, indicator_univ]
  apply ContinuousLinearMap.ext
  intro v
  apply S.ext
  intro n
  filter_upwards [A.spectral_bounded S hg n v,
    fock_energy_bounded_wave (S.fock hbar) hg n v] with k hActive hTotal
  change S.wave n (((S.fock hbar).energy.bounded g) v) k = g (freeTotal hbar k).1 • S.wave n v k
    at hTotal
  rw [hLabel] at hActive
  exact hActive.trans hTotal.symm

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}

/-- The visible common operator has a capped first-power commutator
constant uniform in the two finite-count columns and in the cap. -/
theorem broad_common_power (Y : NewtonRows Z visible Ec δ a) :
    let E : Spectrum completedHilbert := (base c).F.energy
    ∃ K ≥ (0 : ℝ), ∀ᶠ d : ℝ in atTop,
      ∀ (stage : ℕ → ℕ) (sign : Bool) (n : ℕ) (b D : ℝ),
        let G := E.bounded (shellSubtractionWeight b 1)
        let T := newtonColourVisible c visible stage (Y.K sign) D n
        ∀ x y : completedHilbert.E, finiteCount (base c) n x → finiteCount (base c) n y →
          E.P (Icc (d/4) (4*d)) x = x → E.P (Icc (d/4) (4*d)) y = y →
          ‖⟪x, G (T y) - T (G y)⟫_ℂ‖ ≤ K * ‖x‖ * ‖G y‖ := by
  intro E
  obtain ⟨K, hK, hRows⟩ := shell_subtraction_newton_window_rows Y 1
  obtain ⟨late, hLate⟩ := eventually_atTop.mp (shell_subtraction_newton_late_prices Z)
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    eventually_ge_atTop (4 * (c.mass * (10^5 * r late)))] with d hd hFloor
  intro stage sign n b D G T x y hx hy hxB hyB
  have hCeiling {u : completedHilbert.E} (hu : E.P (Icc (d/4) (4*d)) u = u) :
      E.P (Iic (4*d)) u = u := by
    calc
      _ = (E.P (Iic (4*d)) * E.P (Icc (d/4) (4*d))) u :=
        congrArg (E.P (Iic (4*d))) hu.symm
      _ = u := by
        rw [← E.inter _ _ measurableSet_Iic measurableSet_Icc,
          inter_eq_right.mpr (fun _ h => h.2), hu]
  have hWeight :
      (impulseActiveEnergy completedSectors c.hbar (V := univ) MeasurableSet.univ).bounded
        (shellSubtractionWeight b 1) = G :=
    impulseActiveEnergy_univ_bounded completedSectors c.hbar (shellSubtractionWeight_borel b 1)
  let I := commonIndices c visible (128*D)
  have hVisible := shell_subtraction_power_visible c visible stage (Y.K sign) I n (d/4) (4*d) b
    (J := univ) MeasurableSet.univ 1 hK
  dsimp only at hVisible
  rw [hWeight] at hVisible
  change ‖⟪x, G (visibleSum c visible stage (Y.K sign) I n y) -
    visibleSum c visible stage (Y.K sign) I n (G y)⟫_ℂ‖ ≤ _
  refine hVisible (fun i _ hi u v _ hv huB hvB => ?_) x y hx hy hxB hyB
  have hScale : c.mass * (10^5 * r late) ≤ c.mass * (10^5 * r i) :=
    (show c.mass * (10^5 * r late) ≤ d/4 by linarith only [hFloor]).trans hi
  have hiLate : late ≤ i := radialDyad_strictMono.le_iff_le.mp
    ((mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 10^5)).mp
      ((mul_le_mul_iff_right₀ (mass_pos c)).mp hScale))
  have hForm := hRows (V := univ) MeasurableSet.univ (fun _ _ _ => Iff.rfl)
    (D := 4*d) (B₀ := 1) b (mul_nonneg (by norm_num) hd) zero_le_one true false sign i
    (fun _ _ => subset_univ _)
    (fun j hj => (hLate i hiLate true sign j hj).1)
    (fun j hj => (hLate i hiLate true sign j hj).2)
    n u v (hCeiling huB) (hCeiling hvB) hv
  simpa only [hWeight, ite_true, mul_one, mul_assoc] using hForm

end QG.Scalar.Dynamics.Radiation
