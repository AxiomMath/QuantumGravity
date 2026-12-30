import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationFamilyArc

/-! A uniform entrance radius for the two actual colour groups at
the forward Einstein shear. All constants precede window and width choices. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost)
open Witness QG.Approximation QG.Scalar.Integration
open QG.Scalar.Geometry (AmpCore lower_X xNorm_nonneg xNorm_add_le)
open QG.Scalar.Geometry.Dirichlet (x_sub)
open QG.Scalar.Laboratory (newtonStrongCentre newton_strong_centre newton_energy_label)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

namespace OrbitBank

theorem entrance (c : Constants) {r : ℝ} (hr : 0 < r) :
    ∃ δ > (0:ℝ), ∀ {L : ℕ → ℝ} {p : ℕ → Amp} {v : Amp},
      OrbitCalibrationPoint c L p → AmpCore c v → xNorm 6 v ≤ δ →
      Tendsto (fun n => xNorm 2 (toEnergy c (p n) - newtonStrongCentre c v)) atTop (𝓝 0) →
      ∀ᶠ n in atTop, xNorm 2 (toEnergy c (p n)) ≤ r/4 := by
  obtain ⟨C,hC,hBound⟩ := newton_strong_centre c
  have hd : 0 < 1+C := by positivity
  refine ⟨min 1 (r/8/(1+C)),by positivity,?_⟩
  intro L p v hp hv hδ hClose
  have h₂ := (lower_X (by decide : 2 ≤ 6) (hv.1 6)).2.trans hδ
  have hSQ : xNorm 2 v ^ 2 ≤ xNorm 2 v :=
    pow_le_of_le_one (xNorm_nonneg _ _) (h₂.trans (min_le_left _ _)) (by decide)
  obtain ⟨hX,_,hErr⟩ := hBound (hv.1 2)
  have hCap : xNorm 2 (newtonStrongCentre c v) ≤ r/8 := by
    have hAdd := xNorm_add_le (x_sub hX (hv.1 2)) (hv.1 2)
    rw [sub_add_cancel] at hAdd
    have hB := (le_div_iff₀ hd).mp (h₂.trans (min_le_right _ _))
    linarith only [hAdd,hErr,mul_le_mul_of_nonneg_left hSQ hC,hB]
  filter_upwards [hClose.eventually_le_const (by positivity : 0 < r/8)] with n hn
  have hp₂ := (newton_energy_label c 2 (hp.entry.input.valid n) (hp.entry.input.weighted n 3)).1
  have hAdd := xNorm_add_le (x_sub hp₂ hX) hX
  rw [sub_add_cancel] at hAdd
  linarith only [hAdd,hn,hCap]

/-- The physical signed comparison at both colours. The final
amplitude is the actual endpoint of the second small classical flow. -/
theorem signed_groups (c : Constants) :
    ∃ δ > (0:ℝ), ∀ {W : Windows} {start D : ℝ} {first : ℕ}
      {w : ℕ → ℝ} {hw : ∀ j, 0 < w j}
      (cal : Calibration c W start D first (einsteinTable c w hw)),
      0 < D → 4*c.hbar ≤ D^2 →
      ∀ {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {power : ℕ},
      WindowTests E (newtonWindowCost cost rate) W power →
      (∀ᶠ j in atTop, highStageRate old (orbitCalibrationCost c hw) j ≤ |rate j|) →
      ∀ {L : ℕ → ℝ} {p : ℕ → Amp} {v : Amp}, Tendsto L atTop atTop → (∀ n, 0 < L n) →
      OrbitCalibrationPoint c L p → AmpCore c v → xNorm 6 v ≤ δ →
      Tendsto (fun n => xNorm 2 (toEnergy c (p n) - newtonStrongCentre c v)) atTop (𝓝 0) →
      ∃ u z, OrbitCalibrationArc W first 0 (einsteinTable c w hw) L (fun n => toEnergy c (p n)) u ∧
        OrbitCalibrationArc W first 1 (einsteinTable c w hw) L u z ∧
        ∀ {r₀ cap horizon : ℝ} (A : RegisteredSlab c r₀ cap horizon)
        {axes : WeightedAxes} {m : ℕ → ℕ} (Y : FactorFamily (elementaryBoundary c))
        (q : CutPlan Y.finalLaws axes m) (o : OperatingData completedHilbert),
        Y.particle.map = cal.particle.map →
        CalibrationApprox (A.factors Y q o) completedSectors L (fun n => toEnergy c (p n)) z := by
  obtain ⟨r,hr,hr'⟩ := two_small c
  obtain ⟨δ,hδ,hEntry⟩ := entrance c hr.pos
  refine ⟨δ,hδ,?_⟩
  intro W start D first w hw cal hD hLarge E cost rate old power hW hRate L p v hL hl hp hv hSize hClose
  obtain ⟨y,z,_,_,h₀,h₁⟩ := two_families cal hW hRate hL hl hp hr hr' (hEntry hp hv hSize hClose)
  have hPrice := hRate.mono fun j h => (orbit_calibration_cost_dominates c hw old j).trans h
  exact ⟨_,_,h₀,h₁,fun A => orbit_calibration_approx cal hD hLarge hW hPrice hL h₀ h₁ A⟩

end OrbitBank

end QG.Scalar.Dynamics.Einstein
