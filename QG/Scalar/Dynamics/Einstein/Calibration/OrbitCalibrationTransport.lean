import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationDevice
import QG.Scalar.Dynamics.Radiation.Trials.BroadArcFlow
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadIteration
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadVacuum
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftSuffixData

/-! Forward joint-column approximations for the two installed colour runs. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Radiation QG.Spectral
open Scattering.ParticleCalibration (Calibration Table)
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open private inverse_scale_column from QG.Scalar.Dynamics.Einstein.MarkedWords.ForwardExpansion
open private broadVacuum_error_sum from QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadVacuum

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

local notation "Auto" => Unitary completedHilbert completedHilbert

/-- Joint-column approximation between the two unit-strength fitted frames. -/
def OrbitCalibrationTransfer (c : Constants) (L : ℕ → ℝ) (U : Auto) (p r : ℕ → Amp) : Prop :=
  ∀ v, JointColumn (completedSectors.jointEnergy c.hbar 1) L v → ∀ a > (0 : ℝ),
    ∃ u, JointColumn (completedSectors.jointEnergy c.hbar 1) L u ∧ ∀ᶠ n in atTop,
      let A : Auto := fittedDisplacement (x := base c) completedSectors (L n) 1 (p n)
      let B : Auto := fittedDisplacement (x := base c) completedSectors (L n) 1 (r n)
      ‖U (A (v n)) - B (u n)‖ ≤ L n ^ (-a)

variable {c : Constants} {L : ℕ → ℝ} {p r z : ℕ → Amp}
local notation "J" => completedSectors.jointEnergy c.hbar 1

/-- Both errors can be controlled at one extra inverse power at the same
intermediate fitted frame. -/
theorem OrbitCalibrationTransfer.trans {U U' : Auto}
    (h : OrbitCalibrationTransfer c L U p r) (h' : OrbitCalibrationTransfer c L U' r z)
    (hL : Tendsto L atTop atTop) : OrbitCalibrationTransfer c L (U.trans U') p z := by
  intro v hv a ha
  have ha' := add_pos ha zero_lt_one
  obtain ⟨w, hw, hFirst⟩ := h v hv (a+1) ha'
  obtain ⟨u, hu, hSecond⟩ := h' w hw (a+1) ha'
  refine ⟨u, hu, ?_⟩
  filter_upwards [hFirst, hSecond, hL.eventually_ge_atTop 2] with n hFirst hSecond hl
  intro A C
  let B : Auto := fittedDisplacement (x := base c) completedSectors (L n) 1 (r n)
  change ‖U' (U (A (v n))) - C (u n)‖ ≤ _
  have hNear : ‖U' (U (A (v n))) - U' (B (w n))‖ ≤ L n ^ (-(a+1)) := by
    rw [← map_sub, U'.norm_map]
    exact hFirst
  exact (norm_sub_le_norm_sub_add_norm_sub _ (U' (B (w n))) _).trans
    ((add_le_add hNear hSecond).trans (broadVacuum_error_sum hl))

variable {W : Windows} {start D : ℝ} {first : ℕ} {F : Table c}

/-- The signed variation at dates zero and minus one gives the transfer
for the actual positive reciprocal-hbar colour run. -/
theorem orbit_calibration_transport (cal : Calibration c W start D first F) (i : ℕ)
    (hL : Tendsto L atTop atTop) {y : ℕ → ℝ → Amp} {θ : ℕ → ℝ → ℝ}
    (hθ : ∀ᶠ n in atTop, θ n 0 = 0) (he : ∀ᶠ n in atTop, y n 0 = p n ∧ y n (-1) = r n)
    {V : ℕ → ℝ → ℝ → Auto}
    (h : BroadVariation J L (-1) (fun n => broadArcFlow c (L n) (y n) (θ n) (cal.colour i).run) V) :
    OrbitCalibrationTransfer c L ((cal.colour i).run c.hbar⁻¹) p r := by
  have hJ := completedSectors.joint_nonnegative c.quantum zero_le_one
  have hZero : ∀ _ : ℕ, (0:ℝ) ∈ uIcc 0 (-1) := fun _ => left_mem_uIcc
  have hEnd : ∀ _ : ℕ, (-1:ℝ) ∈ uIcc 0 (-1) := fun _ => right_mem_uIcc
  let run : ℝ → Auto := (cal.colour i).run
  intro v hv a ha
  obtain ⟨w, hw, hErr⟩ := h.expansion hJ hL (r := fun _ => 0) (s := fun _ => -1) hZero hEnd v hv a ha
  let u (n : ℕ) := V n 0 (-1) (v n) - (L n:ℂ)⁻¹ • w n
  have hu : JointColumn J L u :=
    (h.columns (fun _ => 0) (fun _ => -1) hZero hEnd v hv).sub (inverse_scale_column hL hw)
  let phase (n : ℕ) := cis (θ n (-1))
  have hPhase (n : ℕ) : ‖phase n‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  refine ⟨fun n => phase n • u n,
    hu.smul zero_le_one (Eventually.of_forall fun n => (hPhase n).le), ?_⟩
  filter_upwards [hθ, he, hErr] with n hθn he hErr
  intro A₀ A₁
  let A (q : ℝ) : Auto := pulseLabFrame (base c) completedSectors (L n) (broadLabel c (L n) (y n) q)
  let X := broadArcFlow c (L n) (y n) (θ n) run 0 (-1)
  have hFrame (q : ℝ) (g : Amp) (hg : y n q = g) :
      A q = fittedDisplacement (x := base c) completedSectors (L n) 1 g := by
    rw [fittedDisplacement_eq_soft (x := base c) completedSectors one_ne_zero, ← hg]
    rfl
  have hExit := broad_arc_exit (c := c) (l := L n) (y := y n) (t := -1) hθn run (v n)
  change phase n • X (v n) = (A (-1)).symm
    (run ((-1/c.hbar)*(-1)) (A 0 (v n))) at hExit
  rw [show (-1/c.hbar)*(-1) = c.hbar⁻¹ by ring] at hExit
  have hPhysical : run c.hbar⁻¹ (A 0 (v n)) = A (-1) (phase n • X (v n)) := by
    rw [hExit, LinearIsometryEquiv.apply_symm_apply]
  have hIn : A 0 = A₀ := hFrame 0 (p n) he.1
  have hOut : A (-1) = A₁ := hFrame (-1) (r n) he.2
  change ‖run c.hbar⁻¹ (A₀ (v n)) - A₁ (phase n • u n)‖ ≤ _
  rw [← hIn, ← hOut, hPhysical, ← map_sub, (A (-1)).norm_map, ← smul_sub, norm_smul, hPhase n, one_mul]
  exact hErr

/-- The common intermediate centre composes the two colour transfers into
the installed particle map. -/
theorem orbit_calibration_particle_transport (cal : Calibration c W start D first F)
    (hL : Tendsto L atTop atTop)
    (h₀ : OrbitCalibrationTransfer c L ((cal.colour 0).run c.hbar⁻¹) p r)
    (h₁ : OrbitCalibrationTransfer c L ((cal.colour 1).run c.hbar⁻¹) r z) :
    OrbitCalibrationTransfer c L cal.particle.map p z := by
  rw [cal.particle_eq]
  exact h₀.trans h₁ hL

end QG.Scalar.Dynamics.Einstein
