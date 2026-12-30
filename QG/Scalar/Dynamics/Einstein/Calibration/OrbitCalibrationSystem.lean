import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationDyadBounds
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationMotion

/-! Energy form of the actual finite colour bank. The dyads,
stages, widths and weights are the ones entering the Stone comparison. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff
open Canonical.RadialDelay (Windows)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)
variable {c : Constants} {j : ℕ} {ℓ : ℝ}

/-- Parameters of a single colour at a fixed macroscopic length. -/
structure OrbitBank where
  windows : Windows
  first : ℕ
  colour : ℕ
  widths : ℕ → ℝ
  width_pos : ∀ j, 0 < widths j
  L : ℝ
  positive : 0 < L

namespace OrbitBank

variable (S : OrbitBank)

def indices := orbitCalibrationBank S.windows S.first S.colour S.L

def stage (d : ℕ) := S.windows.stage (2^d)

theorem ratio_pos (d : ℕ) : 0 < S.L / (2:ℝ)^d := div_pos S.positive (by positivity)

def dyad (c : Constants) (d : ℕ) : E → ℝ :=
  orbitDyad c (S.stage d) (S.width_pos (S.stage d)) (S.ratio_pos d)

def energy (c : Constants) : E → ℝ := ∑ d ∈ S.indices, S.dyad c d

theorem installed {f : Amp} (hf : Amplitude f) (hE : Amplitude (toEnergy c f)) :
    orbitCalibrationHamiltonian S.windows S.first S.colour
        (einsteinTable c S.widths S.width_pos) S.L f = S.energy c (orbitPoint hE) := by
  rw [orbitCalibrationHamiltonian,energy,Finset.sum_apply,Finset.sum_apply]
  exact Finset.sum_congr rfl fun d _ =>
    orbit_dyad_installed (S.stage d) d S.widths S.width_pos S.positive hf hE

theorem dyad_smooth (c : Constants) (d : ℕ) : ContDiff ℝ ∞ (S.dyad c d) :=
  orbit_dyad_smooth c (S.stage d) (S.width_pos (S.stage d)) (S.ratio_pos d)

theorem smooth (c : Constants) : ContDiff ℝ ∞ (S.energy c) := by
  have he : S.energy c = fun x => ∑ d ∈ S.indices, S.dyad c d x := by
    funext x
    rw [energy, Finset.sum_apply]
  rw [he]
  exact ContDiff.sum fun d _ => S.dyad_smooth c d

theorem differential (c : Constants) (x : E) :
    fderiv ℝ (S.energy c) x = ∑ d ∈ S.indices, fderiv ℝ (S.dyad c d) x :=
  fderiv_sum fun d _ => (S.dyad_smooth c d).differentiable (by simp) x

theorem second (c : Constants) (x w v : E) :
    fderiv ℝ (fderiv ℝ (S.energy c)) x w v =
      ∑ d ∈ S.indices, fderiv ℝ (fderiv ℝ (S.dyad c d)) x w v := by
  have h (d : ℕ) (_ : d ∈ S.indices) : DifferentiableAt ℝ (fderiv ℝ (S.dyad c d)) x :=
    ((S.dyad_smooth c d).fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have he : fderiv ℝ (S.energy c) = ∑ d ∈ S.indices, fderiv ℝ (S.dyad c d) := by
    funext y
    rw [S.differential, Finset.sum_apply]
  rw [he,fderiv_sum (A := fun d => fderiv ℝ (S.dyad c d)) (𝕜 := ℝ) (u := S.indices) (x := x) h]
  simp only [sum_apply]

end OrbitBank

end QG.Scalar.Dynamics.Einstein
