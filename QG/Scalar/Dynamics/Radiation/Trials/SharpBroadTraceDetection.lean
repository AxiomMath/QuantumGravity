import QG.Scalar.Dynamics.Radiation.ThinShells.BroadTrace
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadTraceVacuum
import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadQuantumDetectors

/-! Detection from totally bounded menus of reached vacuum traces. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows)
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false

/-- A dyadic cover for the reached vacuum columns supplies the detector
menu for arbitrary broad incident fluctuations at the same reached label. -/
theorem broad_trace_detection {c : Constants} {W : Windows}
    {A : ℕ → Set completedHilbert.E} {H : (ℕ → ℝ) → (ℕ → completedHilbert.E) → Prop}
    (hA : ∀ j, TotallyBounded (A j))
    (cover : ∀ {L v}, H L v → Tendsto L atTop atTop → ∀ᶠ n in atTop,
      ∀ j, (L n)^(99/100 : ℝ)/8 ≤ c.mass*r j → v n ∈ A j) :
    BroadDetection c W (BroadTrace c H) := by
  obtain ⟨G, hG, hTest⟩ := broad_quantum_detectors c A hA
  refine ⟨G, hG, ?_⟩
  intro L b x hL hb hx hLarge hTrace R D v hv p hp
  obtain ⟨U, hU, hMenu⟩ := hTrace
  have hValid (n : ℕ) : Amplitude (x n) := hx.input.valid n
  filter_upwards [cover hMenu hL, broad_trace_vacuum hL hValid hU,
    hLarge.selected_mass hL hb hx, hTest hL hv p hp] with n hCover hVac hMass hDetect
  intro u j hLo hHi
  obtain ⟨w, hwEnergy, hwLower, hwUpper, hwNear⟩ := hVac
  obtain ⟨P, hP, hNear⟩ := hDetect j hLo hHi (x n) (hValid n) (hMass j hLo hHi)
    ⟨w, hwEnergy, hwLower, hwUpper, U n completedSectors.vac, hCover j hLo, hwNear⟩
  have hFrame : u = completedSectors.scaling (L n)
      (completedSectors.displacement (L n • x n) (v n)) := by
    have hLabel := toAmp_toEnergy c (x n)
    have hAmp := (amplitude_congr hLabel).mpr (hValid n)
    have hW := completedSectors.displacement_congr (line_valid hAmp (L n))
      (line_valid (hValid n) (L n)) (hLabel.const_smul (L n))
    change completedSectors.scaling (L n)
      (completedSectors.displacement (L n • toAmp c (toEnergy c (x n))) (v n)) = _
    rw [hW]
  exact ⟨P, hP, by rw [hFrame]; exact hNear⟩

end QG.Scalar.Dynamics.Radiation
