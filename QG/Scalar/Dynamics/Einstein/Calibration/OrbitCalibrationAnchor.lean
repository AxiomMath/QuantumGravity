import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPosition
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationList

/-! `sp:I:qu:anchors`. Position formula for the scalar of the installed table with every
polarization and its mate included. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical
open private width_pos from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {j : ℕ} (B : Assignment j) {ℓ : ℝ} (e : {e // e ∈ terms c B})

local notation "o" => Fintype.card (TrialNegativeSlots (Prod.fst (Subtype.val e)))
local notation "i" => Fintype.card (TrialPositiveSlots (Prod.fst (Subtype.val e)))

def orbitAnchorDensity (c : Constants) (j : ℕ) (ℓ : ℝ) (f : Amp) (p : Space3) : ℝ :=
  (∑ a : Index j, orbitCalibrationIntensity c a f p) *
    (∑ t : Index j, orbitInnerEnergy t ℓ (toEnergy c f) p) *
      (∑ s : Fin 3 → Index j, orbitPlaneValue c s ℓ (toEnergy c f) p)

private theorem position_sum_integral {α : Type*} (l : List α) (g : α → Space3 → ℝ)
    (v : α → ℝ) (h : ∀ e, Integrable (g e) ∧ v e = ∫ p, g e p) :
    Integrable (fun p => (l.map fun e => g e p).sum) ∧
      (l.map v).sum = ∫ p, (l.map fun e => g e p).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ⟨(h a).1.add ih.1, by rw [integral_add (h a).1 ih.1, (h a).2, ih.2]⟩

theorem orbit_calibration_assignment (hℓ : 0 < ℓ) {l r : ℝ} {f : Amp}
    (hf : Amplitude (newtonShellLabel f l r)) (hE : Amplitude (toEnergy c (newtonShellLabel f l r))) :
    Integrable (orbitAssignmentValue c B ℓ (newtonShellLabel f l r)) ∧
      ((terms c B).attach.map fun e => orbitCalibrationValue (einsteinKernel c B hℓ e) l r f).sum =
        ∫ p, orbitAssignmentValue c B ℓ (newtonShellLabel f l r) p := by
  let g (e : {e // e ∈ terms c B}) (p : Space3) :=
    2 * (orbitPositionTerm B e ℓ (newtonShellLabel f l r) p).re
  let v (e : {e // e ∈ terms c B}) := orbitCalibrationValue (einsteinKernel c B hℓ e) l r f
  have h (e : {e // e ∈ terms c B}) : Integrable (g e) ∧ v e = ∫ p, g e p := by
    obtain ⟨hi,h⟩ := orbit_calibration_pairing B e hℓ hf
    exact ⟨hi.re.const_mul _, h⟩
  have he : (fun p => ((terms c B).attach.map fun e => g e p).sum) =
      orbitAssignmentValue c B ℓ (newtonShellLabel f l r) :=
    funext (orbit_calibration_position_sum B hℓ hf hE)
  rw [← he]
  exact position_sum_integral _ g v h

theorem orbit_calibration_anchor_eq (c : Constants) (j : ℕ) (ℓ : ℝ) (f : Amp) :
    (fun p => ∑ B : Assignment j, orbitAssignmentValue c B ℓ f p) =
      orbitAnchorDensity c j ℓ f := by
  funext p
  simp only [orbitAssignmentValue, orbitAnchorDensity, Fintype.sum_prod_type,
    ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]

theorem orbit_calibration_anchor (j : ℕ) (w : ℕ → ℝ) (hw : ∀ j, 0 < w j) {l r : ℝ}
    (hl : 0 < l) (hr : 0 < r) {f : Amp} (hf : Amplitude f) (hE : Amplitude (toEnergy c f)) :
    Integrable (orbitAnchorDensity c j (w j) (newtonShellLabel f l r)) ∧
      orbitCalibrationValues (einsteinTable c w hw j) l r f =
        ∫ p, orbitAnchorDensity c j (w j) (newtonShellLabel f l r) p := by
  obtain ⟨hx,hy,_⟩ := newton_shell_label_spec hl hr hf hE
  have h (B : Assignment j) := orbit_calibration_assignment B (hw j) hx hy
  have he (ps : List (BandKernel c j)) :
      orbitCalibrationValues ps l r f = (ps.map fun P => orbitCalibrationValue P l r f).sum := by
    induction ps with
    | nil => simp [orbitCalibrationValues]
    | cons a ps ih =>
      simp only [orbitCalibrationValues, List.map_cons, List.sum_cons, Pi.add_apply]
      exact congrArg (orbitCalibrationValue a l r f + ·) ih
  rw [← orbit_calibration_anchor_eq, he, einsteinTable_sum]
  refine ⟨integrable_finsetSum _ fun B _ => (h B).1,?_⟩
  rw [integral_finsetSum _ fun B _ => (h B).1]
  exact Finset.sum_congr rfl fun B _ => (h B).2

end QG.Scalar.Dynamics.Einstein
