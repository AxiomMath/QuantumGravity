import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationAnnuli
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationTaylorTail

/-! The seven-leg coefficient of I, (anchors). The two outer slots
are a contraction at the common position. The internal pair is a
localized Gram kernel. Its output taper includes T∞ once per leg.
The three remaining columns use the same annuli before and after
localization, with the output assignment built into the plane form. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace QG.Scalar.Scattering.ParticleCalibration
open ScalarModel FittedTaylorWickSymmetry
open private spinTensor spinDelta from QG.Scalar.Scattering.UpperClock.Energy.FittedTaylorWickSymmetryKernel
open private trialPairEnergyWeights from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearCoefficient

/-- The outer pair, inner pair and the ordered triple, respectively. -/
abbrev Assignment (j : ℕ) := Index j × Index j × (Fin 3 → Index j)

variable {j : ℕ} (B : Assignment j) (ε : Fin 3 → Bool)

local notation "o" => Fintype.card (TrialNegativeSlots ε)
local notation "i" => Fintype.card (TrialPositiveSlots ε)
local notation "Z" => Shell (o+2) × Shell (i+2)

/-- Both legs of each pair occupy one annulus. Slot order in the
remaining triple is the order of the polarized plane form. -/
def assigned (z : Z) : Prop :=
  z.1 0 ∈ annulus B.1 ∧ z.2 0 ∈ annulus B.1 ∧
  z.1 1 ∈ annulus B.2.1 ∧ z.2 1 ∈ annulus B.2.1 ∧
  ∀ t, trialSignedTail ε z.1 z.2 t ∈ annulus (B.2.2 t)

def exteriorWeight (z : Z) : ℝ :=
  if assigned B ε z then
    min 1 (Real.sqrt ‖z.1 0‖)⁻¹ * min 1 (Real.sqrt ‖z.2 0‖)⁻¹
  else 0

variable (L : ℝ) (A : TrialTaylorForm 3) (c : Constants)

def column (j : ℕ) (a : Spins o) (b : Spins i) (k : Shell o) (l : Shell i) : ℂ :=
  tailKernel (patch_measurable L) (measurable_const (a := (1 : ℝ))) (bandMask_measurable j)
    (fun _ => ⟨zero_le_one,le_rfl⟩) (bandMask_bounds j) (bandMask_compact j) ε A c a b k l

/-- Continuous before the sharp cuts on the incident momenta. -/
def density (a : Spins (o+2)) (b : Spins (i+2)) (z : Z) : ℂ :=
  (trialPairEnergyWeights c (z.1 0) (z.2 0) (z.1 1) (z.2 1) : ℂ) *
    spinTensor spinDelta
      (spinTensor (trialLocalizedGram (patch L) (fun _ => 1) (pairTaper B.2.1) (z.1 1) (z.2 1))
        (fun d e => column ε L A c j d e (Fin.tail (Fin.tail z.1)) (Fin.tail (Fin.tail z.2)))) a b

def coefficient (a : Spins (o+2)) (b : Spins (i+2)) (z : Z) : ℂ :=
  (exteriorWeight B ε z : ℂ) * density B ε L A c a b z

end QG.Scalar.Scattering.ParticleCalibration
