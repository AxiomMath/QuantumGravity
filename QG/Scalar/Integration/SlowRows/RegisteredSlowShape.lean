import QG.Scalar.Fields.Occupation.OccupiedCreationPhase
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearCutJets

/-! The smooth three-creation coefficient in the three unit cells. -/

noncomputable section

open Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields.OccupiedSandwich
open private shapeSymbol from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearRatioJets
open private radialProfile apertureProfile from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalActualShearCutJets

set_option autoImplicit false

abbrev SlowShapeParameters := (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)

def slowShapeRange : Set SlowShapeParameters :=
  {w | (∀ j, w.1 j ∈ Icc 0 1) ∧ (∑ j, w.1 j) = 1 ∧
    (∀ j, w.2.1 j ∈ Icc 0 4) ∧ ∀ j, w.2.2 j ∈ Icc 0 2}

def slowShapeParameters (s : ℝ) (ρ : Fin 3 → ℝ) : SlowShapeParameters :=
  (fun j => ρ j / (∑ l, ρ l), fun j => s * ρ j,
    fun j => min 2 (s * Real.sqrt (Real.log (2 + s)) * ρ j))

def slowShapeFactor (ρ : Fin 3 → ℝ) : ℝ := (∑ j, ρ j) / Real.sqrt (∏ j, ρ j)

def slowShape (c : Constants) (cut : ShearCut) (a : Spins 3)
    (w : SlowShapeParameters) (p : Shell 3) : ℂ :=
  radialProfile cut (fun j => w.2.1 j • p j) *
    (∏ j, apertureProfile cut (w.2.2 j • p j)) *
    shapeSymbol c (w.1, -p) a * ∏ j, cubicCreationPhase (a j)

end QG.Scalar.Integration.RegisteredSplitting
