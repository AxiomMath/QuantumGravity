import QG.Scalar.Dynamics.Radiation.Profiles.BroadColourPoint
import QG.Scalar.Dynamics.Radiation.Profiles.BroadQuadraticLaws
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadOrbit

/-! Equations of the leading colour. They use the registered local
generator and the fitted symbol on the same two profiles. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Interval ContDiff InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {N : ℕ}
    {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {δ a l t : ℝ} {j : ℕ} {b : Bool} {F : QG.Scalar.Laboratory.NewtonLocalGroup c}

set_option quotPrecheck false in
local notation "EnergyCore" => movingEnergyCore (completedSectors.fock c.hbar).energy
local notation "CoreEnd" => Module.End ℂ EnergyCore
local notation "Auto" => Unitary completedHilbert completedHilbert

variable {y g : ℝ → Amp} {α : ℝ → ℝ} {V : ℝ → Auto}


def broadLabel (c : Constants) (l : ℝ) (y : ℝ → Amp) (s : ℝ) : Amp :=
  l • toAmp c (y s)

/-- A solution of the scalar and label equations in the finite
retained Hamiltonian. Weighted differentiation applies to increments. -/
structure BroadColourCentre (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (δ a : ℝ) (j : ℕ) (b : Bool) (l t : ℝ) (y g : ℝ → Amp) (α : ℝ → ℝ) : Prop where
  regular : ∀ s, Amplitude (toAmp c (y s))
  symbol : ∀ s ∈ uIcc 0 t, SmoothEnergy (y s) ∧
    ∃ hl : 1 ≤ l, BroadSymbol C w δ a j b hl (regular s) (α s) (g s)
  rate : ContinuousOn α (uIcc 0 t)
  speed : ContinuousOn (fun s => ampLp (g s)) (uIcc 0 t)
  derivative : ∀ s ∈ uIcc 0 t,
    HasDerivAt (fun q => ampLp (broadLabel c l y q)) (ampLp (g s)) s
  weighted : ∀ s ∈ uIcc 0 t, ∀ q, Amplitude (weightAmp (labelWeight 1)
    (broadLabel c l y q - broadLabel c l y s))
  weightedDerivative : ∀ s ∈ uIcc 0 t,
    HasDerivAt (fun q => ampLp (weightAmp (labelWeight 1)
      (broadLabel c l y q - broadLabel c l y s))) (ampLp (weightAmp (labelWeight 1) (g s))) s

/-- The local colour plus the quadratic remainder of the retained
Hamiltonian. The derivative is in Hilbert norm and the number domain
is required only on columns starting at finite count. -/
def BroadLeadingColour (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (δ a : ℝ) (j : ℕ) (b : Bool) (l t : ℝ) (F : QG.Scalar.Laboratory.NewtonLocalGroup c)
    (y g : ℝ → Amp) (α : ℝ → ℝ) (V : ℝ → Auto) : Prop :=
  (∀ x, V 0 x = x) ∧ ∀ s ∈ uIcc 0 t, ∃ (hl : 1 ≤ l) (hf : Amplitude (toAmp c (y s)))
      (Q : CoreEnd), BroadQuadratic C w δ a j b hl hf (α s) (g s) Q ∧
    ∀ v : EnergyCore, (∃ k, finiteCount (base c) k v.1) →
      ∃ (u : EnergyCore) (v' : completedHilbert.E), V s v.1 = u.1 ∧
        u.1 ∈ ((base c).F.number.power 4).domain ∧
        HasDerivAt (fun q => V q v.1) v' s ∧ BroadColourDerivative F l Q u v'

def BroadColourPhase (c : Constants) (l t : ℝ) (y g : ℝ → Amp) (α θ : ℝ → ℝ) : Prop :=
  θ 0 = 0 ∧ ∀ s ∈ uIcc 0 t,
    HasDerivAt θ (α s - (pairAmp (broadLabel c l y s) (g s)).im) s

theorem BroadColourCentre.label (h : BroadColourCentre C w δ a j b l t y g α) (s : ℝ) :
    Amplitude (broadLabel c l y s) := line_valid (h.regular s) l

theorem BroadColourCentre.velocity (h : BroadColourCentre C w δ a j b l t y g α)
    (s : ℝ) (hs : s ∈ uIcc 0 t) :
    Amplitude (g s) ∧ Amplitude (weightAmp (labelWeight 1) (g s)) := by
  obtain ⟨hy,_,hS⟩ := h.symbol s hs
  exact hS.weight hy 1

end QG.Scalar.Dynamics.Radiation
