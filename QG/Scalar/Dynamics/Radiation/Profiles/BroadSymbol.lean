import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadContactSum
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadDirection

/-! The scalar and vector field of the retained contacts, including
both profile derivatives and the uncut low-frequency contributions. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace Topology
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

variable {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (δ a : ℝ) (j : ℕ) (b : Bool) {l : ℝ} {f : Amp}

set_option quotPrecheck false in
local notation "EnergyCore" => movingEnergyCore (completedSectors.fock c.hbar).energy

local notation "CoreEnd" => Module.End ℂ EnergyCore


/-- The scalar divided by the physical semiclassical scale. -/
def broadNearScalar (l : ℝ) (f : Amp) (i : ℕ) : ℝ :=
  let s := idealColourCutRadius w i
  let u := w.J i
  let χ := newtonColourLogFactor δ a u
  let ψ := newtonColourAffineFactor δ u
  let x := newtonProfileCentre c l (r j) (1/s) f
  let z := newtonProfileCentre c l (r j) (u^32/s) f
  (χ x * ψ z)^2 * (newtonCubicScalar C w i l f / l^2)

/-- Velocity in ordinary displacement coordinates, including the factor l. -/
def broadNearDirection (hl : 1 ≤ l) (hf : Amplitude f) (i : ℕ) : Amp :=
  let s := idealColourCutRadius w i
  let u := w.J i
  let χ := newtonColourLogFactor δ a u
  let ψ := newtonColourAffineFactor δ u
  let x := newtonProfileCentre c l (r j) (1/s) f
  let z := newtonProfileCentre c l (r j) (u^32/s) f
  let X := Complex.I • weightAmp (newtonChargeWeight c l (r j) (1/s)) f
  let V := Complex.I • weightAmp (newtonChargeWeight c l (r j) (u^32/s)) f
  newtonCubicDirection c l (χ x * ψ z) (newtonCubicScalar C w i l f / l^2) 1
    (broadProfileDirection χ ψ x z X V) (newtonCubicVelocity C w i hl hf)

/-- Use the same ordered, finite set for the phase and the displacement.
The scalar here is its contribution to the phase derivative in physical time. -/
def BroadSymbol (hl : 1 ≤ l) (hf : Amplitude f) (α : ℝ) (g : Amp) : Prop :=
  ∃ I : Finset ℕ, (∀ i, i ∈ I ↔ newtonRawKeep w.d b j i ∧ r (w.d+i) ≤ l^32) ∧
    let K := I.filter fun i => r (w.d+i) < l^(102/100:ℝ)
    let M := K.filter fun i => l^(98/100:ℝ) ≤ r (w.d+i)
    let N' := I.filter fun i => l^(102/100:ℝ) ≤ r (w.d+i)
    α = (∑ i ∈ M, -(l^2 * broadNearScalar C w δ a j l f i / c.hbar)) +
      ∑ i ∈ N', -(l^2 * (newtonCubicScalar C w i l f/l^2) / c.hbar) ∧
    g = (∑ i ∈ M, broadNearDirection C w δ a j hl hf i) +
      ∑ i ∈ N', newtonCubicVelocity C w i hl hf

variable {C w δ a j b}

theorem BroadSymbol.unique {hl : 1 ≤ l} {hf : Amplitude f} {α α' : ℝ} {g g' : Amp}
    (h : BroadSymbol C w δ a j b hl hf α g) (h' : BroadSymbol C w δ a j b hl hf α' g') :
    α = α' ∧ g = g' := by
  obtain ⟨I,hI,ha,hg⟩ := h
  obtain ⟨J,hJ,ha',hg'⟩ := h'
  have hEq : J = I := Finset.ext fun i => (hJ i).trans (hI i).symm
  subst J
  exact ⟨ha.trans ha'.symm,hg.trans hg'.symm⟩

end QG.Scalar.Dynamics.Radiation
