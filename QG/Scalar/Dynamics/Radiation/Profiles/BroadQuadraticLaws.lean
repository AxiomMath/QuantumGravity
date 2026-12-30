import QG.Scalar.Dynamics.Radiation.Profiles.BroadQuadratic
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadSymbolWeight
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadUnique
import QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadSymmetry
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadLinearSymmetry

/-! Independence of all auxiliary choices and symmetry of the residual
quadratic in the comoving equation. -/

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


variable {C w δ a j b} {hl : 1 ≤ l} {α α' : ℝ} {g g' : Amp}

theorem BroadQuadratic.unique {hf : Amplitude f} {Q Q' : CoreEnd}
    (h : BroadQuadratic C w δ a j b hl hf α g Q)
    (h' : BroadQuadratic C w δ a j b hl hf α' g' Q') :
    α = α' ∧ g = g' ∧ Q = Q' := by
  obtain ⟨rfl,rfl⟩ := h.1.unique h'.1
  obtain ⟨P,hP,hLine⟩ := h.2
  obtain ⟨P',hP',hLine'⟩ := h'.2
  have hEq := hP.unique hP'
  subst P'
  exact ⟨rfl,rfl,hLine.unique hLine'⟩

theorem BroadQuadratic.symmetric {hf : Amplitude f} {Q : CoreEnd}
    (h : BroadQuadratic C w δ a j b hl hf α g Q) :
    LinearMap.IsSymmetric Q := by
  obtain ⟨_,hP,hLine⟩ := h.2
  exact hLine.symmetric hP.symmetric

theorem BroadSymbol.quadratic {y : Amp} {hf : Amplitude (toAmp c y)}
    (h : BroadSymbol C w δ a j b hl hf α g) (hy : SmoothEnergy y) :
    ∃! Q, BroadQuadratic C w δ a j b hl hf α g Q := by
  obtain ⟨ρ,d,Q,hQ⟩ := broad_quadratic C w δ a j b hl hy hf
  obtain ⟨rfl,rfl⟩ := h.unique hQ.1
  exact ⟨Q,hQ,fun _ h' => (h'.unique hQ).2.2⟩

end QG.Scalar.Dynamics.Radiation
