import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadShellBounds
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadShellJoint
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadPairRate
import QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadChargeCommute
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadSecondForm

/-! Form estimate on a single ordered row. The charge lines commute
with each other. Their two products with the cubic velocity are kept in
the anticommutator order. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "Ec" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {δ a l k M A T D : ℝ} {p j i : ℕ} {y : Amp}
    {E : Spectrum completedHilbert} {hl : 1 ≤ l} {hf : Amplitude (toAmp c y)}

theorem BroadNearJoint.form {Y : EndJ} (h : BroadNearJoint C w δ a j i hl hf Y)
    (hE : E = Jc ∨ E = Ec) (hA : BroadShellBounds w l y p A)
    (hk : 0 ≤ k) (hK : BroadPairRate c E p k)
    (hM : 1 ≤ M)
    (hJet : ∀ x z, let χ := newtonColourLogFactor δ a (w.J i)
                    let ψ := newtonColourAffineFactor δ (w.J i)
                    |deriv χ x| ≤ M ∧ |deriv ψ z| ≤ M ∧
                    |iteratedDeriv 2 χ x| ≤ M ∧ |iteratedDeriv 2 ψ z| ≤ M)
    (hT : normAmp (weightAmp (labelWeight (p+1)) (newtonCubicVelocity C w i hl hf)) ≤ T)
    (hD : 0 ≤ D) (hQ : ∀ Q : EndJ, BroadKernel C w i hl hf Q → BroadImaginary Jc E p Q D) :
    BroadImaginary Jc E p Y
      (D + 2*M*|-c.hbar/l| * (k*A*T) +
        |newtonCubicScalar C w i l (toAmp c y)/l^2| * (8*M^2*(k*A^2))) := by
  let s := idealColourCutRadius w i
  let u := w.J i
  let f := toAmp c y
  let χ := newtonColourLogFactor δ a u
  let ψ := newtonColourAffineFactor δ u
  let x := newtonProfileCentre c l (r j) (1/s) f
  let z := newtonProfileCentre c l (r j) (u^32/s) f
  let α := newtonCubicScalar C w i l f/l^2
  obtain ⟨B,R,P,S,V,Q,hR,hS,hV,hU,rfl⟩ := h
  have hRS := broad_charge_commute c hf R S hR.line.action hS.line.action
  have h₁ := hA.charge (r j) (1/s)
  have h₂ := hA.charge (r j) (u^32/s)
  have hT₀ : 0 ≤ T := (Real.sqrt_nonneg _).trans hT
  have hA₀ : 0 ≤ A := zero_le_one.trans hA.one
  obtain ⟨hdχ,hdψ,heχ,heψ⟩ := hJet x z
  exact broad_second_form χ ψ x z α (-c.hbar/l) B R P S V Q hM (by positivity)
    (by positivity) hD (newtonColourLogFactor_abs_le_one δ a u x)
    (newtonColourAffineFactor_abs_le_one δ u z) hdχ hdψ heχ heψ
    (hR.form E hE p) (hS.form E hE p)
    (hK.commuting hk hR.line hR.line h₁ h₁ rfl)
    (hK.commuting hk hR.line hS.line h₁ h₂ hRS)
    (hK.commuting hk hS.line hR.line h₂ h₁ hRS.symm)
    (hK.commuting hk hS.line hS.line h₂ h₂ rfl)
    (hK.mixed hk hR.line hV h₁ hT) (hK.mixed hk hS.line hV h₂ hT) (hQ Q hU)

end QG.Scalar.Dynamics.Radiation
