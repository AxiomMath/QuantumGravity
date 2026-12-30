import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRarePhysical
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareRegistered
import QG.Scalar.Fields.Returns.Closing.RareReturnRegisteredSplittingCarry
import QG.Scalar.Dynamics.Radiation.Counting.RareReturnOutgoingLowPrefix

/-! Scaled carry on the common marked registration, with the same
five-factor floor, splitting and lower radial prescription. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson Recognition QG.Approximation QG.Spectral QG.Scalar.Fields
open QG.Scalar.Integration Scattering Canonical

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

variable {c : Constants}

/-- The square floor supplies the full prefix fixation. The ultrasoft
outer and lower radial prescription supply one common laboratory cap. -/
theorem closingList_marked_scaledCarry (F : FactorFamily (elementaryBoundary c))
    {axes : WeightedAxes} {m : ℕ → ℕ} (plan : CutPlan F.finalLaws axes m)
    (op : OperatingData completedHilbert) {J₀ : ℝ} (hJ : 0 < J₀)
    (hSquare : RareReturnPrefixSquareFixation F J₀)
    {N : ℕ} (cube : WickVertexCubeFamily N) (ramp : WickShellRamp)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (windows : SplittingWindows N c) (hd : 25 ≤ windows.d)
    (hCap : ∀ n, windows.cap n ≤ 2*⌊((2 : ℝ)^(windows.d+n))^2*(windows.J n)^(-1/8 : ℝ)⌋₊)
    (Z O : Unitary completedHilbert completedHilbert)
    (hZ : windows.Rotation cube ramp ρ completedSectors Z) (hReg : F.regular.map = Z.trans O)
    (hOuter : ∀ {a : ℝ}, 1 ≤ a → ∀ v : completedHilbert.E,
      (∀ n, ∀ᵐ k ∂MeasureTheory.volume, completedSectors.wave n v k ≠ 0 →
        (freeTotal c.hbar k).1 ≤ c.mass*a ∧ ∀ i, frequency c (k i) < (a^4)⁻¹) → O v = v)
    {pack : Packets (QG.Scalar.Integration.finalCut F plan op)} {collision : CollisionData}
    (hCore : FullCollisionCoreBounds pack collision) (hGenerator : GeneratorLaw pack collision true)
    (radial : RadialProduct.Data pack collision (QG.Scalar.Integration.registeredFactors F plan op))
    (hRadial : LowerClockPrescription radial.low) :
    ClosingListRareScaledCarry (QG.Scalar.Integration.finalCut F plan op) := by
  let x := QG.Scalar.Integration.finalCut F plan op
  let f := QG.Scalar.Integration.registeredFactors F plan op
  have hF : x.F = completedSectors.fock c.hbar := rfl
  have hAssigned : Assigned x f := (F.finalLaws.registeredAssignment plan op f rfl rfl).1.2.2
  have hBounds : Canonical.FactorBounds f := F.controlsAt (cutPowerCore c) op plan.registeredApproximation
  obtain ⟨d₁, hd₁, hPrefix⟩ := rareReturn_outgoing_selected_prefix_low_energy F hJ hSquare
  obtain ⟨dR, hdR, hRadPlus, _⟩ :=
    closingList_registered_radial_homogeneous (x := x) (f := f) hCore hGenerator radial hRadial
  have hMass : 0 < c.mass := planck_pos c
  let d₂ := min dR (c.mass/2)
  have hd₂ : 0 < d₂ := lt_min hdR (half_pos hMass)
  have hdMass : d₂ < c.mass := (min_le_right _ _).trans_lt (half_lt_self hMass)
  obtain ⟨K, hK, hLow⟩ := hRadPlus (1/2) (by norm_num)
  have hPrefix' (v : x.H.E) (hv : boundedEnergy x d₁ v) :
      f.placement (f.binding (f.clockRotation.symm (f.occupied (f.emission v)))) = v := by
    exact hPrefix v hv
  have hOuter' := rareReturn_outgoing_outer_fixes_low_energy (x := x)
    completedSectors hF O hOuter hdMass
  have hReg' : f.regular = Z.trans O := hReg
  obtain ⟨p, M, _, hM, hCarry⟩ := rareReturn_registered_scaled_carry_of_splitting
    (x := x) (f := f) cube ramp hρ hρ₀ hρ₁ windows hd hCap completedSectors hF
    hAssigned hBounds Z O hZ hReg' (d₁ := d₁) (d₂ := d₂) (p := 1/2) (K := K)
    hd₁ hd₂ (by norm_num) hK hPrefix' hOuter'
    (fun hv hy => hLow (boundedEnergy_mono (x := x) (min_le_left dR (c.mass/2)) hv) hy)
  exact ⟨p, M, hM, hCarry⟩

end QG.Scalar.Dynamics.Radiation
