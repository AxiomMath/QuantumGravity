import QG.Scalar.Fields.Newton.Cubic.NewtonCubicCore
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleSupport
import QG.Scalar.Dynamics.Radiation.Profiles.BroadLowGraph
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadParts

/-! Scalar, linear and quadratic parts of the finite unprofiled sum. -/

noncomputable section

open scoped BigOperators

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ}

set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore (completedSectors.jointEnergy c.hbar 1)

set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ (movingEnergyCore (completedSectors.fock c.hbar).energy)

/-- The same shell contractions supply the low rows, their scalar and
linear parts, and the quadratic action on the joint core. -/
theorem middle_parts (C : WickVertexCubeFamily N) (w : SplittingWindows N c) (I : Finset ℕ)
    {l : ℝ} (hl : 1 ≤ l) {y : Amp} (hy : SmoothEnergy y) (hf : Amplitude (toAmp c y)) :
    ∃ (B : ℕ → EndE) (Q : EndE), (∀ i, BroadLowRow C w i hl hf (B i)) ∧
      BroadLinearPart c (∑ i ∈ I, B i) Q
        (∑ i ∈ I, -(l^2 * (newtonCubicScalar C w i l (toAmp c y) / l^2) / c.hbar))
        (middleSpeed C w I hl hf) ∧
      ∀ v : CoreJ, (Q (newtonJointToFree completedSectors c v)).1 =
        ∑ i ∈ I, (completedSectors.scaling l).symm
          (newtonCubicQuadratic C w i hl hf (newtonCubicScaled c hl (newtonJointToFree completedSectors c v))) := by
  choose R Q hContraction using fun i : ℕ => broad_contractions C w i hl hy hf
  let α (i : ℕ) := newtonCubicScalar C w i l (toAmp c y) / l^2
  let B (i : ℕ) := broadContracted l (α i) (newtonCubicLine c l (R i)) (Q i)
  refine ⟨B, ∑ i ∈ I, Q i, fun i => ⟨R i, Q i, hContraction i, rfl⟩, ?_, ?_⟩
  · obtain ⟨_, _, hVelocity⟩ := broad_velocity_weight C w
    have hlPos := zero_lt_one.trans_le hl
    have hPart (i : ℕ) : BroadLinearPart c (B i) (Q i) (-(l^2 * α i / c.hbar))
        (newtonCubicVelocity C w i hl hf) := by
      obtain ⟨G, hG, hR, _⟩ := hContraction i
      refine broad_linear_part (W := newtonCubicLine c l (R i)) (hVelocity hl i 0 hf).1
        (fun v => ⟨G, (R i v).1, hG, hR v, ?_⟩)
      simp only [newtonCubicLine, LinearMap.smul_apply, Submodule.coe_smul_of_tower, Complex.coe_smul,
        smul_smul, mul_div_cancel₀ _ hlPos.ne']
    exact BroadLinearPart.sum I (fun i _ => hPart i)
  · intro v
    simp only [LinearMap.sum_apply, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨_, _, _, hQ⟩ := hContraction i
    exact hQ (newtonJointToFree completedSectors c v)

end QG.Scalar.Dynamics.Einstein
