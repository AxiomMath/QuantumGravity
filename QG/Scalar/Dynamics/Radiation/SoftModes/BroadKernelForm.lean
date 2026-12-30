import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadShellFamily
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadQuadraticMarginal
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointMarginal

/-! A common upper bound on either marginal, with the factor for a joint
energy cut included before summation. -/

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

variable {E : Spectrum completedHilbert}

/-- The power of the shell width is uniform in the scale and the
point of the path. -/
theorem broad_kernel_form (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (hE : E = Jc ∨ E = Ec) (p : ℕ) (hp : 1 ≤ p) :
    ∃ K ≥ (0:ℝ), ∀ {l : ℝ} (hl : 1 ≤ l) (i : ℕ) {y : Amp},
      SmoothEnergy y → ∀ {hf : Amplitude (toAmp c y)} {Q : EndJ},
        BroadKernel C w i hl hf Q →
        let s := idealColourCutRadius w i
        BroadImaginary Jc E p Q (K * pulseShellCost w i (dilate l (l • toAmp c y)) *
          (1+l/s)^(p+p+1) * (1+s/l)) := by
  rcases hE with rfl | rfl
  · obtain ⟨K,hK,h⟩ := broad_joint_marginal C w p hp
    exact ⟨K,hK,fun {_} hl i {_} hy {hf} {Q} hQ =>
      h hl i hf (broad_cubic_soft c hl hy hf) Q hQ⟩
  obtain ⟨K,hK,h⟩ := broad_quadratic_marginal C w p
  refine ⟨K,hK,?_⟩
  intro l hl i y hy hf Q hQ s
  have hl₀ := zero_lt_one.trans_le hl
  have hs : 0 < s := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hC := pulseShellCost_nonnegative w i (dilate l (l • toAmp c y))
  have hOne : 1 ≤ 1+l/s := le_add_of_nonneg_right (by positivity)
  refine (h hl i hf (broad_cubic_soft c hl hy hf) Q hQ).mono ?_
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
    (show 1 ≤ 1+s/l from le_add_of_nonneg_right (by positivity)))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOne (by omega))
    (mul_nonneg hK hC)

end QG.Scalar.Dynamics.Radiation
