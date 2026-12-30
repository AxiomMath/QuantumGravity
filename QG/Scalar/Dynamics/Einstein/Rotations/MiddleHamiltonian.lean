import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointFamily
import QG.Scalar.Dynamics.Radiation.SoftModes.BroadKernelForm

/-! The bare quadratic on every retained shell, jointly realized on
the energy and number core. The fixed-scale bounds here are used
only to solve the equation. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Radiation QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting (ramp profile profile_spec profile_edges Scheduled)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {c : Constants} {N j₀ : ℕ} {W : Windows}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ

local notation "Auto" => Unitary completedHilbert completedHilbert

/-- The entire quadratic of the translated middle polynomial. -/
def MiddleKernel (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (I : Finset ℕ) {l : ℝ} (hl : 1 ≤ l) {f : Amp} (hf : Amplitude f) (A : EndJ) : Prop :=
  ∀ v, (A v).1 = ∑ i ∈ I, (completedSectors.scaling l).symm
    (newtonCubicQuadratic C w i hl hf
      (newtonCubicScaled c hl (newtonJointToFree completedSectors c v)))

/-- One family with continuous joint-core columns realizes the finite
unprofiled quadratic sum on the entire signed segment. -/
theorem middle_hamiltonian (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (I : Finset ℕ) {l t : ℝ} (hl : 1 ≤ l) {y : ℝ → Amp}
    (hy : ∀ s, SmoothEnergy (y s)) (hf : ∀ s, Amplitude (toAmp c (y s)))
    (hc : ContinuousOn (fun s => ampLp (toAmp c (y s))) (uIcc 0 t)) :
    ∃ A : ℝ → EndJ, BroadHamiltonian Jc (uIcc 0 t) A ∧
      ∀ s ∈ uIcc 0 t, MiddleKernel C w I hl (hf s) (A s) := by
  let T := uIcc 0 t
  have hT : IsCompact T := isCompact_uIcc
  choose Q hQ hReg using fun i => broad_kernel_family C w hl i hT (fun s _ => hy s) hf hc
  let A (s : ℝ) : EndJ := ∑ i ∈ I, Q i s
  have hR := BroadRegular.sum I (fun i _ => hReg i)
  refine ⟨A,⟨?_,hR.1,hR.2,?_⟩,?_⟩
  · intro s hs
    apply LinearMap.isSymmetric_sum
    intro i _
    obtain ⟨_,_,hC⟩ := broad_contractions C w i hl (hy s) (hf s)
    exact ((hQ i s hs).restrict hC).symmetric hC.symmetric.2
  · intro p hp
    obtain ⟨K,hK,hForm⟩ := broad_joint_marginal C w p hp
    obtain ⟨M,hM⟩ := hT.exists_bound_of_continuousOn hc
    let R := idealColourCutRadius w
    let cost (i : ℕ) := wickVertexDyadicStageLength (w.J i)^122 * (R i)⁻¹ * l * max M 0
    let price (i : ℕ) := K * cost i * (1+l/R i)^(p+p+1) * (1+R i/l)
    have hR₁ (i : ℕ) : 1 ≤ R i := idealColourCut_radius_one w i
    refine ⟨∑ i ∈ I, price i, Finset.sum_nonneg (fun i _ => ?_), fun s hs => ?_⟩
    · unfold price cost
      positivity [hR₁ i, le_max_right M 0]
    apply BroadImaginary.sum
    intro i _
    have hBound := hForm hl i (hf s) (broad_cubic_soft c hl (hy s) (hf s)) _ (hQ i s hs)
    have hCost : pulseShellCost w i (dilate l (l • toAmp c (y s))) ≤ cost i := by
      apply (broad_shell_cost w i (zero_lt_one.trans_le hl) (hf s)).trans
      rw [← ampLp_norm (hf s)]
      apply mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0))
      positivity [idealColourCut_radius_one w i]
    refine hBound.mono ?_
    change K * _ * (1+l/R i)^(p+p+1) * (1+R i/l) ≤ _
    dsimp only [price]
    have hr := hR₁ i
    gcongr
  · intro s hs v
    simp only [A,LinearMap.sum_apply,Submodule.coe_sum]
    exact Finset.sum_congr rfl fun i _ => hQ i s hs v

end QG.Scalar.Dynamics.Einstein
