import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadPairCap
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicCore
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadHamiltonian
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadImaginaryScaled

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {N : ℕ} {c : Constants}

/-- The translated quadratic has a polynomial joint-energy form price, uniform
in the dilation, the shell, the label, and the input cap. -/
theorem broad_joint_marginal (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (p : ℕ) (hp : 1 ≤ p) :
    ∃ K ≥ (0 : ℝ), ∀ {L : ℝ} (hL : 1 ≤ L) (i : ℕ) {f : Amp} (hf : Amplitude f),
      Amplitude (weightAmp (softConcentrationWeight c 255) (dilate L (L • f))) →
      let S := completedSectors
      let J := S.jointEnergy c.hbar 1
      ∀ Q : Module.End ℂ (movingEnergyCore J),
        (∀ v, (Q v).val = (S.scaling L).symm (newtonCubicQuadratic C w i hL hf
          (newtonCubicScaled c hL (newtonJointToFree S c v)))) →
        BroadImaginary J J p Q (K * pulseShellCost w i (dilate L (L • f)) *
          (1 + L / idealColourCutRadius w i) ^ (p + p + 1) *
          (1 + idealColourCutRadius w i / L)) := by
  obtain ⟨K₀, hK₀, hPair⟩ := broad_pair_cap C w
  obtain ⟨M, hM, hImag⟩ := broad_imaginary_scaled p hp
  refine ⟨M*K₀^(p+p+1)*K₀, by positivity, ?_⟩
  intro L hL i f hf hWeighted S J Q hQ n v hv y z hy hz
  let r := idealColourCutRadius w i
  let d := K₀ * (1 + L / r)
  let cost := pulseShellCost w i (dilate L (L • f))
  let E := S.jointEnergy (L * c.hbar) 1
  let D := (idealColourEnergyPower S c).domain
  let U := S.scaling L
  let T := newtonCubicQuadratic C w i hL hf
  let B := K₀ * cost * (1 + r / L)
  have hL₀ := zero_lt_one.trans_le hL
  have hr := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hd : 1 ≤ d := one_le_mul_of_one_le_of_one_le hK₀
    (le_add_of_nonneg_right (div_nonneg hL₀.le hr.le))
  have hCost : 0 ≤ cost := pulseShellCost_nonnegative w i (dilate L (L • f))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hE := S.joint_nonnegative (mul_pos hL₀ c.quantum) zero_le_one
  obtain ⟨hSym,hCap⟩ := hPair hL i hf hWeighted
  simp only [pow_one] at hCap
  let x := newtonCubicScaled c hL (newtonJointToFree S c v)
  have hx : E.P (Iic (n : ℝ)) x.val = x.val := by
    change E.P (Iic (n : ℝ)) (U v.val) = U v.val
    exact (newton_cubic_joint_cap_dilation S hL₀ n v.val).trans (congrArg U hv)
  have hy' : Graph (E.power (p : ℝ)) x.val (U y) :=
    (rareReturn_incident_joint_dilation S hL₀ p v.val y).mpr hy
  have hz' : Graph (E.power ((p : ℝ) + p)) x.val (U z) := by
    rw [← Nat.cast_add]
    exact (rareReturn_incident_joint_dilation S hL₀ (p + p) v.val z).mpr
      (by simpa only [Nat.cast_add] using hz)
  have hResult := hImag d hd E hE D T hSym B hB
    (fun _ ht _ hu => newton_cubic_scaled_joint_domain S c hL₀ ht hu)
    hCap n x hx (U y) (U z) hy' hz'
  rw [hQ v]
  change |(⟪z,U.symm (T x)⟫_ℂ).im| ≤ _
  have hPair : ⟪z,U.symm (T x)⟫_ℂ = ⟪U z,T x⟫_ℂ := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      (U.inner_map_map z (U.symm (T x))).symm
  rw [hPair]
  rw [U.norm_map] at hResult
  refine hResult.trans_eq ?_
  dsimp only [d, B, cost, r]
  rw [mul_pow]
  ring

end QG.Scalar.Dynamics.Radiation
