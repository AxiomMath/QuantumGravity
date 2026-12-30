import QG.Scalar.Fields.Newton.Cubic.NewtonCubicCore
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadLocalHamiltonian
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadBandForm

/-! Free-energy marginal bounds for the translated quadratic on the joint core. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {N : ℕ} {c : Constants}

/-- The translated quadratic has a free-energy form price on joint-cut inputs.
The constant precedes the dilation, shell, and label. -/
theorem broad_quadratic_marginal (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (p : ℕ) : ∃ K ≥ (0:ℝ), ∀ {L : ℝ} (hL : 1 ≤ L) (i : ℕ) {f : Amp} (hf : Amplitude f),
      Amplitude (weightAmp (softConcentrationWeight c 255) (dilate L (L • f))) →
      let S := completedSectors
      let J := S.jointEnergy c.hbar 1
      let E := (S.fock c.hbar).energy
      ∀ Q : Module.End ℂ (movingEnergyCore J),
        (∀ v, (Q v).val = (S.scaling L).symm (newtonCubicQuadratic C w i hL hf
          (newtonCubicScaled c hL (newtonJointToFree S c v)))) →
        BroadImaginary J E p Q (K * pulseShellCost w i (dilate L (L • f)) *
          (1+L/idealColourCutRadius w i)^p) := by
  obtain ⟨K₀,hK₀,hBands⟩ := newton_cubic_bands C w
  obtain ⟨M,hM,hForm⟩ := broad_band_form p (pulseShellWidth w) (pulseShellWidth_one w)
  refine ⟨M*K₀,mul_nonneg hM hK₀,?_⟩
  intro L hL i f hf hW S J E Q hQ n v hv y z hy hz
  let U := S.scaling L
  let T := newtonCubicQuadratic C w i hL hf
  let x := newtonCubicScaled c hL (newtonJointToFree S c v)
  let cost := pulseShellCost w i (dilate L (L • f))
  have hL₀ := zero_lt_one.trans_le hL
  have hLabel : Amplitude (dilate L (L • f)) := dilate_valid hL₀ (line_valid hf L)
  have hBand : PulseQuadraticBand S c T (idealColourCutRadius w i) (pulseShellWidth w)
      (K₀*cost) := by
    unfold T
    rw [newton_cubic_quadratic_eq C w i hL hf hW]
    exact (hBands i).2.2.2 hLabel hW
  have hx : (S.fock (L*c.hbar)).energy.P (Iic (n:ℝ)) x.val = x.val :=
    (broad_scaled_cap hL₀ hv).2
  have hResult := hForm hBand hL₀ x (Nat.cast_nonneg n) hx (U y) (U z)
    (broad_scaled_graph hL₀ hy) (broad_scaled_graph hL₀ hz)
  rw [hQ v]
  change |(⟪z,U.symm (T x)⟫_ℂ).im| ≤ _
  have hPair : ⟪z,U.symm (T x)⟫_ℂ = ⟪U z,T x⟫_ℂ := by
    simpa only [LinearIsometryEquiv.apply_symm_apply] using
      (U.inner_map_map z (U.symm (T x))).symm
  rw [hPair]
  simpa only [U.norm_map, mul_assoc] using hResult

end QG.Scalar.Dynamics.Radiation
