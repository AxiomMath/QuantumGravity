import QG.Scalar.Dynamics.Einstein.Rotations.MiddleHamiltonian

/-! The finite middle kernel is additive in its comoving amplitude. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Radiation QG.Spectral
open private dilate_add_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {I : Finset ℕ} {l : ℝ} {f g : Amp}

private theorem response_dilate_add (l : ℝ) (f g : Amp) :
    dilate l (l • (f + g)) = dilate l (l • f) + dilate l (l • g) := by
  rw [smul_add, dilate_add_amp]

private theorem response_dilate_sub (l : ℝ) (f g : Amp) :
    dilate l (l • (f - g)) = dilate l (l • f) - dilate l (l • g) := by
  rw [smul_sub]
  funext k a
  simp only [dilate, Pi.sub_apply, mul_sub]

/-- The soft concentration condition is closed under addition. -/
theorem response_soft_add
    (hsf : Amplitude (weightAmp (softConcentrationWeight c 255) (dilate l (l • f))))
    (hsg : Amplitude (weightAmp (softConcentrationWeight c 255) (dilate l (l • g)))) :
    Amplitude (weightAmp (softConcentrationWeight c 255) (dilate l (l • (f + g)))) := by
  rw [response_dilate_add, weighted_amp_add]
  exact amplitude_add hsf hsg

/-- The soft concentration condition is closed under subtraction. -/
theorem response_soft_sub
    (hsf : Amplitude (weightAmp (softConcentrationWeight c 255) (dilate l (l • f))))
    (hsg : Amplitude (weightAmp (softConcentrationWeight c 255) (dilate l (l • g)))) :
    Amplitude (weightAmp (softConcentrationWeight c 255) (dilate l (l • (f - g)))) := by
  rw [response_dilate_sub, weightAmp_sub]
  exact amplitude_sub hsf hsg

variable {hl : 1 ≤ l} {hf : Amplitude f} {hg : Amplitude g}
    {A B : Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))}

/-- Adding the comoving amplitudes adds the realized middle kernels. -/
theorem MiddleKernel.add (hA : MiddleKernel C w I hl hf A) (hB : MiddleKernel C w I hl hg B)
    (hsf : Amplitude (weightAmp (softConcentrationWeight c 255) (dilate l (l • f))))
    (hsg : Amplitude (weightAmp (softConcentrationWeight c 255) (dilate l (l • g)))) :
    MiddleKernel C w I hl (amplitude_add hf hg) (A + B) := by
  intro v
  rw [LinearMap.add_apply, Submodule.coe_add, hA v, hB v, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨_, _, hBands⟩ := newton_cubic_bands C w
  obtain ⟨hGraph, _, hSymbol, _⟩ := hBands i
  let T := newtonCubicShell C w i
  have hPos := zero_lt_one.trans_le hl
  have hX := dilate_valid hPos (line_valid hf l)
  have hY := dilate_valid hPos (line_valid hg l)
  have hLinear (Z : Amp) (hZ : Amplitude Z)
      (hZW : Amplitude (weightAmp (softConcentrationWeight c 255) Z))
      (he : Z = dilate l (l • f) + dilate l (l • g)) :
      idealColourQuadratic completedSectors c T hZ hZW =
        idealColourQuadratic completedSectors c T hX hsf +
          idealColourQuadratic completedSectors c T hY hsg := by
    subst Z
    exact idealColourQuadratic_centre_add completedSectors c T hGraph hSymbol hX hsf hY hsg hZW
  rw [← map_add, newton_cubic_quadratic_eq C w i hl hf hsf,
    newton_cubic_quadratic_eq C w i hl hg hsg,
    newton_cubic_quadratic_eq C w i hl (amplitude_add hf hg) (response_soft_add hsf hsg),
    hLinear _ _ _ (response_dilate_add l f g), LinearMap.add_apply]

/-- Subtracting the comoving amplitudes subtracts the realized middle kernels. -/
theorem MiddleKernel.sub (hA : MiddleKernel C w I hl hf A) (hB : MiddleKernel C w I hl hg B)
    (hsf : Amplitude (weightAmp (softConcentrationWeight c 255) (dilate l (l • f))))
    (hsg : Amplitude (weightAmp (softConcentrationWeight c 255) (dilate l (l • g)))) :
    MiddleKernel C w I hl (amplitude_sub hf hg) (A - B) := by
  intro v
  rw [LinearMap.sub_apply, Submodule.coe_sub, hA v, hB v, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨_, _, hBands⟩ := newton_cubic_bands C w
  obtain ⟨hGraph, _, hSymbol, _⟩ := hBands i
  let T := newtonCubicShell C w i
  let x := newtonCubicScaled c hl (newtonJointToFree completedSectors c v)
  have hPos := zero_lt_one.trans_le hl
  have hX := dilate_valid hPos (line_valid hf l)
  have hY := dilate_valid hPos (line_valid hg l)
  have hLinear (Z : Amp) (hZ : Amplitude Z)
      (hZW : Amplitude (weightAmp (softConcentrationWeight c 255) Z))
      (he : Z = dilate l (l • f) - (1 : ℝ) • dilate l (l • g)) :
      idealColourQuadratic completedSectors c T hZ hZW x =
        idealColourQuadratic completedSectors c T hX hsf x -
          idealColourQuadratic completedSectors c T hY hsg x := by
    subst Z
    simpa only [one_smul] using idealColourQuadratic_centre_sub_smul completedSectors c T
      hGraph hSymbol 1 hX hsf hY hsg hZ hZW x
  rw [← map_sub, newton_cubic_quadratic_eq C w i hl hf hsf,
    newton_cubic_quadratic_eq C w i hl hg hsg,
    newton_cubic_quadratic_eq C w i hl (amplitude_sub hf hg) (response_soft_sub hsf hsg),
    hLinear (dilate l (l • (f - g))) _ _ (by rw [one_smul, response_dilate_sub])]

end QG.Scalar.Dynamics.Einstein
