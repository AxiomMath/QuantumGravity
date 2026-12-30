import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadQuadratic
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadScaleCore

/-! The price of the exact quadratic shell on the rescaled free-energy core. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- Conjugating the exact quadratic insert by scale `R` reduces its
laboratory pullback scale from `L` to `L/R`. -/
theorem broad_quadratic_scale {c : Constants} {N : ℕ}
    (C : WickVertexCubeFamily N) (w : SplittingWindows N c) :
    ∃ K : ℕ → ℝ, (∀ m, 0 ≤ K m) ∧
      ∀ {L R : ℝ} (hL : 1 ≤ L) (hR : 1 ≤ R), 1 ≤ L/R →
        ∀ i, L/R ≤ idealColourCutRadius w i → ∀ {f : Amp} (hf : Amplitude f),
          Amplitude (weightAmp (softConcentrationWeight c 255) (dilate L (L • f))) →
          let E := (completedSectors.fock c.hbar).energy
          let e := broadCoreScale c hR
          ∃ Q : Module.End ℂ (movingEnergyCore E),
            (∀ v, (Q v).1 = (completedSectors.scaling L).symm
              (newtonCubicQuadratic C w i hL hf (newtonCubicScaled c hL v))) ∧
            ∀ m, movingCoreBound (e.conj Q) m (m+3)
              (K m*(pulseShellCost w i (dilate L (L • f))*(1+idealColourCutRadius w i/(L/R)))) := by
  obtain ⟨A, hA, hBands⟩ := newton_cubic_bands C w
  obtain ⟨B, hB, hPull⟩ := broad_quadratic_pull c (pulseShellWidth_one w)
  refine ⟨fun m => B m * A, fun m => mul_nonneg (hB m) hA, ?_⟩
  intro L R hL hR hRatio i hs f hf hW E e
  have hX := dilate_valid (zero_lt_one.trans_le hL) (line_valid hf L)
  have hBand := (hBands i).2.2.2 hX hW
  rw [← newton_cubic_quadratic_eq C w i hL hf hW] at hBand
  obtain ⟨T, hT, hPrice⟩ := hPull hRatio hs _ hBand
  have hScale (u : completedHilbert.E) :
      completedSectors.scaling (L/R) (completedSectors.scaling R u) =
        completedSectors.scaling L u := by
    have hR₀ := zero_lt_one.trans_le hR
    rw [completedSectors.scaling_compose (zero_lt_one.trans_le hRatio) hR₀,
      div_mul_cancel₀ _ hR₀.ne']
  have hInverse (u : completedHilbert.E) :
      (completedSectors.scaling R).symm ((completedSectors.scaling (L/R)).symm u) =
        (completedSectors.scaling L).symm u := by
    apply (completedSectors.scaling L).injective
    rw [LinearIsometryEquiv.apply_symm_apply, ← hScale,
      LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  have hInput (v : movingEnergyCore E) :
      newtonCubicScaled c hRatio (e v) = newtonCubicScaled c hL v := by
    apply Subtype.ext
    change completedSectors.scaling (L/R) (e v).val = completedSectors.scaling L v.val
    rw [broadCoreScale_apply c hR, hScale]
  refine ⟨e.symm.conj T, ?_, ?_⟩
  · intro v
    change (e.symm (T (e v))).val = _
    rw [broadCoreScale_symm_apply c hR, hT, hInput, hInverse]
  · intro m
    rw [LinearEquiv.conj_conj_symm]
    simpa only [mul_assoc] using hPrice m

end QG.Scalar.Dynamics.Radiation
