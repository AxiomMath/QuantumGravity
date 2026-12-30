import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadContactSum

/-! Contacts with at least one centre insertion vanish at zero centre. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open private idealColourAmp_ae_zero idealColourPower_norm_one
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourVelocityPolar
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ}

set_option quotPrecheck false in
local notation "EnergyCore" => movingEnergyCore (completedSectors.fock c.hbar).energy

private theorem broad_dilate_zero (l : ℝ) : dilate l (0 : Amp) = 0 := by
  funext k i
  simp [dilate]

private theorem broad_cubic_scalar_zero (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) (i : ℕ) (l : ℝ) : newtonCubicScalar C w i l 0 = 0 := by
  have hOne : datedGapPower completedSectors 1 0 = 0 :=
    norm_eq_zero.mp ((idealColourPower_norm_one completedSectors zero_amplitude).trans normAmp_zero)
  simp only [newtonCubicScalar, smul_zero, broad_dilate_zero, idealColourSymbol, hOne,
    map_zero, inner_zero_right, inner_zero_left, add_zero, Complex.zero_re]

/-- Both contraction maps of a cubic contact vanish at the zero centre. -/
theorem broad_zero_contractions {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {i : ℕ} {l : ℝ} {hl : 1 ≤ l} {R Q : Module.End ℂ EnergyCore}
    (h : BroadContractions C w i hl (f := 0) zero_amplitude R Q) : R = 0 ∧ Q = 0 := by
  let S := completedSectors
  let D := S.scaling l
  let U := (S.displacement (l • (0 : Amp))).trans D
  let T := newtonCubicShell C w i
  have hl₀ := zero_lt_one.trans_le hl
  let g := newtonCubicVelocity C w i hl zero_amplitude
  let A := newtonCubicBlock C w i
  let hX := dilate_valid hl₀ (line_valid zero_amplitude l)
  have hAmp : Amplitude g :=
    dilate_valid (inv_pos.mpr hl₀) (idealColourVelocity_amplitude S c A hX)
  have hXNorm : normAmp (dilate l (l • (0 : Amp))) = 0 := by
    rw [smul_zero, broad_dilate_zero, normAmp_zero]
  have hVel : idealColourVelocity S c A hX =ᵐ[volume] 0 := by
    apply idealColourAmp_ae_zero (idealColourVelocity_amplitude S c A hX)
    exact le_antisymm (by simpa only [hXNorm, pow_two, mul_zero] using
      idealColourVelocity_norm S c A hX) (Real.sqrt_nonneg _)
  have hg : g =ᵐ[volume] 0 := by
    have hD := dilate_congr_amp (inv_pos.mpr hl₀) hVel
    rw [broad_dilate_zero] at hD
    exact hD
  have hDisp (t : ℝ) : S.displacement (t • g) = S.displacement 0 := by
    refine S.displacement_congr (line_valid hAmp t) zero_amplitude (hg.mono ?_)
    intro k hk
    simp only [Pi.smul_apply, hk, Pi.zero_apply, smul_zero]
  have hR : R = 0 := by
    obtain ⟨G, hG, hGraph, _⟩ := h
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (R v).1 = 0
    have hOrbit : (fun t : ℝ => S.displacement (t • g) v.1) = fun _ => v.1 := by
      funext t
      rw [hDisp, S.displacement_zero]
    have hZero : Graph G.operator v.1 0 := by
      apply (hG.2 v.1 0).mp
      change HasDerivAt (fun t => S.displacement (t • g) v.1) _ _
      rw [hOrbit, smul_zero]
      exact hasDerivAt_const (0 : ℝ) v.1
    exact graphUnique (hGraph v) hZero
  refine ⟨hR, ?_⟩
  have hW : Amplitude (weightAmp (softConcentrationWeight c 255) (dilate l (l • (0 : Amp)))) := by
    have hWeight : weightAmp (softConcentrationWeight c 255) (0 : Amp) = 0 := by
      funext k
      simp [weightAmp]
    rw [smul_zero, broad_dilate_zero, hWeight]
    exact zero_amplitude
  have hU (v : completedHilbert.E) : U v = D v := by
    change D (S.displacement (l • (0 : Amp)) v) = D v
    rw [smul_zero, S.displacement_zero]
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change (Q v).1 = 0
  obtain ⟨hMem, hEq⟩ := h.translate hW v
  have hInput : (⟨U v.1, hMem⟩ : (idealColourEnergyPower S c).domain) =
      newtonCubicScaled c hl v := Subtype.ext (hU v.1)
  change T ⟨U v.1, hMem⟩ =
    U (D.symm (T (newtonCubicScaled c hl v)) +
      (broadContracted l (newtonCubicScalar C w i l 0 / l^2) (newtonCubicLine c l R) Q v).1) at hEq
  rw [hInput, hU, hR, broad_cubic_scalar_zero] at hEq
  simp only [broadContracted, newtonCubicLine, zero_div, mul_zero, Complex.ofReal_zero,
    zero_smul, smul_zero, zero_add] at hEq
  have hAdd := D.injective ((D.apply_symm_apply (T (newtonCubicScaled c hl v))).trans hEq)
  exact add_left_cancel (hAdd.symm.trans (add_zero _).symm)

private theorem broad_taylor_row_zero {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {i : ℕ} {δ a B : ℝ} {l : ℝ} {hl : 1 ≤ l} {P : Module.End ℂ EnergyCore}
    (h : BroadTaylorRow C w i δ a B hl (f := 0) zero_amplitude P) : P = 0 := by
  obtain ⟨R, Q, hRQ, _, _, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := broad_zero_contractions hRQ
  simp [broadTaylor, broadContracted, newtonCubicLine, newtonCubicFirst,
    newtonCubicSecond, broad_cubic_scalar_zero]

private theorem broad_low_row_zero {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {i : ℕ} {l : ℝ} {hl : 1 ≤ l} {P : Module.End ℂ EnergyCore}
    (h : BroadLowRow C w i hl (f := 0) zero_amplitude P) : P = 0 := by
  obtain ⟨R, Q, hRQ, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := broad_zero_contractions hRQ
  simp [broadContracted, newtonCubicLine, broad_cubic_scalar_zero]

theorem broad_contact_zero (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (δ a : ℝ) (j : ℕ) (b : Bool) {l : ℝ} (hl : 1 ≤ l) {P : Module.End ℂ EnergyCore}
    (h : BroadContactSum C w δ a j b hl (f := 0) zero_amplitude P) : P = 0 := by
  obtain ⟨I, _, T, Q, hT, hQ, rfl⟩ := h
  rw [Finset.sum_eq_zero (fun i hi => broad_taylor_row_zero (hT i hi)),
    Finset.sum_eq_zero (fun i hi => broad_low_row_zero (hQ i hi)), add_zero]

end QG.Scalar.Dynamics.Radiation
