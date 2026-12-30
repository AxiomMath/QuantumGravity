import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseWickShift
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealVacuumOrbitCompare

/-! On the driven orbit the two cut errors and the velocity error leave
the quadratic column with the forcing subtracted. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {H : Hilbert}

private theorem idealVacuumDefect_bound (S : Sectors H) (c : Constants) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L →
      ∀ {A₀ A : Op H} (_hA : IsSelfAdjoint A)
        {U : (idealColourEnergyPower S c).domain →ₗ[ℂ] H.E},
      IdealColourGraphBound S c U → IdealColourCoherentSymbol S U A →
      ∀ {X g : Amp} (hX : Amplitude X)
        (hXW : Amplitude (weightAmp (softConcentrationWeight c 255) X)),
      Amplitude g → Amplitude (weightAmp (labelWeight 1) (idealColourVelocity S c A hX - g)) →
      ∀ (v : (idealColourEnergyPower S c).domain)
        (hvD : S.displacement X (v : H.E) ∈ (idealColourEnergyPower S c).domain)
        {z₁ z f : H.E} {b ε₀ ε₁ : ℝ},
      Graph ((S.fock (L*c.hbar)).energy.power 1) (v : H.E) z₁ →
      (∃ B : Spectrum H, Stone B (fun t => S.displacement (t • g)) ∧ Graph B.operator (v : H.E) z) →
      ‖A₀ v - U v‖ ≤ ε₀ →
      ‖A₀ (S.displacement X (v : H.E)) - U ⟨S.displacement X (v : H.E), hvD⟩‖ ≤ ε₁ →
      ‖idealVacuumOrbit_defect S A₀ (-1/c.hbar) X (idealColourSymbol S A X X).re b f v z‖ ≤
        |-1/c.hbar| * (‖idealColourQuadratic S c U hX hXW v - b • f‖ + (ε₁+ε₀)) +
          C * normAmp (weightAmp (labelWeight 1) (idealColourVelocity S c A hX - g)) * ‖z₁‖ := by
  obtain ⟨C, hC, hOrd⟩ := marked_ordinary_stone_graph_price S c.quantum
  refine ⟨C, hC, ?_⟩
  intro L hL A₀ A hA U hU hSymbol X g hX hXW hg hδW v hvD z₁ z f b ε₀ ε₁ hz₁ hStone hCut₀ hCut₁
  let κ : ℝ := -1/c.hbar
  let D := S.displacement X
  let r := (idealColourSymbol S A X X).re
  let Q := idealColourQuadratic S c U hX hXW
  let g₀ := idealColourVelocity S c A hX
  let δ := g₀ - g
  have hκ : κ ≠ 0 := div_ne_zero (by norm_num) c.quantum.ne'
  have hg₀ : Amplitude g₀ := idealColourVelocity_amplitude S c A hX
  have hδ : Amplitude δ := amplitude_sub hg₀ hg
  obtain ⟨B, hB, hz⟩ := hStone
  obtain ⟨B₀, hB₀⟩ := stone_exists _ (ordinary_line S hg₀) (ordinary_continuous S hg₀)
  obtain ⟨Bδ, hBδ⟩ := stone_exists _ (ordinary_line S hδ) (ordinary_continuous S hδ)
  obtain ⟨a, ha, haN⟩ := pulse_first_lab_graph (S := S) (c := c) hL hz₁
  obtain ⟨e, he, heN⟩ := hOrd hδ hδW hBδ ha
  have hSum : Stone B₀ (fun t => S.displacement (t • (g+δ))) := by
    rw [show g+δ = g₀ by dsimp only [δ]; abel]
    exact hB₀
  have hGraph := ordinary_graph_add S hg hδ hB hBδ hSum hz he
  obtain ⟨z₀, hz₀, hCancel⟩ := idealColourQuadratic_cancel S c U hX hXW hU hSymbol hg₀ hB₀
    (idealColourSymbol_self_real S hA X) (fun ha hb => idealColourVelocity_symbol S c hA hX ha hb) v
  have hOne : S.displacement ((1 : ℝ) • X) (v : H.E) ∈ (idealColourEnergyPower S c).domain := by
    simpa only [one_smul] using hvD
  rw [graphUnique hz₀ hGraph, idealColourConjugated_apply S c U hX hXW 1 v hOne] at hCancel
  have hConj : D.symm (U ⟨D (v : H.E), hvD⟩) = U v + r • (v : H.E) + κ⁻¹ • (z+e) + Q v := by
    simpa only [one_smul] using hCancel
  let a₀ := A₀ v - U v
  let a₁ := A₀ (D (v : H.E)) - U ⟨D (v : H.E), hvD⟩
  have hDiff : D.symm (A₀ (D (v : H.E))) - A₀ v - r • (v : H.E) - b • f =
      κ⁻¹ • (z+e) + ((Q v - b • f) + (D.symm a₁ - a₀)) := by
    dsimp only [a₁, a₀]
    rw [map_sub, hConj]
    abel
  have hId : idealVacuumOrbit_defect S A₀ κ X r b f v z =
      κ • ((Q v - b • f) + (D.symm a₁ - a₀)) + e := by
    change κ • (D.symm (A₀ (D (v : H.E))) - A₀ v - r • (v : H.E) - b • f) - z = _
    rw [hDiff, smul_add, smul_smul, mul_inv_cancel₀ hκ, one_smul]
    abel
  change ‖idealVacuumOrbit_defect S A₀ κ X r b f v z‖ ≤ _
  rw [hId]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  refine add_le_add (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl ?_))
    (abs_nonneg κ)) (heN.trans ?_)
  · exact (norm_sub_le _ _).trans (by rw [LinearIsometryEquiv.norm_map]; exact add_le_add hCut₁ hCut₀)
  · exact mul_le_mul_of_nonneg_left haN (mul_nonneg hC.le (Real.sqrt_nonneg _))

end QG.Scalar.Dynamics.Radiation
