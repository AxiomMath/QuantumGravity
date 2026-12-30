import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGapModes

/-! Cyclic sum of the oriented bracket. The only denominator used in
this identity is the perimeter, so it also holds at a collinear split. -/

noncomputable section
open scoped Matrix.Norms.Elementwise

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields
open private tensorSplitMomenta from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorSymbol
open private pulseSplit pulseSplitMixed pulseSplitTensor pulseFactor_permute
  from QG.Scalar.Dynamics.Radiation.SoftModes.PulseGapModes
open private pulseMomentumRadius_permute from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealSignedMateJets

set_option autoImplicit false
set_option maxHeartbeats 900000

private theorem pulseSplit_rate (p : Space3 × Space3) :
    pulseModeRate (tensorSplitMomenta p) pulseSplit = rareSplitGap p := by
  simp [pulseModeRate,pulseSplit,tensorSplitMomenta,Fin.sum_univ_three,pulseLegSign,
    rareSplitGap,sub_eq_add_neg]

private theorem pulseSplit_phase (p : Space3 × Space3) (σ : Equiv.Perm (Fin 3)) :
    pulseModeRate (tensorSplitMomenta p ∘ σ) (pulseSplit ∘ σ) = rareSplitGap p ∧
      (∏ j, (pulseLegSign ((pulseSplit ∘ σ) j) : ℂ)) = -1 := by
  constructor
  · rw [← pulseSplit_rate]
    exact Equiv.sum_comp σ (fun j => pulseLegSign (pulseSplit j) * ‖tensorSplitMomenta p j‖)
  · refine (Equiv.prod_comp σ (fun j => (pulseLegSign (pulseSplit j) : ℂ))).trans ?_
    simp [Fin.prod_univ_three,pulseSplit,pulseLegSign]

private theorem pulseSplit_bracket (c : Constants) (f : Amp) (p : Space3 × Space3) (n : Fin 3) :
    let k := tensorSplitMomenta p
    let q := ((rareSplitGap p / momentumRadius k : ℝ) : ℂ)
    pulseBracketMode c f (k ∘ Equiv.addRight n) (pulseSplit ∘ Equiv.addRight n) =
      pulseModeFactor c k * (pulseSplitTensor f p / 36 +
        (1 - q * (pulseLegSign (pulseSplit n) : ℂ)) * pulseSplitMixed f p n / 2) := by
  intro k q
  obtain ⟨h₁,h₂⟩ := pulseSplit_phase p (Equiv.addRight n)
  rw [pulseBracketMode,pulseEnergyMode,pulseShearMode,pulseFactor_permute,
    pulseMomentumRadius_permute,pulseModeTensor_permute,pulseModeWhite_permute,h₁,h₂,
    show (pulseSplit ∘ Equiv.addRight n) 0 = pulseSplit n from
      congrArg pulseSplit (zero_add n)]
  dsimp only [pulseSplitTensor,pulseSplitMixed,q,k]
  rw [Complex.ofReal_div]
  simp only [div_eq_mul_inv]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem pulseBracketMode_cycle (c : Constants) (f : Amp) (p : Space3 × Space3)
    (h₀ : p.1 ≠ 0) (h₁ : p.2 ≠ 0) (h₂ : p.1+p.2 ≠ 0) (hf : ∀ k, Screen k (f k)) :
    (∑ n : Fin 3, pulseBracketMode c f (planeTriple (-p) ∘ Equiv.addRight n)
      (![true,true,false] ∘ Equiv.addRight n)) =
      (pulseGapVertex c f p + pulseGapVertex c f p.swap) / 2 := by
  have hk : planeTriple (-p) = tensorSplitMomenta p := by
    funext j
    fin_cases j <;> simp [planeTriple,tensorSplitMomenta,sub_eq_add_neg]
  rw [hk,pulseGapVertex_exchange c f p h₀ h₁ h₂ hf]
  change (∑ n : Fin 3, pulseBracketMode c f (tensorSplitMomenta p ∘ Equiv.addRight n)
      (pulseSplit ∘ Equiv.addRight n)) = _
  rw [Fin.sum_univ_three,pulseSplit_bracket,pulseSplit_bracket,pulseSplit_bracket,
    show pulseLegSign (pulseSplit 0) = 1 from rfl,
    show pulseLegSign (pulseSplit 1) = 1 from rfl,
    show pulseLegSign (pulseSplit 2) = -1 from rfl,Complex.ofReal_one,
    Complex.ofReal_neg,Complex.ofReal_one]
  ring

end QG.Scalar.Dynamics.Radiation