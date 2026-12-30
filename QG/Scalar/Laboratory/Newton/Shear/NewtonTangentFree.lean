import QG.Spectral.Core

/-! The free energy acting on the incident vector has a real weighted diagonal form. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Recognition QG.Spectral

set_option autoImplicit false

/-- Adding the free energy output to the perturbation preserves the order-16
budget. The imaginary part of the double-power pairing comes from the perturbation. -/
theorem newton_tangent_free {H : Hilbert} {E : Spectrum H} (hE : E.nonnegative)
    {p L : ℝ} (hp : 17 ≤ p) {v y q : H.E}
    (hy : Graph (E.power p) v y) (hyN : ‖y‖ ≤ L / 4)
    (hq : E.graphBound 16 q (L / 2)) :
    ∃ K, Graph E.operator v (K - q) ∧ E.graphBound 16 K L ∧
      ∀ b, Graph (E.power (p + p)) v b → (⟪b, K⟫_ℂ).im = (⟪b, q⟫_ℂ).im := by
  obtain ⟨shifted, hShifted, _⟩ := powerMono hE (show 1 ≤ p by linarith) hy
  obtain ⟨v16, hv16, hv16N⟩ := powerMono hE (show 16 ≤ p by linarith) hy
  obtain ⟨v17, hv17, hv17N⟩ := powerMono hE (show 1 + 16 ≤ p by linarith) hy
  obtain ⟨q16, hq16, hq16N⟩ := hq
  let free := shifted - v
  have hFree : Graph E.operator v free := (powerOne E v free).mp (by
    simpa only [free, sub_add_cancel] using hShifted)
  have hShifted16 : Graph (E.power 16) shifted v17 :=
    (powerProduct hE hShifted 16 v17).mpr hv17
  have hFree16 : Graph (E.power 16) free (v17 - v16) := graphSub hShifted16 hv16
  refine ⟨free + q, ?_, ⟨v17 - v16 + q16, ?_, ?_⟩, ?_⟩
  · simpa only [add_sub_cancel_right] using hFree
  · exact graphMem.mpr ((E.power 16).graph.add_mem (graphMem.mp hFree16) (graphMem.mp hq16))
  · calc
      ‖v17 - v16 + q16‖ ≤ ‖v17 - v16‖ + ‖q16‖ := norm_add_le _ _
      _ ≤ ‖v17‖ + ‖v16‖ + ‖q16‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ L := by linarith only [hv17N, hv16N, hq16N, hyN]
  · intro b hb
    have hyb : Graph (E.power p) y b := (powerProduct hE hy p b).mpr hb
    obtain ⟨a, ha, _⟩ := powerMono hE (show p + 1 ≤ p + p by linarith) hb
    have haY : Graph (E.power 1) y a := (powerProduct hE hy 1 a).mpr ha
    have haShifted : Graph (E.power p) shifted a := (powerProduct hE hShifted p a).mpr (by
      rwa [add_comm 1 p])
    have haFree : Graph (E.power p) free (a - y) := graphSub haShifted hy
    have hyFree : Graph E.operator y (a - y) := (powerOne E y (a - y)).mp (by
      simpa only [sub_add_cancel] using haY)
    have hPair : ⟪b, free⟫_ℂ = ⟪y, a - y⟫_ℂ :=
      symmetricPair (symmetricOfSelfAdjoint (powerSelfAdjoint E p)) hyb haFree
    have hIm := congrArg Complex.im
      (symmetricPair (realSymmetric E (f := id) measurable_id) hyFree hyFree)
    rw [← inner_conj_symm (𝕜 := ℂ) (a - y) y, Complex.conj_im] at hIm
    have hReal : (⟪y, a - y⟫_ℂ).im = 0 := by linarith only [hIm]
    rw [inner_add_right, Complex.add_im, hPair, hReal, zero_add]

end QG.Scalar.Laboratory
