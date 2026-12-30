import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockRadialResidual
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockLowerSignedIntegral

/-! The full first kick above a fixed incident cap and its installed radial source. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Spectral
open private closing_firstKick_tail_eq from QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockFirstKickTail
open private opening_band_edge_eventually from QG.Scalar.Fields.Returns.Closing.RareReturnClosingOpeningWait
open private scaled_annular_label from QG.Scalar.Fields.Returns.Gap.RareReturnReachedIncidentStrengthPrice

variable {c : Constants} {x : Realized c} {factors : Factors x}

private theorem closing_high_free_commute (d s : ℝ) (u : x.H.E) :
    x.F.energy.P (Ioi d) (x.F.free s u) = x.F.free s (x.F.energy.P (Ioi d) u) := by
  let E := x.F.energy
  change E.P (Ioi d) (E.bounded (forward c.hbar s) u) =
    E.bounded (forward c.hbar s) (E.P (Ioi d) u)
  rw [← boundedInd E measurableSet_Ioi, boundedMul E (indBB measurableSet_Ioi) (forwardBB _ _),
    mul_comm, ← boundedMul E (forwardBB _ _) (indBB measurableSet_Ioi)]

/-- The vacuum and exact opening make zero contribution above any fixed
positive incident cap, at every signed free time and every strength. -/
theorem rareReturn_closing_full_high_eq
    (hfactors : Assigned x factors) (w : Field x) (shear : Shear c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar)
    {δ M N d : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hd : 0 < d) :
    ∀ᶠ L in atTop, ∀ (B : WhiteBasis), x.θ.boundary = shear.boundary S B →
      ∀ {f : Amp}, Amplitude f →
      (∀ a, ¬(δ ≤ ‖a‖ ∧ ‖a‖ ≤ M) → f a = 0) → normAmp f ≤ N →
      let g := L • dilate L f
      ∀ {opening : x.H.E},
        HasDerivAt (fun b : ℝ => shear.W S B ((b : ℂ) • g) S.vac) opening 0 →
        ∀ b s : ℝ,
          let u := shear.W S B ((b : ℂ) • g) S.vac
          let r := u - S.vac - (b : ℂ) • opening
          x.F.energy.P (Ioi d) (x.F.free s r) = x.F.energy.P (Ioi d) (x.F.free s u) := by
  filter_upwards [opening_band_edge_eventually (c := c) hδ hM hd,
    eventually_ge_atTop (1 : ℝ)] with L hEdge hL
  intro B hx f hf hBand hfN g opening hOpen b s u r
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨hg, hgBand, _⟩ := scaled_annular_label hL₀ hf hBand hfN
  rw [closing_high_free_commute d s r, closing_high_free_commute d s u]
  congr 1
  have h := closing_firstKick_tail_eq hfactors w shear S B hF hx hδ hM hL₀ hd
    hg hgBand hOpen hEdge b 0
  simpa only [zero_smul, sub_zero] using h

/-- Rapid maximal energy graphs for the full first kick on the fixed small
count window, uniformly over the signed incident time. -/
theorem rareReturn_closing_full_high_tail
    (hfactors : Assigned x factors) (w : Field x) (shear : Shear c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (k j : ℕ)
    {δ M N d : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N) (hd : 0 < d) :
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ ∀ᶠ L in atTop,
      ∀ (B : WhiteBasis), x.θ.boundary = shear.boundary S B →
      ∀ {f : Amp}, Amplitude f →
      (∀ a, ¬(δ ≤ ‖a‖ ∧ ‖a‖ ≤ M) → f a = 0) → normAmp f ≤ N →
      let g := L • dilate L f
      ∀ {opening : x.H.E},
        HasDerivAt (fun b : ℝ => shear.W S B ((b : ℂ) • g) S.vac) opening 0 →
        ∀ {b : ℝ}, L*b^2 ≤ min 1 (d/(2*(1+c.hbar*M*N^2))) →
        let u := shear.W S B ((b : ℂ) • g) S.vac
        ∀ s : ℝ, x.F.energy.graphBound k (x.F.energy.P (Ioi d) (x.F.free s u)) (G L/L^j*|b|) := by
  obtain ⟨G,hG,hTail⟩ := rareReturn_closing_firstKick_tail hfactors w shear S hF k j hδ hM hN hd
  refine ⟨G,hG,?_⟩
  filter_upwards [hTail, rareReturn_closing_full_high_eq (N := N) hfactors w shear S hF hδ hM hd]
    with L hTail hEq
  intro B hx f hf hBand hfN g opening hOpen b hb u s
  obtain ⟨z,hz,hzN⟩ := hTail B hx hf hBand hfN hOpen hb
  obtain ⟨hs,hsN⟩ := response_free_energyGraph k s hz
  rw [← closing_high_free_commute, hEq B hx hf hBand hfN hOpen b s] at hs
  exact ⟨_,hs,hsN.trans_le hzN⟩

end QG.Scalar.Fields
