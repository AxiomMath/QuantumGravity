import QG.Scalar.Fields.Transfers.MovingDisplacementPolynomial
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
import QG.Spectral.Interpolate

/-! Propagation of the centered free remainder through the bare displacement. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

/-- The bare ordinary displacement preserves the half-order maximal free
energy graph with a polynomial price in its weighted frequency label and
its free-energy mean. The incoming remainder needs only half an energy
order. This estimate has no selected-factor hypothesis. -/
theorem rareReturn_closing_displacement_half_graph {H : Hilbert} {h : ℝ}
    (S : Sectors H) (hh : 0 < h) :
    ∃ C > (0 : ℝ), ∀ {g : Amp},
      let ω (k : Space3) := h * ‖k‖
      let f := Complex.I • weightAmp ω g
      Amplitude g →
      Amplitude (weightAmp (labelWeight 1) g) →
      Amplitude (weightAmp ω g) →
      Amplitude (weightAmp ω (weightAmp (labelWeight 1) g)) →
      ∀ B ≥ (0 : ℝ), Amplitude (weightAmp (labelWeight 1) f) →
        normAmp (weightAmp (labelWeight 1) f) ≤ B →
        ∀ {v y : H.E}, Graph ((S.fock h).energy.power (1/2)) v y →
          (S.fock h).energy.graphBound (1/2) (S.displacement g v)
            ((3 + C * B + |(pairAmp g (weightAmp ω g)).re|) * ‖y‖) := by
  obtain ⟨C, hC, hPolynomial⟩ := moving_displacement_power_polynomial S hh 1
  refine ⟨C, hC, ?_⟩
  intro g ω f hg hg₁ hω hω₁ B hB hf hfB v y hy
  let E := (S.fock h).energy
  let K := 3 + C * B + |(pairAmp g (weightAmp ω g)).re|
  let U := unitaryOp (S.displacement g)
  have hK : 1 ≤ K := by
    dsimp only [K]
    linarith [mul_nonneg hC.le hB, abs_nonneg (pairAmp g (weightAmp ω g)).re]
  have hU : ‖U‖ ≤ K := by
    apply le_trans _ hK
    refine U.opNorm_le_bound zero_le_one fun u => ?_
    change ‖S.displacement g u‖ ≤ 1 * ‖u‖
    rw [LinearIsometryEquiv.norm_map, one_mul]
  have hEnd (v y : H.E) (hy : Graph (E.power 1) v y) : E.graphBound 1 (U v) (K * ‖y‖) := by
    have hLabel (j : ℕ) (hj : j < 1) :
        Amplitude (weightAmp (labelWeight (j+1)) f) ∧ normAmp (weightAmp (labelWeight (j+1)) f) ≤ B := by
      have hj₀ : j = 0 := by omega
      subst j
      exact ⟨hf, hfB⟩
    change E.graphBound 1 (S.displacement g v) (K * ‖y‖)
    simpa only [Nat.cast_one, pow_one, K, ω, E] using
      hPolynomial hg hg₁ hω hω₁ B hB hLabel (by simpa only [Nat.cast_one] using hy)
  have hE : E.nonnegative := (S.energyScale hh).nonnegative
  have hFinal := powerGraphBoundInterpolate E E hE hE zero_le_one zero_le_one U
    (zero_le_one.trans hK) hU hEnd (1/2) (by constructor <;> norm_num) v y
    (by simpa only [one_mul] using hy)
  change E.graphBound (1 * (1/2)) (S.displacement g v) (K * ‖y‖) at hFinal
  simpa only [one_mul, K, E] using hFinal

/-- Inverse scaling changes the exact laboratory closing displacement
to strength `L*b²` on the normalized comoving label. -/
theorem rareReturn_closing_displacement_scale {H : Hilbert} (S : Sectors H)
    {L : ℝ} (hL : 0 < L) (b : ℝ) {X : Amp} (hX : Amplitude X) (v : H.E) :
    (S.scaling L).symm (S.displacement (((b^2 : ℝ) : ℂ) • X) v) =
      S.displacement ((L*b^2) • (L⁻¹ • dilate L⁻¹ X)) ((S.scaling L).symm v) := by
  have hLabel : (L*b^2) • (L⁻¹ • dilate L⁻¹ X) = ((b^2 : ℝ) : ℂ) • dilate L⁻¹ X := by
    rw [smul_smul, ← Complex.coe_smul, mul_comm L, mul_assoc, mul_inv_cancel₀ hL.ne', mul_one]
  rw [hLabel]
  apply (S.scaling L).injective
  rw [LinearIsometryEquiv.apply_symm_apply,
    S.scaling_displacement hL (amplitude_smul _ (dilate_valid (inv_pos.mpr hL) hX)),
    LinearIsometryEquiv.apply_symm_apply, dilate_smul_amp, dilate_inverse hL]

end QG.Scalar.Fields
