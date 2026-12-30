import QG.Scalar.Fields.Probes.Moments.ResponseSquareHalfEnergy
import QG.Scalar.Integration.Propagation.RegisteredComovingQuadratic
import QG.Scalar.Dynamics.Einstein.MarkedWords.CutStone
import QG.Scalar.Dynamics.Einstein.MarkedWords.Transport

/-! The actual comoving probe on the first free-energy graph. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open QG.Scalar.Integration.RegisteredQuiet (scaleCost)
open QG.Scalar.Dynamics.Einstein (cutEntry cut_stone_of_quadratic)
open private weightAmp_real_smul from QG.Scalar.Integration.Propagation.RegisteredComovingQuadratic
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The actual unscaled dilated generator costs one ordinary comoving free power.
Only the quadratic correction contributes the logarithmic factor divided by L. -/
theorem response_comoving_probe_price {c : Constants} {x : Realized c} (w : Field x)
    {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar) (z : Label) :
    let f := amplitude c.hbar z
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {v y : x.H.E},
      Graph (x.F.energy.power 1) v y →
      ∃ a, Graph (w.Φ (dilate L f)).operator (cutEntry x L v) a ∧
        ‖a‖ ≤ C * (1 + scaleCost L ^ 4 / L) * ‖y‖ := by
  intro f
  let E := (S.fock c.hbar).energy
  let τ : ℝ := -1 / c.hbar
  have hScale := S.energyScale c.quantum
  have hE := hScale.nonnegative
  have hf : Amplitude f := amplitude_valid c.quantum z
  have hfW (m : ℕ) : Amplitude (weightAmp (labelWeight m) f) :=
    weighted_amplitude_valid m c.quantum z
  have hStone : Stone (w.freeΦ f) (fun t => S.displacement (t • f)) := by
    have h := w.ordinary f hf
    rw [hF] at h
    exact h
  obtain ⟨D, hD, hLinear⟩ := response_ordinary_half_energy_lift (c := c) S 0
  obtain ⟨K, hK, hQuadratic⟩ := QG.Scalar.Integration.RegisteredQuiet.quadratic_graphControl A S hScale
  let M := D * normAmp (weightAmp (labelWeight 0) f)
  let N := |τ| * K 0 * normAmp (weightAmp (labelWeight 4) f)
  have hM : 0 ≤ M := mul_nonneg hD.le (Real.sqrt_nonneg _)
  have hN : 0 ≤ N := mul_nonneg (mul_nonneg (abs_nonneg _) (hK 0).le) (Real.sqrt_nonneg _)
  refine ⟨M + N, add_nonneg hM hN, ?_⟩
  intro L hL v y hy
  have hL₀ := zero_lt_one.trans_le hL
  have hyE : Graph (E.power 1) v y := by simpa only [hF, E] using hy
  obtain ⟨u, hu, huN⟩ := powerMono hE (show (0 : ℝ) + 1/2 ≤ 1 by norm_num) hyE
  obtain ⟨l, hl, j, hj, hjN⟩ := hLinear 0 le_rfl (by norm_num) hf (hfW 0) hStone hu
  have hlN : ‖l‖ ≤ M * ‖y‖ := by
    rw [← (powerZero E l j).mp hj] at hjN
    exact hjN.trans (mul_le_mul_of_nonneg_left huN hM)
  let g : Amp := L⁻¹ • f
  have hg : Amplitude g := line_valid hf _
  have hgW (m : ℕ) : Amplitude (weightAmp (labelWeight m) g) := by
    dsimp only [g]
    rw [weightAmp_real_smul]
    exact line_valid (hfW m) _
  have hCancel : L • g = f := by
    simp only [g, smul_smul, mul_inv_cancel₀ hL₀.ne', one_smul]
  obtain ⟨T, _, _, hT, _, _, hGraph, _, _⟩ := hQuadratic B hL₀ hg hgW 0
  let q := T y
  have hq : Graph (((A.form (shift (dilate L f))).quadraticPart.pullback
      (dilationFrame hL₀)).stoneSpectrum S B).operator v q := by
    rw [← hCancel, (Removal.graphInverse_iff hE 1 v y).mp (by simpa only [Nat.cast_one] using hyE)]
    exact hGraph y
  have hqN : ‖q‖ ≤ (K 0 * normAmp (weightAmp (labelWeight 4) f)) * (scaleCost L ^ 4 / L) * ‖y‖ := by
    refine (T.le_opNorm y).trans (mul_le_mul_of_nonneg_right (hT.trans_eq ?_) (norm_nonneg _))
    change K 0 * scaleCost L ^ 4 * normAmp (weightAmp (labelWeight 4) g) = _
    dsimp only [g]
    rw [weightAmp_real_smul, normAmp_real_smul _ (hfW 4), abs_of_pos (inv_pos.mpr hL₀),
      div_eq_mul_inv]
    ring
  refine ⟨cutEntry x L (l + τ • q), ?_, ?_⟩
  · simp only [cutEntry, LinearIsometryEquiv.trans_apply, hF]
    exact (field_graph x A S B hx w (dilate_valid hL₀ hf) freqMeas _ _).mp
      (cut_stone_of_quadratic A S B hL₀ hf hStone hl hq)
  · rw [LinearIsometryEquiv.norm_map]
    have hqτ : ‖τ • q‖ ≤ N * (scaleCost L ^ 4 / L) * ‖y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hqN (abs_nonneg _)).trans_eq (by unfold N; ring)
    calc
      _ ≤ M * ‖y‖ + N * (scaleCost L ^ 4 / L) * ‖y‖ :=
        (norm_add_le _ _).trans (add_le_add hlN hqτ)
      _ ≤ (M + N) * (1 + scaleCost L ^ 4 / L) * ‖y‖ := by
        have hR : 0 ≤ scaleCost L ^ 4 / L := div_nonneg (by positivity) hL₀.le
        have hCross := mul_nonneg (add_nonneg hN (mul_nonneg hM hR)) (norm_nonneg y)
        nlinarith only [hCross]

end QG.Scalar.Fields
