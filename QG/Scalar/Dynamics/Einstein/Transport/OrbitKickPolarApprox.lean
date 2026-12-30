import QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
import QG.Scalar.Fields.Reconstruction.ReconstructRank
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

/-! Approximation by annular inputs in the physical amplitude and order-two energy norms. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private annular_weight_away bracket_contDiff energyRoot_contDiffAt
  from QG.Scalar.Fields.Reconstruction.ReconstructRank
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

set_option autoImplicit false

private theorem orbit_kick_annular_approx {c : Constants} {a : Amp} (ha : Amplitude a)
    (haX : X 2 (toEnergy c a)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f, Annular f ∧ normAmp (f - a) < ε ∧
      xNorm 2 (toEnergy c f - toEnergy c a) < ε := by
  let m (k : Space3) := bracket k ^ 2 * Real.sqrt (c.hbar * ‖k‖)
  let w (k : Space3) := 1 + m k
  have hm₀ (k : Space3) : 0 ≤ m k := by dsimp [m]; positivity
  have hw₀ (k : Space3) : 0 < w k := add_pos_of_pos_of_nonneg zero_lt_one (hm₀ k)
  have hm : Measurable m := by unfold m bracket; fun_prop
  have hEnergy (f g : Amp) :
      weightAmp m (f - g) = xWeight 2 (toEnergy c f - toEnergy c g) := by
    funext k i
    simp only [weightAmp, xWeight, toEnergy, weightedAmp, Pi.sub_apply, Pi.smul_apply,
      Complex.real_smul, m, Complex.ofReal_mul, smul_eq_mul]
    ring
  have hw : Amplitude (weightAmp w a) := by
    have he : weightAmp w a = a + xWeight 2 (toEnergy c a) := by
      funext k i
      simp only [weightAmp, w, m, xWeight, toEnergy, weightedAmp, Pi.smul_apply, Pi.add_apply,
        Complex.real_smul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, smul_eq_mul]
      ring
    rw [he]
    exact amplitude_add ha haX
  obtain ⟨g, hg, hgNear⟩ := annular_approx_amp hw hε
  let f := weightedAmp g fun k => (w k)⁻¹
  have hf : Annular f := by
    apply annular_weight_away hg
    intro q k hk
    exact (contDiffAt_const.add
      (((bracket_contDiff q).pow 2).contDiffAt.mul (energyRoot_contDiffAt c q hk))).inv
        (hw₀ k).ne'
  have hCancel : weightAmp w f = g := by
    funext k
    change w k • ((w k)⁻¹ • g k) = g k
    exact smul_inv_smul₀ (hw₀ k).ne' _
  have hWeighted : Amplitude (weightAmp w (f - a)) := by
    rw [weightAmp_sub, hCancel]
    exact amplitude_sub hg.1 hw
  have hNear : normAmp (weightAmp w (f - a)) < ε := by
    rw [weightAmp_sub, hCancel, ← ampLp_norm (amplitude_sub hg.1 hw),
      ampLp_sub hg.1 hw, norm_sub_rev, ← ampLp_sub hw hg.1, ampLp_norm (amplitude_sub hw hg.1)]
    exact hgNear
  have hDiff := amplitude_sub hf.1 ha
  have hBare := (weightAmp_budget (w := fun _ => 1) hDiff measurable_const hWeighted zero_le_one
    (fun k => by rw [abs_one, one_mul, abs_of_pos (hw₀ k)]; exact le_add_of_nonneg_right (hm₀ k))).2
  have hOrder := (weightAmp_budget hDiff hm hWeighted zero_le_one
    (fun k => by rw [one_mul, abs_of_nonneg (hm₀ k), abs_of_pos (hw₀ k)]; exact le_add_of_nonneg_left zero_le_one)).2
  have hOne : weightAmp (fun _ => 1) (f - a) = f - a := by
    funext k
    simp [weightAmp]
  rw [hOne, one_mul] at hBare
  rw [hEnergy, one_mul] at hOrder
  exact ⟨f, hf, hBare.trans_lt hNear, hOrder.trans_lt hNear⟩

end QG.Scalar.Dynamics.Einstein
