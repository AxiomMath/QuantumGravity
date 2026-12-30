import QG.Scalar.Fields.Newton.Angular.HighDirectionalComposition
import QG.Scalar.Fields.Newton.Angular.HighDirectionalLinear
import QG.Scalar.Fields.Newton.Activation.NewtonSlackSlope
import QG.Scalar.Scattering.UpperClock.Calibration.ControlledGramStage

/-! The same saturation controls both the small directional jets
and the value entering the slack polynomial. -/

noncomputable section

open Set
open scoped Polynomial

namespace QG.Scalar.Fields

open ScalarModel Scattering Geometry.Dirichlet
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

private abbrev E := ↥freeSpace

/-- Saturation preserves the strong small factor. Its centred slack
argument stays in the interval paid for by the selected stage. -/
theorem high_directional_mass (k : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ C > (0 : ℝ), ∀ {c : Constants} {x : Realized c} {F : Canonical.CellRegion.Profiles}
      {a C₀ b₀ loss : ℝ} {ha : 0 < a}, 0 < C₀ → 0 < b₀ →
      ∀ {j : ℕ} {hj : 3 ≤ j}, k + 2 ≤ j →
      ∀ {b ℓ : ℝ} {hb : 0 < b} {hbj : b ≤ (j:ℝ)^18} {hℓ : 0 < ℓ}
        {ps : List TrialRealTaylorTerm}
        (W : TrialOrderedGramStageData x F ha C₀ b₀ loss hj hb hbj hℓ ps), W.controls →
      ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
        {u : P} {T : P →L[ℝ] E} {d t : ℝ} {f : E → ℝ},
        HighDirectionalJets k u T d f (B*t) → B*t ≤ b₀*a^3 →
      ∀ z : ℝ × ℝ × ℝ, ‖z‖ ≤ 16*a →
        let m := fun y => (1 - 3 * Real.exp (-(j : ℝ))) * W.saturation.eval (f y)
        HighDirectionalJets k u T d m (C*t) ∧
        |c.mass⁻¹ ^ 3 * m (T u) + trialOrderedLengthSymbol a (trialOrderedHeight b) z| ≤ C₀ := by
  obtain ⟨C,hC,hSat⟩ := high_directional_saturation k
  refine ⟨C*B,mul_pos hC hB,?_⟩
  intro c x F a C₀ b₀ loss ha hC₀ hb₀ j hj hj' b ℓ hb hbj hℓ ps W hw
    P _ _ u T d t f hF hSize z hz m
  let S := b₀*a^3
  have hS : 0 < S := by dsimp only [S]; positivity
  have hV : |f (T u)| ≤ S := by
    simpa only [Function.comp_apply, Real.norm_eq_abs] using hF.value.value.trans hSize
  obtain ⟨⟨hSmall,_⟩,hMargin,_,D,hD,hBound,_⟩ := hw
  have hJet := hSat hS hSmall W.saturation W.saturation_zero hj'
    (fun n hn y hy => by simpa only [S,mul_assoc] using W.saturation_jets n hn y hy)
    hF (hSize.trans hSmall) hV
  have hj₃ : (3:ℝ) ≤ j := by exact_mod_cast hj
  have hExp : Real.exp (-(j:ℝ)) ≤ 4⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by norm_num) (by linarith only [Real.add_one_le_exp (j:ℝ), hj₃])
  have hCoef : |1 - 3 * Real.exp (-(j:ℝ))| ≤ 1 := by
    rw [abs_of_nonneg (by linarith only [hExp])]
    linarith only [Real.exp_pos (-(j:ℝ))]
  refine ⟨(hJet.const_mul _).mono ?_,?_⟩
  · rw [mul_assoc C]
    exact mul_le_of_le_one_left hJet.value.nonneg hCoef
  have hm : |m (T u)| ≤ 2*S := by
    dsimp only [m]
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hCoef).trans (hBound _ (abs_le.mp (hV.trans hD)))
  have hh : 1 ≤ trialOrderedHeight b := (by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _)
  have hc : 0 ≤ c.mass⁻¹ ^ 3 := pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _
  refine (abs_add_le _ _).trans ((add_le_add ?_ (newton_length_bound ha hh hz).2).trans (hMargin hC₀))
  rw [abs_mul,abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left hm hc

end QG.Scalar.Fields
