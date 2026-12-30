import QG.Scalar.Fields.Transfers.MovingAdditiveCenter
import QG.Scalar.Fields.Operators.Frequency
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

/-! Weights of the measured active energy and annular occupation in the
original Fock model. -/

noncomputable section

open MeasureTheory Filter

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

/-- Pointwise domination by the free one-particle energy supplies the
weighted amplitude with the same norm constant, also at zero momentum. -/
theorem moving_amplitude_energy_domination {h κ : ℝ} {w : Space3 → ℝ}
    (hw : Measurable w) (hκ : 0 ≤ κ)
    (hW : ∀ k, |w k| ≤ κ*(h*‖k‖)) {f : Amp} (hf : Amplitude f)
    (hE : Amplitude (weightAmp (fun k => h*‖k‖) f)) :
    Amplitude (weightAmp w f) ∧
      normAmp (weightAmp w f) ≤ κ * normAmp (weightAmp (fun k => h*‖k‖) f) := by
  let F := weightAmp (fun k => h*‖k‖) f
  have hfκ : Amplitude (κ • F) := line_valid hE κ
  have hPrice (k : Space3) (i : Component) : ‖weightAmp w f k i‖ ≤ ‖(κ • F : Amp) k i‖ := by
    change ‖(w k : ℂ) * f k i‖ ≤ ‖(κ : ℝ) • (((h * ‖k‖ : ℝ) : ℂ) * f k i)‖
    simp only [norm_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ]
    simpa only [abs_mul, mul_assoc] using mul_le_mul_of_nonneg_right ((hW k).trans
      (mul_le_mul_of_nonneg_left (le_abs_self (h*‖k‖)) hκ)) (norm_nonneg (f k i))
  have hg : Amplitude (weightAmp w f) := by
    refine ⟨fun i => (hfκ.1 i).mono ?_ (Eventually.of_forall fun k => hPrice k i), ?_⟩
    · exact hw.complex_ofReal.aestronglyMeasurable.mul (hf.1 i).aestronglyMeasurable
    · filter_upwards [hf.2] with k hk
      exact screen_smul (w k : ℂ) hk
  refine ⟨hg, (normAmp_le_of_component_le hg hfκ hPrice).trans_eq ?_⟩
  rw [normAmp_real_smul _ hE, abs_of_nonneg hκ]

/-- The literal active-energy summand used by `Windows.low`. Its pointwise
price involves the same dyad radius as the physical sum. -/
theorem moving_activeEnergy_weight (c : Constants) (s : Schedule) (j : ℕ) :
    let w (k : Space3) := scaledEdge (s.band j) (r j) (frequency c k)
    Measurable w ∧
      ∀ k, |w k| ≤ (c.length/(r j*c.hbar)) * (c.hbar*‖k‖) := by
  have hr : 0 < r j := pow_pos (by norm_num) _
  have hf : Continuous (frequency c) := continuous_const.mul continuous_norm
  refine ⟨?_, fun k => ?_⟩
  · unfold scaledEdge
    exact Measurable.ite
      (measurableSet_le (measurable_const.mul hf.measurable) measurable_const)
      (hf.measurable.div_const _) measurable_const
  · dsimp only [scaledEdge]
    have hn : 0 ≤ frequency c k := by unfold frequency Constants.length; positivity
    split
    · rw [abs_of_nonneg (div_nonneg hn hr.le), frequency]
      field_simp [hr.ne', c.quantum.ne']
      exact le_rfl
    · rw [abs_zero]
      unfold Constants.length
      positivity [c.quantum, c.gravity]

/-- An occupation multiplier restricted to a positive annular frequency
floor is bounded by the original energy with reciprocal-floor price. -/
theorem moving_annularCount_weight (c : Constants) {V : Set Space3}
    (hV : MeasurableSet V) {d : ℝ} (hd : 0 < d)
    (hFloor : ∀ k ∈ V, d ≤ c.hbar * ‖k‖) :
    let w := V.indicator (fun _ : Space3 => (1 : ℝ))
    Measurable w ∧ ∀ k, |w k| ≤ d⁻¹ * (c.hbar * ‖k‖) := by
  refine ⟨measurable_const.indicator hV, fun k => ?_⟩
  by_cases hk : k ∈ V
  · simp only [Set.indicator_of_mem hk, abs_one]
    simpa only [div_eq_inv_mul] using (le_div_iff₀ hd).mpr (by simpa using hFloor k hk)
  · simp only [Set.indicator_of_notMem hk, abs_zero]
    exact mul_nonneg (inv_nonneg.mpr hd.le) (mul_nonneg c.quantum.le (norm_nonneg k))

end QG.Scalar.Fields
