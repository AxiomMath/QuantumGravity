import QG.Scalar.Fields.Newton.Spin.NewtonOutputWindow
import QG.Scalar.Fields.Newton.Spin.NewtonShiftCreation
import QG.Scalar.Fields.Newton.Spin.NewtonOneDisplaced

/-! The output contraction against a displaced input, including the zero-offset window. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering

set_option autoImplicit false

set_option maxHeartbeats 1000000 in
/-- On a finite displaced input, the output pairing takes its coherent
value up to the first graph price and the offset-zero count tail. -/
theorem newton_cartesian_output {h : ℝ} (hh : 0 < h)
    {V : Set Space3} (hV : MeasurableSet V) {γ : ℝ} (hγ : 0 < γ)
    (hActive : ∀ p ∈ V, γ ≤ h * ‖p‖) (j : ℕ) (a : ℝ) (k : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C ≥ (0:ℝ), ∀ {H : Hilbert} (S : Sectors H) {r : ℝ}, 1 ≤ r →
      ∀ {f : Amp} (hf : Amplitude f),
        (∀ l, ‖newtonSpinProduct l (newton_indicator_amp hV hf)‖ ≤ A ^ l) →
        ∀ {v y : H.E}, Graph ((S.fock h).energy.power 1) v y →
        ∀ {κ : Type} [Fintype κ] (p : κ → Amp), (∀ i, Amplitude (p i)) →
          ∀ d : κ → ℂ, let u := S.displacement (r • f) v
          u = (∑ i, d i • S.expVec (p i)) →
          ∀ {ι : Type} [Fintype ι] (g : ι → Amp) (hg : ∀ i, Amplitude (g i)) (c : ι → ℂ),
            let W := newtonCountWindow (S.fock h) hV j a r
            let w := ∑ i, c i • S.expVec (g i)
            ‖(∑ i, c i • (⟪u,W k (S.expVec (g i))⟫_ℂ • (((r:ℂ)^k)⁻¹ •
                newtonSpinProduct k (newton_indicator_amp hV (hg i))))) -
              ⟪u,w⟫_ℂ • newtonSpinProduct k (newton_indicator_amp hV hf)‖ ≤
              C * (‖y‖/r + ‖u - W 0 u‖) * ‖w‖ := by
  let B := (k:ℝ) * (1+A+Real.sqrt (1+trialAnnularEnergyBudget j a))^k * (1+γ⁻¹)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨B + A^k, by positivity, ?_⟩
  intro H S r hr f hf hfA v y hy κ instκ p hp d u hu ι instι g hg c W w
  let F := S.fock h
  let b := (r:ℂ) • newtonSpinProduct 1 (newton_indicator_amp hV hf)
  let δ := (1+γ⁻¹)*‖y‖
  let z := newtonSpinProduct k (newton_indicator_amp hV hf)
  let E := ‖y‖/r + ‖u - W 0 u‖
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hTest := newton_output_window F hV j a hr₀ k g hg hf c hA
    (by simpa only [pow_one] using hfA 1) hδ u (fun l c' =>
      newton_shift_creation F hV j a r p hp d hu b hδ
        (fun g' hg' c'' => newton_one_out S hh hV hγ hActive hy f hf r g' hg' c'') l g hg c')
  have hRate :
      (k:ℝ) * (1+A+Real.sqrt (1+trialAnnularEnergyBudget j a))^k * δ/r ≤ B*E := by
    rw [show (k:ℝ) * (1+A+Real.sqrt (1+trialAnnularEnergyBudget j a))^k * δ/r =
      B*(‖y‖/r) by dsimp only [δ,B]; ring]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hB
  have hCut : ‖⟪u,W 0 w⟫_ℂ • z - ⟪u,w⟫_ℂ • z‖ ≤ A^k * E * ‖w‖ := by
    have hAdj : IsSelfAdjoint (W 0) := newtonCountWindow_selfAdjoint _ _ _ _ _ _
    rw [← sub_smul, ← (W 0).adjoint_inner_left, hAdj.adjoint_eq, ← inner_sub_left, norm_smul]
    have hLoss : ‖W 0 u - u‖ ≤ E := by
      rw [norm_sub_rev]
      exact le_add_of_nonneg_left (div_nonneg (norm_nonneg _) hr₀.le)
    rw [mul_assoc (A^k), mul_comm (A^k)]
    exact mul_le_mul ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      hLoss (norm_nonneg w))) (hfA k) (norm_nonneg _) (by dsimp only [E]; positivity)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (⟪u,W 0 w⟫_ℂ • z) _).trans ?_
  rw [add_mul, add_mul]
  exact add_le_add (hTest.trans (mul_le_mul_of_nonneg_right hRate (norm_nonneg w))) hCut

end QG.Scalar.Fields
