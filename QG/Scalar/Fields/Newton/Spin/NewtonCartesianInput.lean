import QG.Scalar.Fields.Newton.Spin.NewtonInputWindow
import QG.Scalar.Fields.Newton.Spin.NewtonOneDisplaced
import QG.Spectral.Powers

/-! The incoming tensor comparison with the full displaced vector. -/

noncomputable section

open MeasureTheory
open scoped TensorProduct

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering QG.Spectral

set_option autoImplicit false

/-- The first free energy graph controls the incoming tensor at each fixed
degree, together with the tail of the count window at offset zero. -/
theorem newton_cartesian_input {h : ℝ} (hh : 0 < h)
    {V : Set Space3} (hV : MeasurableSet V) {γ : ℝ} (hγ : 0 < γ)
    (hActive : ∀ p ∈ V, γ ≤ h * ‖p‖) (j : ℕ) (a : ℝ) (k : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C ≥ (0 : ℝ), ∀ {H : Hilbert} (S : Sectors H) {r : ℝ}, 1 ≤ r →
      ∀ {f : Amp} (hf : Amplitude f),
        (∀ l, ‖newtonSpinProduct l (newton_indicator_amp hV hf)‖ ≤ A ^ l) →
        ∀ {v y : H.E}, Graph ((S.fock h).energy.power 1) v y →
        ∀ {ι : Type} [Fintype ι] (p : ι → Amp) (hp : ∀ i, Amplitude (p i)) (d : ι → ℂ),
          let u := S.displacement (r • f) v
          u = (∑ i, d i • S.expVec (p i)) →
          ‖(∑ i, d i • ((((r : ℂ) ^ k)⁻¹ • newtonSpinProduct k (newton_indicator_amp hV (hp i))) ⊗ₜ[ℂ]
              newtonCountWindow (S.fock h) hV j a r k (S.expVec (p i)))) -
            newtonSpinProduct k (newton_indicator_amp hV hf) ⊗ₜ[ℂ] u‖ ≤
              C * (‖y‖ / r + ‖u - newtonCountWindow (S.fock h) hV j a r 0 u‖) := by
  classical
  obtain ⟨K, hK, hOffset⟩ := newtonCountWindow_sub_norm_le
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  let B := (k : ℝ) * (1 + A + Real.sqrt (1 + trialAnnularEnergyBudget j a)) ^ k * (1 + γ⁻¹)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let C := B + A ^ k * (K * (k : ℝ) + 1)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro H S r hr f hf hfA v y hy ι inst p hp d u hu
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  let F := S.fock h
  let W := newtonCountWindow F hV j a r
  let φ := newtonSpinProduct k (newton_indicator_amp hV hf)
  let P := ∑ i, d i • ((((r : ℂ) ^ k)⁻¹ • newtonSpinProduct k (newton_indicator_amp hV (hp i))) ⊗ₜ[ℂ]
    W k (S.expVec (p i)))
  let δ := (1 + γ⁻¹) * ‖y‖
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hFirst := newton_one_in S hh hV hγ hActive hy f hf r p hp d hu
  have hWindow := newton_input_window F hV j a hr₀ (le_refl k) p hp hf d hA
    (by simpa only [pow_one] using hfA 1) hδ hFirst
  have hTensor : ‖P - φ ⊗ₜ[ℂ] W k u‖ ≤ B * (‖y‖ / r) := by
    have hEq : B * (‖y‖ / r) =
        (k : ℝ) * (1 + A + Real.sqrt (1 + trialAnnularEnergyBudget j a)) ^ k * δ / r := by
      dsimp only [B, δ]
      ring
    rw [hEq]
    rw [hu]
    exact hWindow
  have hInputNorm : ‖u‖ ≤ ‖y‖ := by
    change ‖S.displacement (r • f) v‖ ≤ ‖y‖
    rw [LinearIsometryEquiv.norm_map]
    exact powerExpansive (S.energyScale hh).nonnegative zero_le_one hy
  have hShift : ‖W k u - W 0 u‖ ≤ K * (k : ℝ) * (‖y‖ / r) := by
    change ‖(W k - W 0) u‖ ≤ _
    have hScale : ‖y‖ / r ^ 2 ≤ ‖y‖ / r := by
      apply div_le_div_of_nonneg_left (norm_nonneg _) hr₀
      rw [pow_two]
      exact le_mul_of_one_le_right hr₀.le hr
    calc
      _ ≤ ‖W k - W 0‖ * ‖u‖ := (W k - W 0).le_opNorm u
      _ ≤ (K * (k : ℝ) / r ^ 2) * ‖y‖ :=
        mul_le_mul (hOffset F hV j a r hr₀ k) hInputNorm (norm_nonneg _) (by positivity)
      _ = K * (k : ℝ) * (‖y‖ / r ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hScale (by positivity)
  let E := ‖y‖ / r + ‖u - W 0 u‖
  have hGraph : ‖y‖ / r ≤ E := le_add_of_nonneg_right (norm_nonneg _)
  have hCount : ‖W k u - u‖ ≤ (K * (k : ℝ) + 1) * E := by
    have hTail : ‖W 0 u - u‖ ≤ E := by
      rw [norm_sub_rev]
      exact le_add_of_nonneg_left (div_nonneg (norm_nonneg _) hr₀.le)
    calc
      _ ≤ ‖W k u - W 0 u‖ + ‖W 0 u - u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (K * (k : ℝ)) * E + E :=
        add_le_add (hShift.trans (mul_le_mul_of_nonneg_left hGraph (by positivity))) hTail
      _ = _ := by ring
  have hCentre : ‖φ ⊗ₜ[ℂ] W k u - φ ⊗ₜ[ℂ] u‖ ≤ A ^ k * ((K * (k : ℝ) + 1) * E) := by
    rw [← TensorProduct.tmul_sub, TensorProduct.norm_tmul]
    exact mul_le_mul (hfA k) hCount (norm_nonneg _) (pow_nonneg hA _)
  change ‖P - φ ⊗ₜ[ℂ] u‖ ≤ C * E
  calc
    _ ≤ ‖P - φ ⊗ₜ[ℂ] W k u‖ + ‖φ ⊗ₜ[ℂ] W k u - φ ⊗ₜ[ℂ] u‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ B * E + A ^ k * ((K * (k : ℝ) + 1) * E) :=
      add_le_add (hTensor.trans (mul_le_mul_of_nonneg_left hGraph hB)) hCentre
    _ = _ := by dsimp only [C]; ring

end QG.Scalar.Fields
