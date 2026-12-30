import QG.Scalar.Fields.Energy.Contact.RelativeEntryEnergy

/-! Relative entrance energy above the tiny-strength interval. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Recognition Fields

set_option autoImplicit false

/-- Above the tiny-strength cutoff, the factor `L*b` absorbs a
subpower RMS price uniformly along the sequence. -/
theorem relative_above_tiny {c : Constants} {x : Realized c}
    {L b E a A : ℕ → ℝ} {v : ℕ → x.H.E} {η : ℝ} (hη : 0 < η)
    (hL : Tendsto L atTop atTop) (hb : ∀ n, 0 < b n)
    (hE : ∀ n, (b n)^2/2 ≤ E n) (hv : ∀ n, ‖v n‖ = 1)
    (hA : subpower atTop L A 0)
    (ha : ∀ δ > (0 : ℝ), ∀ᶠ n in atTop, (L n)^(η-1) < b n →
      |a n - E n| ≤ δ * (b n)^2)
    (hRms : ∀ᶠ n in atTop, (L n)^(η-1) < b n → ∃ y,
      Graph x.D.energy.operator (v n) y ∧ ‖y - (L n * a n) • v n‖ ≤ A n * b n) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, (L n)^(η-1) < b n →
      |rawMean x.D.energy (v n) / (L n * E n) - 1| < ε := by
  intro ε hε
  let δ := ε/4
  have hδ : 0 < δ := div_pos hε (by norm_num)
  have hη₂ : 0 < η/2 := div_pos hη (by norm_num)
  have hDecay : Tendsto (fun n => (L n)^(-(η/2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hη₂).comp hL
  filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hA (η/2) hη₂, ha δ hδ, hRms,
    hDecay.eventually_lt_const hδ] with n hL₁ hPrice hFit hGraph hSmall
  intro hAbove
  have hL₀ := zero_lt_one.trans_le hL₁
  have hBn := hb n
  have hEn : 0 < E n := (div_pos (sq_pos_of_pos hBn) (by norm_num)).trans_le (hE n)
  have hAbs : A n ≤ (L n)^(η/2) := (le_abs_self _).trans (by simpa only [zero_add] using hPrice)
  have hStrength : (L n)^η < L n * b n := by
    calc
      _ = (L n)^(1 : ℝ) * (L n)^(η-1) := by
        rw [← Real.rpow_add hL₀, show 1 + (η-1) = η by ring]
      _ = L n * (L n)^(η-1) := by rw [Real.rpow_one]
      _ < _ := mul_lt_mul_of_pos_left hAbove hL₀
  have hCost : A n * b n < L n * (δ * (b n)^2) := by
    calc
      _ ≤ (L n)^(η/2) * b n := mul_le_mul_of_nonneg_right hAbs hBn.le
      _ = (L n)^(-(η/2)) * ((L n)^η * b n) := by
        rw [← mul_assoc, ← Real.rpow_add hL₀, show -(η/2) + η = η/2 by ring]
      _ < δ * ((L n)^η * b n) := mul_lt_mul_of_pos_right hSmall
        (mul_pos (Real.rpow_pos_of_pos hL₀ _) hBn)
      _ ≤ δ * ((L n * b n) * b n) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hStrength.le hBn.le) hδ.le
      _ = _ := by ring
  obtain ⟨y, hy, hyN⟩ := hGraph hAbove
  have hShift : ‖(L n * a n) • v n - (L n * E n) • v n‖ ≤ L n * (δ * (b n)^2) := by
    rw [← sub_smul, ← mul_sub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hL₀,
      hv n, mul_one]
    exact mul_le_mul_of_nonneg_left (hFit hAbove) hL₀.le
  have hTrue : rms x.D.energy (v n) (L n * E n) (L n * (ε * E n)) := by
    refine ⟨y, hy, ?_⟩
    calc
      _ = ‖(y - (L n * a n) • v n) + ((L n * a n) • v n - (L n * E n) • v n)‖ := by
        rw [sub_add_sub_cancel]
      _ ≤ ‖y - (L n * a n) • v n‖ + ‖(L n * a n) • v n - (L n * E n) • v n‖ :=
        norm_add_le _ _
      _ < L n * (δ * (b n)^2) + L n * (δ * (b n)^2) :=
        add_lt_add_of_lt_of_le (hyN.trans_lt hCost) hShift
      _ = L n * (ε * ((b n)^2/2)) := by dsimp only [δ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hE n) hε.le) hL₀.le
  exact (entry_relative_of_rms (hv n) hL₀ hEn hTrue).2

end QG.Scalar.Dynamics.Einstein
