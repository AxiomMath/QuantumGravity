import QG.Scalar.Fields.Newton.Spin.NewtonEdgeMass
import QG.Scalar.Fields.Newton.Spin.NewtonShellStrong
import QG.Scalar.Fields.Newton.Spin.NewtonWickCost

/-! The lower-edge scalar stays inside the polynomial's Taylor interval. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry Scattering Canonical.CellRegion
open private validStage from QG.Scalar.Fields.Newton.Spin.NewtonWickCost

set_option autoImplicit false
set_option maxRecDepth 8192

/-- At a valid stage the raw Taylor symbol is exactly the real center integral. -/
theorem newton_wick_mass (c : Constants) (a : ℝ) (b ℓ : ℕ → ℝ) {j : ℕ} (hj : 3 ≤ j)
    (hb : 0 < b j) (hbj : b j ≤ (j:ℝ)^18) (hℓ : 1 ≤ ℓ j) {q : ℝ} (hq : 1 ≤ q)
    {f : Amp} (hf : Amplitude f) (hy : X 2 (toEnergy c f)) :
    (newtonWickValues c a b ℓ j f q).1 =
      trialEinsteinCenterMass (newtonEdgeOperators c trialProfiles j hj hq (ℓ j)
        (zero_lt_one.trans_le hℓ)) c (j^4-2) (trialOrderedStageBeta a j) (trialStrongPoint hy) := by
  have hℓ₀ := zero_lt_one.trans_le hℓ
  have hv : validStage b ℓ j ∧ 1 ≤ q ∧ Amplitude f := ⟨⟨hj,hb,hbj,hℓ₀⟩,hq,hf⟩
  simp only [newtonWickValues, dite_eq_left hv, newtonEdgeValue,
    newton_edge_mass c trialProfiles j hj hq (ℓ j) hℓ₀ a hℓ hf hy, Complex.ofReal_re]

private theorem edge_budget (c : Constants) :
    ∃ D > (0:ℝ), ∀ {a b₀ : ℝ}, 0 < a → D * Real.sqrt a ≤ min 1 b₀ →
      ∀ (b ℓ : ℕ → ℝ) (j : ℕ), 1 ≤ ℓ j → ∀ {q : ℝ} {f : Amp}, Amplitude f →
        X 2 (toEnergy c f) → xNorm 2 (toEnergy c f) ≤ 3 * Real.sqrt (c.mass*a) →
          |(newtonWickValues c a b ℓ j f q).1| ≤ (b₀*a^3)/2 := by
  obtain ⟨K,r,C,hK,hr,hC,hMass⟩ := newton_edge_operators c
  let A := 1 + 3 * Real.sqrt c.mass
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hA₀ := zero_lt_one.trans_le hA
  have hK₀ := zero_lt_one.trans_le hK
  let D := max (K*A/r) (2*C*A^7)
  have hD : 0 < D := (show 0 < K*A/r by positivity).trans_le (le_max_left _ _)
  refine ⟨D,hD,?_⟩
  intro a b₀ ha hSmall b ℓ j hℓ q f hf hy hY
  have h₁ := hSmall.trans (min_le_left _ _)
  have h₂ := hSmall.trans (min_le_right _ _)
  have hb₀ : 0 < b₀ := (mul_pos hD (Real.sqrt_pos.mpr ha)).trans_le h₂
  by_cases hv : validStage b ℓ j ∧ 1 ≤ q ∧ Amplitude f
  · rw [newton_wick_mass c a b ℓ hv.1.1 hv.1.2.1 hv.1.2.2.1 hℓ hv.2.1 hf hy]
    let t := A * Real.sqrt a
    have ht : K*t ≤ r := by
      have h := (mul_le_mul_of_nonneg_right (le_max_left (K*A/r) (2*C*A^7))
        (Real.sqrt_nonneg a)).trans h₁
      rw [div_mul_eq_mul_div, div_le_iff₀ hr, one_mul, mul_assoc] at h
      exact h
    have hβ : 0 ≤ trialOrderedStageBeta a j := by unfold trialOrderedStageBeta; positivity
    have hβt : trialOrderedStageBeta a j ≤ t := by
      have hexp : Real.exp (-(j:ℝ)/2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num))
      exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) hexp).trans
        (le_mul_of_one_le_left (Real.sqrt_nonneg _) hA)
    have hx : ‖trialStrongPoint hy‖ ≤ t := by
      have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
      refine (coordinates_norm_le_xNorm hy).trans (hY.trans ?_)
      rw [Real.sqrt_mul hm.le, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.sqrt_nonneg _)
    refine ((hMass trialProfiles j hv.1.1 hv.2.1 (ℓ j) hv.1.2.2.2 hℓ (j^4-2)
      (trialOrderedStageBeta a j)).2 _ hβ hβt ht hx).trans ?_
    have hC' := (mul_le_mul_of_nonneg_right (le_max_right (K*A/r) (2*C*A^7))
      (Real.sqrt_nonneg a)).trans h₂
    have h6 : Real.sqrt a ^ 6 = a^3 := by
      rw [show (6:ℕ) = 2*3 by decide, pow_mul, Real.sq_sqrt ha.le]
    calc
      C*t^7 = 2*C*A^7 * Real.sqrt a * a^3 / 2 := by rw [← h6]; dsimp only [t]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC' (by positivity)) (by norm_num)
  · rw [newtonWickValues, dite_eq_right hv]
    change |(0:ℝ)| ≤ _
    rw [abs_zero]
    positivity

/-- This cap depends only on the physical constants. It can be supplied
to the controlled selection before choosing the region, widths or clock. -/
def newtonTaylorBudget (c : Constants) : ℝ := (edge_budget c).choose

theorem newtonTaylorBudget_pos (c : Constants) : 0 < newtonTaylorBudget c :=
  (edge_budget c).choose_spec.1

/-- Uniformly over the active mass support the Taylor interval has a factor
of two to spare, including the bias guard at every selected stage. -/
theorem newton_wick_margin {c : Constants} {a b₀ L r : ℝ} (ha : 0 < a)
    (hSmall : newtonTaylorBudget c * Real.sqrt a ≤ min 1 b₀)
    (b ℓ : ℕ → ℝ) (j : ℕ) (hℓ : 1 ≤ ℓ j) (hL : 0 < L) (hr : 0 < r)
    {f : Amp} (hf : Amplitude f) (hy : X 2 (toEnergy c f))
    (hY : xNorm 2 (toEnergy c f) ≤ Real.sqrt (c.mass*a)/4)
    (hMass : movingOrderedWaitTaylorMassProfile c a (L/r * normAmp (toEnergy c f)^2) ≠ 0)
    (q : ℝ) :
    |(newtonWickValues c a b ℓ j (newtonShellLabel f L r) q).1| ≤ (b₀*a^3)/2 := by
  obtain ⟨hz,hZ⟩ := newton_shell_strong ha hL hr hf hy hY hMass
  exact (edge_budget c).choose_spec.2 ha hSmall b ℓ j hℓ
    (line_valid (dilate_valid (div_pos hL hr) hf) _) hz hZ

end QG.Scalar.Fields
