import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseSteps

/-! Agreement to every inverse power preserves the signed step bounds. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

set_option autoImplicit false

/-- Rapid errors at the centre and the two signed dates preserve both
one-sided bounds and the symmetric second difference. -/
theorem ResponseSteps.of_rapid {X : Type*} [NormedAddCommGroup X] {s : ResponseScale}
    {k : ℕ} {u v w u' v' w' : ℕ → X} (h : ResponseSteps s k u v w)
    (hu : ∀ p > (0 : ℝ), ∀ᶠ n in atTop, ‖u' n - u n‖ ≤ (s.L n)^(-p))
    (hv : ∀ p > (0 : ℝ), ∀ᶠ n in atTop, ‖v' n - v n‖ ≤ (s.L n)^(-p))
    (hw : ∀ p > (0 : ℝ), ∀ᶠ n in atTop, ‖w' n - w n‖ ≤ (s.L n)^(-p)) :
    ResponseSteps s k u' v' w' := by
  intro ε hε
  let q : ℝ := 2*(k : ℝ)+1
  have hq : 0 < q := by dsimp only [q]; positivity
  filter_upwards [h (ε/2) (half_pos hε), hu q hq, hv q hq, hw q hq, s.range,
    ((tendsto_rpow_atTop (half_pos hε)).comp s.large).eventually_ge_atTop 4]
    with n hn hu hv hw hr hLarge
  let l := s.L n
  let a := (l^k)⁻¹ * s.R n
  let e := l^(-q)
  have hl : 1 ≤ l := hr.1.trans hr.2
  have hl₀ := zero_lt_one.trans_le hl
  have hInv : 0 ≤ (l^k)⁻¹ := inv_nonneg.mpr (pow_nonneg hl₀.le _)
  have hA : (l^k)⁻¹ ≤ a := le_mul_of_one_le_right hInv hr.1
  have ha₀ := hInv.trans hA
  have he₁ : e ≤ a := calc
    _ ≤ l^(-(k : ℝ)) := Real.rpow_le_rpow_of_exponent_le hl
      (by dsimp only [q]; linarith only [Nat.cast_nonneg (α := ℝ) k])
    _ = (l^k)⁻¹ := by rw [Real.rpow_neg hl₀.le, Real.rpow_natCast]
    _ ≤ _ := hA
  have he₂ : e ≤ a^2 := calc
    _ ≤ l^(-(k : ℝ)*(2 : ℕ)) := Real.rpow_le_rpow_of_exponent_le hl (by
      dsimp only [q]
      norm_num
      linarith)
    _ = ((l^k)⁻¹)^2 := by
      rw [Real.rpow_mul_natCast hl₀.le, Real.rpow_neg hl₀.le, Real.rpow_natCast]
    _ ≤ _ := pow_le_pow_left₀ hInv hA 2
  have hAbsorb : l^(ε/2) + 4 ≤ l^ε := calc
    _ ≤ l^(ε/2) + l^(ε/2) := add_le_add_right hLarge _
    _ = 2*l^(ε/2) := by ring
    _ ≤ l^(ε/2)*l^(ε/2) := mul_le_mul_of_nonneg_right
      ((by norm_num : (2 : ℝ) ≤ 4).trans hLarge) (Real.rpow_nonneg hl₀.le _)
    _ = _ := by rw [← Real.rpow_add hl₀, add_halves]
  have hFinish {b : ℝ} (hb : 0 ≤ b) (he : e ≤ b) : l^(ε/2)*b + 4*e ≤ l^ε*b := calc
    _ ≤ l^(ε/2)*b + 4*b := add_le_add_right (mul_le_mul_of_nonneg_left he (by norm_num)) _
    _ = (l^(ε/2)+4)*b := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hAbsorb hb
  have hError {r r' : X} (hNear : ‖r' - r‖ ≤ e) :
      ‖(r' - u' n) - (r - u n)‖ ≤ 2*e := calc
    _ = ‖(r' - r) - (u' n - u n)‖ := by congr 1; abel
    _ ≤ ‖r' - r‖ + ‖u' n - u n‖ := norm_sub_le _ _
    _ ≤ 2*e := (add_le_add hNear hu).trans_eq (two_mul e).symm
  have hV := hError hv
  have hW := hError hw
  change ‖v n - u n‖ ≤ l^(ε/2)*a ∧ ‖w n - u n‖ ≤ l^(ε/2)*a ∧
    ‖(v n - u n) + (w n - u n)‖ ≤ l^(ε/2)*a^2 at hn
  have hFirst {r r' : X} (hStep : ‖r‖ ≤ l^(ε/2)*a) (hDiff : ‖r' - r‖ ≤ 2*e) :
      ‖r'‖ ≤ l^ε*a :=
    (norm_le_norm_add_norm_sub' r' r).trans
      ((add_le_add hStep (hDiff.trans
        (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hl₀.le (-q))))).trans
        (hFinish ha₀ he₁))
  refine ⟨hFirst hn.1 hV, hFirst hn.2.1 hW, ?_⟩
  let v₀ := v n - u n
  let v₁ := v' n - u' n
  let w₀ := w n - u n
  let w₁ := w' n - u' n
  have hSum : ‖(v₁+w₁) - (v₀+w₀)‖ ≤ 4*e := calc
    _ = ‖(v₁-v₀) + (w₁-w₀)‖ := by congr 1; abel
    _ ≤ ‖v₁-v₀‖ + ‖w₁-w₀‖ := norm_add_le _ _
    _ ≤ 2*e + 2*e := add_le_add hV hW
    _ = _ := by ring
  exact (norm_le_norm_add_norm_sub' (v₁+w₁) (v₀+w₀)).trans
    ((add_le_add hn.2.2 hSum).trans (hFinish (sq_nonneg a) he₂))

end QG.Scalar.Fields
