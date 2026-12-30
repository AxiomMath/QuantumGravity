import QG.Scalar.Scattering.Collision.Angular.ChargeDeflectionSeries

/-! Weighted angular-series remainders after removing the first term. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private angularPower_sub_control angularPower_weight_control
  from QG.Scalar.Scattering.Collision.Angular.ChargeDeflectionSeries

/-- The terms of the ordered exponential starting at quadratic order. -/
def angularBornRemainder (B : AngularKernel) : AngularKernel :=
  fun v u i j => angularSeries B v u i j - Complex.I * B v u i j

private def angularTerm (B : AngularKernel) (v u : Angle) (i j : Hel) (n : ℕ) : ℂ :=
  Complex.I ^ (n + 1) * angularPower B n v u i j / (n + 1).factorial

private theorem angularTerm_summable {B : AngularKernel} {R : ℝ}
    (h : ∀ v u i j, ‖B v u i j‖ ≤ R) (v u : Angle) (i j : Hel) :
    Summable (angularTerm B v u i j) :=
  (summable_norm_angularSeries ⟨R, h⟩ v u i j).of_norm

private theorem angularBornRemainder_eq_tsum {B : AngularKernel} {R : ℝ}
    (h : ∀ v u i j, ‖B v u i j‖ ≤ R) (v u : Angle) (i j : Hel) :
    angularBornRemainder B v u i j = ∑' n : ℕ, angularTerm B v u i j (n + 1) := by
  change (∑' n, angularTerm B v u i j n) - _ = _
  rw [(angularTerm_summable h v u i j).tsum_eq_zero_add]
  simp [angularTerm, angularPower]

private theorem weighted_angular_tail_le {a : ℕ → ℂ} {w C X : ℝ} (hw : 0 ≤ w)
    (hterm : ∀ n : ℕ, w * ‖a n‖ ≤ C * (X ^ (n + 1) / (n + 1).factorial)) :
    w * ‖∑' n, a n‖ ≤ C * (Real.exp X - 1) := by
  let m (n : ℕ) := C * (X ^ n / n.factorial)
  have hs : HasSum m (C * Real.exp X) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp X).mul_left C
  have ht : HasSum (fun n => m (n + 1)) (C * (Real.exp X - 1)) := by
    have hsum := ((summable_nat_add_iff 1).2 hs.summable).hasSum
    convert hsum using 1
    calc
      _ = (∑' n, m n) - m 0 := by rw [hs.tsum_eq]; simp [m]; ring
      _ = _ := by rw [hs.summable.tsum_eq_zero_add]; simp
  rw [← Real.norm_of_nonneg hw, ← Complex.norm_real, ← norm_mul, ← tsum_mul_left]
  refine tsum_of_norm_bounded ht fun n => ?_
  simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw] using hterm n

/-- Under two-sided Schur control, the weighted nonlinear angular remainder
costs an additional factor `exp (36*S) - 1`. -/
theorem angularBornRemainder_weight_le {B : AngularKernel} {R S W : ℝ}
    (hB : AngularEntryControl B R S W) (hS : 0 ≤ S) (hW : 0 ≤ W)
    (v u : Angle) (i j : Hel) :
    (1 - ⟪v.val, u.val⟫_ℝ) * ‖angularBornRemainder B v u i j‖ ≤
      W * (Real.exp (36 * S) - 1) := by
  rw [angularBornRemainder_eq_tsum hB.entry]
  have hw := (angularWeight_bounds v u).1
  refine weighted_angular_tail_le hw fun n => ?_
  let k := n + 1
  change _ * ‖angularTerm B v u i j k‖ ≤ W * ((36 * S) ^ k / (k.factorial : ℝ))
  simp only [angularTerm, norm_div, norm_mul, norm_pow, Complex.norm_I, one_pow,
    one_mul, Complex.norm_natCast, ← mul_div_assoc]
  have hf : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ k)
  exact div_le_div₀ (by positivity) (angularPower_weight_control hB hS hW k v u i j)
    (by positivity) hf

/-- The difference of two nonlinear remainders pays the size of the
generator difference and the same extra small Schur factor. -/
theorem angularBornRemainder_sub_weight_le {B D : AngularKernel} {R S W δ : ℝ}
    (hB : AngularEntryControl B R S W) (hD : AngularEntryControl D R S W)
    (hΔ : AngularEntryControl (angularSub B D) (R * δ) (S * δ) (W * δ))
    (hS : 0 ≤ S) (hW : 0 ≤ W) (hδ : 0 ≤ δ) (v u : Angle) (i j : Hel) :
    (1 - ⟪v.val, u.val⟫_ℝ) * ‖angularBornRemainder B v u i j - angularBornRemainder D v u i j‖ ≤
      (W * δ) * (Real.exp (36 * S) - 1) := by
  rw [angularBornRemainder_eq_tsum hB.entry, angularBornRemainder_eq_tsum hD.entry,
    ← ((summable_nat_add_iff 1).2 (angularTerm_summable hB.entry v u i j)).tsum_sub
      ((summable_nat_add_iff 1).2 (angularTerm_summable hD.entry v u i j))]
  have hw := (angularWeight_bounds v u).1
  refine weighted_angular_tail_le hw fun n => ?_
  let k := n + 1
  have hterm :
      angularTerm B v u i j k - angularTerm D v u i j k =
        Complex.I ^ (k+1) * angularSub (angularPower B k) (angularPower D k) v u i j /
          (k+1).factorial := by
    dsimp only [angularTerm, angularSub]
    ring
  change _ * ‖angularTerm B v u i j k - angularTerm D v u i j k‖ ≤
    (W * δ) * ((36 * S) ^ k / (k.factorial : ℝ))
  rw [hterm]
  simp only [norm_div, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
    Complex.norm_natCast, ← mul_div_assoc]
  have hf : ((k+1).factorial : ℝ) = (k+1 : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hn : 0 < (k : ℝ) + 1 := by positivity
  have hfac : 0 < (k.factorial : ℝ) := by positivity
  refine (div_le_div_of_nonneg_right
    ((angularPower_sub_control hB hD hΔ hS hW hδ k).2 v u i j) (by positivity)).trans_eq ?_
  rw [hf]
  field_simp [hn.ne', hfac.ne']

end QG.Scalar.Scattering
