import QG.Scalar.Scattering.Collision.Generators.SolvedChargeMoments
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Bounds for the logarithmic derivatives of the solved Stieltjes moments. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private charge_hStar_pos from QG.Scalar.Scattering.Collision.Angular.ChargeFixedPoint
open private chargeResolventMoment hasDerivAt_chargeResolventMoment
  contDiffOn_chargeResolventMoment integrable_chargeResolventMoment
  from QG.Scalar.Scattering.Collision.Generators.SolvedChargeMoments

private def chargeLogMoment (p : ℝ → ℝ) (j n : ℕ) (x : ℝ) : ℝ :=
  (Real.exp x)^(j+n) * chargeResolventMoment p n (Real.exp x)

private theorem contDiff_chargeLogMoment (p : ℝ → ℝ) (hp : Measurable p)
    (hInt : ∀ z > 0, IntegrableOn (fun t => p t / (t+z/hStar)) (Ioi 0))
    (j n k : ℕ) : ContDiff ℝ k (chargeLogMoment p j n) := by
  have h := (contDiffOn_chargeResolventMoment p hp hInt k n).comp_contDiff
    (Real.contDiff_exp.of_le le_top) (fun x => Real.exp_pos x)
  exact (Real.contDiff_exp.of_le le_top |>.pow _).mul h

private theorem hasDerivAt_chargeLogMoment (p : ℝ → ℝ) (hp : Measurable p)
    (hInt : ∀ z > 0, IntegrableOn (fun t => p t / (t+z/hStar)) (Ioi 0))
    (j n : ℕ) (x : ℝ) :
    HasDerivAt (chargeLogMoment p j n)
      ((j+n : ℝ) * chargeLogMoment p j n x -
        ((n+1 : ℝ)/hStar) * chargeLogMoment p j (n+1) x) x := by
  let z := Real.exp x
  have hz : 0 < z := Real.exp_pos _
  have hM := (hasDerivAt_chargeResolventMoment p hp hInt n hz).comp x (Real.hasDerivAt_exp x)
  have hE : HasDerivAt (fun x => (Real.exp x)^(j+n)) ((j+n : ℝ)*z^(j+n)) x := by
    convert (Real.hasDerivAt_exp x).pow (j+n) using 1
    change _ = ((j+n : ℕ) : ℝ)*z^(j+n-1)*z
    have he : z^(j+n-1)*z = z^(j+n) ∨ j+n = 0 := by
      by_cases h : j+n = 0
      · exact Or.inr h
      · exact Or.inl (by rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero h)])
    rcases he with he | he
    · rw [Nat.cast_add, mul_assoc, he]
    · have hj : j = 0 := by omega
      have hn : n = 0 := by omega
      simp [hj,hn]
  convert hE.mul hM using 1
  · rfl
  · change _ = (j+n : ℝ)*z^(j+n)*chargeResolventMoment p n z +
      z^(j+n)*((-(n+1 : ℝ)/hStar * chargeResolventMoment p (n+1) z)*z)
    simp only [chargeLogMoment, ← Nat.add_assoc, pow_succ, z]
    ring

private theorem chargeLogMoment_nonneg (p : ℝ → ℝ) (h : ∀ t > 0, 0 ≤ p t)
    (j n : ℕ) (x : ℝ) : 0 ≤ chargeLogMoment p j n x := by
  apply mul_nonneg (by positivity)
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact div_nonneg (h t ht)
    (pow_nonneg (add_nonneg (le_of_lt ht) (div_nonneg (Real.exp_pos x).le charge_hStar_pos.le)) _)

private theorem chargeLogMoment_le (p : ℝ → ℝ) (hp : Measurable p)
    (h : ∀ t > 0, 0 ≤ p t)
    (hInt : ∀ z > 0, IntegrableOn (fun t => p t / (t+z/hStar)) (Ioi 0))
    (j n : ℕ) (x : ℝ) :
    chargeLogMoment p j n x ≤ hStar^n * chargeLogMoment p j 0 x := by
  let z := Real.exp x
  have hz : 0 < z := Real.exp_pos _
  change z^(j+n) * chargeResolventMoment p n z ≤ hStar^n * (z^(j+0) * chargeResolventMoment p 0 z)
  rw [pow_add, Nat.add_zero, mul_assoc, mul_left_comm (hStar^n) (z^j)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hz.le _)
  unfold chargeResolventMoment
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono_ae ((integrable_chargeResolventMoment p hp n hz (hInt z hz)).const_mul _)
    (by simpa only [zero_add, pow_one] using (hInt z hz).const_mul (hStar^n)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  let d := t+z/hStar
  have hd : 0 < d := add_pos ht (div_pos hz charge_hStar_pos)
  change z^n * (p t / d^(n+1)) ≤ hStar^n * (p t / d^(0+1))
  have hdiv : z/d ≤ hStar := by
    apply (div_le_iff₀ hd).mpr
    dsimp only [d]
    rw [mul_add, mul_div_cancel₀ z charge_hStar_pos.ne']
    exact le_add_of_nonneg_left (mul_nonneg charge_hStar_pos.le ht.le)
  calc
    _ = (z/d)^n * (p t/d) := by rw [pow_succ, div_pow]; ring
    _ ≤ hStar^n * (p t/d) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg hz.le hd.le) hdiv n) (div_nonneg (h t ht) hd.le)
    _ = _ := by simp

/-- All logarithmic derivatives are controlled by the positive order-zero
moment of the same Stieltjes density. The two applications use `j = 0`
for the charge and `j = 1` for the divided charge. -/
private theorem exists_bound_iteratedDeriv_chargeLogMoment (p : ℝ → ℝ) (hp : Measurable p)
    (h : ∀ t > 0, 0 ≤ p t)
    (hInt : ∀ z > 0, IntegrableOn (fun t => p t / (t+z/hStar)) (Ioi 0))
    (j k n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ x,
      |iteratedDeriv k (chargeLogMoment p j n) x| ≤ C * chargeLogMoment p j 0 x := by
  induction k generalizing n with
  | zero =>
    refine ⟨hStar^n, pow_nonneg charge_hStar_pos.le _, fun x => ?_⟩
    simp only [iteratedDeriv_zero, abs_of_nonneg (chargeLogMoment_nonneg p h j n x)]
    exact chargeLogMoment_le p hp h hInt j n x
  | succ k ih =>
    obtain ⟨C,hC,hC'⟩ := ih n
    obtain ⟨B,hB,hB'⟩ := ih (n+1)
    let a : ℝ := j+n
    let b : ℝ := (n+1 : ℝ)/hStar
    have ha : 0 ≤ a := by dsimp only [a]; positivity
    have hb : 0 ≤ b := by dsimp only [b]; positivity [charge_hStar_pos]
    refine ⟨a*C+b*B, by positivity, ?_⟩
    intro x
    have hDeriv : deriv (chargeLogMoment p j n) =
        ((fun x => a * chargeLogMoment p j n x) - (fun x => b * chargeLogMoment p j (n+1) x)) :=
      funext fun x => (hasDerivAt_chargeLogMoment p hp hInt j n x).deriv
    have hF := (contDiff_const (c := a)).mul (contDiff_chargeLogMoment p hp hInt j n k) |>.contDiffAt (x := x)
    have hG := (contDiff_const (c := b)).mul (contDiff_chargeLogMoment p hp hInt j (n+1) k) |>.contDiffAt (x := x)
    rw [iteratedDeriv_succ', hDeriv, iteratedDeriv_sub (f := fun y => a*chargeLogMoment p j n y)
      (g := fun y => b*chargeLogMoment p j (n+1) y) hF hG]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    calc
      _ ≤ |a * iteratedDeriv k (chargeLogMoment p j n) x| +
          |b * iteratedDeriv k (chargeLogMoment p j (n+1)) x| := by
            simpa [sub_eq_add_neg] using abs_add_le (a * iteratedDeriv k (chargeLogMoment p j n) x)
              (-(b * iteratedDeriv k (chargeLogMoment p j (n+1)) x))
      _ ≤ a * (C * chargeLogMoment p j 0 x) + b * (B * chargeLogMoment p j 0 x) := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        exact add_le_add (mul_le_mul_of_nonneg_left (hC' x) ha) (mul_le_mul_of_nonneg_left (hB' x) hb)
      _ = _ := by ring

/-- The exact spectrum of the solved ordered charge supplies the positive
Stieltjes moment bounds for both normalizations. -/
theorem exists_bound_iteratedDeriv_solvedChargeLogMoment (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (j k : ℕ) :
    let J (x : ℝ) := (Real.exp x)^j *
      ∫ t in Ioi 0, deflection (orderedExponential c A t) t / (t + Real.exp x / hStar)
    ∃ C ≥ (0 : ℝ), ∀ x, |iteratedDeriv k J x| ≤ C * J x := by
  let p (t : ℝ) := deflection (orderedExponential c A t) t
  have hp : Measurable p := measurable_ordered_deflection c A
  have hInt : ∀ z > 0, IntegrableOn (fun t => p t / (t+z/hStar)) (Ioi 0) :=
    fun z hz => (hCharge z hz).1
  have he : (fun x => (Real.exp x)^j * ∫ t in Ioi 0, p t / (t + Real.exp x/hStar)) =
      chargeLogMoment p j 0 := by
    funext x
    simp [chargeLogMoment, chargeResolventMoment]
  let J (x : ℝ) := (Real.exp x)^j * ∫ t in Ioi 0, p t / (t + Real.exp x/hStar)
  change ∃ C ≥ (0 : ℝ), ∀ x, |iteratedDeriv k J x| ≤ C * J x
  rw [show J = chargeLogMoment p j 0 from he]
  exact exists_bound_iteratedDeriv_chargeLogMoment p hp
    (fun t _ => deflection_nonneg (orderedExponential c A t) t) hInt j k 0

end QG.Scalar.Scattering
