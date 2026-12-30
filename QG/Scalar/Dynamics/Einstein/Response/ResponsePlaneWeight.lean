import QG.Scalar.Dynamics.Einstein.Response.ResponsePlaneProduct
import QG.Scalar.Dynamics.Radiation.SoftModes.LargePlanePolar
import QG.Scalar.Integration.Propagation.RegisteredComovingDoublePole

/-! The energy test cancels the pole on the free leg. The incident
legs absorb the polynomial and the two other poles in labelWeight 4. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Dynamics.Einstein.ResponsePlane

open ScalarModel Boson
open private pulsePlanePolar_triangle pulsePlanePolar_sum_cycle pulsePlanePolar_prod_cycle
  from QG.Scalar.Dynamics.Radiation.SoftModes.LargePlanePolar
open private inverse_sqrt_le_radial from QG.Scalar.Integration.Propagation.RegisteredComovingDoublePole

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem test_weight (c : Constants) (g : Amp) (k : Space3) :
    (Real.sqrt ‖k‖)⁻¹ * both (toEnergy c g) k ≤ Real.sqrt c.hbar * both g k := by
  have he : both (toEnergy c g) k = Real.sqrt ‖k‖ * (Real.sqrt c.hbar * both g k) := by
    simp only [both,toEnergy,weightedAmp,norm_smul,norm_neg,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),Real.sqrt_mul c.quantum.le]
    ring
  rw [he,← mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg (Real.sqrt_nonneg _) (both_nonneg _ _)) inv_mul_le_one

private theorem leg_weight (f : Amp) (k : Space3) :
    (1+‖k‖)^2 * ((Real.sqrt ‖k‖)⁻¹ * both f k) ≤
      decay k * both (weightAmp (labelWeight 4) f) k := by
  have he : both (weightAmp (labelWeight 4) f) k = labelWeight 4 k * both f k := by
    have h : 0 ≤ labelWeight 4 k := by unfold labelWeight; positivity
    have hn : labelWeight 4 (-k) = labelWeight 4 k := by simp only [labelWeight,norm_neg]
    simp only [both,weightAmp,norm_smul,hn,Complex.norm_real,Real.norm_of_nonneg h,mul_add]
  rw [he]
  have hb : (Real.sqrt ‖k‖)⁻¹ ≤ 1 + ‖k‖ ^ (-3/4 : ℝ) :=
    inverse_sqrt_le_radial ‖k‖ _ (norm_nonneg _) (by norm_num)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (both_nonneg f k))
    (sq_nonneg _)).trans_eq ?_
  unfold decay labelWeight
  have hp : 0 < 1 + ‖k‖ := by positivity
  field_simp

theorem weighted_term (c : Constants) (p : Space3 × Space3) (i : Fin 3)
    (f g h : Amp) {C : ℝ} (hC : 0 ≤ C) {a b d K : ℂ}
    (hK : ‖K‖ ≤ C * (1+momentumRadius (planeTriple p))^2 /
      ∏ j, Real.sqrt ‖planeTriple p j‖)
    (ha : ‖a‖ ≤ both (toEnergy c h) (planeTriple p i))
    (hb : ‖b‖ ≤ both f (planeTriple p (i+1)))
    (hd : ‖d‖ ≤ both g (planeTriple p (i+2))) :
    ‖K * (a*b*d)‖ ≤ (4*C*Real.sqrt c.hbar) *
      product (weightAmp (labelWeight 4) f) (weightAmp (labelWeight 4) g) h i p := by
  let k := planeTriple p
  let s (j : Fin 3) := Real.sqrt ‖k j‖
  let m := k (i+1)
  let n := k (i+2)
  have ht : 1 + momentumRadius k ≤ 2 * (1+‖m‖) * (1+‖n‖) := by
    rw [momentumRadius, pulsePlanePolar_sum_cycle (fun j => ‖k j‖) i]
    have tri : ‖k i‖ ≤ ‖m‖ + ‖n‖ := pulsePlanePolar_triangle p i
    nlinarith only [tri,mul_nonneg (norm_nonneg m) (norm_nonneg n)]
  have h₀ : 0 ≤ momentumRadius k := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hCost : ‖K‖ ≤ C * (2 * (1+‖m‖) * (1+‖n‖))^2 /
      (s i * s (i+1) * s (i+2)) := by
    refine hK.trans ?_
    rw [← pulsePlanePolar_prod_cycle s i]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 2) hC)
      (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
  have hn := leg_weight g n
  have hn' : (1+‖n‖)^2 * ((s (i+2))⁻¹ * both g n) ≤ both (weightAmp (labelWeight 4) g) n :=
    hn.trans (mul_le_of_le_one_left (both_nonneg _ _) (inv_le_one_of_one_le₀
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))))
  have hsn (j : Fin 3) : 0 ≤ s j := Real.sqrt_nonneg _
  have hs := test_weight c h (k i)
  have hm := leg_weight f m
  have hsign : 0 ≤ decay m := by unfold decay; positivity
  have hBoth := both_nonneg
  rw [norm_mul,norm_mul,norm_mul]
  calc
    _ ≤ (C * (2 * (1+‖m‖) * (1+‖n‖))^2 / (s i * s (i+1) * s (i+2))) *
        (both (toEnergy c h) (k i) * both f m * both g n) :=
      mul_le_mul hCost (mul_le_mul (mul_le_mul ha hb (norm_nonneg _) (hBoth _ _)) hd
        (norm_nonneg _) (mul_nonneg (hBoth _ _) (hBoth _ _))) (by positivity)
        ((norm_nonneg _).trans hCost)
    _ = 4*C * ((s i)⁻¹ * both (toEnergy c h) (k i)) *
        ((1+‖m‖)^2 * ((s (i+1))⁻¹ * both f m)) *
        ((1+‖n‖)^2 * ((s (i+2))⁻¹ * both g n)) := by
      simp only [div_eq_mul_inv,mul_inv]
      ring
    _ ≤ 4*C * (Real.sqrt c.hbar * both h (k i)) *
        (decay m * both (weightAmp (labelWeight 4) f) m) *
        both (weightAmp (labelWeight 4) g) n := by
      have t (j : Fin 3) (y : Amp) (z : Space3) : 0 ≤ (s j)⁻¹ * both y z :=
        mul_nonneg (inv_nonneg.mpr (hsn j)) (hBoth y z)
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity)) hm
        (mul_nonneg (sq_nonneg _) (t ..)) (mul_nonneg (by positivity)
          (mul_nonneg (Real.sqrt_nonneg _) (hBoth _ _)))) hn'
          (mul_nonneg (sq_nonneg _) (t ..))
          (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (hBoth _ _)))
            (mul_nonneg hsign (hBoth _ _)))
    _ = _ := by dsimp only [product,k,m,n]; ring

end QG.Scalar.Dynamics.Einstein.ResponsePlane
