import QG.Scalar.Integration.Propagation.RegisteredComovingSingle
import QG.Scalar.Integration.Propagation.RegisteredComovingDoublePole
import QG.Scalar.Integration.Propagation.RegisteredComovingQuadratic
import QG.Scalar.Fields.Returns.Laws.ScalarParity

/-! Bound the shear with two copies of the same normalized shift.
Polynomial input gives the logarithmic estimate on covariance
directions. For the reference labels their infrared bounds also
pay the pole, uniformly in scale. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel Boson Fields
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem contraction_price {c : Constants} (E : Shear c) (m : ℕ)
    {w : Space3 → ℝ} (hw : Measurable w) (hpos : ∀ k, 0 < w k) (heven : ∀ k, w (-k) = w k)
    (cost : ℝ → ℝ) (hCost : ∀ L, 0 < L → 0 ≤ cost L)
    {A : ℝ} (hA : 0 ≤ A)
    (bound : ∀ {L : ℝ}, 0 < L → ∀ (k : Shell 3), (∑ j, k j = 0) →
      (∃ t, AtScale k (scaleCost L) t) →
      (Real.sqrt (responseMinRadius k))⁻¹ * labelWeight m (k 1) ≤
        A * cost L * pole (k 1) * (w (k 0) * w (k 2))) :
    ∃ C ≥ (0 : ℝ), ContractionPrice E m w cost C := by
  obtain ⟨J, hJ, hKernel⟩ := kernel E
  let P := Real.sqrt (∫ k, pole k ^ 2)
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  let count : ℝ := Fintype.card (Spins 3)
  have hcount : 0 ≤ count := Nat.cast_nonneg _
  refine ⟨count * 4 * J * A * P, by positivity, ?_⟩
  intro L hL f hf hfW u d hd v
  obtain ⟨K, hK, hb, hs, hEval⟩ := hKernel hL
  let z := (dilationFrame hL).symm v
  let g := dilate L⁻¹ (frameRep v)
  let N := normAmp (weightAmp w f)
  let B := J/L * (A * cost L)
  have hB : 0 ≤ B := mul_nonneg (div_nonneg hJ.le hL.le) (mul_nonneg hA (hCost _ hL))
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hLeg (i : Spins 3) (k : Shell 3) (hk : ∑ j, k j = 0) :
      ‖K i k‖ * labelWeight m (k 1) ≤ B * pole (k 1) * (w (k 0) * w (k 2)) := by
    by_cases h : K i k = 0
    · rw [h, norm_zero, zero_mul]
      exact mul_nonneg (mul_nonneg hB (pole_nonneg _)) (mul_nonneg (hpos _).le (hpos _).le)
    refine (mul_le_mul_of_nonneg_right (hb i k hk)
      (by unfold labelWeight; positivity : 0 ≤ labelWeight m (k 1))).trans ?_
    rw [div_eq_mul_inv (J/L), mul_assoc]
    exact (mul_le_mul_of_nonneg_left (bound hL k hk (hs i k h))
      (div_nonneg hJ.le hL.le)).trans_eq (by unfold B; ring)
  obtain ⟨hg, hgN⟩ := pullback_shift hL hf heven hfW
  have he : g =ᵐ[volume] frameRep z := by
    have eq := dilate_congr_amp (inv_pos.mpr hL) (dilationFrame_rep hL z)
    rw [show dilationFrame hL z = v from (dilationFrame hL).apply_symm_apply _] at eq
    simpa only [show dilate L⁻¹ (dilate L (frameRep z)) = frameRep z from by
      simpa only [inv_inv] using dilate_inverse (inv_pos.mpr hL) (frameRep z)] using eq
  have heW : weightAmp w g =ᵐ[volume] weightAmp w (frameRep z) := by
    filter_upwards [he] with k hk
    simp only [weightAmp, hk]
  have hz := (amplitude_congr heW).mp hg
  have hzN : normAmp (weightAmp w (frameRep z)) ≤ 2*N := (normAmp_congr heW).symm.trans_le hgN
  let term (i : Spins 3) := ∫ p, firstLeg (i 0) (K i) g p *
    frameRep d p.1 (i 1) * frameRep z p.2 (i 2)
  have hTerm (i : Spins 3) : |(term i).re| ≤ B * P * (2*N) * ‖u‖ * (2*N) := by
    refine (Complex.abs_re_le_norm _).trans ((single_test m hw hpos hB (hK i) (hLeg i)
      hg u d hd z hz i).trans ?_)
    have hg' : normAmp (weightAmp w g) ≤ 2*N := hgN
    change B * P * normAmp (weightAmp w g) * ‖u‖ * normAmp (weightAmp w (frameRep z)) ≤ _
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg'
      (mul_nonneg hB hP)) (norm_nonneg _)) hzN (Real.sqrt_nonneg _) (by positivity)
  have he : 3 * E.A v v (dilationFrame hL d) = ∑ i, (term i).re := by
    have h := hEval v d z
    rw [E.form_B, show dilationFrame hL z = v from (dilationFrame hL).apply_symm_apply _,
      E.swap₂] at h
    exact h
  calc
    _ ≤ |3 * E.A v v (dilationFrame hL d)| := by
      rw [abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) (by norm_num)
    _ = |∑ i, (term i).re| := by rw [he]
    _ ≤ ∑ i, |(term i).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Spins 3, B * P * (2*N) * ‖u‖ * (2*N) :=
      Finset.sum_le_sum fun i _ => hTerm i
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, count, N, B]
      ring

theorem shear_price {c : Constants} (E : Shear c) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ShearPrice E m C := by
  refine contraction_price E m (w := poly (m+2)) (by unfold poly; fun_prop)
    (fun _ => by unfold poly; positivity) (fun _ => by simp [poly])
    (fun L => scaleCost L^(m+3)) (fun _ hL => pow_nonneg (zero_le_one.trans (scaleCost_one hL)) _)
    (by positivity : (0:ℝ) ≤ 4 * 3^(m+2)) ?_
  intro L hL k _ ht
  obtain ⟨t, hs⟩ := ht
  refine (hs.single m).trans ?_
  have hp : 1 ≤ poly (m+2) (k 2) := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  rw [mul_right_comm _ (poly (m+2) (k 0)) (pole (k 1)), ← mul_assoc _ (poly (m+2) (k 0))]
  exact le_mul_of_one_le_right (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (pow_nonneg (zero_le_one.trans (scaleCost_one hL)) _)) (pole_nonneg _))
    (by unfold poly; positivity)) hp

theorem shear_label_price {c : Constants} (E : Shear c) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ContractionPrice E m (labelWeight (m+2)) (fun _ => 1) C := by
  refine contraction_price E m (LabelBounds.measurable_labelWeight (m+2))
    (fun _ => by unfold labelWeight; positivity) (fun _ => by simp [labelWeight])
    (fun _ => 1) (fun _ _ => zero_le_one) (by norm_num : (0:ℝ) ≤ 2) ?_
  intro L _ k hk _
  rw [mul_one]
  exact double_pole m k hk

end QG.Scalar.Integration.RegisteredQuiet
