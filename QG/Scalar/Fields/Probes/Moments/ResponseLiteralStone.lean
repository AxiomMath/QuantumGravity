import QG.Scalar.Fields.Probes.Moments.ResponseSquarePlacedStone
import QG.Scalar.Fields.Probes.Moments.ResponseCutStonePrice

/-! Weighted membership and actual Stone columns of the signed response kicks. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

variable {c : Constants} {x : Realized c}

/-- A dilation of a weighted amplitude is admissible for every positive scale.
    The polynomial weight costs only on the scales below one, and the
    singular weight costs only on the scales above one. -/
theorem response_dilated_label_weight_positive {L : ℝ} (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) (m : ℕ) (hw : Amplitude (weightAmp (labelWeight m) f)) :
    Amplitude (weightAmp (labelWeight m) (dilate L f)) ∧
      normAmp (weightAmp (labelWeight m) (dilate L f)) ≤
        ((max 1 L⁻¹)^m * (max 1 L)^(3/4 : ℝ)) * normAmp (weightAmp (labelWeight m) f) := by
  let A : ℝ := max 1 L⁻¹
  let B : ℝ := (max 1 L)^(3/4 : ℝ)
  have hA : 1 ≤ A := le_max_left _ _
  have hB : 1 ≤ B := Real.one_le_rpow (le_max_left _ _) (by norm_num)
  have hWeight (k : Space3) : labelWeight m k ≤ (A^m * B) * labelWeight m (L • k) := by
    have hNorm : ‖L • k‖ = L * ‖k‖ := by rw [norm_smul, Real.norm_of_nonneg hL.le]
    have hLin : 1 + ‖k‖ ≤ A * (1 + L * ‖k‖) := by
      rw [mul_add, mul_one]
      have hAL : 1 ≤ A * L := by
        simpa only [inv_mul_cancel₀ hL.ne'] using
          mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) L⁻¹) hL.le
      exact add_le_add hA (by
        rw [← mul_assoc]
        exact le_mul_of_one_le_left (norm_nonneg _) hAL)
    have hSingCoeff : 1 ≤ B * L^(-3/4 : ℝ) := by
      have hPow : L^(3/4 : ℝ) ≤ B :=
        Real.rpow_le_rpow hL.le (le_max_right _ _) (by norm_num)
      rw [show (-3/4 : ℝ) = -(3/4) by ring, Real.rpow_neg hL.le, ← div_eq_mul_inv]
      exact (one_le_div (Real.rpow_pos_of_pos hL _)).2 hPow
    have hSing : 1 + ‖k‖^(-3/4 : ℝ) ≤ B * (1 + (L * ‖k‖)^(-3/4 : ℝ)) := by
      rw [Real.mul_rpow hL.le (norm_nonneg _), mul_add, mul_one, ← mul_assoc]
      exact add_le_add hB (le_mul_of_one_le_left (Real.rpow_nonneg (norm_nonneg _) _) hSingCoeff)
    rw [labelWeight, labelWeight, hNorm]
    calc
      _ ≤ (A * (1 + L * ‖k‖))^m * (B * (1 + (L * ‖k‖)^(-3/4 : ℝ))) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hLin _) hSing (by positivity)
          (pow_nonneg (mul_nonneg (zero_le_one.trans hA) (by positivity)) _)
      _ = _ := by rw [mul_pow]; ring
  let K := A^m * B
  have hK : 0 ≤ K := mul_nonneg (pow_nonneg (zero_le_one.trans hA) _) (zero_le_one.trans hB)
  let F := weightAmp (labelWeight m) (dilate L f)
  let G : Amp := (K : ℂ) • dilate L (weightAmp (labelWeight m) f)
  have hDil := dilate_valid hL hf
  have hG : Amplitude G := amplitude_smul _ (dilate_valid hL hw)
  have hW (k : Space3) : 0 ≤ labelWeight m k := by unfold labelWeight; positivity
  have hDom (k : Space3) (i : Component) : ‖F k i‖ ≤ ‖G k i‖ := by
    simp only [F, G, weightAmp, dilate, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real]
    rw [Real.norm_of_nonneg (hW k), Real.norm_of_nonneg hK, Real.norm_of_nonneg (hW (L • k))]
    calc
      _ ≤ (K * labelWeight m (L • k)) * (‖L ^ (3/2 : ℝ)‖ * ‖f (L • k) i‖) :=
        mul_le_mul_of_nonneg_right (hWeight k) (by positivity)
      _ = _ := by ring
  have hF : Amplitude F := by
    refine ⟨fun i => (hG.1 i).mono ?_ (Eventually.of_forall fun k => hDom k i), ?_⟩
    · exact (Complex.continuous_ofReal.measurable.comp
        (LabelBounds.measurable_labelWeight m)).aestronglyMeasurable.mul
        (hDil.1 i).aestronglyMeasurable
    · filter_upwards [hDil.2] with k hk
      exact screen_smul (labelWeight m k : ℂ) hk
  refine ⟨hF, (normAmp_le_of_component_le hF hG hDom).trans_eq ?_⟩
  change normAmp ((K : ℝ) • dilate L (weightAmp (labelWeight m) f)) = _
  rw [normAmp_real_smul _ (dilate_valid hL hw), abs_of_nonneg hK]
  simp only [normAmp, dilate_pair hL, K, A, B]

/-- At fixed dilation the literal kick and probe amplitudes have all
    the indicated Schwartz-label weights. The real multiplier includes
    either sign of the kick and the inverse scale of a marked probe. -/
theorem response_scaled_label_weight (z : Label) {L : ℝ} (hL : 0 < L) (t : ℝ) (m : ℕ) :
    let f := t • dilate L (amplitude c.hbar z)
    Amplitude f ∧ Amplitude (weightAmp (labelWeight m) f) ∧
      normAmp (weightAmp (labelWeight m) f) ≤
        (|t| * ((max 1 L⁻¹)^m * (max 1 L)^(3/4 : ℝ))) *
          normAmp (weightAmp (labelWeight m) (amplitude c.hbar z)) := by
  have hf := amplitude_valid c.quantum z
  obtain ⟨hw, hN⟩ := response_dilated_label_weight_positive hL hf m
    (weighted_amplitude_valid m c.quantum z)
  refine ⟨line_valid (dilate_valid hL hf) t, ?_⟩
  have hSmul (g : Amp) :
      weightAmp (labelWeight m) (t • g) = t • weightAmp (labelWeight m) g := by
    funext k i
    simp only [weightAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  rw [hSmul]
  refine ⟨line_valid hw t, ?_⟩
  rw [normAmp_real_smul _ hw, mul_assoc]
  exact mul_le_mul_of_nonneg_left hN (abs_nonneg t)

/-- Every signed kick has its maximal physical Stone graph on the order-one
    cut graph of the actual entering vector. The two signs share one bound. -/
theorem response_literal_signed_stone_price (w : Field x)
    (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (z : Label) {L : ℝ} (hL : 0 < L) :
    ∃ C ≥ (0 : ℝ), ∀ (sign : Bool) (u y : x.H.E),
      Graph ((S.fock c.hbar).energy.power 1) (x.J.symm u) y →
      let f : Amp := if sign then L • dilate L (amplitude c.hbar z)
        else -(L • dilate L (amplitude c.hbar z))
      ∃ d, Graph (w.Φ f).operator u d ∧ ‖d‖ ≤ C * ‖y‖ := by
  have h (t : ℝ) := response_physical_stone_price w a S B hx
    (response_scaled_label_weight (c := c) z hL t 1).1
    (response_scaled_label_weight (c := c) z hL t 1).2.1
    (response_scaled_label_weight (c := c) z hL t 0).2.1
  obtain ⟨Cplus, hCplus, hPlus⟩ := h L
  obtain ⟨Cminus, _, hMinus⟩ := h (-L)
  refine ⟨max Cplus Cminus, hCplus.trans (le_max_left _ _), ?_⟩
  intro sign u y hy
  cases sign with
  | false =>
    obtain ⟨d, hd, hdn⟩ := hMinus u y hy
    refine ⟨d, ?_, hdn.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
    simpa only [neg_smul, Bool.false_eq_true, ite_false] using hd
  | true =>
    obtain ⟨d, hd, hdn⟩ := hPlus u y hy
    exact ⟨d, hd, hdn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩

end QG.Scalar.Fields
