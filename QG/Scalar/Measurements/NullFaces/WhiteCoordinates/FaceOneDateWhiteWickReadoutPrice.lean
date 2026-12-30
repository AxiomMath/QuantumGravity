import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickBilateralReadout
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickAttainedExterior

/-! The scalar infrared and third-order Cotton prices in the two-mask estimate. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Boson.Labels
open QG.Scalar.Evaporation.TerminalContractedShell

namespace QG.Scalar.Laboratory

open private cottonSymbol_norm_le from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalCompactLabels
open private kCoord tensorPart from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalCottonInverse

/-- A common squared radial envelope for the exact readout and a fixed
additional polynomial weight. -/
def whiteWickReadoutWeight (n : ℕ) (k : Space3) : ℝ :=
  if ‖k‖ ≤ 1 then ‖k‖⁻¹ else (‖k‖ ^ (n + 4)) ^ 2

theorem whiteWickReadoutWeight_measurable (n : ℕ) : Measurable (whiteWickReadoutWeight n) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const)
    measurable_norm.inv ((measurable_norm.pow_const _).pow_const _)

theorem whiteWickReadoutWeight_nonneg (n : ℕ) (k : Space3) :
    0 ≤ whiteWickReadoutWeight n k := by
  unfold whiteWickReadoutWeight
  split <;> positivity

theorem whiteWickReadoutWeight_low (n : ℕ) (k : Space3) (hk : ‖k‖ ≤ 1) :
    whiteWickReadoutWeight n k ≤ ‖k‖ ^ (-(5 / 2) : ℝ) := by
  rw [whiteWickReadoutWeight, ite_eq_left hk, ← Real.rpow_neg_one]
  exact by
    by_cases hz : k = 0
    · simp [hz, Real.zero_rpow]
    · exact Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hz) hk (by norm_num)

theorem whiteWickReadoutWeight_high (n : ℕ) (k : Space3) (hk : 1 < ‖k‖) :
    whiteWickReadoutWeight n k = (‖k‖ ^ (n + 4)) ^ 2 := ite_eq_right hk.not_ge

private theorem whiteWickCauchyReadout_sq_le (h : ℝ) (k : Space3) (v : Fibre) (a : Component) :
    ‖whiteWickCauchyReadout h k v a‖ ^ 2 ≤
      (12 * ‖fieldScale h‖) ^ 2 *
        (if a = sc then ‖k‖⁻¹ else ‖k‖ ^ 7) * ‖v‖ ^ 2 := by
  rcases a with ⟨i, j⟩ | ⟨⟩
  · change ‖whiteWickCauchyReadout h k v (tt i j)‖ ^ 2 ≤
      (12 * ‖fieldScale h‖) ^ 2 * ‖k‖ ^ 7 * ‖v‖ ^ 2
    have hK (a : Axis) : ‖kCoord k a‖ ≤ ‖k‖ := by
      rw [kCoord, Complex.norm_real]
      exact PiLp.norm_apply_le k a
    have hV (a b : Axis) : ‖tensorPart v a b‖ ≤ ‖v‖ := norm_le_pi_norm v (tt a b)
    rw [whiteWickCauchyReadout_tt]
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, positionWeight,
      Real.sq_sqrt (norm_nonneg _)]
    have hB := pow_le_pow_left₀ (norm_nonneg _) (cottonSymbol_norm_le hK hV i j) 2
    calc
      _ ≤ ‖fieldScale h‖ ^ 2 * ‖k‖ * (12 * ‖k‖ ^ 3 * ‖v‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hB (by positivity)
      _ = _ := by ring
  · change ‖whiteWickCauchyReadout h k v sc‖ ^ 2 ≤
      (12 * ‖fieldScale h‖) ^ 2 * ‖k‖⁻¹ * ‖v‖ ^ 2
    rw [whiteWickCauchyReadout_sc]
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, momentumWeight,
      inv_pow, positionWeight, Real.sq_sqrt (norm_nonneg _)]
    gcongr
    · nlinarith [sq_nonneg ‖fieldScale h‖]
    · exact norm_le_pi_norm v sc

private theorem maxPow_sq_mul_radial_le (n : ℕ) (k : Space3) (a : Component) :
    (max 1 ‖k‖ ^ n) ^ 2 * (if a = sc then ‖k‖⁻¹ else ‖k‖ ^ 7) ≤
      whiteWickReadoutWeight n k := by
  by_cases hk : ‖k‖ ≤ 1
  · simp only [whiteWickReadoutWeight, hk, ite_true, max_eq_left hk, one_pow, one_mul]
    split_ifs with ha
    · exact le_rfl
    · by_cases hz : k = 0
      · simp [hz]
      · exact (pow_le_one₀ (norm_nonneg _) hk).trans (one_le_inv₀ (norm_pos_iff.mpr hz) |>.mpr hk)
  · have hk' : 1 < ‖k‖ := lt_of_not_ge hk
    simp only [whiteWickReadoutWeight, hk, ite_false, max_eq_right hk'.le, pow_add, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    split_ifs with ha
    · exact (inv_le_one_of_one_le₀ hk'.le).trans (one_le_pow₀ (one_le_pow₀ hk'.le))
    · rw [← pow_mul]
      exact pow_le_pow_right₀ hk'.le (by norm_num)

private theorem fibre_norm_sq_le_sum (v : Fibre) : ‖v‖ ^ 2 ≤ ∑ a, ‖v a‖ ^ 2 := by
  let S := ∑ a, ‖v a‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : ‖v‖ ≤ Real.sqrt S := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun a =>
    le_of_sq_le_sq (by
      rw [Real.sq_sqrt hS]
      exact Finset.single_le_sum (f := fun b => ‖v b‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ a)) (Real.sqrt_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans_eq (Real.sq_sqrt hS)

private theorem whiteWickCauchyReadout_weighted_sq_le (n : ℕ) (h : ℝ)
    (k : Space3) (v : Fibre) (a : Component) :
    (max 1 ‖k‖ ^ n) ^ 2 * ‖whiteWickCauchyReadout h k v a‖ ^ 2 ≤
      (12 * ‖fieldScale h‖) ^ 2 * whiteWickReadoutWeight n k * ∑ b, ‖v b‖ ^ 2 := by
  calc
    _ ≤ (max 1 ‖k‖ ^ n) ^ 2 * ((12 * ‖fieldScale h‖) ^ 2 *
        (if a = sc then ‖k‖⁻¹ else ‖k‖ ^ 7) * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (whiteWickCauchyReadout_sq_le h k v a) (sq_nonneg _)
    _ = (12 * ‖fieldScale h‖) ^ 2 *
        ((max 1 ‖k‖ ^ n) ^ 2 * (if a = sc then ‖k‖⁻¹ else ‖k‖ ^ 7)) * ‖v‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_left (maxPow_sq_mul_radial_le n k a) (sq_nonneg _))
      (fibre_norm_sq_le_sum v) (sq_nonneg _)
      (mul_nonneg (sq_nonneg _) (whiteWickReadoutWeight_nonneg _ _))

/-- Price both exact readouts by the original two independent radial weights.
There is no lower cutoff restriction on either momentum of the omitted pair. -/
theorem whiteWickBilateralReadout_weighted_sq_le (d e : ℕ) (h : ℝ)
    (q : Plane) (V : Component → Fibre) (i j : Component) :
    ((max 1 ‖q.1‖ ^ d) * (max 1 ‖q.2‖ ^ e)) ^ 2 *
        ‖whiteWickBilateralReadout h q V i j‖ ^ 2 ≤
      (12 * ‖fieldScale h‖) ^ 4 * whiteWickReadoutWeight d q.1 * whiteWickReadoutWeight e q.2 *
        ∑ r, ∑ s, ‖V r s‖ ^ 2 := by
  let D := (12 * ‖fieldScale h‖) ^ 2
  let w₁ := whiteWickReadoutWeight d q.1
  let w₂ := whiteWickReadoutWeight e q.2
  let O₂ (r : Component) := whiteWickCauchyReadout h q.2 (V r) j
  let b := (max 1 ‖q.2‖ ^ e) ^ 2
  have hb (r : Component) : b * ‖O₂ r‖ ^ 2 ≤ D * w₂ * ∑ s, ‖V r s‖ ^ 2 :=
    whiteWickCauchyReadout_weighted_sq_le e h q.2 (V r) j
  have hS : b * (∑ r, ‖O₂ r‖ ^ 2) ≤ D * w₂ * ∑ r, ∑ s, ‖V r s‖ ^ 2 := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => by simpa only [Finset.mul_sum] using hb r
  calc
    _ = b * ((max 1 ‖q.1‖ ^ d) ^ 2 * ‖whiteWickCauchyReadout h q.1 O₂ i‖ ^ 2) := by
      simp only [whiteWickBilateralReadout, O₂, b]
      ring
    _ ≤ b * (D * w₁ * ∑ r, ‖O₂ r‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (whiteWickCauchyReadout_weighted_sq_le d h q.1 O₂ i) (sq_nonneg _)
    _ = D * w₁ * (b * ∑ r, ‖O₂ r‖ ^ 2) := by ring
    _ ≤ D * w₁ * (D * w₂ * ∑ r, ∑ s, ‖V r s‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hS (mul_nonneg (sq_nonneg _) (whiteWickReadoutWeight_nonneg _ _))
    _ = _ := by dsimp [D, w₁, w₂]; ring

private theorem cauchyReadout_measurable {α : Type*} [MeasurableSpace α]
    (h : ℝ) {k : α → Space3} (hk : Measurable k) {V : α → Fibre}
    (hV : ∀ a, Measurable (fun x => V x a)) (a : Component) :
    Measurable (fun x => whiteWickCauchyReadout h (k x) (V x) a) := by
  open QG.Scalar.Evaporation.TerminalCompactLabels (cottonSymbol crossColumn) in
    rcases a with ⟨i, j⟩ | ⟨⟩
    · have hK (a : Axis) : Measurable (fun x => (k x a : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp ((PiLp.continuous_apply 2 _ a).measurable.comp hk)
      have hCross (a b : Axis) : Measurable (fun x =>
          crossColumn (fun s => (k x s : ℂ)) (fun r s => V x (tt r s)) a b) := by
        fin_cases a <;> simp [crossColumn] <;> fun_prop
      have hSum : Measurable (fun x => ∑ a : Axis, (k x a : ℂ) ^ 2) :=
        Finset.measurable_sum _ fun a _ => (hK a).pow_const 2
      have hDiv (a : Axis) : Measurable (fun x => ∑ b : Axis,
          crossColumn (fun s => (k x s : ℂ)) (fun r s => V x (tt r s)) a b * (k x b : ℂ)) :=
        Finset.measurable_sum _ fun b _ => (hCross a b).mul (hK b)
      have hSymbol : Measurable (fun x => cottonSymbol (fun a => (k x a : ℂ))
          (fun a b => V x (tt a b)) i j) := by
        unfold cottonSymbol
        exact measurable_const.mul (((hSum.mul ((hCross i j).add (hCross j i))).sub
          ((hDiv i).mul (hK j))).sub ((hDiv j).mul (hK i)))
      simp only [show Sum.inl (i, j) = tt i j from rfl, whiteWickCauchyReadout_tt]
      exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        (measurable_positionWeight.comp hk))).mul hSymbol
    · change Measurable (fun x => whiteWickCauchyReadout h (k x) (V x) sc)
      simp only [whiteWickCauchyReadout_sc]
      exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        (measurable_momentumWeight.comp hk))).mul (hV sc)

/-- A finite sum of the weighted component bounds controls the physical
bilateral readout in squared weighted Lebesgue norm. -/
theorem whiteWickBilateralReadout_weighted_integral_le (d e : ℕ) (h : ℝ)
    (V : Plane → Component → Fibre) (hV : ∀ r s, Measurable (fun q => V q r s))
    (B : Component → Component → ℝ) (i j : Component)
    (hB : ∀ r s,
      let G (q : Plane) := whiteWickReadoutWeight d q.1 * whiteWickReadoutWeight e q.2 *
        ‖V q r s‖ ^ 2
      Integrable G whiteWickPlaneVolume ∧ (∫ q, G q ∂whiteWickPlaneVolume) ≤ B r s) :
    let H (q : Plane) := ((max 1 ‖q.1‖ ^ d) * (max 1 ‖q.2‖ ^ e)) ^ 2 *
      ‖whiteWickBilateralReadout h q (V q) i j‖ ^ 2
    Integrable H whiteWickPlaneVolume ∧
      (∫ q, H q ∂whiteWickPlaneVolume) ≤ (12 * ‖fieldScale h‖) ^ 4 * ∑ r, ∑ s, B r s := by
  let C := (12 * ‖fieldScale h‖) ^ 4
  let G (r s : Component) (q : Plane) := whiteWickReadoutWeight d q.1 *
    whiteWickReadoutWeight e q.2 * ‖V q r s‖ ^ 2
  let Gsum (q : Plane) := C * ∑ r, ∑ s, G r s q
  intro H
  have hH : Measurable H := by
    have hOut : Measurable (fun q => whiteWickBilateralReadout h q (V q) i j) :=
      cauchyReadout_measurable h measurable_fst
        (fun r => cauchyReadout_measurable h measurable_snd (hV r) j) i
    exact (((measurable_const.max (measurable_norm.comp measurable_fst)).pow_const d).mul
      ((measurable_const.max (measurable_norm.comp measurable_snd)).pow_const e)).pow_const 2
      |>.mul (hOut.norm.pow_const 2)
  have hGn (q : Plane) : 0 ≤ H q := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hGi (r : Component) : Integrable (fun q => ∑ s, G r s q) whiteWickPlaneVolume :=
    integrable_finsetSum _ fun s _ => (hB r s).1
  have hG : Integrable Gsum whiteWickPlaneVolume :=
    (integrable_finsetSum _ fun r _ => hGi r).const_mul C
  have hle (q : Plane) : H q ≤ Gsum q := by
    refine (whiteWickBilateralReadout_weighted_sq_le d e h q (V q) i j).trans_eq ?_
    simp only [C, Gsum, G, ← Finset.mul_sum, mul_assoc]
  have hI : Integrable H whiteWickPlaneVolume :=
    hG.mono' hH.aestronglyMeasurable (ae_of_all _ fun q => by
      rw [Real.norm_of_nonneg (hGn q)]
      exact hle q)
  refine ⟨hI, (integral_mono hI hG hle).trans ?_⟩
  unfold Gsum
  rw [integral_const_mul, integral_finsetSum _ (fun r _ => hGi r)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun r _ => ?_
  rw [integral_finsetSum _ (fun s _ => (hB r s).1)]
  exact Finset.sum_le_sum fun s _ => (hB r s).2

end QG.Scalar.Laboratory
