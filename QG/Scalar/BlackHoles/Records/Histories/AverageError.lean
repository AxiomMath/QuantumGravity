import QG.Scalar.BlackHoles.Records.Histories.ClockAverage
import QG.Scalar.BlackHoles.Records.Memory.ChannelEntries
import QG.Witness.Processing

/-! The even dial cancels the first-order contribution to the channel error. -/

noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH.Driven Recognition Witness

variable {R : ℝ}

/-- On the even dial, a symmetric second-difference bound controls the
integrated change from the central value. -/
theorem dial_average_second_difference (ξ : Dial R) (hR : 0 < R) (f : ℝ → ℂ)
    (hf : Integrable f (dialMeasure ξ)) (hneg : Integrable (fun ρ => f (-ρ)) (dialMeasure ξ))
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ρ ∈ Set.Icc (-width R) (width R), ‖f ρ + f (-ρ) - 2 * f 0‖ ≤ 2 * (c * ρ ^ 2)) :
    ‖(∫ ρ, f ρ ∂dialMeasure ξ) - f 0‖ ≤ c * (width R) ^ 2 := by
  let μ := dialMeasure ξ
  let : IsProbabilityMeasure μ := dialMeasure_probability ξ hR
  let g (ρ : ℝ) := (2 : ℂ)⁻¹ * (f ρ + f (-ρ) - 2 * f 0)
  have hsym : (∫ ρ, g ρ ∂μ) = (∫ ρ, f ρ ∂μ) - f 0 := by
    have hfμ : Integrable f μ := hf
    have hnegμ : Integrable (fun ρ => f (-ρ)) μ := hneg
    have hadd : Integrable (fun ρ => f ρ + f (-ρ)) μ := hfμ.add hnegμ
    have hconst : Integrable (fun _ : ℝ => (2 : ℂ) * f 0) μ := integrable_const _
    have hneg' : (∫ ρ, f (-ρ) ∂μ) = ∫ ρ, f ρ ∂μ := dialMeasure_integral_neg ξ hR f
    change (∫ ρ, (2 : ℂ)⁻¹ * (f ρ + f (-ρ) - 2 * f 0) ∂μ) = _
    rw [integral_const_mul, integral_sub hadd hconst, integral_add hfμ hnegμ, hneg',
      integral_const]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    ring
  change ‖(∫ ρ, f ρ ∂μ) - f 0‖ ≤ _
  rw [← hsym]
  have hg : ∀ᵐ ρ ∂μ, ‖g ρ‖ ≤ c * (width R) ^ 2 := by
    filter_upwards [dialMeasure_ae_window ξ hR] with ρ hρ
    have habs := abs_le.mpr hρ
    have hsq : ρ ^ 2 ≤ (width R) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg ρ) habs 2
    calc
      ‖g ρ‖ = (2 : ℝ)⁻¹ * ‖f ρ + f (-ρ) - 2 * f 0‖ := by
        change ‖(2 : ℂ)⁻¹ * (f ρ + f (-ρ) - 2 * f 0)‖ = _
        rw [norm_mul, norm_inv, show ‖(2 : ℂ)‖ = 2 by norm_num]
      _ ≤ (2 : ℝ)⁻¹ * (2 * (c * ρ ^ 2)) :=
        mul_le_mul_of_nonneg_left (h ρ hρ) (by norm_num)
      _ = c * ρ ^ 2 := by ring
      _ ≤ c * (width R) ^ 2 := mul_le_mul_of_nonneg_left hsq hc
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
    norm_integral_le_of_norm_le_const hg

variable {H K : Hilbert} {ι : Type} [Fintype ι]

private theorem op_entry_norm_of_norm_le_one (T : Op H) (hT : ‖T‖ ≤ 1) (x y : H.E) :
    ‖⟪x, T y⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ := by
  refine (norm_inner_le_norm x (T y)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg x))
  exact (T.le_opNorm y).trans ((mul_le_mul_of_nonneg_right hT (norm_nonneg y)).trans_eq (one_mul _))

private theorem entry_second_difference (J : ℝ → Iso (Register ι) H)
    (T : Op H) (hT : ‖T‖ ≤ 1) (u v : (Register ι).E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ρ l m : ℝ)
    (hpu : ‖J ρ u - J 0 u‖ ≤ l * |ρ|) (hmu : ‖J (-ρ) u - J 0 u‖ ≤ l * |ρ|)
    (hpv : ‖J ρ v - J 0 v‖ ≤ l * |ρ|) (hmv : ‖J (-ρ) v - J 0 v‖ ≤ l * |ρ|)
    (hsu : ‖J ρ u + J (-ρ) u - (2 : ℂ) • J 0 u‖ ≤ m * ρ ^ 2)
    (hsv : ‖J ρ v + J (-ρ) v - (2 : ℂ) • J 0 v‖ ≤ m * ρ ^ 2) :
    let f (s : ℝ) := ⟪J s u, T (J s v)⟫_ℂ
    ‖f ρ + f (-ρ) - 2 * f 0‖ ≤ 2 * ((m + l ^ 2) * ρ ^ 2) := by
  let f (s : ℝ) := ⟪J s u, T (J s v)⟫_ℂ
  let du (s : ℝ) := J s u - J 0 u
  let dv (s : ℝ) := J s v - J 0 v
  let su := J ρ u + J (-ρ) u - (2 : ℂ) • J 0 u
  let sv := J ρ v + J (-ρ) v - (2 : ℂ) • J 0 v
  let a := ⟪su, T (J 0 v)⟫_ℂ
  let b := ⟪J 0 u, T sv⟫_ℂ
  let c := ⟪du ρ, T (dv ρ)⟫_ℂ
  let d := ⟪du (-ρ), T (dv (-ρ))⟫_ℂ
  change ‖f ρ + f (-ρ) - 2 * f 0‖ ≤ _
  have hsum : f ρ + f (-ρ) - 2 * f 0 = a + b + c + d := by
    simp only [f, a, b, c, d, su, sv, du, dv, map_add, map_sub, map_smul,
      inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, map_ofNat]
    ring
  have ha : ‖a‖ ≤ m * ρ ^ 2 := by
    refine (op_entry_norm_of_norm_le_one T hT su (J 0 v)).trans ?_
    simpa only [LinearIsometry.norm_map, hv, mul_one] using hsu
  have hb : ‖b‖ ≤ m * ρ ^ 2 := by
    refine (op_entry_norm_of_norm_le_one T hT (J 0 u) sv).trans ?_
    simpa only [LinearIsometry.norm_map, hu, one_mul] using hsv
  have hc : ‖c‖ ≤ (l * |ρ|) ^ 2 := by
    refine (op_entry_norm_of_norm_le_one T hT (du ρ) (dv ρ)).trans ?_
    rw [pow_two]
    exact mul_le_mul hpu hpv (norm_nonneg _) ((norm_nonneg _).trans hpu)
  have hd : ‖d‖ ≤ (l * |ρ|) ^ 2 := by
    refine (op_entry_norm_of_norm_le_one T hT (du (-ρ)) (dv (-ρ))).trans ?_
    rw [pow_two]
    exact mul_le_mul hmu hmv (norm_nonneg _) ((norm_nonneg _).trans hmu)
  rw [hsum]
  calc
    _ ≤ ‖a + b + c‖ + ‖d‖ := norm_add_le _ _
    _ ≤ (‖a + b‖ + ‖c‖) + ‖d‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (‖a‖ + ‖b‖ + ‖c‖) + ‖d‖ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    _ ≤ m * ρ ^ 2 + m * ρ ^ 2 + (l * |ρ|) ^ 2 + (l * |ρ|) ^ 2 :=
      add_le_add (add_le_add (add_le_add ha hb) hc) hd
    _ = _ := by rw [mul_pow, sq_abs]; ring

/-- Uniform first and symmetric second differences of the dilation columns
bound the full reference-assisted error of dial averaging. -/
theorem completeError_dial_average [Nonempty ι] [MeasurableSpace H.E] [BorelSpace H.E]
    (ξ : Dial R) (hR : 0 < R) (J : ℝ → Iso (Register ι) H)
    (hJ : ∀ v, Measurable fun ρ => J ρ v) (C : Channel H K) (A : Channel (Register ι) K)
    (hA : ∀ (T : Op K) (u v : (Register ι).E),
      ⟪u, A.pull T v⟫_ℂ = ∫ ρ, ⟪J ρ u, C.pull T (J ρ v)⟫_ℂ ∂dialMeasure ξ)
    {l m : ℝ}
    (hfirst : ∀ ρ ∈ Set.Icc (-width R) (width R), ∀ v : (Register ι).E, ‖v‖ = 1 →
      ‖J ρ v - J 0 v‖ ≤ l * |ρ|)
    (hsecond : ∀ ρ ∈ Set.Icc (-width R) (width R), ∀ v : (Register ι).E, ‖v‖ = 1 →
      ‖J ρ v + J (-ρ) v - (2 : ℂ) • J 0 v‖ ≤ m * ρ ^ 2) :
    completeError A (process C (J 0)) Set.univ ≤
      (Fintype.card ι : ℝ) ^ 2 * (m + l ^ 2) * (width R) ^ 2 := by
  let μ := dialMeasure ξ
  let : IsProbabilityMeasure μ := dialMeasure_probability ξ hR
  have hw : 0 < width R := Real.rpow_pos_of_pos hR _
  let i₀ : ι := Classical.choice inferInstance
  have hm : 0 ≤ m := by
    have h := hsecond (width R) ⟨by linarith, le_rfl⟩ (ket i₀)
      ((EuclideanSpace.basisFun ι ℂ).norm_eq_one i₀)
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) (pow_pos hw 2)
  rw [mul_assoc]
  apply completeError_le_entries
  intro i j T hT
  let X := C.pull T
  have hX : ‖X‖ ≤ 1 := (pullNorm C.toOperation T).trans hT
  let u := ket i
  let v := ket j
  have hu : ‖u‖ = 1 := (EuclideanSpace.basisFun ι ℂ).norm_eq_one i
  have hv : ‖v‖ = 1 := (EuclideanSpace.basisFun ι ℂ).norm_eq_one j
  let f (ρ : ℝ) := ⟪J ρ u, X (J ρ v)⟫_ℂ
  have hf : Measurable f := (hJ u).inner (X.continuous.measurable.comp (hJ v))
  have hbound (ρ : ℝ) : ‖f ρ‖ ≤ 1 := by
    simpa only [f, LinearIsometry.norm_map, hu, hv, one_mul] using
      op_entry_norm_of_norm_le_one X hX (J ρ u) (J ρ v)
  have hint : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable 1
    (Filter.Eventually.of_forall hbound)
  have hneg : Integrable (fun ρ => f (-ρ)) μ := Integrable.of_bound
    (hf.comp measurable_neg).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ρ => hbound (-ρ))
  rw [sub_apply, inner_sub_right, hA]
  have hcentre : ⟪u, (process C (J 0)).pull T v⟫_ℂ = f 0 :=
    sandwichEntry (J 0).toContinuousLinearMap X u v
  rw [hcentre]
  refine dial_average_second_difference ξ hR f hint hneg (add_nonneg hm (sq_nonneg _)) (fun ρ hρ => ?_)
  have hρ' : -ρ ∈ Set.Icc (-width R) (width R) := ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
  exact entry_second_difference J X hX u v hu hv ρ l m
    (hfirst ρ hρ u hu) (by simpa only [abs_neg] using hfirst (-ρ) hρ' u hu)
    (hfirst ρ hρ v hv) (by simpa only [abs_neg] using hfirst (-ρ) hρ' v hv)
    (hsecond ρ hρ u hu) (hsecond ρ hρ v hv)

end QG.Scalar.Records
