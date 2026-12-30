import QG.Boson.Labels.Weights

noncomputable section
open Filter MeasureTheory
open scoped SchwartzMap
namespace QG.Boson
open ScalarModel Labels

/-- The label weight has polynomial growth at infinity and an integrable singularity
after multiplication by the worst radial amplitude factor. -/
def labelWeight (m : ℕ) (k : Space3) : ℝ :=
  (1 + ‖k‖) ^ m * (1 + ‖k‖ ^ (-3 / 4 : ℝ))

namespace LabelBounds

theorem measurable_labelWeight (m : ℕ) : Measurable (labelWeight m) := by
  unfold labelWeight
  fun_prop

private theorem labelWeight_nonneg (m : ℕ) (k : Space3) : 0 ≤ labelWeight m k := by
  unfold labelWeight
  positivity

private def radialMajorant (k : Space3) : ℝ :=
  if ‖k‖ < 1 then ‖k‖ ^ (-5 / 4 : ℝ) else ((1 + ‖k‖) ^ 2)⁻¹

private theorem radialMajorant_nonneg (k : Space3) : 0 ≤ radialMajorant k := by
  unfold radialMajorant
  split <;> positivity

private theorem measurable_radialMajorant : Measurable radialMajorant := by
  unfold radialMajorant
  exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) (by fun_prop)

private theorem radialMajorant_memLp : MemLp radialMajorant 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm measurable_radialMajorant.aestronglyMeasurable).2
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (radialMajorant_nonneg _)]
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : Space3) 1), integrableOn_union]
  constructor
  · have hlocal : IntegrableOn (fun k : Space3 => ‖k‖ ^ (-(5 / 2) : ℝ)) (Metric.ball 0 1) volume :=
      integrableOn_ball_of_norm_le_rpow (C := 1) (α := 5 / 2) (by simp) (by norm_num)
        (ae_of_all _ fun k => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul])
        ((by fun_prop : Measurable (fun k : Space3 => ‖k‖ ^ (-(5 / 2) : ℝ))).aestronglyMeasurable)
    refine hlocal.congr_fun (fun k hk => ?_) measurableSet_ball
    simp only [Metric.mem_ball, dist_zero_right] at hk
    rw [radialMajorant, ite_eq_left hk, ← Real.rpow_mul_natCast (norm_nonneg _)]
    norm_num
  · have htail : Integrable (fun k : Space3 => (1 + ‖k‖) ^ (-(4 : ℝ))) volume :=
      integrable_one_add_norm (μ := volume) (by norm_num)
    refine htail.integrableOn.congr_fun (fun k hk => ?_) measurableSet_ball.compl
    have hk' : ¬ ‖k‖ < 1 := fun h => hk (by simpa only [Metric.mem_ball, dist_zero_right] using h)
    simp only [radialMajorant, ite_eq_right hk', inv_pow, ← pow_mul, Nat.reduceMul,
      Real.rpow_neg (by positivity : 0 ≤ 1 + ‖k‖), Real.rpow_ofNat]

private theorem weight_near (m : ℕ) (k : Space3) (hk : ‖k‖ < 1) :
    labelWeight m k * radialBound k ≤ (2 : ℝ) ^ (m + 1) * radialMajorant k := by
  by_cases hzero : k = 0
  · subst k
    simp [radialBound, radialMajorant, positionWeight, momentumWeight]
  have hpos : 0 < ‖k‖ := norm_pos_iff.mpr hzero
  have hsing : 1 ≤ ‖k‖ ^ (-3 / 4 : ℝ) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hpos hk.le (show (-3 / 4 : ℝ) ≤ 0 by norm_num)
  have hpow : (1 + ‖k‖) ^ m ≤ (2 : ℝ) ^ m :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hw : momentumWeight k = ‖k‖ ^ (-1 / 2 : ℝ) := by
    rw [momentumWeight, positionWeight, Real.sqrt_eq_rpow,
      show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (norm_nonneg _)]
  simp only [labelWeight, radialBound, radialMajorant, ite_eq_left hk, hw]
  calc
    _ ≤ ((2 : ℝ) ^ m * (2 * ‖k‖ ^ (-3 / 4 : ℝ))) * ‖k‖ ^ (-1 / 2 : ℝ) := by
      gcongr
      linarith
    _ = _ := by
      rw [pow_succ, mul_assoc, mul_assoc (2 : ℝ), ← Real.rpow_add hpos,
        show (-3 / 4 : ℝ) + -1 / 2 = -5 / 4 by norm_num]
      ring

private theorem weight_far (m : ℕ) (k : Space3) (hk : 1 ≤ ‖k‖) :
    labelWeight m k * radialBound k ≤ (2 : ℝ) * (1 + ‖k‖) ^ (m + 1) := by
  have hp := Real.rpow_le_one_of_one_le_of_nonpos hk (show (-3 / 4 : ℝ) ≤ 0 by norm_num)
  rw [labelWeight, radialBound, ite_eq_right (not_lt.mpr hk), pow_succ]
  calc
    _ ≤ ((1 + ‖k‖) ^ m * 2) * (1 + ‖k‖) := by
      gcongr
      linarith
    _ = _ := by ring

private def labelSeminorm (m : ℕ) : Seminorm ℝ 𝓢(Space3, ℂ) :=
  (Finset.Iic (m + 3, 0)).sup (schwartzSeminormFamily ℝ Space3 ℂ)

private def boundConstant (m : ℕ) : ℝ := (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 3)

private theorem weighted_norm_le (m : ℕ) {v : Space3 → ℝ}
    (hv : ∀ k, |v k| ≤ radialBound k) (f : 𝓢(Space3, ℂ)) (k : Space3) :
    ‖((labelWeight m k * v k : ℝ) : ℂ) * f k‖ ≤
      (boundConstant m * labelSeminorm m f) * radialMajorant k := by
  have hseminorm {d : ℕ} (hd : d ≤ m + 3) :
      (1 + ‖k‖) ^ d * ‖f k‖ ≤ (2 : ℝ) ^ (m + 3) * labelSeminorm m f := by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜 := ℝ) (m := (m + 3, 0)) hd (n := 0) le_rfl f k
    change (1 + ‖k‖) ^ d * ‖iteratedFDeriv ℝ 0 f k‖ ≤
      (2 : ℝ) ^ (m + 3) * labelSeminorm m f at h
    simpa only [norm_iteratedFDeriv_zero] using h
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (labelWeight_nonneg m k)]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hv k) (labelWeight_nonneg m k)) (norm_nonneg _)).trans
  by_cases hk : ‖k‖ < 1
  · calc
      _ ≤ ((2 : ℝ) ^ (m + 1) * radialMajorant k) * ‖f k‖ :=
        mul_le_mul_of_nonneg_right (weight_near m k hk) (norm_nonneg _)
      _ ≤ ((2 : ℝ) ^ (m + 1) * radialMajorant k) * ((2 : ℝ) ^ (m + 3) * labelSeminorm m f) :=
        mul_le_mul_of_nonneg_left (by simpa using hseminorm (d := 0) (by omega))
          (mul_nonneg (by positivity) (radialMajorant_nonneg k))
      _ = _ := by rw [boundConstant]; ring
  · have htwo : (2 : ℝ) ≤ 2 ^ (m + 1) := by
      simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (show 1 ≤ m + 1 by omega))
    calc
      _ ≤ (2 * (1 + ‖k‖) ^ (m + 1)) * ‖f k‖ :=
        mul_le_mul_of_nonneg_right (weight_far m k (not_lt.mp hk)) (norm_nonneg _)
      _ ≤ ((2 : ℝ) ^ (m + 1) * (1 + ‖k‖) ^ (m + 1)) * ‖f k‖ := by
        gcongr
      _ ≤ _ := by
        rw [radialMajorant, ite_eq_right hk, ← div_eq_mul_inv, le_div_iff₀ (by positivity), boundConstant]
        have hp : (1 + ‖k‖) ^ (m + 3) = (1 + ‖k‖) ^ (m + 1) * (1 + ‖k‖) ^ 2 :=
          pow_add _ (m + 1) 2
        calc
          _ = (2 : ℝ) ^ (m + 1) * ((1 + ‖k‖) ^ (m + 3) * ‖f k‖) := by rw [hp]; ring
          _ ≤ _ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (hseminorm le_rfl) (by positivity)

private theorem weighted_memLp (m : ℕ) {v : Space3 → ℝ} (hm : Measurable v)
    (hv : ∀ k, |v k| ≤ radialBound k) (f : 𝓢(Space3, ℂ)) :
    MemLp (fun k => ((labelWeight m k * v k : ℝ) : ℂ) * f k) 2 volume := by
  refine (radialMajorant_memLp.const_mul (boundConstant m * labelSeminorm m f)).mono ?_ ?_
  · have hw := measurable_labelWeight m
    exact ((Complex.continuous_ofReal.measurable.comp (hw.mul hm)).mul
      f.continuous.measurable).aestronglyMeasurable
  · refine ae_of_all _ fun k => ?_
    have hn : 0 ≤ (boundConstant m * labelSeminorm m f) * radialMajorant k :=
      mul_nonneg (mul_nonneg (by unfold boundConstant; positivity) (apply_nonneg _ _))
        (radialMajorant_nonneg k)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using weighted_norm_le m hv f k

private def weightedLp (m : ℕ) {v : Space3 → ℝ} (hm : Measurable v)
    (hv : ∀ k, |v k| ≤ radialBound k) (f : 𝓢(Space3, ℂ)) : MomentumLp :=
  (weighted_memLp m hm hv f).toLp _

private theorem weightedLp_coe (m : ℕ) {v : Space3 → ℝ} (hm : Measurable v)
    (hv : ∀ k, |v k| ≤ radialBound k) (f : 𝓢(Space3, ℂ)) :
    (weightedLp m hm hv f : Space3 → ℂ) =ᵐ[volume] fun k =>
      ((labelWeight m k * v k : ℝ) : ℂ) * f k :=
  (weighted_memLp m hm hv f).coeFn_toLp

def weightedSchwartz (m : ℕ) {v : Space3 → ℝ} (hm : Measurable v)
    (hv : ∀ k, |v k| ≤ radialBound k) : 𝓢(Space3, ℂ) →L[ℝ] MomentumLp := by
  refine SchwartzMap.mkCLMtoNormedSpace (weightedLp m hm hv) ?_ ?_ ?_
  · intro f g
    apply Lp.ext
    filter_upwards [weightedLp_coe m hm hv (f + g), weightedLp_coe m hm hv f,
      weightedLp_coe m hm hv g, Lp.coeFn_add (weightedLp m hm hv f) (weightedLp m hm hv g)]
      with k hfg hf hg hsum
    rw [hfg, hsum]
    simp [hf, hg, mul_add]
  · intro r f
    apply Lp.ext
    filter_upwards [weightedLp_coe m hm hv (r • f), weightedLp_coe m hm hv f,
      Lp.coeFn_smul r (weightedLp m hm hv f)] with k hrf hf hs
    rw [hrf, RingHom.id_apply, hs]
    simp [hf, Complex.real_smul, mul_left_comm]
  · let G := radialMajorant_memLp.toLp radialMajorant
    refine ⟨Finset.Iic (m + 3, 0), boundConstant m * ‖G‖,
      mul_nonneg (by unfold boundConstant; positivity) (norm_nonneg _), fun f => ?_⟩
    change ‖weightedLp m hm hv f‖ ≤ (boundConstant m * ‖G‖) * labelSeminorm m f
    let C := boundConstant m * labelSeminorm m f
    have hc : 0 ≤ C := mul_nonneg (by unfold boundConstant; positivity) (apply_nonneg _ _)
    calc
      _ ≤ ‖C • G‖ := by
        apply Lp.norm_le_norm_of_ae_le
        filter_upwards [weightedLp_coe m hm hv f, Lp.coeFn_smul C G,
          radialMajorant_memLp.coeFn_toLp] with k hf hc' hG
        rw [hf, hc', Pi.smul_apply, show G k = radialMajorant k from hG, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg hc, Real.norm_eq_abs, abs_of_nonneg (radialMajorant_nonneg k)]
        exact weighted_norm_le m hv f k
      _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]; unfold C; ring

theorem weightedSchwartz_coe (m : ℕ) {v : Space3 → ℝ} (hm : Measurable v)
    (hv : ∀ k, |v k| ≤ radialBound k) (f : 𝓢(Space3, ℂ)) :
    (weightedSchwartz m hm hv f : Space3 → ℂ) =ᵐ[volume] fun k =>
      ((labelWeight m k * v k : ℝ) : ℂ) * f k :=
  weightedLp_coe m hm hv f

end LabelBounds
end QG.Boson
