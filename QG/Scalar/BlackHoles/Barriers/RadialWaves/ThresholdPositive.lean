import QG.Scalar.BlackHoles.Barriers.RadialWaves.ThresholdWave

/-! Positivity of the zero-frequency incoming solution for a repulsive
radial potential. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Barriers

private def zeroValueMap (x : ℝ) : (ℂ × ℂ) →L[ℝ] ℝ :=
  Complex.reCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℂ) + x • (ContinuousLinearMap.snd ℝ ℂ ℂ))

private theorem zeroValueMap_apply (x : ℝ) (q : ℂ × ℂ) :
    zeroValueMap x q = (q.1 + (x : ℂ)*q.2).re := by
  rfl

private theorem zeroValueMap_kernel (V : ℝ → ℝ) (x t : ℝ) (q : ℂ × ℂ) :
    zeroValueMap x (thresholdKernel V 0 0 t q) = (x-t)*V t*zeroValueMap t q := by
  simp only [zeroValueMap_apply, thresholdKernel,thresholdSin,thresholdCos,zero_mul,Real.sinc_zero,
    Real.cos_zero,mul_one,Complex.ofReal_one,one_mul,← Complex.ofReal_neg,← Complex.ofReal_mul,
    Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

private theorem thresholdWave_zero_value {V : ℝ → ℝ} (x : ℝ) :
    (thresholdWave V 0 x).re = zeroValueMap x (thresholdPair V 0 x) := by
  simp [thresholdWave,zeroValueMap_apply,thresholdCos,thresholdSin]

/-- Every iterate in the reconstructed zero-frequency value is
nonnegative, and the zeroth iterate equals one. -/
theorem thresholdWave_zero_re_ge_one {V : ℝ → ℝ} (hV : Continuous V)
    (hM : Integrable (thresholdEnvelope V)) (hpos : ∀ x, 0 ≤ V x) (x : ℝ) :
    1 ≤ (thresholdWave V 0 x).re := by
  let K := thresholdKernel V 0
  let b := thresholdDatum 0
  let M := thresholdEnvelope V
  have hK := thresholdKernel_on hV hM 0
  have hb : ‖b‖ ≤ 1 := thresholdDatum_norm (by norm_num)
  have hz : (0 : ℂ) ∈ (univ : Set ℂ) := mem_univ _
  have hint (n : ℕ) : Integrable (fun t => K 0 t (iterateWave K b n 0 t)) := by
    refine (majorant_integrable hK.cont hM hK.nonneg n).mono'
      (hK.continuous 0 hz (iterate_continuous hK hb hz n)).aestronglyMeasurable ?_
    exact .of_forall fun t => (hK.bound 0 hz t _).trans
      (mul_le_mul_of_nonneg_left (iterate_bound hK hb hz n t) (hK.nonneg t))
  have hbase (y : ℝ) : zeroValueMap y b = 1 := by simp [b,thresholdDatum,zeroValueMap_apply]
  have hn (n : ℕ) (y : ℝ) : 0 ≤ zeroValueMap y (iterateWave K b n 0 y) := by
    induction n generalizing y with
    | zero => rw [iterateWave,hbase]; exact zero_le_one
    | succ n ih =>
      rw [iterateWave,← (zeroValueMap y).integral_comp_comm (hint n).integrableOn]
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Iic (a := y))] with t ht
      change t ≤ y at ht
      exact (zeroValueMap_kernel V y t _).symm ▸
        mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) (hpos t)) (ih t)
  have hsum : HasSum (fun n => zeroValueMap x (iterateWave K b n 0 x))
      (zeroValueMap x (thresholdPair V 0 x)) :=
    (series_hasSum hK hb hz x).map (zeroValueMap x) (zeroValueMap x).continuous
  rw [thresholdWave_zero_value, ← hsum.tsum_eq]
  simpa only [iterateWave,hbase] using hsum.summable.le_tsum 0 (fun n _ => hn n x)

private def velocityRealMap : (ℂ × ℂ) →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)

private theorem velocityRealMap_kernel (V : ℝ → ℝ) (t : ℝ) (q : ℂ × ℂ) :
    velocityRealMap (thresholdKernel V 0 0 t q) = V t * zeroValueMap t q := by
  change ((thresholdKernel V 0 0 t q).2).re = _
  simp [thresholdKernel,thresholdCos,thresholdSin,zeroValueMap_apply,Complex.mul_re]

/-- Beyond a nontrivial nonnegative potential the threshold solution has
strictly positive radial slope. This rules out a zero-energy resonance
for the incoming-normalized solution. -/
theorem thresholdVelocity_zero_re_pos {V : ℝ → ℝ} (hV : Continuous V)
    (hM : Integrable (thresholdEnvelope V)) (hpos : ∀ t, 0 ≤ V t)
    {x y : ℝ} (hVx : ∀ t > x, V t = 0) (hy : 0 < V y) :
    0 < (thresholdVelocity V 0 x).re := by
  let K := thresholdKernel V 0
  let b := thresholdDatum 0
  let f (t : ℝ) := velocityRealMap (K 0 t (thresholdPair V 0 t))
  have hK := thresholdKernel_on hV hM 0
  have hb : ‖b‖ ≤ 1 := thresholdDatum_norm (by norm_num)
  have hz : (0:ℂ) ∈ (univ : Set ℂ) := mem_univ _
  have hf : Integrable f := velocityRealMap.integrable_comp (series_integrable hK hb hz)
  have hfc : Continuous f := velocityRealMap.continuous.comp
    (hK.continuous 0 hz (series_continuous hK hb hz))
  have hVf (t : ℝ) : f t = V t*(thresholdWave V 0 t).re := by
    rw [thresholdWave_zero_value]
    exact velocityRealMap_kernel V t _
  have hgood : 0 < ∫ t, f t := by
    refine integral_pos_of_integrable_nonneg_nonzero (x := y) hfc hf (fun t => ?_) ?_
    · rw [hVf]
      exact mul_nonneg (hpos t) (zero_le_one.trans (thresholdWave_zero_re_ge_one hV hM hpos t))
    · rw [hVf]
      exact (mul_pos hy (zero_lt_one.trans_le (thresholdWave_zero_re_ge_one hV hM hpos y))).ne'
  have hvanish : (∫ t in Ioi x,f t) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0:ℝ))
      (fun t ht => by rw [hVf,hVx t ht,zero_mul]),integral_zero]
  have heq : (thresholdVelocity V 0 x).re = ∫ t in Iic x,f t := by
    have he := series_eq hK hb hz x
    change thresholdPair V 0 x = b + ∫ t in Iic x, K 0 t (thresholdPair V 0 t) at he
    have h' : (thresholdVelocity V 0 x).re = velocityRealMap (thresholdPair V 0 x) := by
      simp [thresholdVelocity,thresholdCos,velocityRealMap]
    have hint : IntegrableOn (fun t => K 0 t (thresholdPair V 0 t)) (Iic x) :=
      (series_integrable hK hb hz).integrableOn
    rw [h',he,map_add,← velocityRealMap.integral_comp_comm hint]
    simp [b,thresholdDatum,velocityRealMap,f]
  rw [heq]
  have hsum := integral_add_compl (s := Iic x) measurableSet_Iic hf
  rw [compl_Iic,hvanish,add_zero] at hsum
  exact hsum.symm ▸ hgood

end QG.Scalar.Barriers
