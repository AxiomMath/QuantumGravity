import QG.Boson.WeightedPair
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! The infrared cost of two output removal weights on the original
two-leg momentum plane. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition WeightedPair

open private firstLeg_removedSymbol from QG.Boson.WeightedPair
open private removal_scalar_bound from QG.Boson.WeightedPair.Radial

private def probePairShape (x : Space3) : ℝ :=
  ‖x‖⁻¹ * ((max 1 ‖x‖)^3)⁻¹

private theorem probePairShape_measurable : Measurable probePairShape := by
  unfold probePairShape
  fun_prop

private theorem probePairShape_nonneg (x : Space3) : 0 ≤ probePairShape x := by
  unfold probePairShape
  positivity

private theorem probePairShape_integrable : Integrable probePairShape := by
  let B := Metric.ball (0 : Space3) 2
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hIn : IntegrableOn probePairShape B volume := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1)
      (by norm_num) (by norm_num) _ probePairShape_measurable.aestronglyMeasurable
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (probePairShape_nonneg x), one_mul, Real.rpow_neg_one]
    apply mul_le_of_le_one_right (inv_nonneg.mpr (norm_nonneg _))
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_max_left _ _))
  have hRef : Integrable (fun x : Space3 => (1 + ‖x‖) ^ (-4 : ℝ)) volume := by
    exact integrable_one_add_norm (by norm_num [Space3, finrank_euclideanSpace])
  have hOut : IntegrableOn probePairShape Bᶜ volume := by
    refine ((hRef.const_mul 16).integrableOn (s := Bᶜ)).mono'
      probePairShape_measurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hB.compl] with x hx
    have hr : 2 ≤ ‖x‖ := by
      exact le_of_not_gt (fun h => hx (mem_ball_zero_iff.mpr h))
    have hr₁ : 1 ≤ ‖x‖ := (by norm_num : (1 : ℝ) ≤ 2).trans hr
    have hr₀ : 0 < ‖x‖ := zero_lt_one.trans_le hr₁
    rw [Real.norm_of_nonneg (probePairShape_nonneg x), probePairShape, max_eq_right hr₁,
      ← mul_inv, ← pow_succ', Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖x‖)
      (show 1 + ‖x‖ ≤ 2 * ‖x‖ by linarith) 4
    refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq ?_
    rw [mul_pow, mul_left_comm, inv_mul_cancel₀ (by positivity), mul_one]
    norm_num
  have h := hIn.union hOut
  rwa [union_compl_self, integrableOn_univ] at h

private def probePairFibre (p : Space3 × Space3) : ℝ :=
  let s := (‖p.2‖/2)⁻¹
  s^4 * probePairShape (s • p.1)

private theorem probePairFibre_measurable : Measurable probePairFibre := by
  unfold probePairFibre
  have hs : Measurable (fun p : Space3 × Space3 => (‖p.2‖/2)⁻¹) := by fun_prop
  exact (hs.pow_const 4).mul (probePairShape_measurable.comp (hs.smul measurable_fst))

private theorem probePairFibre_nonneg (p : Space3 × Space3) : 0 ≤ probePairFibre p := by
  unfold probePairFibre
  exact mul_nonneg (by positivity) (probePairShape_nonneg _)

private theorem probePairFibre_eq {z : Space3} (hz : 0 < ‖z‖) (x : Space3) :
    probePairFibre (x,z) = ‖x‖⁻¹ * ((max (‖z‖/2) ‖x‖)^3)⁻¹ := by
  let R := ‖z‖/2
  have hR : 0 < R := by dsimp only [R]; positivity
  have he : R⁻¹ * max R ‖x‖ = max 1 (R⁻¹ * ‖x‖) := by
    rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr hR.le), inv_mul_cancel₀ hR.ne']
  change R⁻¹^4 * (‖R⁻¹ • x‖⁻¹ * ((max 1 ‖R⁻¹ • x‖)^3)⁻¹) =
    ‖x‖⁻¹ * ((max R ‖x‖)^3)⁻¹
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ← he,
    mul_pow, mul_inv, mul_inv]
  simp only [inv_pow, inv_inv]
  field_simp

private theorem probePairFibre_lintegral (z : Space3) :
    (∫⁻ x : Space3, ENNReal.ofReal (probePairFibre (x,z))) =
      ENNReal.ofReal (2 * ‖z‖⁻¹) * ENNReal.ofReal (∫ x, probePairShape x) := by
  rcases (norm_nonneg z).eq_or_lt with hz | hz
  · simp [probePairFibre, ← hz]
  let R := ‖z‖/2
  have hR : 0 < R := by dsimp only [R]; positivity
  let F (x : Space3) := ENNReal.ofReal (probePairShape x)
  have hF : Measurable F := probePairShape_measurable.ennreal_ofReal
  change (∫⁻ x : Space3, ENNReal.ofReal (R⁻¹^4 * probePairShape (R⁻¹ • x))) = _
  simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ R⁻¹^4)]
  change (∫⁻ x : Space3, ENNReal.ofReal (R⁻¹^4) * F (R⁻¹ • x)) = _
  have hS : Measurable (fun x : Space3 => F (R⁻¹ • x)) := hF.comp (measurable_const_smul _)
  rw [lintegral_const_mul _ hS, ← lintegral_map hF (measurable_const_smul R⁻¹),
    Measure.map_addHaar_smul volume (inv_ne_zero hR.ne'), lintegral_smul_measure, smul_eq_mul,
    show Module.finrank ℝ Space3 = 3 from by simp [Space3],
    show (R⁻¹ ^ 3)⁻¹ = R^3 by simp, abs_of_nonneg (pow_nonneg hR.le _), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ofReal_integral_eq_lintegral_ofReal
      probePairShape_integrable (Eventually.of_forall probePairShape_nonneg)]
  congr 2
  dsimp only [R]
  field_simp

private theorem rpow_neg_half_sq {r : ℝ} (hr : 0 ≤ r) :
    (r ^ (-1 / 2 : ℝ)) ^ (2 : ℕ) = r⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr]
  norm_num [Real.rpow_neg_one]

private theorem ordered_probePair_coeff {C L : ℝ} {x y z : Space3}
    (hC : 0 ≤ C) (hL₀ : 0 ≤ L) (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) (hz : 0 < ‖z‖)
    (hxy : ‖x‖ ≤ ‖y‖) (hy₂ : ‖y‖ ≤ 2) (hzy : ‖z‖ ≤ 2 * ‖y‖)
    (hL : L ≤ C / ‖y‖) :
    (L * removalWeight x * removalWeight y)^2 ≤ (9*C)^2 * probePairFibre (x,z) := by
  let r := ‖x‖
  let s := ‖y‖
  have hb : max (‖z‖/2) r ≤ s := max_le (by linarith) hxy
  have hb₀ : 0 < max (‖z‖/2) r := hx.trans_le (le_max_right _ _)
  have hMul : L * removalWeight x * removalWeight y ≤
      C / s * (3 * r ^ (-1 / 2 : ℝ)) * (3 * s ^ (-1 / 2 : ℝ)) := by
    exact mul_le_mul
      (mul_le_mul hL (removal_scalar_bound hx (hxy.trans hy₂)) (removalWeight_nonneg _)
        (by positivity))
      (removal_scalar_bound hy hy₂) (removalWeight_nonneg _) (by positivity)
  calc
    _ ≤ (C / s * (3 * r ^ (-1 / 2 : ℝ)) * (3 * s ^ (-1 / 2 : ℝ)))^2 :=
      pow_le_pow_left₀ (mul_nonneg (mul_nonneg hL₀ (removalWeight_nonneg _))
        (removalWeight_nonneg _)) hMul 2
    _ = (C^2 / s^2) * (3^2 * r⁻¹) * (3^2 * s⁻¹) := by
      simp only [mul_pow, div_pow]
      rw [rpow_neg_half_sq (r := r) hx.le, rpow_neg_half_sq (r := s) hy.le]
    _ = (9*C)^2 * (r⁻¹ * (s^3)⁻¹) := by
      rw [show s^3 = s * s^2 by ring, mul_inv]
      ring
    _ ≤ (9*C)^2 * (r⁻¹ * (max (‖z‖/2) r ^ 3)⁻¹) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (inv_le_inv₀ (by positivity) (by positivity) |>.mpr
            (pow_le_pow_left₀ hb₀.le hb 3)) (inv_nonneg.mpr hx.le)) (sq_nonneg _)
    _ = _ := by rw [probePairFibre_eq hz]

private theorem weightedPairKernel_probe_sq_le (C : ℝ) (hC : 0 ≤ C) (n : ℕ)
    {K : Shell 3 → ℂ} (hK : ∀ k i, ‖K k‖ ≤ C * shellMajorant n (k i))
    (f : Amp) (a : Component) (p : Space3 × Space3) :
    ‖weightedPairKernel a K f p‖ ^ 2 ≤ (9*C)^2 *
      (probePairFibre (p.1, -p.1 - p.2) * ‖f (-p.1 - p.2) a‖^2 +
       probePairFibre (p.2, -p.1 - p.2) * ‖f (-p.1 - p.2) a‖^2) := by
  let z := -p.1 - p.2
  let k : Shell 3 := ![z, p.1, p.2]
  by_cases hw : K k = 0
  · have he : weightedPairKernel a K f p = 0 := by
      change K k * f z a * removalWeight p.1 * removalWeight p.2 = 0
      simp [hw]
    rw [he, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (add_nonneg
      (mul_nonneg (probePairFibre_nonneg _) (sq_nonneg _))
      (mul_nonneg (probePairFibre_nonneg _) (sq_nonneg _)))
  have hz : 0 < ‖z‖ := (shellMajorant_support hw (hK k 0)).1
  have hx : 0 < ‖p.1‖ ∧ ‖p.1‖ ≤ 2 ∧ ‖K k‖ ≤ C / ‖p.1‖ :=
    shellMajorant_support hw (hK k 1)
  have hy : 0 < ‖p.2‖ ∧ ‖p.2‖ ≤ 2 ∧ ‖K k‖ ≤ C / ‖p.2‖ :=
    shellMajorant_support hw (hK k 2)
  have htri : ‖z‖ ≤ ‖p.1‖ + ‖p.2‖ := by
    simpa only [norm_neg] using norm_sub_le (-p.1) p.2
  have hnorm : ‖weightedPairKernel a K f p‖ =
      (‖K k‖ * removalWeight p.1 * removalWeight p.2) * ‖f z a‖ := by
    change ‖K k * f z a * removalWeight p.1 * removalWeight p.2‖ = _
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (removalWeight_nonneg _)]
    ring
  rw [hnorm, mul_pow, mul_add]
  rcases le_total ‖p.1‖ ‖p.2‖ with ho | ho
  · have hb := ordered_probePair_coeff hC (norm_nonneg (K k)) hx.1 hy.1 hz ho hy.2.1
      (htri.trans (by linarith)) hy.2.2
    rw [← mul_assoc, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (sq_nonneg _) (probePairFibre_nonneg _))
        (sq_nonneg _)))
  · have hb := ordered_probePair_coeff hC (norm_nonneg (K k)) hy.1 hx.1 hz ho hx.2.1
      (htri.trans (by linarith)) hx.2.2
    rw [mul_right_comm ‖K k‖ _ _] at hb
    rw [← mul_assoc, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg (mul_nonneg (sq_nonneg _) (probePairFibre_nonneg _))
        (sq_nonneg _)))

private theorem probePair_label_sq (f : Amp) (a : Component) (z : Space3) :
    ‖z‖⁻¹ * ‖f z a‖^2 ≤ ‖weightAmp removalWeight f z a‖^2 := by
  rw [weightAmp, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (removalWeight_nonneg z), mul_pow, ← rpow_neg_half_sq (norm_nonneg z)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) (le_add_of_nonneg_left zero_le_one) 2)
    (sq_nonneg _)

private theorem probePair_plane_lintegral {f : Amp} (hf : Amplitude f)
    (hw : Amplitude (weightAmp removalWeight f)) (a : Component) (i : Fin 3) (hi : i ≠ 2) :
    (∫⁻ p, ENNReal.ofReal (probePairFibre (planeTriple p i, planeTriple p 2) *
      ‖f (planeTriple p 2) a‖^2)) ≤
      ENNReal.ofReal (2 * (∫ x, probePairShape x) * normAmp (weightAmp removalWeight f)^2) := by
  let B (z : Space3) := ENNReal.ofReal (‖f z a‖^2)
  let H (p : Space3 × Space3) := ENNReal.ofReal (probePairFibre p) * B p.2
  have hB : AEMeasurable B volume := ((hf.1 a).aestronglyMeasurable.aemeasurable.norm.pow_const 2).ennreal_ofReal
  have hH : AEMeasurable H (volume : Measure (Space3 × Space3)) :=
    probePairFibre_measurable.ennreal_ofReal.aemeasurable.mul
      (hB.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  let J := ∫ x, probePairShape x
  have hJ : 0 ≤ J := integral_nonneg probePairShape_nonneg
  have hmp := plane_pair i 2 hi
  have hChange : (∫⁻ p, H (planeTriple p i, planeTriple p 2)) = ∫⁻ p, H p := by
    calc
      _ = ∫⁻ p, H p ∂Measure.map (fun p => (planeTriple p i, planeTriple p 2)) volume :=
        (lintegral_map' (f := H) (hmp.map_eq.symm ▸ hH) hmp.measurable.aemeasurable).symm
      _ = _ := by rw [hmp.map_eq]
  calc
    _ = ∫⁻ p, H (planeTriple p i, planeTriple p 2) :=
      lintegral_congr fun p => ENNReal.ofReal_mul (probePairFibre_nonneg _)
    _ = ∫⁻ z : Space3, ∫⁻ x : Space3, H (x,z) := by
      rw [hChange, Measure.volume_eq_prod, lintegral_prod_symm H]
      exact hH
    _ ≤ ∫⁻ z : Space3, ENNReal.ofReal (2 * J) * ENNReal.ofReal (‖weightAmp removalWeight f z a‖^2) := by
      apply lintegral_mono
      intro z
      change (∫⁻ x : Space3, ENNReal.ofReal (probePairFibre (x,z)) * B z) ≤ _
      have hm : Measurable (fun x : Space3 => ENNReal.ofReal (probePairFibre (x,z))) :=
        probePairFibre_measurable.ennreal_ofReal.comp (measurable_id.prodMk measurable_const)
      rw [lintegral_mul_const _ hm, probePairFibre_lintegral]
      have he : ENNReal.ofReal (2 * ‖z‖⁻¹) * ENNReal.ofReal J * B z =
          ENNReal.ofReal (2 * J) * ENNReal.ofReal (‖z‖⁻¹ * ‖f z a‖^2) := by
        simp only [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg z)), B]
        ac_rfl
      rw [he]
      exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (probePair_label_sq f a z)) zero_le
    _ ≤ _ := by
      rw [lintegral_const_mul'' _ ((hw.1 a).aestronglyMeasurable.aemeasurable.norm.pow_const 2).ennreal_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal (sqInt (hw.1 a)) (Eventually.of_forall fun _ => sq_nonneg _),
        ← ENNReal.ofReal_mul (mul_nonneg zero_le_two hJ)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (component_sq_le a hw) (mul_nonneg zero_le_two hJ))

/-- Two removed output legs on the actual momentum plane cost the probe
infrared weight on the input and one constant independent of the first
retained dyadic. -/
theorem weightedPair_probe_infrared_bound (C : ℝ) (hC : 0 < C) :
    ∃ D > (0 : ℝ), ∀ (n : ℕ) (K : Shell 3 → ℂ), Measurable K →
      (∀ k i, ‖K k‖ ≤ C * shellMajorant n (k i)) →
      ∀ (f : Amp), Amplitude f → Amplitude (weightAmp removalWeight f) →
      ∀ a : Component, MemLp (weightedPairKernel a K f) 2 volume ∧
        (∫ p, ‖weightedPairKernel a K f p‖^2) ≤ D * normAmp (weightAmp removalWeight f)^2 := by
  let J := ∫ x, probePairShape x
  have hJ : 0 ≤ J := integral_nonneg probePairShape_nonneg
  let D := (9*C)^2 * (4 * J) + 1
  refine ⟨D, by dsimp only [D]; positivity, fun n K hKm hK f hf hw a => ?_⟩
  let F := weightedPairKernel a K f
  let G (i : Fin 3) (p : Space3 × Space3) := ENNReal.ofReal
    (probePairFibre (planeTriple p i, planeTriple p 2) * ‖f (planeTriple p 2) a‖^2)
  let c := ENNReal.ofReal ((9*C)^2)
  have hG (i : Fin 3) : AEMeasurable (G i) volume := by
    have hm : Measurable (fun p => probePairFibre (planeTriple p i, planeTriple p 2)) :=
      probePairFibre_measurable.comp ((plane_leg_quasiMeasurePreserving i).measurable.prodMk
        (plane_leg_quasiMeasurePreserving 2).measurable)
    have hb := (hf.1 a).aestronglyMeasurable.aemeasurable.norm.pow_const 2
    exact (hm.aemeasurable.mul (hb.comp_quasiMeasurePreserving
      (plane_leg_quasiMeasurePreserving 2))).ennreal_ofReal
  have hLi : (∫⁻ p, ENNReal.ofReal (‖F p‖^2)) ≤ ENNReal.ofReal (D * normAmp (weightAmp removalWeight f)^2) := by
    calc
      _ ≤ ∫⁻ p, c * (G 0 p + G 1 p) := by
        apply lintegral_mono
        intro p
        simp only [c, G]
        rw [← ENNReal.ofReal_add (mul_nonneg (probePairFibre_nonneg _) (sq_nonneg _))
          (mul_nonneg (probePairFibre_nonneg _) (sq_nonneg _)), ← ENNReal.ofReal_mul (sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (weightedPairKernel_probe_sq_le C hC.le n hK f a p)
      _ = c * ((∫⁻ p, G 0 p) + ∫⁻ p, G 1 p) := by
        have hs : AEMeasurable (fun p => G 0 p + G 1 p) volume := (hG 0).add (hG 1)
        rw [lintegral_const_mul'' _ hs, lintegral_add_left' (hG 0)]
      _ ≤ c * (ENNReal.ofReal (2 * J * normAmp (weightAmp removalWeight f)^2) +
          ENNReal.ofReal (2 * J * normAmp (weightAmp removalWeight f)^2)) :=
        mul_le_mul_of_nonneg_left (add_le_add (probePair_plane_lintegral hf hw a 0 (by decide))
          (probePair_plane_lintegral hf hw a 1 (by decide))) zero_le
      _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        dsimp only [D]
        nlinarith only [sq_nonneg (normAmp (weightAmp removalWeight f))]
  have hF := firstLeg_meas a (measurable_removedSymbol hKm) hf
  rw [firstLeg_removedSymbol] at hF
  have hInt : Integrable (fun p => ‖F p‖^2) := by
    refine ⟨hF.norm.pow 2, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    simpa only [Real.enorm_of_nonneg (sq_nonneg _)] using hLi.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq_norm hF).mpr hInt, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ => sq_nonneg _)]
  exact hLi

end QG.Scalar.Fields
