import QG.Scalar.Scattering.Collision.Angular.ChargeSeed
import QG.Scalar.Scattering.Collision.Angular.ChargeDeflectionMass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The ordered charge equation supplies a quantitative infrared charge ratio. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

private theorem hardCharge_hStar_pos : 0 < hStar := by
  unfold hStar
  positivity

private theorem split_hardCharge {e : ℝ} (he : 0 < e) : Ioc 0 e ∪ Ioi e = Ioi 0 := by
  ext t
  simp only [mem_union, mem_Ioc, mem_Ioi]
  exact ⟨fun h => h.elim And.left he.trans, fun ht =>
    (le_or_gt t e).imp (fun h => ⟨ht, h⟩) id⟩

private theorem hardCharge_integral_bound (c : Constants) (A : CollisionData) (r : ChargeTrial)
    (heq : OrderedChargeEquation c (withTrialCharge A r)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝[>] (0 : ℝ),
      (∫ t in Ioi 0, trialDeflection c A r t / (t + y / hStar)) ≤
        C * (1 + |Real.log y|) := by
  obtain ⟨e, he, P, _, hP, _, henv, _⟩ := trialDeflection_uniform_envelope c A
  obtain ⟨M, hM⟩ := trialDeflection_uniform_mass c A
  let C := P * (hStar + |Real.log e| + 1) + (M : ℝ) / e
  have hstar := hardCharge_hStar_pos
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT he] with y hy
  let D := trialDeflection c A r
  let f := fun t => D t / (t + y / hStar)
  have hy' := hy.1
  have hye := hy.2
  have hfi : IntegrableOn f (Ioi 0) := (heq y hy').1
  have hi₀ : IntegrableOn f (Ioc 0 y) := hfi.mono_set fun _ ht => ht.1
  have hi₁ : IntegrableOn f (Ioc y e) := hfi.mono_set fun _ ht => hy'.trans ht.1
  have hi₂ : IntegrableOn f (Ioi e) := hfi.mono_set fun _ ht => he.trans ht
  have hlow : (∫ t in Ioc 0 y, f t) ≤ P * hStar := by
    calc
      _ ≤ ∫ _t in Ioc 0 y, P / (y / hStar) := by
        refine setIntegral_mono_on hi₀ (integrableOn_const (by simp)) measurableSet_Ioc fun t ht => ?_
        have hpos := div_pos hy' hstar
        exact (div_le_div_of_nonneg_right (henv r t ⟨ht.1, ht.2.trans hye⟩)
          (add_nonneg ht.1.le hpos.le)).trans
          (div_le_div_of_nonneg_left hP hpos (le_add_of_nonneg_left ht.1.le))
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, sub_zero, max_eq_left hy'.le]
        field_simp [hy'.ne', hstar.ne']
  have hmid : (∫ t in Ioc y e, f t) ≤ P * (|Real.log e| + |Real.log y|) := by
    have hi : IntegrableOn (fun t => P * t⁻¹) (Ioc y e) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hye]
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hye]
      exact continuousOn_const.mul (continuousOn_id.inv₀ fun t ht => (hy'.trans_le ht.1).ne')
    calc
      _ ≤ ∫ t in Ioc y e, P * t⁻¹ := by
        refine setIntegral_mono_on hi₁ hi measurableSet_Ioc fun t ht => ?_
        have ht' : 0 < t := hy'.trans ht.1
        rw [← div_eq_mul_inv]
        exact (div_le_div_of_nonneg_right (henv r t ⟨ht', ht.2⟩) (by positivity)).trans
          (div_le_div_of_nonneg_left hP ht' (le_add_of_nonneg_right (div_nonneg hy'.le hstar.le)))
      _ = P * Real.log (e/y) := by
        rw [← intervalIntegral.integral_of_le hye, intervalIntegral.integral_const_mul,
          integral_inv_of_pos hy' he]
      _ ≤ _ := by
        rw [Real.log_div he.ne' hy'.ne']
        have hE := le_abs_self (Real.log e)
        have hY := neg_le_abs (Real.log y)
        exact mul_le_mul_of_nonneg_left (by linarith only [hE, hY]) hP
  have htail : (∫ t in Ioi e, f t) ≤ (M : ℝ) / e := by
    have hm := (hM r).1
    have hm' : IntegrableOn D (Ioi e) := hm.mono_set fun _ ht => he.trans ht
    calc
      _ ≤ ∫ t in Ioi e, D t / e := by
        refine setIntegral_mono_on hi₂ (hm'.div_const _) measurableSet_Ioi fun t ht => ?_
        have ht' : e < t := ht
        exact div_le_div_of_nonneg_left (trialDeflection_nonneg c A r t) he
          (ht'.le.trans (le_add_of_nonneg_right (div_nonneg hy'.le hstar.le)))
      _ ≤ (∫ t in Ioi 0, D t) / e := by
        rw [integral_div]
        refine div_le_div_of_nonneg_right (setIntegral_mono_set hm ?_ ?_) he.le
        · exact ae_restrict_of_ae (Eventually.of_forall fun _ => trialDeflection_nonneg c A r _)
        · exact Eventually.of_forall fun _ ht => he.trans ht
      _ ≤ _ := div_le_div_of_nonneg_right (hM r).2 he.le
  have hsplit : Ioc 0 y ∪ Ioc y e = Ioc 0 e := by
    ext t
    simp only [mem_union, mem_Ioc]
    constructor
    · exact fun ht => ht.elim (fun ht => ⟨ht.1, ht.2.trans hye⟩) (fun ht => ⟨hy'.trans ht.1, ht.2⟩)
    · exact fun ht => (le_or_gt t y).imp (fun h => ⟨ht.1, h⟩) (fun h => ⟨h, ht.2⟩)
  have hdis : Disjoint (Ioc (0 : ℝ) y) (Ioc y e) := by
    refine disjoint_left.mpr fun t ht ht' => ?_
    exact (not_lt_of_ge ht.2) ht'.1
  change (∫ t in Ioi 0, f t) ≤ _
  rw [← split_hardCharge he, ← hsplit,
    setIntegral_union (hsplit ▸ Ioc_disjoint_Ioi_same) measurableSet_Ioi (hi₀.union hi₁) hi₂,
    setIntegral_union hdis measurableSet_Ioc hi₀ hi₁]
  have hCP : 0 ≤ C - P := by
    have h : C - P = P * (hStar + |Real.log e|) + (M : ℝ) / e := by
      dsimp only [C]
      ring
    rw [h]
    positivity
  have hextra := mul_nonneg hCP (abs_nonneg (Real.log y))
  dsimp only [C] at hextra ⊢
  nlinarith only [hlow, hmid, htail, hP, hextra]

/-- A solved canonical trial charge differs from its linear term by a
relative error bounded by the mass times one logarithm. -/
theorem orderedCharge_ratio_log (c : Constants) (A : CollisionData) (r : ChargeTrial)
    (heq : OrderedChargeEquation c (withTrialCharge A r)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝[>] (0 : ℝ),
      |(withTrialCharge A r).u y / y - 1| ≤ C * y * (1 + |Real.log y|) := by
  obtain ⟨B, hB, hb⟩ := hardCharge_integral_bound c A r heq
  let C := A.fixedPoint⁻¹ + A.strength * B
  have hg : 0 < A.fixedPoint := A.positive.1
  have hs : 0 < A.strength := A.positive.2.1
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  filter_upwards [hb, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with y hI hy
  let U := (withTrialCharge A r).u y
  let I := ∫ t in Ioi 0, trialDeflection c A r t / (t + y / hStar)
  let J := A.fixedPoint⁻¹ + A.strength * I
  have hy' := hy.1
  have hU : 0 < U := (withTrialCharge A r).positive.2.2.1 y hy'
  have hI₀ : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun t ht =>
    div_nonneg (trialDeflection_nonneg c A r t) (add_nonneg ht.le (div_nonneg hy'.le hardCharge_hStar_pos.le))
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hden : 0 < 1 + y * J := by positivity
  have hrec : U⁻¹ = y⁻¹ + J := by
    rw [← add_assoc]
    exact (heq y hy').2
  have hratio : U/y - 1 = -(y*J / (1 + y*J)) := by
    have hmul : (U/y) * (1 + y*J) = 1 := by
      calc
        _ = U * (y⁻¹ + J) := by field_simp [hy'.ne']
        _ = 1 := by rw [← hrec, mul_inv_cancel₀ hU.ne']
    rw [← neg_div]
    apply (eq_div_iff hden.ne').2
    linarith only [hmul]
  change |U/y - 1| ≤ _
  rw [hratio, abs_neg, abs_of_nonneg (div_nonneg (by positivity) hden.le)]
  calc
    _ ≤ y * J := (div_le_self (by positivity) (by linarith only [mul_nonneg hy'.le hJ]))
    _ ≤ C * y * (1+|Real.log y|) := by
      have hh := mul_le_mul_of_nonneg_left hI hs.le
      have hlog := mul_nonneg (inv_nonneg.mpr hg.le) (abs_nonneg (Real.log y))
      have hJb : J ≤ C * (1+|Real.log y|) := by
        dsimp only [J,C,I]
        nlinarith only [hh, hlog]
      calc
        _ ≤ y * (C * (1+|Real.log y|)) := mul_le_mul_of_nonneg_left hJb hy'.le
        _ = _ := by ring

end QG.Scalar.Scattering
