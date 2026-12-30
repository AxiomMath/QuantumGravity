import QG.Scalar.Geometry.ForwardRates.ForwardSecondMixedCoefficients
import QG.Scalar.Geometry.ForwardRates.ForwardSecondMixedFreeRates
import QG.Scalar.Geometry.ForwardRates.ForwardSecondMixedProducts

/-! Compact-date order-two bounds for the differentiated physical
load, using L⁶ for free metric values and L² for free rates. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal ContDiff

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Approximation

open private LoadCoordinates canonicalLoadPolynomial canonicalLoadPolynomial_smooth from QG.Scalar.Geometry.ForwardRates.ForwardSecondMixedDensity
open private freeMetricValues from QG.Scalar.Geometry.MassVariation.MassRayActualValueCoordinates
open private loadRateDegree loadRateDegree_pos loadRateDegree_le canonicalLoadPolynomial_scale
  load_polynomial_partial_value_scale load_polynomial_partial_rate_scale
  continuation_mixed_coefficient_word_price from QG.Scalar.Geometry.ForwardRates.ForwardSecondMixedCoefficients
open private ratePowerExponent from QG.Scalar.Geometry.MassVariation.MassRayHomogeneousMultiplier
open private holder_three_six holder_nnreal from QG.Scalar.Geometry.Dirichlet.PerturbHolder
open private firstOrderIndex from QG.Scalar.Geometry.MassVariation.MassRayWeakTranslationJets
open private holder_two_three from QG.Scalar.Geometry.MassVariation.MassRayCanonicalResidual

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

private local instance (i : AuxiliaryJet) : Fact (1 ≤ loadExponent i) := ⟨by
  cases i with
  | inl i =>
    change (1 : ℝ≥0∞) ≤ 6/5
    rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top
      (ENNReal.div_ne_top (by norm_num) (by norm_num))]
    norm_num [ENNReal.toReal_div]
  | inr i => norm_num [loadExponent]⟩

private theorem holder_three_halves_six : ENNReal.HolderTriple (3 / 2) 6 (6 / 5) := by
  simpa only [ENNReal.coe_div (show (2 : ℝ≥0) ≠ 0 by norm_num),
    ENNReal.coe_div (show (5 : ℝ≥0) ≠ 0 by norm_num), ENNReal.coe_ofNat] using
    holder_nnreal (3 / 2) 6 (6 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem freeMassRate_smooth {w : Amp} (hw : SmoothEnergy w) (i : RateIndex) (n : ℕ) :
    ContDiff ℝ n (freeMassRate w i) := by
  rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩
  · exact contDiff_const.mul (partialD_smooth (position_smooth_order hw _ _) _)
  · exact (velocity_smooth_order hw _ n).div_const _
  · exact velocity_smooth_order hw _ n
  · exact partialD_smooth (position_smooth_order hw _ _) _
  · exact contDiff_const
  · exact contDiff_const

private def metricAndRateBasis : (Axis × Axis) ⊕ RateIndex → LoadCoordinates
  | .inl j => ((fun i k => if j = (i,k) then units.kappa else 0, 0, 0), 0)
  | .inr j => (0, fun k => if j = k then 1 else 0)

private def freeLoadComponent (w : Amp) : (Axis × Axis) ⊕ RateIndex → Function3
  | .inl j => position w (tt j.1 j.2)
  | .inr j => freeMassRate w j

private theorem freeLoadComponent_expansion (w : Amp) (x : Space3) :
    (∑ j, freeLoadComponent w j x • metricAndRateBasis j) =
      (freeMetricValues w x, fun j => freeMassRate w j x) := by
  classical
  rw [Fintype.sum_sum_type]
  have he (j : Axis × Axis) : freeLoadComponent w (.inl j) x • metricAndRateBasis (.inl j) =
      ((fun i k => position w (tt j.1 j.2) x * (if j = (i,k) then units.kappa else 0), 0, 0), 0) := by
    ext i k
    all_goals
      simp [metricAndRateBasis, freeLoadComponent, Pi.smul_apply, smul_eq_mul]
  have hR (j : RateIndex) : freeLoadComponent w (.inr j) x • metricAndRateBasis (.inr j) =
      (0, fun k => freeMassRate w j x * (if j = k then (1 : ℝ) else 0)) := by
    ext i
    all_goals
      simp [metricAndRateBasis, freeLoadComponent, Pi.smul_apply, smul_eq_mul]
  simp_rw [he, hR]
  ext
  · simp [Prod.fst_sum, Finset.sum_apply, freeMetricValues, mul_ite, Finset.sum_ite_eq', mul_comm units.kappa]
  · simp [Prod.fst_sum, Prod.snd_sum, freeMetricValues]
  · simp [Prod.fst_sum, Prod.snd_sum, freeMetricValues]
  · simp only [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply, Pi.zero_apply,
      Finset.sum_const_zero, zero_add, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]

private theorem continuation_mixed_coefficient_price
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {F : LoadCoordinates → ℝ} (hF : ∀ n : ℕ, ContDiff ℝ n F)
    {m : ℕ} (hm : m ≤ 2) (b : LoadCoordinates)
    (hq : ∀ v d (q : ℝ), fderiv ℝ F (v,q • d) b = q ^ m * fderiv ℝ F (v,d) b) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K,
      let G := fun x => fderiv ℝ F ((baseDensityValues units (A.y t) (A.a t) x).coords,
        (baseDensityRates units (A.y t) (A.a t) x).entry) b
      SpatialJetMemLp (ratePowerExponent m) G ∧ ∀ l : List Axis, l.length ≤ 2 →
        lpNorm (spatialDerivative G l) (ratePowerExponent m) volume ≤ C := by
  classical
  choose C hC h using fun a : Orders 2 =>
    continuation_mixed_coefficient_word_price A hK hF hm b hq (List.ofFn a.2)
  refine ⟨∑ a, C a, Finset.sum_nonneg (fun a _ => hC a), fun t ht => ?_⟩
  exact ⟨(h (firstOrderIndex 2) t ht).1, fun l hl => by
    let a : Orders 2 := ⟨⟨l.length, Nat.lt_succ_of_le hl⟩, l.get⟩
    exact ((by simpa only [a, List.ofFn_get] using (h a t ht).2) :
      lpNorm (spatialDerivative _ l) (ratePowerExponent m) volume ≤ C a).trans
      (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ a))⟩

private theorem continuation_mixed_monomial_price
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {F : LoadCoordinates → ℝ} (hF : ∀ n : ℕ, ContDiff ℝ n F)
    {m : ℕ} (hm : m ≤ 2) (b : LoadCoordinates)
    (hq : ∀ v d (q : ℝ), fderiv ℝ F (v,q • d) b = q ^ m * fderiv ℝ F (v,d) b)
    {p r : ℝ≥0∞} [ENNReal.HolderTriple (ratePowerExponent m) p r] [Fact (1 ≤ r)]
    (R : Amp → Function3) {D : ℝ} (hD : 0 ≤ D)
    (hR : ∀ w, SmoothEnergy w → SpatialJetMemLp p (R w) ∧
      ∀ l : List Axis, l.length ≤ 2 → lpNorm (spatialDerivative (R w) l) p volume ≤ D * xNorm 2 w) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ w, SmoothEnergy w →
      let G := fun x => fderiv ℝ F ((baseDensityValues units (A.y t) (A.a t) x).coords,
        (baseDensityRates units (A.y t) (A.a t) x).entry) b * R w x
      SpatialJetMemLp r G ∧ ∀ l : List Axis, l.length ≤ 2 →
        lpNorm (spatialDerivative G l) r volume ≤ C * xNorm 2 w := by
  obtain ⟨C,hC,hCprice⟩ := continuation_mixed_coefficient_price A hK hF hm b hq
  refine ⟨4 * (C * D), by positivity, fun t ht w hw => ?_⟩
  obtain ⟨h₁,h₂⟩ := hCprice t ht
  obtain ⟨h₃,h₄⟩ := hR w hw
  have h := mixed_load_ordered_mul (r := r) h₁ h₃ hC (mul_nonneg hD (xNorm_nonneg 2 w)) h₂ h₄
  simpa only [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num, mul_assoc, Pi.mul_def] using h

/-- The derivative of the literal frozen-auxiliary polynomial has a
uniform physical L² or L^(6/5) price through two spatial words. -/
theorem continuation_mixed_load_words
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    (Q : RateIndex → RateIndex → ValueCoordinates → ℝ)
    (V : AuxiliarySlot → RateIndex → RateIndex → ValueCoordinates → ℝ)
    (hQ : ∀ i j, ∀ n : ℕ, ContDiff ℝ n (Q i j))
    (hV : ∀ i j k, ∀ n : ℕ, ContDiff ℝ n (V i j k)) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ w, SmoothEnergy w → ∀ i : AuxiliaryJet,
      let G := fun x => fderiv ℝ (canonicalLoadPolynomial Q V i)
        ((baseDensityValues units (A.y t) (A.a t) x).coords,
          (baseDensityRates units (A.y t) (A.a t) x).entry)
        (freeMetricValues w x, fun j => freeMassRate w j x)
      SpatialJetMemLp (loadExponent i) G ∧ ∀ l : List Axis, l.length ≤ 2 →
        lpNorm (spatialDerivative G l) (loadExponent i) volume ≤ C * xNorm 2 w := by
  classical
  let I := (Axis × Axis) ⊕ RateIndex
  let F (i : AuxiliaryJet) := canonicalLoadPolynomial Q V i
  let H (i : AuxiliaryJet) (j : I) (t : ℝ) (w : Amp) : Function3 :=
    fun x => fderiv ℝ (F i) ((baseDensityValues units (A.y t) (A.a t) x).coords,
      (baseDensityRates units (A.y t) (A.a t) x).entry) (metricAndRateBasis j) * freeLoadComponent w j x
  have hF (i : AuxiliaryJet) := canonicalLoadPolynomial_smooth Q V hQ hV i
  have hMono (i : AuxiliaryJet) (j : I) : ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ w, SmoothEnergy w →
      SpatialJetMemLp (loadExponent i) (H i j t w) ∧ ∀ l : List Axis, l.length ≤ 2 →
        lpNorm (spatialDerivative (H i j t w) l) (loadExponent i) volume ≤ C * xNorm 2 w := by
    rcases j with j | j
    · have hSlot := load_polynomial_partial_value_scale (hF i) (canonicalLoadPolynomial_scale Q V i)
      have hR (w : Amp) (hw : SmoothEnergy w) :
          SpatialJetMemLp 6 (freeLoadComponent w (.inl j)) ∧
          ∀ l : List Axis, l.length ≤ 2 →
            lpNorm (spatialDerivative (freeLoadComponent w (.inl j)) l) 6 volume ≤
              (3 * compactSobolevConstant * 2) * xNorm 2 w :=
        ⟨⟨position_smooth_order hw _, fun l => (radial_free_position_word_six_price hw l le_rfl _).1⟩,
          fun l hl => (radial_free_position_word_six_price hw l hl _).2⟩
      have : ENNReal.HolderTriple (ratePowerExponent (loadRateDegree i)) 6 (loadExponent i) := by
        cases i
        · exact holder_three_halves_six
        · exact holder_three_six
      exact continuation_mixed_monomial_price A hK (hF i) (loadRateDegree_le i)
        (metricAndRateBasis (.inl j)) (fun v d q => hSlot v (metricAndRateBasis (.inl j)).1 d q)
        (fun w => freeLoadComponent w (.inl j)) (by
          have := compactSobolevConstant_nonneg; positivity) hR
    · have hSlot := load_polynomial_partial_rate_scale (loadRateDegree_pos i) (hF i)
        (canonicalLoadPolynomial_scale Q V i)
      have hR (w : Amp) (hw : SmoothEnergy w) :
          SpatialJetMemLp 2 (freeLoadComponent w (.inr j)) ∧
          ∀ l : List Axis, l.length ≤ 2 →
            lpNorm (spatialDerivative (freeLoadComponent w (.inr j)) l) 2 volume ≤
              (2 * max 1 (max ‖units.kappa‖ ‖units.kappa⁻¹‖)) * xNorm 2 w :=
        ⟨⟨freeMassRate_smooth hw j, fun l => (radial_free_mass_rate_word_price hw l le_rfl j).1⟩,
          fun l hl => (radial_free_mass_rate_word_price hw l hl j).2⟩
      have : ENNReal.HolderTriple (ratePowerExponent (loadRateDegree i - 1)) 2 (loadExponent i) := by
        cases i
        · exact holder_two_three.symm
        · exact inferInstanceAs (ENNReal.HolderTriple ∞ 2 2)
      exact continuation_mixed_monomial_price A hK (hF i) (m := loadRateDegree i - 1)
        (by have := loadRateDegree_le i; omega)
        (metricAndRateBasis (.inr j)) (fun v d q => hSlot v d (metricAndRateBasis (.inr j)).2 q)
        (fun w => freeLoadComponent w (.inr j)) (by positivity) hR
  choose C hC h using hMono
  let D := ∑ i, ∑ j, C i j
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC i j
  refine ⟨D,hD,fun t ht w hw i => ?_⟩
  obtain ⟨hMem,hPrice⟩ := mixed_load_ordered_sum (fun j => (h i j t ht w hw).1)
    (fun j l hl => (h i j t ht w hw).2 l hl)
  have hEq (x : Space3) :
      ∑ j, H i j t w x = fderiv ℝ (F i) ((baseDensityValues units (A.y t) (A.a t) x).coords,
        (baseDensityRates units (A.y t) (A.a t) x).entry)
        (freeMetricValues w x, fun j => freeMassRate w j x) := by
    rw [← freeLoadComponent_expansion, map_sum]
    simp only [map_smul, smul_eq_mul, H]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp_rw [hEq] at hMem hPrice
  refine ⟨hMem,fun l hl => (hPrice l hl).trans ?_⟩
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hC i j) (Finset.mem_univ i))
    (xNorm_nonneg _ _)

end QG.Scalar.Geometry.Dirichlet
