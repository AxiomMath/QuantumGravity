import QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialIntegrability
import QG.Scalar.Scattering.Collision.Angular.PairSpinSchur

/-! Two quartic estimates for splitting by the invariant active mass. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private scalarEdgeCoeff scalarEdgeCoeff_nonneg abs_scalarEdgePairValue_le
  from QG.Scalar.Scattering.Collision.Angular.ScalarPairEdgeSchur
open private scalarPair_rest_angle from QG.Scalar.Scattering.Collision.Angular.ScalarPairFibreSchur
open private norm_lintegral_add_le_of_uniform_bound measurable_fixedBoostedRestPair
  from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialIntegrability
open private norm_pairKernel_le pairAdjustment from QG.Scalar.Scattering.Collision.Angular.PairSpinSchur

private theorem scalarEdgePairValue_bounded_on_compact_scale (A : CollisionData) {a b : ℝ}
    (ha : 0 < a) : ∃ C ≥ (0 : ℝ), ∀ t ∈ Icc a b, ∀ r ∈ Icc (0 : ℝ) 1,
      |scalarEdgePairValue A t r| ≤ C := by
  obtain ⟨e, he, hf⟩ := edgeShort_lower A (half_pos ha) (le_max_left (a/2) A.edge)
  let η := min 1 (fractionPower * e)
  have hη : 0 < η := lt_min one_pos (mul_pos fractionPower_pos he)
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hc : ContinuousOn (fun t => scalarEdgeCoeff A t η) (Icc a b) := by
    have hlog : ContinuousOn Real.log (Icc a b) :=
      Real.continuousOn_log.mono fun t ht => ne_of_gt (ha.trans_le ht.1)
    unfold scalarEdgeCoeff scalarLoopLogBound
    fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨max M 0 * η⁻¹, mul_nonneg (le_max_right _ _) (inv_nonneg.mpr hη.le), ?_⟩
  intro t ht r hr
  have ht₀ := ha.trans_le ht.1
  have hfloor (w : ℝ) (hw : w ∈ Icc (t/2) t) (hwE : w ≤ A.edge) :
      η ≤ fractionPower * edgeShort A w :=
    (min_le_right _ _).trans (mul_le_mul_of_nonneg_left
      (hf w ⟨by linarith [ht.1, hw.1], hwE.trans (le_max_right _ _)⟩) fractionPower_pos.le)
  refine (abs_scalarEdgePairValue_le A ht₀ hr hη hfloor).trans ?_
  split_ifs with hd
  · exact mul_le_mul ((hM (mem_image_of_mem _ ht)).trans (le_max_left _ _))
      (inv_anti₀ hη hd) (inv_nonneg.mpr (hη.le.trans hd)) (le_max_right _ _)
  · positivity

/-- Away from zero active mass, the exact trial quartic has a pointwise bound
uniform in both angular slots and all spins. No bound on the active boost is
needed. -/
theorem trialQuartic_pointwise_compact_scale (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    {B a b : ℝ} (hB : ∀ t > 0, |β t| ≤ B) (ha : 0 < a) :
    ∃ D ≥ (0 : ℝ), ∀ P ∈ futureCone,
      c.G * invariantMass P ^ 2 / c.hbar ∈ Icc a b →
      ∀ (p q : Angle) (i j : Spins 2),
        ‖trialPrescribedBlock A c β 2 2 (boostedRestPair P p) (boostedRestPair P q) i j‖ ≤ D := by
  obtain ⟨E, hE, hedge⟩ := scalarEdgePairValue_bounded_on_compact_scale A (b := b) ha
  obtain ⟨S, hS, hscalar⟩ := norm_scalarChargePairEntry_le A c
  obtain ⟨D, hD, hD'⟩ := ordered_weight_away_zero A a ha
  obtain ⟨K, hK, htree⟩ := pair_tree_boosted_pole c (canonical_fourLegTreeWard c)
  obtain ⟨J, hJ, hc⟩ := trialPairCorrection_pointwise A c
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 1 one_pos)
  refine ⟨E + S + D*K + J*(max b 0 * B), by positivity, ?_⟩
  intro P hP ht p q i j
  let t := c.G * invariantMass P ^ 2 / c.hbar
  let x := pairCos (boostedRestPair P p) (boostedRestPair P q) i j
  have ht₀ : 0 < t := ha.trans_le ht.1
  have htc : J * (t * |β t|) ≤ J * (max b 0 * B) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (ht.2.trans (le_max_left _ _)) (hB t ht₀)
      (abs_nonneg _) (le_max_right _ _)) hJ
  change ‖pairKernel A c false (boostedRestPair P p) (boostedRestPair P q) i j +
    trialPairCorrection A c β (boostedRestPair P p) (boostedRestPair P q) i j‖ ≤ _
  refine (norm_add_le _ _).trans (add_le_add ?_ ((hc β P hP p q i j).trans htc))
  by_cases hs : allScalar i ∧ allScalar j
  · rw [pairKernel_split_scalarCharge A c false _ _ i j hs.1 hs.2,
      total_boostedRestPair P hP p, scalarPair_rest_angle hP p q i j hs.1 hs.2]
    have hb := (angle_fraction p q).1
    have hr : (1 - ⟪p.val,q.val⟫_ℝ)/2 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [(abs_le.mp hb).2], by linarith [(abs_le.mp hb).1]⟩
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real]
    exact (add_le_add (hedge t ht _ hr) (hscalar _ _ _ _)).trans
      (le_add_of_nonneg_right (mul_nonneg hD hK))
  · have ht1 := norm_pairKernel_le A c false (boostedRestPair P p) (boostedRestPair P q) i j hs
    rw [total_boostedRestPair P hP p] at ht1
    simp only [pairAdjustment, Bool.false_eq_true, false_and, ite_false, abs_zero, mul_zero, add_zero] at ht1
    have hx : |x| ≤ 1 := (abs_pairCos_boostedRestPair P hP p q i j).trans_le (angle_fraction p q).1
    have hfrac := pairFraction_boostedRestPair P hP p q i j
    have hcharge : |pairChargeMultiplier A t x| ≤ (D / t) * pairFraction p q := by
      have hh := hD' t ht.1 x hx
      dsimp only at hh
      rw [show (1-x)/2*(1-(1-x)/2) = pairFraction p q from hfrac] at hh
      unfold pairChargeMultiplier
      dsimp only
      rwa [show (1-x)/2*(1-(1-x)/2) = pairFraction p q from hfrac]
    refine ht1.trans ?_
    calc
      _ ≤ ‖treeEntry c (boostedRestPair P p) (boostedRestPair P q) i j‖ *
          ((D / t) * pairFraction p q) := mul_le_mul_of_nonneg_left hcharge (norm_nonneg _)
      _ = (D / t) * (pairFraction p q *
          ‖treeEntry c (boostedRestPair P p) (boostedRestPair P q) i j‖) := by ring
      _ ≤ (D / t) * (K * t) := mul_le_mul_of_nonneg_left (htree P hP p q i j) (div_nonneg hD ht₀.le)
      _ = D * K := by field_simp [ht₀.ne']
      _ ≤ _ := le_add_of_nonneg_left (add_nonneg hE hS)

set_option maxHeartbeats 400000 in
/-- On a low active scale the absolute angular row integrals of the exact
trial quartic vanish uniformly with the cutoff. The estimate is valid for
both orientations of the active angular measure. -/
theorem trialQuartic_angular_rows_small_scale (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    {B : ℝ} (hB : ∀ t > 0, |β t| ≤ B) (i j : Spins 2) :
    ∃ D ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ P ∈ futureCone,
      c.G * invariantMass P ^ 2 / c.hbar ≤ δ → ∀ a : Angle,
        (∫⁻ b, ‖trialPrescribedBlock A c β 2 2 (boostedRestPair P a)
          (boostedRestPair P b) i j‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal (D * Real.sqrt δ) ∧
        (∫⁻ b, ‖trialPrescribedBlock A c β 2 2 (boostedRestPair P b)
          (boostedRestPair P a) i j‖ₑ ∂phaseTwo) ≤ ENNReal.ofReal (D * Real.sqrt δ) := by
  have hbase : ∃ C ≥ (0 : ℝ), ∀ P ∈ futureCone, ∀ a : Angle,
      let s := min 1 (Real.sqrt (c.G * invariantMass P ^ 2 / c.hbar))
      (∫⁻ b, ‖pairKernel A c false (boostedRestPair P a) (boostedRestPair P b) i j‖ₑ
        ∂phaseTwo) ≤ ENNReal.ofReal (C * s) ∧
      (∫⁻ b, ‖pairKernel A c false (boostedRestPair P b) (boostedRestPair P a) i j‖ₑ
        ∂phaseTwo) ≤ ENNReal.ofReal (C * s) := by
    by_cases hs : allScalar i ∧ allScalar j
    · exact scalar_pairKernel_fibre_rows_scale A c false i j hs.1 hs.2
    · obtain ⟨K, hK, htree⟩ := pair_tree_boosted_pole c (canonical_fourLegTreeWard c)
      obtain ⟨C, hC, hrows⟩ := pairKernel_nonscalar_schur_of_tree_scale A c hK
      exact ⟨C, hC, fun P hP => hrows P hP (htree P hP) false i j hs⟩
  obtain ⟨C, hC, hbase⟩ := hbase
  obtain ⟨J, hJ, hcorr⟩ := trialPairCorrection_pointwise A c
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 1 one_pos)
  let D := C + J * B * phaseTwo.real univ
  refine ⟨D, add_nonneg hC (mul_nonneg (mul_nonneg hJ hB₀) ENNReal.toReal_nonneg), ?_⟩
  intro δ hδ P hP htδ a
  let t := c.G * invariantMass P ^ 2 / c.hbar
  have ht : 0 < t := div_pos (mul_pos c.gravity (pow_pos (invariantMass_pos_of_future P hP) _)) c.quantum
  have hδsqrt : δ ≤ Real.sqrt δ := by
    have h := mul_le_of_le_one_right (Real.sqrt_nonneg δ) (Real.sqrt_le_one.mpr hδ.2)
    rwa [← pow_two, Real.sq_sqrt hδ.1.le] at h
  let T := Real.sqrt δ
  have hle : ENNReal.ofReal (C * min 1 (Real.sqrt t)) ≤ ENNReal.ofReal (C*T) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (Real.sqrt_le_sqrt htδ)) hC)
  have hcorr' (p q : Angle) : ‖trialPairCorrection A c β (boostedRestPair P p)
      (boostedRestPair P q) i j‖ₑ ≤ ENNReal.ofReal (J*B*T) := by
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    refine (hcorr β P hP p q i j).trans ?_
    rw [mul_assoc, mul_comm B T]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (htδ.trans hδsqrt) (hB t ht) (abs_nonneg _) (Real.sqrt_nonneg _)) hJ
  have hp : Measurable (boostedRestPair P) := measurable_fixedBoostedRestPair P
  have hmf (p : Angle) : Measurable (fun q : Angle => pairKernel A c false
      (boostedRestPair P p) (boostedRestPair P q) i j) := by
    have h : Measurable (fun q : Angle => (boostedRestPair P p, boostedRestPair P q)) :=
      measurable_const.prodMk hp
    simpa only [Function.comp_def] using (measurable_pairKernel A c false i j).comp h
  have hmg (q : Angle) : Measurable (fun p : Angle => pairKernel A c false
      (boostedRestPair P p) (boostedRestPair P q) i j) := by
    have h : Measurable (fun p : Angle => (boostedRestPair P p, boostedRestPair P q)) :=
      hp.prodMk measurable_const
    simpa only [Function.comp_def] using (measurable_pairKernel A c false i j).comp h
  have hsum : C*T + (J*B*T) * phaseTwo.real univ = D * Real.sqrt δ := by
    dsimp only [D,T]
    ring
  rw [← hsum]
  exact ⟨norm_lintegral_add_le_of_uniform_bound _ _ (hmf a)
      (mul_nonneg hC (Real.sqrt_nonneg _)) (by positivity)
      ((hbase P hP a).1.trans hle) (hcorr' a),
    norm_lintegral_add_le_of_uniform_bound _ _ (hmg a)
      (mul_nonneg hC (Real.sqrt_nonneg _)) (by positivity)
      ((hbase P hP a).2.trans hle) (fun b => hcorr' b a)⟩


end QG.Scalar.Scattering
