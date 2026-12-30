import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedDeflectionWeight

/-! Exact support of the two-crossing correction on the physical rest fibres. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel

open private measurable_physicalMixedDeflectionWeight norm_physicalMixedDeflectionWeight_le
  weightedAngularColumn weightedAngularColumn_congr trialMixedExponentialFibre
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedDeflectionWeight

private theorem ordinaryMixedRestColumnLp_zero (A : CollisionData) (c : Constants)
    (P : futureCone) (n : ℕ) (hz : ∀ u v, ordinaryMixedRestEntry A c n P u v = 0) :
    ordinaryMixedRestColumnLp A c n P = 0 := by
  apply Lp.ext
  filter_upwards [coe_ordinaryMixedRestColumnLp A c n P.property,
    Lp.coeFn_zero (Lp ℂ 2 (ordinaryRestPhase n)) 2 angularPhase] with u hu hzero
  rw [hu, hzero, Pi.zero_apply]
  apply Lp.ext
  filter_upwards [ordinaryMixedRestColumn_ae_eq A c n P.property u,
    Lp.coeFn_zero ℂ 2 (ordinaryRestPhase n)]
    with v hv hvzero
  rw [hv, hvzero, Pi.zero_apply, hz]

private theorem markedRestKernel_zero_above (A : CollisionData) (c : Constants)
    (P : futureCone) (hz : A.Rs ≤ c.vertex * invariantMass P)
    (u : AngularIndex) (v : MarkedRestIndex) : markedRestKernel A c P u v = 0 := by
  rw [markedRestKernel, marked_true_sub_false_eq_sum_addedMarkSlot]
  apply Finset.sum_eq_zero
  intro a _
  apply addedMarkSlot_eq_zero_of_window_zero
  by_contra h
  have he := total_boostedRestPair P P.property u.1
  have hm := invariantMass_pos_of_future P P.property
  have hc := (markedWindow_cuts A c _ _ a (he.symm ▸ hm) h).ceiling
  rw [markedZ, he] at hc
  exact (not_lt_of_ge hz) hc

private theorem markedPhysicalRestColumnLp_zero_above (A : CollisionData) (c : Constants)
    (P : futureCone) (hz : A.Rs ≤ c.vertex * invariantMass P) :
    markedPhysicalRestColumnLp A c P = 0 := by
  by_cases h : A.Rs ≤ 1/2 ∧ (P : Four) ∈ futureCone ∧ c.vertex * invariantMass P < 1
  · apply Lp.ext
    filter_upwards [coe_markedPhysicalRestColumnLp A c h.1 h.2.1 h.2.2,
      Lp.coeFn_zero (Lp ℂ 2 markedRestPhase) 2 angularPhase]
      with u hu hzero
    rw [hu, hzero, Pi.zero_apply]
    apply Lp.ext
    filter_upwards [markedPhysicalRestColumn_ae_eq A c h.1 h.2.1 h.2.2 u,
      Lp.coeFn_zero ℂ 2 markedRestPhase]
      with v hv hvzero
    rw [hv, hvzero, Pi.zero_apply, markedRestKernel_zero_above A c P hz, smul_zero]
  · exact dite_eq_right h

/-- On the entire positive-total carrier, the crossing is zero once all
added ceilings close. The original mark does not contribute from the mixed pair. -/
theorem fixedTotalPhysicalMixedColumnLp_zero_above (A : CollisionData) (c : Constants)
    (P : futureCone) (hR : ∀ d ≥ 5, A.R d ≤ c.vertex * invariantMass P)
    (hRs : A.Rs ≤ c.vertex * invariantMass P) :
    fixedTotalPhysicalMixedColumnLp A c P = 0 := by
  have hOrd (n : ℕ) : fixedTotalPhysicalOrdinaryColumnTerm A c P n = 0 := by
    unfold fixedTotalPhysicalOrdinaryColumnTerm
    have hzero : ordinaryMixedRestColumnLp A c n P = 0 := by
      apply ordinaryMixedRestColumnLp_zero
      intro u v
      by_cases hd : 5 ≤ 2+(2+n)
      · exact ordinaryMixedRestEntry_eq_zero_above A c n P.property (hR _ hd) u v
      · simp [ordinaryMixedRestEntry, higherOrdinaryBlock, hd]
    rw [hzero]
    exact (((fixedTotalRestColumnInclusion n).comp (mixedRestSpinAction n P)).compLpₗ
      2 angularPhase).map_zero
  rw [fixedTotalPhysicalMixedColumnLp, show fixedTotalPhysicalOrdinaryColumnTerm A c P =
      (fun _ => 0) from funext hOrd, tsum_zero, zero_add]
  unfold fixedTotalPhysicalAddedColumnTerm
  rw [markedPhysicalRestColumnLp_zero_above A c P hRs]
  exact (((fixedTotalRestColumnInclusion 1).comp (mixedRestSpinAction 1 P)).compLpₗ
    2 angularPhase).map_zero

/-- The dressed correction vanishes identically once the two crossing
families close. The assertion is uniform in the trial profile and the middle group. -/
theorem fixedTotalMixedDeflectionCorrection_zero_above (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (P : futureCone)
    (G : BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property))
    (hR : ∀ d ≥ 5, A.R d ≤ c.vertex * invariantMass P)
    (hRs : A.Rs ≤ c.vertex * invariantMass P) :
    fixedTotalMixedDeflectionCorrection A c β hβ P G = 0 := by
  have h : ‖fixedTotalPhysicalMixedColumnLp A c P‖ = 0 := by
    rw [fixedTotalPhysicalMixedColumnLp_zero_above A c P hR hRs, norm_zero]
  unfold fixedTotalMixedDeflectionCorrection
  have hz := norm_fixedTotalPhysicalMixedDuhamel_le A c β hβ P G
    measurable_physicalMixedDeflectionWeight.aestronglyMeasurable (by norm_num : (0 : ℝ) ≤ 2)
    (ae_of_all _ norm_physicalMixedDeflectionWeight_le)
  rw [h] at hz
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul] at hz
  rw [norm_le_zero_iff.mp hz, smul_zero]

/-- The isolated angular reading depends only on the value of the profile at
the full total. The submass profiles can enter through the correction alone. -/
theorem fixedTotalIsolatedMixedDeflection_congr_at_mass (A : CollisionData) (c : Constants)
    (β γ : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (hγ : ContinuousOn γ (Ioi 0))
    (P : futureCone) (h : β (c.G * invariantMass P ^ 2 / c.hbar) =
      γ (c.G * invariantMass P ^ 2 / c.hbar)) :
    fixedTotalIsolatedMixedDeflection A c β hβ P = fixedTotalIsolatedMixedDeflection A c γ hγ P := by
  have hK : trialMixedRestAngularKernel A c β P = trialMixedRestAngularKernel A c γ P := by
    funext b a j i
    unfold trialMixedRestAngularKernel
    change 2 * ((pairKernel A c false + trialPairCorrection A c β)
      (boostedRestPair P a) (boostedRestPair P b) ![sc, Sum.inl i] ![sc, Sum.inl j]) =
      2 * ((pairKernel A c false + trialPairCorrection A c γ)
      (boostedRestPair P a) (boostedRestPair P b) ![sc, Sum.inl i] ![sc, Sum.inl j])
    simp only [Pi.add_apply, trialPairCorrection, total_boostedRestPair P P.property, h]
  unfold fixedTotalIsolatedMixedDeflection
  apply congrArg (fun v => (c.G * invariantMass P ^ 2 / c.hbar)⁻¹ • v)
  apply weightedAngularColumn_congr
  funext a b
  change angularSeries (trialMixedRestAngularKernel A c β P) a.1 b.1 a.2 b.2 =
    angularSeries (trialMixedRestAngularKernel A c γ P) a.1 b.1 a.2 b.2
  rw [hK]

/-- At positive rest masses where the added vertices close and the trial profile
vanishes, the two-crossing reading reduces exactly to the reference datum. -/
theorem fixedTotalMixedDeflection_eq_reference_above (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (t : ℝ) (ht : 0 < t)
    (G : BoundedInteraction.Group (fixedTotalOccupationSumHilbert
      (fixedTotalMixedRestCentre c t ht) (fixedTotalMixedRestCentre c t ht).property))
    (hR : ∀ d ≥ 5, A.R d ≤ c.vertex * invariantMass (fixedTotalMixedRestCentre c t ht))
    (hRs : A.Rs ≤ c.vertex * invariantMass (fixedTotalMixedRestCentre c t ht))
    (hzero : β t = 0) :
    fixedTotalMixedDeflection A c β hβ (fixedTotalMixedRestCentre c t ht) G =
      deflection (orderedExponential c A t) t := by
  rw [fixedTotalMixedDeflection, fixedTotalMixedDeflectionCorrection_zero_above A c β hβ _ G hR hRs,
    add_zero, fixedTotalIsolatedMixedDeflection_congr_at_mass A c β 0 hβ (by fun_prop) _
      (by rw [fixedTotalMixedRestCentre_massParameter]; exact hzero)]
  exact fixedTotalIsolatedMixedDeflection_zero A c t ht

end QG.Scalar.Scattering
