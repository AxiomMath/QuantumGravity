import QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentPicard

/-! The supported Picard equation for the physical weighted deflection. -/

noncomputable section
open MeasureTheory Set
open scoped NNReal

namespace QG.Scalar.Scattering
open ScalarModel

/-- The prescribed leading slope, after the ordered spin sum and
the change to the relative angular cosine. -/
def physicalMixedAdjustmentSlope (A : CollisionData) : ℝ :=
  2 * ∫ b in (-1 : ℝ)..1, A.bump b * (1 + b)^2

theorem physicalMixedAdjustmentSlope_pos (A : CollisionData) : 0 < physicalMixedAdjustmentSlope A := by
  obtain ⟨b, hb⟩ : ∃ b : ℝ, A.bump b ≠ 0 := by
    by_contra! h
    exact A.adjustment.2.2.2.1 (funext h)
  have hB : b ∈ Ioo (1/3 : ℝ) (2/3) := A.adjustment.2.1 (subset_tsupport A.bump hb)
  have hc : Continuous (fun x : ℝ => A.bump x * (1 + x)^2) :=
    ((A.adjustment.1 0).1.continuous).mul (by fun_prop)
  unfold physicalMixedAdjustmentSlope
  apply mul_pos (by norm_num : (0 : ℝ) < 2)
  have hI := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (a := (-1 : ℝ)) (b := 1) (f := fun _ => 0) (g := fun x => A.bump x * (1 + x)^2)
    (by norm_num) continuousOn_const hc.continuousOn
    (fun x _ => mul_nonneg (A.adjustment.2.2.1 x) (sq_nonneg _))
    ⟨b, ⟨by linarith [hB.1], by linarith [hB.2]⟩,
      mul_pos (lt_of_le_of_ne (A.adjustment.2.2.1 b) hb.symm)
        (sq_pos_of_pos (by linarith [hB.1]))⟩
  simpa only [intervalIntegral.integral_zero] using hI

private def physicalRestCentre (c : Constants) (t : PositiveMassParameter) : futureCone :=
  fixedTotalMixedRestCentre c t t.property

private theorem physicalRestCentre_massParameter (c : Constants) (t : PositiveMassParameter) :
    c.G * invariantMass (physicalRestCentre c t) ^ 2 / c.hbar = t :=
  fixedTotalMixedRestCentre_massParameter c t t.property

abbrev MixedAdjustmentGroups (c : Constants) (T : ℝ) :=
  ∀ (_ : MixedAdjustmentTrial T) (t : PositiveMassParameter),
    BoundedInteraction.Group (fixedTotalOccupationSumHilbert
      (physicalRestCentre c t) (physicalRestCentre c t).property)

def mixedAdjustmentIsolated (A : CollisionData) (c : Constants) {T : ℝ}
    (r : MixedAdjustmentTrial T) (t : PositiveMassParameter) :
    Lp ℂ 2 (angularPhase.prod angularPhase) :=
  fixedTotalIsolatedMixedDeflection A c (mixedAdjustmentProfile r)
    (continuousOn_mixedAdjustmentProfile r) (physicalRestCentre c t)

def mixedAdjustmentCorrection (A : CollisionData) (c : Constants) {T : ℝ}
    (G : MixedAdjustmentGroups c T) (r : MixedAdjustmentTrial T) (t : PositiveMassParameter) :
    Lp ℂ 2 (angularPhase.prod angularPhase) :=
  fixedTotalMixedDeflectionCorrection A c (mixedAdjustmentProfile r)
    (continuousOn_mixedAdjustmentProfile r) (physicalRestCentre c t) (G r t)

def mixedAdjustmentIsolatedDefect (A : CollisionData) (c : Constants) {T : ℝ}
    (r : MixedAdjustmentTrial T) (t : PositiveMassParameter) : ℝ :=
  ‖mixedAdjustmentIsolated A c r t‖ ^ 2 - deflection (orderedExponential c A t) t

def mixedAdjustmentCoupledDefect (A : CollisionData) (c : Constants) {T : ℝ}
    (G : MixedAdjustmentGroups c T) (r : MixedAdjustmentTrial T) (t : PositiveMassParameter) : ℝ :=
  ‖mixedAdjustmentIsolated A c r t + mixedAdjustmentCorrection A c G r t‖ ^ 2 -
    ‖mixedAdjustmentIsolated A c r t‖ ^ 2

private theorem mixedAdjustmentIsolatedDefect_zero_of_profile_zero (A : CollisionData)
    (c : Constants) {T : ℝ} (r : MixedAdjustmentTrial T) (t : PositiveMassParameter)
    (h : mixedAdjustmentProfile r t = 0) :
    mixedAdjustmentIsolatedDefect A c r t = 0 := by
  have he := fixedTotalIsolatedMixedDeflection_congr_at_mass A c (mixedAdjustmentProfile r) 0
    (continuousOn_mixedAdjustmentProfile r) (by fun_prop) (physicalRestCentre c t)
    (by rw [physicalRestCentre_massParameter]; exact h)
  have hz : ‖fixedTotalIsolatedMixedDeflection A c 0 (by fun_prop) (physicalRestCentre c t)‖ ^ 2 =
      deflection (orderedExponential c A t) t := fixedTotalIsolatedMixedDeflection_zero A c t t.property
  unfold mixedAdjustmentIsolatedDefect mixedAdjustmentIsolated
  rw [he, hz, sub_self]

/-- The literal normalized Picard map for the physical weighted reading has
the exact fixed-total equation as its fixed point condition. The update
holds through the ceiling, including the region where both defects vanish. -/
theorem exists_fixedTotalMixedAdjustment_picard (A : CollisionData) (c : Constants) {T : ℝ}
    (G : MixedAdjustmentGroups c T)
    (hR : ∀ t : PositiveMassParameter, T ≤ t.val → ∀ d ≥ 5,
      A.R d ≤ c.vertex * invariantMass (physicalRestCentre c t))
    (hRs : ∀ t : PositiveMassParameter, T ≤ t.val →
      A.Rs ≤ c.vertex * invariantMass (physicalRestCentre c t))
    (hcont : ∀ r, Continuous (fun t =>
      mixedAdjustmentIsolatedDefect A c r t + mixedAdjustmentCoupledDefect A c G r t))
    (hzero : ∀ t : PositiveMassParameter, t.val < T →
      |mixedAdjustmentCoupledDefect A c G 0 t| ≤
        (physicalMixedAdjustmentSlope A * mixedProfileWeight t) / 2)
    (hslope : ∀ (r s : MixedAdjustmentTrial T) (t : PositiveMassParameter), t.val < T →
      |mixedAdjustmentIsolatedDefect A c r t - mixedAdjustmentIsolatedDefect A c s t -
        physicalMixedAdjustmentSlope A *
          (mixedAdjustmentProfile r t - mixedAdjustmentProfile s t)| ≤
        (physicalMixedAdjustmentSlope A * mixedProfileWeight t) / 4 * dist r s)
    (hcorrection : ∀ (r s : MixedAdjustmentTrial T) (t : PositiveMassParameter), t.val < T →
      |mixedAdjustmentCoupledDefect A c G r t - mixedAdjustmentCoupledDefect A c G s t| ≤
        (physicalMixedAdjustmentSlope A * mixedProfileWeight t) / 4 * dist r s) :
    ∃ Φ : MixedAdjustmentTrial T → MixedAdjustmentTrial T,
      ContractingWith (1/2 : ℝ≥0) Φ ∧
      (∀ r t, (Φ r).val t = r.val t -
        (mixedAdjustmentIsolatedDefect A c r t + mixedAdjustmentCoupledDefect A c G r t) /
          (physicalMixedAdjustmentSlope A * mixedProfileWeight t)) ∧
      (∀ r, Function.IsFixedPt Φ r ↔ ∀ t : PositiveMassParameter,
        fixedTotalMixedDeflection A c (mixedAdjustmentProfile r) (continuousOn_mixedAdjustmentProfile r)
          (physicalRestCentre c t) (G r t) = deflection (orderedExponential c A t) t) := by
  have hκ := physicalMixedAdjustmentSlope_pos A
  have hp := fun t : PositiveMassParameter => mul_nonneg hκ.le (Real.rpow_nonneg t.property.le (3/2 : ℝ))
  have hI (r : MixedAdjustmentTrial T) (t : PositiveMassParameter) (ht : T ≤ t.val) :
      mixedAdjustmentIsolatedDefect A c r t = 0 :=
    mixedAdjustmentIsolatedDefect_zero_of_profile_zero A c r t (mixedAdjustmentProfile_zero_above r ht)
  have hE (r : MixedAdjustmentTrial T) (t : PositiveMassParameter) (ht : T ≤ t.val) :
      mixedAdjustmentCoupledDefect A c G r t = 0 := by
    unfold mixedAdjustmentCoupledDefect mixedAdjustmentCorrection
    rw [fixedTotalMixedDeflectionCorrection_zero_above A c _ _ _ _ (hR t ht) (hRs t ht),
      add_zero, sub_self]
  have hI₀ (t : PositiveMassParameter) : mixedAdjustmentIsolatedDefect A c (0 : MixedAdjustmentTrial T) t = 0 :=
    mixedAdjustmentIsolatedDefect_zero_of_profile_zero A c 0 t (by
      rw [mixedAdjustmentProfile_pos]
      exact mul_zero _)
  obtain ⟨Φ, hΦ, hUpdate, hFixed⟩ := exists_mixedAdjustmentTrial_picard hκ (mixedAdjustmentIsolatedDefect A c)
    (mixedAdjustmentCoupledDefect A c G) hcont (fun r t ht => by rw [hI r t ht, hE r t ht, zero_add])
    (fun t => by
      rw [hI₀, zero_add]
      by_cases ht : t.val < T
      · exact hzero t ht
      · rw [hE 0 t (le_of_not_gt ht), abs_zero]
        exact div_nonneg (hp t) (by norm_num))
    (fun r s t => by
      by_cases ht : t.val < T
      · exact hslope r s t ht
      · have ht := le_of_not_gt ht
        rw [hI r t ht, hI s t ht, mixedAdjustmentProfile_zero_above r ht,
          mixedAdjustmentProfile_zero_above s ht, sub_zero, mul_zero, sub_zero, abs_zero]
        exact mul_nonneg (div_nonneg (hp t) (by norm_num)) dist_nonneg)
    (fun r s t => by
      by_cases ht : t.val < T
      · exact hcorrection r s t ht
      · have ht := le_of_not_gt ht
        rw [hE r t ht, hE s t ht, sub_zero, abs_zero]
        exact mul_nonneg (div_nonneg (hp t) (by norm_num)) dist_nonneg)
  refine ⟨Φ, hΦ, hUpdate, fun r => (hFixed r).trans ?_⟩
  apply forall_congr'
  intro t
  rw [mixedAdjustmentIsolatedDefect, mixedAdjustmentCoupledDefect,
    show ‖mixedAdjustmentIsolated A c r t‖ ^ 2 - deflection (orderedExponential c A t) t +
        (‖mixedAdjustmentIsolated A c r t + mixedAdjustmentCorrection A c G r t‖ ^ 2 -
          ‖mixedAdjustmentIsolated A c r t‖ ^ 2) =
      ‖mixedAdjustmentIsolated A c r t + mixedAdjustmentCorrection A c G r t‖ ^ 2 -
        deflection (orderedExponential c A t) t by ring,
    sub_eq_zero]
  rfl

/-- Resolve the exact physical weighted reading on every positive rest mass
under the two cutoff closures and the supported defect bounds. -/
theorem existsUnique_fixedTotalMixedAdjustment (A : CollisionData) (c : Constants) {T : ℝ}
    (G : MixedAdjustmentGroups c T)
    (hR : ∀ t : PositiveMassParameter, T ≤ t.val → ∀ d ≥ 5,
      A.R d ≤ c.vertex * invariantMass (physicalRestCentre c t))
    (hRs : ∀ t : PositiveMassParameter, T ≤ t.val →
      A.Rs ≤ c.vertex * invariantMass (physicalRestCentre c t))
    (hcont : ∀ r, Continuous (fun t =>
      mixedAdjustmentIsolatedDefect A c r t + mixedAdjustmentCoupledDefect A c G r t))
    (hzero : ∀ t : PositiveMassParameter, t.val < T →
      |mixedAdjustmentCoupledDefect A c G 0 t| ≤
        (physicalMixedAdjustmentSlope A * mixedProfileWeight t) / 2)
    (hslope : ∀ (r s : MixedAdjustmentTrial T) (t : PositiveMassParameter), t.val < T →
      |mixedAdjustmentIsolatedDefect A c r t - mixedAdjustmentIsolatedDefect A c s t -
        physicalMixedAdjustmentSlope A *
          (mixedAdjustmentProfile r t - mixedAdjustmentProfile s t)| ≤
        (physicalMixedAdjustmentSlope A * mixedProfileWeight t) / 4 * dist r s)
    (hcorrection : ∀ (r s : MixedAdjustmentTrial T) (t : PositiveMassParameter), t.val < T →
      |mixedAdjustmentCoupledDefect A c G r t - mixedAdjustmentCoupledDefect A c G s t| ≤
        (physicalMixedAdjustmentSlope A * mixedProfileWeight t) / 4 * dist r s) :
    ∃! r : MixedAdjustmentTrial T, ∀ t : PositiveMassParameter,
      fixedTotalMixedDeflection A c (mixedAdjustmentProfile r) (continuousOn_mixedAdjustmentProfile r)
        (physicalRestCentre c t) (G r t) = deflection (orderedExponential c A t) t := by
  obtain ⟨Φ, hΦ, _, hFixed⟩ := exists_fixedTotalMixedAdjustment_picard A c G hR hRs hcont
    hzero hslope hcorrection
  exact ⟨hΦ.fixedPoint, (hFixed _).mp hΦ.fixedPoint_isFixedPt,
    fun r hr => hΦ.fixedPoint_unique ((hFixed r).mpr hr)⟩

end QG.Scalar.Scattering
