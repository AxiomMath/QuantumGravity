import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedDeflectionWeight

/-! Compare the dressed physical Duhamel term with the frozen crossing. -/

noncomputable section
open Filter MeasureTheory Set NormedSpace
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private RestHilbert ExitColumn from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedDuhamel
open private trialMixedRestFibreKernel from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedRestDressing
open private fixedTotalCrossingMiddle_norm_le from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMeasuredMiddle
open private trialMixedRestColumnOperator_selfAdjoint integrable_fixedTotalPhysicalMixedDuhamel_integrand
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedBounds
open private measurable_physicalMixedDeflectionWeight norm_physicalMixedDeflectionWeight_le
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedDeflectionWeight
open private coe_crossingKernelLp from QG.Scalar.Scattering.Collision.Angular.MixedDeflectionLimit

private theorem crossingKernelLp_move_middle {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (U : H →L[ℂ] H) (f : Lp H 2 μ) (g : Lp H 2 ν)
    {ω : X × Y → ℂ} (hω : AEStronglyMeasurable ω (μ.prod ν))
    {W : ℝ} (hW : 0 ≤ W) (hωB : ∀ᵐ z ∂(μ.prod ν), ‖ω z‖ ≤ W) :
    crossingKernelLp U f g hω hW hωB =
      crossingKernelLp (ContinuousLinearMap.id ℂ H) f (U.compLp g) hω hW hωB := by
  apply Lp.ext
  filter_upwards [coe_crossingKernelLp U f g hω hW hωB,
    coe_crossingKernelLp (ContinuousLinearMap.id ℂ H) f (U.compLp g) hω hW hωB,
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae (U.coeFn_compLp' g)]
    with z hz h₁ h₂
  rw [hz, h₁, ContinuousLinearMap.id_apply]
  exact congrArg (fun u => ω z * ⟪f z.1,u⟫_ℂ) h₂.symm

/-- The constant term obtained by putting the identity in the full middle
and using both undressed physical exit columns. -/
def fixedTotalFrozenMixedCorrection (A : CollisionData) (c : Constants) (P : futureCone) :
    Lp ℂ 2 (angularPhase.prod angularPhase) :=
  (c.G * invariantMass P ^ 2 / c.hbar)⁻¹ •
    mixedRestDuhamelKernel (fun _ => ContinuousLinearMap.id ℂ RestHilbert.E)
      (fun _ => fixedTotalPhysicalMixedColumnLp A c P) (fun _ => fixedTotalPhysicalMixedColumnLp A c P)
      measurable_physicalMixedDeflectionWeight.aestronglyMeasurable (by norm_num : (0 : ℝ) ≤ 2)
      (ae_of_all _ norm_physicalMixedDeflectionWeight_le)

theorem ae_fixedTotalFrozenMixedCorrection_im_eq_zero (A : CollisionData) (c : Constants)
    (P : futureCone)
    (hGram : ∀ᵐ z ∂angularPhase.prod angularPhase,
      (⟪fixedTotalPhysicalMixedColumnLp A c P z.1, fixedTotalPhysicalMixedColumnLp A c P z.2⟫_ℂ).im = 0) :
    ∀ᵐ z ∂angularPhase.prod angularPhase, (fixedTotalFrozenMixedCorrection A c P z).im = 0 := by
  let f := fixedTotalPhysicalMixedColumnLp A c P
  let K := crossingKernelLp (ContinuousLinearMap.id ℂ RestHilbert.E) f f
    measurable_physicalMixedDeflectionWeight.aestronglyMeasurable (by norm_num : (0 : ℝ) ≤ 2)
    (ae_of_all _ norm_physicalMixedDeflectionWeight_le)
  let t := c.G * invariantMass P ^ 2 / c.hbar
  change ∀ᵐ z ∂angularPhase.prod angularPhase, ((t⁻¹ • (-(∫ _, K ∂mixedDuhamelMeasure))) z).im = 0
  rw [integral_const]
  filter_upwards [Lp.coeFn_smul t⁻¹ (-(mixedDuhamelMeasure.real univ • K)),
    Lp.coeFn_neg (mixedDuhamelMeasure.real univ • K), Lp.coeFn_smul (mixedDuhamelMeasure.real univ) K,
    coe_crossingKernelLp (ContinuousLinearMap.id ℂ RestHilbert.E) f f
      measurable_physicalMixedDeflectionWeight.aestronglyMeasurable (by norm_num : (0 : ℝ) ≤ 2)
      (ae_of_all _ norm_physicalMixedDeflectionWeight_le), hGram] with z h₁ h₂ h₃ h₄ hz
  change K z = _ at h₄
  change (⟪f z.1,f z.2⟫_ℂ).im = 0 at hz
  rw [h₁, Pi.smul_apply, h₂, Pi.neg_apply, h₃, Pi.smul_apply, h₄, ContinuousLinearMap.id_apply]
  simp [physicalMixedDeflectionWeight, Complex.mul_im, hz]

/-- Replacing the full middle by the identity requires its norm change
only on the undressed physical exit column, in the exact angular L² space.
The change of each endpoint is controlled by its actual angular generator. -/
theorem norm_fixedTotalMixedDeflectionCorrection_sub_frozen_le (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (P : futureCone)
    (G : BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property)) {ε : ℝ}
    (hMiddle : ∀ s ∈ mixedDuhamelTimes,
      ‖(fixedTotalCrossingMiddle P P.property G s).compLp (fixedTotalPhysicalMixedColumnLp A c P) -
        fixedTotalPhysicalMixedColumnLp A c P‖ ≤ ε) :
    let K := (trialMixedRestFibreKernel A c β hβ P).columnOperator (H := RestHilbert.E) angularPhase
    let t := c.G * invariantMass P ^ 2 / c.hbar
    ‖fixedTotalMixedDeflectionCorrection A c β hβ P G - fixedTotalFrozenMixedCorrection A c P‖ ≤
      2 * t⁻¹ * (ε * ‖fixedTotalPhysicalMixedColumnLp A c P‖ +
        2*‖K‖*‖fixedTotalPhysicalMixedColumnLp A c P‖^2) * mixedDuhamelMeasure.real univ := by
  intro K t
  let f := fixedTotalPhysicalMixedColumnLp A c P
  let dress := fixedTotalDressedPhysicalMixedColumn A c β hβ P
  let U := fixedTotalCrossingMiddle P P.property G
  let Id := ContinuousLinearMap.id ℂ RestHilbert.E
  have hm : AEStronglyMeasurable physicalMixedDeflectionWeight (angularPhase.prod angularPhase) :=
    measurable_physicalMixedDeflectionWeight.aestronglyMeasurable
  have hw : ∀ᵐ z ∂angularPhase.prod angularPhase, ‖physicalMixedDeflectionWeight z‖ ≤ 2 :=
    ae_of_all _ norm_physicalMixedDeflectionWeight_le
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hNorm (s : ℝ) : ‖dress s‖ = ‖f‖ := norm_fixedTotalDressedPhysicalMixedColumn A c β hβ P s
  have hDress (s : ℝ) (hs : |s| ≤ 1) : ‖dress s - f‖ ≤ ‖K‖ * ‖f‖ := by
    have h := norm_exp_imag_selfAdjoint_sub_le K 0
      (trialMixedRestColumnOperator_selfAdjoint A c β hβ P) (by simp) s
    have h' : ‖exp (s • (Complex.I • K)) - 1‖ ≤ |s| * ‖K‖ := by
      have hZero : s • (Complex.I • (0 : (Lp RestHilbert.E 2 angularPhase) →L[ℂ]
          (Lp RestHilbert.E 2 angularPhase))) = 0 := by
        ext v : 1
        change s • (Complex.I • (0 : Lp RestHilbert.E 2 angularPhase)) = 0
        simp
      change ‖exp (s • (Complex.I • K)) -
        exp (s • (Complex.I • (0 : (Lp RestHilbert.E 2 angularPhase) →L[ℂ]
          (Lp RestHilbert.E 2 angularPhase))))‖ ≤ |s| * ‖K - 0‖ at h
      simpa only [hZero, exp_zero, sub_zero] using h
    change ‖exp (s • (Complex.I • K)) f - f‖ ≤ _
    calc
      _ = ‖(exp (s • (Complex.I • K)) - 1) f‖ := by rw [sub_apply]; rfl
      _ ≤ ‖exp (s • (Complex.I • K)) - 1‖ * ‖f‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖K‖ * ‖f‖ := mul_le_mul_of_nonneg_right
        (h'.trans (mul_le_of_le_one_left (norm_nonneg _) hs)) (norm_nonneg _)
  have hTime (s : ℝ × ℝ) (hs : s ∈ mixedDuhamelTimes) :
      ‖crossingKernelLp (U s) (dress (s.2-1)) (dress s.1) hm h2 hw -
        crossingKernelLp Id f f hm h2 hw‖ ≤ 2 * (ε * ‖f‖ + 2*‖K‖*‖f‖^2) := by
    let a := crossingKernelLp (U s) (dress (s.2-1)) (dress s.1) hm h2 hw
    let b := crossingKernelLp (U s) f f hm h2 hw
    let d := crossingKernelLp Id f f hm h2 hw
    change ‖a-d‖ ≤ _
    have hLeft : ‖a-b‖ ≤ 2 * (2 * ‖K‖ * ‖f‖^2) := by
      have hd := norm_crossingKernelLp_sub_cols_le (U s) (dress (s.2-1)) f (dress s.1) f hm h2 hw
      change ‖a-b‖ ≤ _ at hd
      rw [hNorm] at hd
      have hS₂ := hDress (s.2-1) (abs_le.mpr ⟨by linarith [hs.1.trans hs.2.1], by linarith [hs.2.2]⟩)
      have hS₁ := hDress s.1 (abs_le.mpr ⟨by linarith [hs.1], hs.2.1.trans hs.2.2⟩)
      calc
        _ ≤ 2 * ‖U s‖ * (‖dress (s.2-1)-f‖ * ‖f‖ + ‖f‖ * ‖dress s.1-f‖) := hd
        _ ≤ 2 * 1 * ((‖K‖*‖f‖)*‖f‖ + ‖f‖*(‖K‖*‖f‖)) := by
          gcongr
          exact fixedTotalCrossingMiddle_norm_le P P.property G s
        _ = _ := by ring
    have hRight : ‖b-d‖ ≤ 2 * ε * ‖f‖ := by
      unfold b d
      rw [crossingKernelLp_move_middle]
      have h := norm_crossingKernelLp_sub_cols_le Id f f ((U s).compLp f) f hm h2 hw
      rw [sub_self, norm_zero, zero_mul, zero_add] at h
      calc
        _ ≤ 2 * ‖Id‖ * (‖f‖ * ‖(U s).compLp f - f‖) := h
        _ ≤ 2 * 1 * (‖f‖ * ε) := by
          gcongr
          · exact ContinuousLinearMap.norm_id_le
          · exact hMiddle s hs
        _ = _ := by ring
    exact ((norm_sub_le_norm_sub_add_norm_sub a b d).trans (add_le_add hLeft hRight)).trans_eq (by ring)
  have hInt := integrable_fixedTotalPhysicalMixedDuhamel_integrand A c β hβ P G hm h2 hw
  have hIntegral : ‖fixedTotalPhysicalMixedDuhamel A c β hβ P G hm h2 hw -
      mixedRestDuhamelKernel (fun _ => Id) (fun _ => f) (fun _ => f) hm h2 hw‖ ≤
      (2 * (ε * ‖f‖ + 2*‖K‖*‖f‖^2)) * mixedDuhamelMeasure.real univ := by
    unfold fixedTotalPhysicalMixedDuhamel mixedRestDuhamelKernel
    rw [neg_sub_neg, norm_sub_rev, ← integral_sub hInt (integrable_const _)]
    apply norm_integral_le_of_norm_le_const
    exact (ae_restrict_mem measurableSet_mixedDuhamelTimes).mono hTime
  have ht : 0 < t := div_pos (mul_pos c.gravity (sq_pos_of_pos (invariantMass_pos_of_future P P.property)))
    c.quantum
  unfold fixedTotalMixedDeflectionCorrection fixedTotalFrozenMixedCorrection
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  exact (mul_le_mul_of_nonneg_left hIntegral (inv_nonneg.mpr ht.le)).trans_eq (by dsimp [f]; ring)

end QG.Scalar.Scattering
