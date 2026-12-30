import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedDeflectionWeight
import QG.Scalar.Scattering.Collision.Angular.MixedAngularLimit

/-! Continuity of the isolated weighted deflection on the product angular measure. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private trialMixedRestAngularKernel_locally_bounded measurable_trialMixedRestAngularKernel
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedRestDressing
open private trialMixedExponentialFibre weightedAngularColumn
  norm_physicalMixedDeflectionWeight_le from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedDeflectionWeight
open private ae_continuousAt_angularSeries from QG.Scalar.Scattering.Collision.Angular.MixedAngularLimit
open private ae_mixedPairFraction_pos from QG.Scalar.Scattering.Collision.Mixed.MixedBoostedKernel
open private norm_sq_L2_eq_integral from QG.Scalar.Scattering.Collision.Angular.MixedDeflectionLimit

private theorem continuous_weightedTrialMixedColumn (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) :
    Continuous (fun P => weightedAngularColumn (trialMixedExponentialFibre A c β hβ P)) := by
  apply continuous_iff_continuousAt.mpr
  intro P
  obtain ⟨C, hC, hSub⟩ := trialMixedRestAngularKernel_locally_bounded A c β hβ P
  have hBound : ∀ᶠ Q : Four in 𝓝 P.val, ∀ b a j i, ‖trialMixedRestAngularKernel A c β Q b a j i‖ ≤ C := by
    rw [← map_nhds_subtype_coe_eq_nhds P.property (isOpen_futureCone.mem_nhds P.property)]
    exact hSub
  have hFraction : Measurable (fun z : Angle × Angle => pairFraction z.2 z.1) := by
    unfold pairFraction
    fun_prop
  have hRegular : ∀ᵐ z : Angle × Angle ∂phaseTwo.prod phaseTwo, 0 < pairFraction z.2 z.1 := by
    have h := (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const
      (hFraction.comp measurable_swap))).mpr (ae_of_all phaseTwo ae_mixedPairFraction_pos)
    exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h
  have hKernel : ∀ᵐ z : Angle × Angle ∂phaseTwo.prod phaseTwo, ∀ j i,
      ContinuousAt (fun Q => trialMixedRestAngularKernel A c β Q z.1 z.2 j i) P.val :=
    hRegular.mono fun _ hz j i =>
      (continuousAt_trialPair_boostedRest A c β hβ P.property hz
        ![sc, Sum.inl i] ![sc, Sum.inl j]).const_mul 2
  have hSeries := ae_continuousAt_angularSeries
    (measurable_trialMixedRestAngularKernel A c β hβ) hKernel hC hBound
  let F (Q : futureCone) := trialMixedExponentialFibre A c β hβ Q
  let K (Q : futureCone) := weightedAngularColumn (F Q)
  let k (Q : futureCone) (z : AngularIndex × AngularIndex) := (deflectionWeighted (F Q)).value z.1 z.2
  let M := C * Real.exp (9 * phaseTwo.real univ * C)
  have hm (Q : futureCone) : Measurable (k Q) := (deflectionWeighted (F Q)).measurable
  have hcoe (Q : futureCone) : ⇑(K Q) =ᵐ[angularPhase.prod angularPhase] k Q :=
    (deflectionWeighted_memLp (F Q)).coeFn_toLp
  have hPointwiseBound : ∀ᶠ Q in 𝓝 P, ∀ z, ‖k Q z‖ ≤ 2 * M := by
    filter_upwards [hSub] with Q hQ z
    change ‖physicalMixedDeflectionWeight z *
      angularSeries (trialMixedRestAngularKernel A c β Q) z.1.1 z.2.1 z.1.2 z.2.2‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (norm_physicalMixedDeflectionWeight_le z)
      (norm_angularSeries_le hQ _ _ _ _) (norm_nonneg _) (by norm_num)
  change Tendsto K (𝓝 P) (𝓝 (K P))
  rw [tendsto_nhds_iff_seq_tendsto]
  intro Q hQ
  change Tendsto (fun n => K (Q n)) atTop (𝓝 (K P))
  have hAe : ∀ᵐ z : AngularIndex × AngularIndex ∂angularPhase.prod angularPhase,
      Tendsto (fun n => k (Q n) z) atTop (𝓝 (k P z)) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_tendsto_fun
      (fun n => hm (Q n)) (hm P))).mpr
    have hfst := Measure.quasiMeasurePreserving_fst (μ := phaseTwo) (ν := Measure.count (α := Hel))
    filter_upwards [hfst.ae hSeries] with b hb
    filter_upwards [hfst.ae hb] with a ha
    have hVal : Tendsto (fun n => (Q n).val) atTop (𝓝 P.val) :=
      Tendsto.comp continuous_subtype_val.continuousAt hQ
    exact (Tendsto.comp (ha b.2 a.2) hVal).const_mul (physicalMixedDeflectionWeight (b,a))
  have hdiff (n : ℕ) :
      ‖K (Q n) - K P‖ ^ 2 = ∫ z, ‖k (Q n) z - k P z‖ ^ 2 ∂(angularPhase.prod angularPhase) := by
    rw [norm_sq_L2_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (K (Q n)) (K P), hcoe (Q n), hcoe P] with z hz hn hP
    rw [hz, Pi.sub_apply, hn, hP]
  have hsq : Tendsto (fun n => ‖K (Q n) - K P‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hdiff]
    rw [← integral_zero (μ := angularPhase.prod angularPhase) (G := ℝ)]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (2 * M + 2 * M)^2)
    · exact Eventually.of_forall fun n => (((hm (Q n)).sub (hm P)).norm.pow_const 2).aestronglyMeasurable
    · filter_upwards [hQ.eventually hPointwiseBound] with n hn
      exact ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (add_le_add (hn z) (hPointwiseBound.self_of_nhds z))) 2
    · exact integrable_const _
    · filter_upwards [hAe] with z hz
      simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
        (hz.sub (tendsto_const_nhds (x := k P z))).norm.pow 2
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

/-- The mass-normalized isolated reading is continuous in the weighted
product-L² norm at every future timelike total. -/
theorem continuous_fixedTotalIsolatedMixedDeflection (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) :
    Continuous (fixedTotalIsolatedMixedDeflection A c β hβ) := by
  have hMass : Continuous (fun P : futureCone => c.G * invariantMass P ^ 2 / c.hbar) := by
    unfold invariantMass minkowski
    fun_prop
  have hPos (P : futureCone) : 0 < c.G * invariantMass P ^ 2 / c.hbar :=
    div_pos (mul_pos c.gravity (sq_pos_of_pos (invariantMass_pos_of_future P P.property))) c.quantum
  exact (hMass.inv₀ (fun P => (hPos P).ne')).smul (continuous_weightedTrialMixedColumn A c β hβ)

end QG.Scalar.Scattering
