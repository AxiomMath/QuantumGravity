import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedDeflectionWeight
import Mathlib.MeasureTheory.Function.Holder

/-! The measured angular kernel of the isolated series and the exact physical crossing. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private trialMixedExponentialFibre weightedAngularColumn
  measurable_physicalMixedDeflectionWeight norm_physicalMixedDeflectionWeight_le
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedDeflectionWeight
open private integrable_fixedTotalPhysicalMixedDuhamel_integrand
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedBounds
open private coe_crossingKernelLp norm_sq_L2_eq_integral
  from QG.Scalar.Scattering.Collision.Angular.MixedDeflectionLimit

private local instance mixedMeasuredKernelPhaseFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

local notation "μ" => angularPhase.prod angularPhase
local notation "L²" => Lp ℂ 2 μ

private def angularPairWithSpins : (Angle × Angle) × (Hel × Hel) ≃ᵐ AngularIndex × AngularIndex where
  toEquiv :=
    { toFun := fun z => ((z.1.1,z.2.1),(z.1.2,z.2.2))
      invFun := fun z => ((z.1.1,z.2.1),(z.1.2,z.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  measurable_toFun :=
    (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd.snd)
  measurable_invFun :=
    (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd.snd)

private theorem angularPairWithSpins_preserving :
    MeasurePreserving angularPairWithSpins
      ((phaseTwo.prod phaseTwo).prod (Measure.count.prod Measure.count)) μ := by
  let ν : Measure Hel := Measure.count
  let σ := phaseTwo
  have h₁ := measurePreserving_prodAssoc σ σ (ν.prod ν)
  have h₂ := (MeasurePreserving.id σ).prod
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc σ ν ν))
  have hSwap : MeasurePreserving (Prod.swap : Angle × Hel → Hel × Angle) (σ.prod ν) (ν.prod σ) :=
    Measure.measurePreserving_swap
  have h₃ := (MeasurePreserving.id σ).prod (hSwap.prod (MeasurePreserving.id ν))
  have h₄ := (MeasurePreserving.id σ).prod (measurePreserving_prodAssoc ν σ ν)
  have h₅ := MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc σ ν (σ.prod ν))
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

/-- Integrate an exact angular product representative by summing both spin labels. -/
theorem angularPhase_pair_integral_of_integrable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : AngularIndex × AngularIndex → E) (hg : Integrable g μ) :
    Integrable (fun z : Angle × Angle => ∑ i : Hel, ∑ j : Hel, g ((z.1,i),(z.2,j)))
      (phaseTwo.prod phaseTwo) ∧
    (∫ z, g z ∂μ) = ∫ v, ∫ u, ∑ i : Hel, ∑ j : Hel, g ((v,i),(u,j)) ∂phaseTwo ∂phaseTwo := by
  let f (z : (Angle × Angle) × (Hel × Hel)) := g (angularPairWithSpins z)
  have h := (angularPairWithSpins_preserving.integrable_comp_emb
    angularPairWithSpins.measurableEmbedding).mpr hg
  change Integrable f ((phaseTwo.prod phaseTwo).prod (Measure.count.prod Measure.count)) at h
  have he (z : Angle × Angle) :
      (∫ s, f (z,s) ∂Measure.count.prod Measure.count) =
        ∑ i : Hel, ∑ j : Hel, g ((z.1,i),(z.2,j)) := by
    rw [integral_prod _ Integrable.of_finite]
    simp only [integral_count]
    rfl
  have hi := h.integral_prod_left
  simp_rw [he] at hi
  refine ⟨hi,?_⟩
  rw [← angularPairWithSpins_preserving.integral_comp angularPairWithSpins.measurableEmbedding g]
  change (∫ zs, f zs ∂((phaseTwo.prod phaseTwo).prod (Measure.count.prod Measure.count))) = _
  rw [integral_prod f h]
  simp_rw [he]
  exact integral_prod _ hi

theorem angularHS_of_memLp {T : AngularKernel}
    (h : MemLp (fun z : AngularIndex × AngularIndex => T z.1.1 z.2.1 z.1.2 z.2.2) 2 μ) :
    angularHS T :=
  (angularPhase_pair_integral_of_integrable _ (h.integrable_norm_pow (by decide : 2 ≠ 0))).1

/-- Deflection is a squared norm for any (L^2) representative of the angular
kernel multiplied by the physical deflection weight. -/
theorem deflection_eq_norm_sq_of_ae {T : AngularKernel} (t : ℝ) (W : L²)
    (hW : ⇑W =ᵐ[μ] fun z => physicalMixedDeflectionWeight z * T z.1.1 z.2.1 z.1.2 z.2.2) :
    deflection T t = ‖t⁻¹ • W‖ ^ 2 := by
  have hNorm : (fun z => ‖W z‖ ^ 2) =ᵐ[μ]
      fun z => ‖physicalMixedDeflectionWeight z * T z.1.1 z.2.1 z.1.2 z.2.2‖ ^ 2 :=
    hW.mono fun _ h => congrArg (fun a : ℂ => ‖a‖ ^ 2) h
  have hInt := ((Lp.memLp W).integrable_norm_pow (by decide : 2 ≠ 0)).congr hNorm
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, norm_sq_L2_eq_integral,
    integral_congr_ae hNorm, (angularPhase_pair_integral_of_integrable _ hInt).2]
  unfold deflection
  simp only [physicalMixedDeflectionWeight, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, Finset.mul_sum]

private theorem unweightedCrossing_measurable :
    AEStronglyMeasurable (fun _ : AngularIndex × AngularIndex => (1 : ℂ)) μ :=
  aestronglyMeasurable_const

private theorem unweightedCrossing_bound :
    ∀ᵐ z : AngularIndex × AngularIndex ∂μ, ‖(fun _ : AngularIndex × AngularIndex => (1 : ℂ)) z‖ ≤ 1 :=
  ae_of_all _ fun _ => by simp

/-- The exact unweighted crossing in the common angular product space. -/
def fixedTotalUnweightedMixedDuhamel (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (P : futureCone)
    (G : BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property)) : L² :=
  fixedTotalPhysicalMixedDuhamel A c β hβ P G unweightedCrossing_measurable zero_le_one
    unweightedCrossing_bound

/-- The isolated series plus the exact unweighted physical crossing representative. -/
def fixedTotalMeasuredKernel (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (P : futureCone)
    (G : BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property)) : AngularKernel :=
  fun v u i j => angularSeries (trialMixedRestAngularKernel A c β P) v u i j +
    fixedTotalUnweightedMixedDuhamel A c β hβ P G ((v,i),(u,j))

private def physicalMixedWeightLp : Lp ℂ ∞ μ :=
  (memLp_top_of_bound measurable_physicalMixedDeflectionWeight.aestronglyMeasurable 2
    (ae_of_all _ norm_physicalMixedDeflectionWeight_le)).toLp physicalMixedDeflectionWeight

private def physicalMixedWeightMap : L² →L[ℂ] L² :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2 physicalMixedWeightLp

private theorem physicalMixedWeightMap_ae (u : L²) :
    ⇑(physicalMixedWeightMap u) =ᵐ[μ] fun z => physicalMixedDeflectionWeight z * u z := by
  have h := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) physicalMixedWeightLp u
  change ⇑(physicalMixedWeightMap u) =ᵐ[μ] fun z => physicalMixedWeightLp z * u z at h
  have hw : ⇑physicalMixedWeightLp =ᵐ[μ] physicalMixedDeflectionWeight := MemLp.coeFn_toLp _
  filter_upwards [h,hw] with z hz hzw
  rw [hz,hzw]

private theorem fixedTotalPhysicalMixedDuhamel_weighted (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0)) (P : futureCone)
    (G : BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property)) :
    physicalMixedWeightMap (fixedTotalUnweightedMixedDuhamel A c β hβ P G) =
      fixedTotalPhysicalMixedDuhamel A c β hβ P G
        measurable_physicalMixedDeflectionWeight.aestronglyMeasurable (by norm_num : (0 : ℝ) ≤ 2)
        (ae_of_all _ norm_physicalMixedDeflectionWeight_le) := by
  unfold fixedTotalUnweightedMixedDuhamel fixedTotalPhysicalMixedDuhamel mixedRestDuhamelKernel
  rw [map_neg, ← physicalMixedWeightMap.integral_comp_comm
    (integrable_fixedTotalPhysicalMixedDuhamel_integrand A c β hβ P G
      unweightedCrossing_measurable zero_le_one unweightedCrossing_bound)]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun s => ?_
  let middle := fixedTotalCrossingMiddle P P.property G s
  let left := fixedTotalDressedPhysicalMixedColumn A c β hβ P (s.2-1)
  let right := fixedTotalDressedPhysicalMixedColumn A c β hβ P s.1
  apply Lp.ext
  filter_upwards [physicalMixedWeightMap_ae
      (crossingKernelLp middle left right unweightedCrossing_measurable zero_le_one unweightedCrossing_bound),
    coe_crossingKernelLp middle left right unweightedCrossing_measurable zero_le_one unweightedCrossing_bound,
    coe_crossingKernelLp middle left right measurable_physicalMixedDeflectionWeight.aestronglyMeasurable
      (by norm_num : (0 : ℝ) ≤ 2) (ae_of_all _ norm_physicalMixedDeflectionWeight_le)] with z he hu hw
  rw [he,hu,hw,one_mul]

section
variable (A : CollisionData) (c : Constants) (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0))
    (P : futureCone) (G : BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property))

theorem measurable_fixedTotalMeasuredKernel :
    Measurable (fun z : AngularIndex × AngularIndex =>
      fixedTotalMeasuredKernel A c β hβ P G z.1.1 z.2.1 z.1.2 z.2.2) :=
  (trialMixedExponentialFibre A c β hβ P).measurable.add
    (Lp.stronglyMeasurable (fixedTotalUnweightedMixedDuhamel A c β hβ P G)).measurable

set_option maxHeartbeats 900000 in
theorem measurable_fixedTotalMeasuredKernel_entries (i j : Hel) :
    Measurable (fun z : Angle × Angle => fixedTotalMeasuredKernel A c β hβ P G z.1 z.2 i j) := by
  let insertSpins (z : Angle × Angle) : AngularIndex × AngularIndex := ((z.1,i),(z.2,j))
  have he : Measurable insertSpins :=
    (measurable_fst.prodMk measurable_const).prodMk (measurable_snd.prodMk measurable_const)
  let f (z : AngularIndex × AngularIndex) :=
    fixedTotalMeasuredKernel A c β hβ P G z.1.1 z.2.1 z.1.2 z.2.2
  change Measurable (f ∘ insertSpins)
  exact (show Measurable f from measurable_fixedTotalMeasuredKernel A c β hβ P G).comp he

theorem memLp_fixedTotalMeasuredKernel :
    MemLp (fun z : AngularIndex × AngularIndex =>
      fixedTotalMeasuredKernel A c β hβ P G z.1.1 z.2.1 z.1.2 z.2.2) 2 μ := by
  let K := trialMixedExponentialFibre A c β hβ P
  have hK : MemLp (Function.uncurry K.value) 2 μ :=
    (memLp_const K.bound).mono' K.measurable.aestronglyMeasurable
      (ae_of_all _ fun z => K.entry_le z.1 z.2)
  exact hK.add (Lp.memLp (fixedTotalUnweightedMixedDuhamel A c β hβ P G))

theorem angularHS_fixedTotalMeasuredKernel :
    angularHS (fixedTotalMeasuredKernel A c β hβ P G) :=
  angularHS_of_memLp (memLp_fixedTotalMeasuredKernel A c β hβ P G)

theorem deflection_fixedTotalMeasuredKernel :
    deflection (fixedTotalMeasuredKernel A c β hβ P G) (c.G * invariantMass P ^ 2 / c.hbar) =
      fixedTotalMixedDeflection A c β hβ P G := by
  let K := trialMixedExponentialFibre A c β hβ P
  let U := fixedTotalUnweightedMixedDuhamel A c β hβ P G
  let W := weightedAngularColumn K + physicalMixedWeightMap U
  have hK : ⇑(weightedAngularColumn K) =ᵐ[μ]
      fun z => physicalMixedDeflectionWeight z * K.value z.1 z.2 := MemLp.coeFn_toLp _
  have hW : ⇑W =ᵐ[μ] fun z => physicalMixedDeflectionWeight z *
      fixedTotalMeasuredKernel A c β hβ P G z.1.1 z.2.1 z.1.2 z.2.2 := by
    filter_upwards [Lp.coeFn_add (weightedAngularColumn K) (physicalMixedWeightMap U), hK,
      physicalMixedWeightMap_ae U] with z hsum h₁ h₂
    change W z = physicalMixedDeflectionWeight z * (K.value z.1 z.2 + U z)
    rw [hsum, Pi.add_apply, h₁, h₂, mul_add]
  rw [deflection_eq_norm_sq_of_ae _ W hW]
  unfold fixedTotalMixedDeflection fixedTotalIsolatedMixedDeflection fixedTotalMixedDeflectionCorrection
  rw [show W = weightedAngularColumn K + physicalMixedWeightMap U from rfl, smul_add,
    fixedTotalPhysicalMixedDuhamel_weighted A c β hβ P G]

end

end QG.Scalar.Scattering
