import QG.Scalar.Geometry.ForwardRates.ForwardFourDeterminant
import QG.Scalar.Geometry.ForwardRates.ForwardFourVelocity
import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixRateComparison

/-! Continuous linear physical value and rate controls of the completed
order-four chart, before smoothness of the stationary root is known. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open QG.Canonical.BH.RegularFlow (coordinates)
local notation "PhaseFour" => QG.Canonical.BH.RegularFlow.Phase
private local instance phaseFourRateThreeExponent : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
open QG.Canonical.Energy (position_smooth velocity_smooth)

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 2048

open private rateDirection_eq_sum from QG.Scalar.Geometry.MassVariation.MassRayAffineRateFields
open private lpNorm_rateCoordinates_sub_le from QG.Scalar.Geometry.MassVariation.MassRaySelectedCoordinates
open private rateCoordinates_memLp_three_of_entries from QG.Scalar.Geometry.MassVariation.MassRayFrozenConvergence
open private rateEntry_memLp_of_rateCoordinates from QG.Scalar.Geometry.MassVariation.MassRayPhaseSixRateComparison
open private phaseFourValueBoundedMap from QG.Scalar.Geometry.ForwardRates.ForwardFourValueJets
open private phaseFourAuxiliary_zero from QG.Scalar.Geometry.ForwardRates.ForwardFourDeterminant

private theorem fourDirichlet_contDiff_two (u : ScalarCompletion 4) :
    ContDiff ℝ 2 (⇑(dirichletValue 2 u)) := by
  have h := dirichletValue_contDiffOn_time_space 2 (I := univ) isOpen_univ (s := 2)
    (by decide) (f := fun _ => u) contDiffOn_const
  rw [univ_prod_univ, contDiffOn_univ] at h
  exact h.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ 2 (fun x : Space3 => ((0 : ℝ),x)))

theorem phaseFourAuxiliary_contDiff_two {a : Aux}
    (ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f) (z : StrongPhaseFourParameter)
    {f : Function3} (hf : f ∈ auxFields (phaseFourAuxiliary a z)) : ContDiff ℝ 2 f := by
  obtain ⟨q,rfl⟩ := mem_auxFields_iff.mp hf
  rw [phaseFourAuxiliary_slot, fourAuxiliaryIncrement_slot]
  exact (ha _ (auxiliarySlot_mem _ q)).add (fourDirichlet_contDiff_two (z.2 q))

private def freePhaseFourRateThree : RateIndex → PhaseFour →L[ℝ] SpatialLp 3
  | .inl (k,i,j) => units.kappa • phaseFourPositionDerivativeThree [k] (by simp) (by simp) (tt i j)
  | .inr (.inl (i,j)) => units.kappa⁻¹ • phaseFourVelocityDerivativeThree [] (by simp) (tt i j)
  | .inr (.inr (.inl _)) => phaseFourVelocityDerivativeThree [] (by simp) sc
  | .inr (.inr (.inr (.inl i))) => phaseFourPositionDerivativeThree [i] (by simp) (by simp) sc
  | .inr (.inr (.inr (.inr _))) => 0

private theorem freePhaseFourRateThree_ae (y : Amp) (hy : SmoothEnergy y) (i : RateIndex) :
    ⇑(freePhaseFourRateThree i (coordinates 4 y)) =ᵐ[volume] freeMassRate y i := by
  rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩
  · simp only [freePhaseFourRateThree, smul_apply,freeMassRate]
    filter_upwards [Lp.coeFn_smul units.kappa
      (phaseFourPositionDerivativeThree [k] (by simp) (by simp) (tt i j) (coordinates 4 y)),
      phaseFourPositionDerivativeThree_ae [k] (by simp) (by simp) (tt i j) hy] with x hx h
    simp only [hx,Pi.smul_apply,smul_eq_mul,h,spatialDerivative,List.foldr_cons,List.foldr_nil]
  · simp only [freePhaseFourRateThree, smul_apply,freeMassRate]
    filter_upwards [Lp.coeFn_smul units.kappa⁻¹
      (phaseFourVelocityDerivativeThree [] (by simp) (tt i j) (coordinates 4 y)),
      phaseFourVelocityDerivativeThree_ae [] (by simp) (tt i j) hy] with x hx h
    simp only [hx,Pi.smul_apply,smul_eq_mul,h,spatialDerivative,List.foldr_nil,div_eq_mul_inv,mul_comm]
  · exact phaseFourVelocityDerivativeThree_ae [] (by simp) sc hy
  · exact phaseFourPositionDerivativeThree_ae [i] (by simp) (by simp) sc hy
  · exact Lp.coeFn_zero ℝ 3 volume
  · exact Lp.coeFn_zero ℝ 3 volume

private def phaseFourAuxiliaryRateThree (i : Axis) : ScalarCompletion 4 →L[ℝ] SpatialLp 3 :=
  scalarDerivativeL3 [i] (by simp) (by simp) ∘L dirichletForget (by decide)

private theorem phaseFourAuxiliaryRateThree_ae (i : Axis) (u : ScalarCompletion 4) :
    ⇑(phaseFourAuxiliaryRateThree i u) =ᵐ[volume] partialD (dirichletValue 2 u) i := by
  let v : ScalarCompletion 2 := dirichletForget (by decide) u
  have he : dirichletValue 0 v = scalarDerivativeBCF [] (by simp) v := by
    refine (dense_scalar 2).induction_on v
      (isClosed_eq (dirichletValue 0).continuous (scalarDerivativeBCF [] (by simp)).continuous) ?_
    intro f
    apply BoundedContinuousFunction.ext
    intro x
    rw [dirichletValue_test]
    rw [congrFun (scalarDerivativeBCF_test [] (by simp) f) x]
    rfl
  have hf : (⇑(dirichletValue 2 u) : Function3) = ⇑(dirichletValue 0 v) := rfl
  rw [hf,he,scalarDerivativeBCF_partialD]
  exact (scalarDerivativeBCF_ae_L3 [i] (by simp) (by simp) v).symm

private def phaseFourRateIncrementThree (i : RateIndex) : StrongPhaseFourParameter →L[ℝ] SpatialLp 3 :=
  freePhaseFourRateThree i ∘L ContinuousLinearMap.fst ℝ PhaseFour (AuxiliarySlot → ScalarCompletion 4) +
    ∑ l : AuxiliarySlot × Axis, rateGradientEntry l i •
      (phaseFourAuxiliaryRateThree l.2 ∘L ContinuousLinearMap.proj l.1 ∘L
        ContinuousLinearMap.snd ℝ PhaseFour (AuxiliarySlot → ScalarCompletion 4))

private theorem freeMassRate_increment_three_ae {y Y : Amp} (hy : SmoothEnergy y) (hY : SmoothEnergy Y)
    {p : PhaseFour} (hp : coordinates 4 y + p = coordinates 4 Y) (i : RateIndex) :
    ⇑(freePhaseFourRateThree i p) =ᵐ[volume] freeMassRate Y i - freeMassRate y i := by
  have he : p = coordinates 4 Y - coordinates 4 y := by
    rw [← hp,add_comm,add_sub_cancel_right]
  rw [he,map_sub]
  filter_upwards [Lp.coeFn_sub (freePhaseFourRateThree i (coordinates 4 Y))
    (freePhaseFourRateThree i (coordinates 4 y)), freePhaseFourRateThree_ae Y hY i,
    freePhaseFourRateThree_ae y hy i] with x hx h₁ h₂
  simp only [hx,Pi.sub_apply,h₁,h₂]

/-- The completed physical coordinate difference has an entrywise
continuous linear realization even for auxiliary increments of finite
spatial regularity. -/
private theorem phaseFourRateIncrementThree_ae {y Y : Amp} (hy : SmoothEnergy y) (hY : SmoothEnergy Y)
    {a : Aux} (ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f)
    {z : StrongPhaseFourParameter} (hz : coordinates 4 y + z.1 = coordinates 4 Y) (i : RateIndex) :
    ⇑(phaseFourRateIncrementThree i z) =ᵐ[volume]
      (fun x => (baseDensityRates units Y (phaseFourAuxiliary a z) x).entry i) -
      (fun x => (baseDensityRates units y a x).entry i) := by
  let P (l : AuxiliarySlot × Axis) := phaseFourAuxiliaryRateThree l.2 (z.2 l.1)
  have hAux (q : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot (phaseFourAuxiliary a z) q) := by
    exact phaseFourAuxiliary_contDiff_two ha z (auxiliarySlot_mem _ q)
  have hEntry (l : AuxiliarySlot × Axis) :
      partialD (auxiliarySlot (phaseFourAuxiliary a z) l.1) l.2 =
        partialD (auxiliarySlot a l.1) l.2 + partialD (dirichletValue 2 (z.2 l.1)) l.2 := by
    rw [phaseFourAuxiliary_slot, fourAuxiliaryIncrement_slot]
    funext x
    have h := fourDirichlet_contDiff_two (z.2 l.1)
    simp only [partialD, fderiv_add ((ha _ (auxiliarySlot_mem _ l.1)).differentiable (by decide) x)
      (h.differentiable (by decide) x), add_apply,Pi.add_apply]
  have hE {v : Aux} (f : Amp) (hf : SmoothEnergy f)
      (h : ∀ q, ContDiff ℝ 2 (auxiliarySlot v q)) :
      (fun x => (baseDensityRates units f v x).entry i) =
        freeMassRate f i + ∑ l : AuxiliarySlot × Axis, rateGradientEntry l i • partialD (auxiliarySlot v l.1) l.2 := by
    have hdiff (g : Function3) (hg : g ∈ auxFields v) : Differentiable ℝ g := by
      obtain ⟨q,rfl⟩ := mem_auxFields_iff.mp hg
      exact (h q).differentiable (by decide)
    rw [funext (baseDensityRates_eq_free_add hf hdiff i)]
    change freeMassRate f i + (fun x => (densityRatesDirection v x).entry i) = _
    rw [rateDirection_eq_sum]
  rw [hE Y hY hAux, hE y hy (fun q => ha _ (auxiliarySlot_mem _ q))]
  simp only [hEntry,smul_add,Finset.sum_add_distrib,add_sub_add_comm,add_sub_cancel_left]
  have hsum : ⇑(∑ l : AuxiliarySlot × Axis, rateGradientEntry l i • P l) =ᵐ[volume]
      ∑ l : AuxiliarySlot × Axis, rateGradientEntry l i • partialD (dirichletValue 2 (z.2 l.1)) l.2 := by
    exact (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun l _ =>
      (Lp.coeFn_smul (rateGradientEntry l i) (P l)).trans
        ((phaseFourAuxiliaryRateThree_ae l.2 (z.2 l.1)).fun_comp (rateGradientEntry l i • ·)))
  have he : phaseFourRateIncrementThree i z =
      freePhaseFourRateThree i z.1 + ∑ l, rateGradientEntry l i • P l := by
    simp only [phaseFourRateIncrementThree, add_apply, sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply]
    rfl
  rw [he]
  exact (Lp.coeFn_add _ _).trans ((freeMassRate_increment_three_ae hy hY hz i).add hsum)

private theorem phaseFour_rate_memLp_from_base {y Y : Amp} (hy : SmoothEnergy y) (hY : SmoothEnergy Y)
    {a : Aux} (ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f)
    {z : StrongPhaseFourParameter} (hz : coordinates 4 y + z.1 = coordinates 4 Y)
    (hD₀ : MemLp (fun x => (baseDensityRates units y a x).coords) 3 volume)
    (hD : Continuous (fun x => (baseDensityRates units Y (phaseFourAuxiliary a z) x).coords)) :
    MemLp (fun x => (baseDensityRates units Y (phaseFourAuxiliary a z) x).coords) 3 volume := by
  apply rateCoordinates_memLp_three_of_entries _ hD
  intro i
  have h := (Lp.memLp _).ae_eq (phaseFourRateIncrementThree_ae hy hY ha hz i)
  simpa only [sub_add_cancel] using h.add (rateEntry_memLp_of_rateCoordinates hD₀ i)

/-- The completed order-four rate map controls the actual spatial L³
difference of two represented physical endpoints on the same base. -/
theorem phaseFour_physical_rates_difference_le :
    ∃ C ≥ (0 : ℝ), ∀ (y Y₁ Y₂ : Amp) (a : Aux),
      SmoothEnergy y → SmoothEnergy Y₁ → SmoothEnergy Y₂ →
      (∀ f ∈ auxFields a, ContDiff ℝ 2 f) →
      MemLp (fun x => (baseDensityRates units y a x).coords) 3 volume →
      ∀ z₁ z₂ : StrongPhaseFourParameter,
        coordinates 4 y + z₁.1 = coordinates 4 Y₁ →
        coordinates 4 y + z₂.1 = coordinates 4 Y₂ →
        let D₁ (x : Space3) := (baseDensityRates units Y₁ (phaseFourAuxiliary a z₁) x).coords
        let D₂ (x : Space3) := (baseDensityRates units Y₂ (phaseFourAuxiliary a z₂) x).coords
        Continuous D₁ → Continuous D₂ →
        MemLp D₁ 3 volume ∧ MemLp D₂ 3 volume ∧ lpNorm (D₁-D₂) 3 volume ≤ C * ‖z₁-z₂‖ := by
  let C := ∑ i, ‖phaseFourRateIncrementThree i‖
  refine ⟨C,?_ ,?_⟩
  · exact Finset.sum_nonneg fun i _ => norm_nonneg (phaseFourRateIncrementThree i)
  intro y Y₁ Y₂ a hy hY₁ hY₂ ha hD₀ z₁ z₂ hz₁ hz₂
  let D₁ (x : Space3) := (baseDensityRates units Y₁ (phaseFourAuxiliary a z₁) x).coords
  let D₂ (x : Space3) := (baseDensityRates units Y₂ (phaseFourAuxiliary a z₂) x).coords
  change Continuous D₁ → Continuous D₂ → _
  intro hD₁ hD₂
  have hL₁ := phaseFour_rate_memLp_from_base hy hY₁ ha hz₁ hD₀ hD₁
  have hL₂ := phaseFour_rate_memLp_from_base hy hY₂ ha hz₂ hD₀ hD₂
  refine ⟨hL₁,hL₂,(lpNorm_rateCoordinates_sub_le hL₁ hL₂).trans ?_⟩
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  let L := phaseFourRateIncrementThree i
  have h₁ := phaseFourRateIncrementThree_ae hy hY₁ ha hz₁ i
  have h₂ := phaseFourRateIncrementThree_ae hy hY₂ ha hz₂ i
  have h := (Lp.coeFn_sub (L z₁) (L z₂)).trans (h₁.sub h₂)
  rw [← sub_sub_sub_comm, sub_self, sub_zero, ← map_sub] at h
  rw [← toReal_eLpNorm, ← eLpNorm_congr_ae h, ← Lp.norm_def]
  exact L.le_opNorm _

-- The affine increment controls the pointwise values even when the
-- completed auxiliary field is only twice spatially differentiable.
theorem phaseFour_physical_values_difference_le :
    ∃ C ≥ (0 : ℝ), ∀ {y Y : Amp} {a : Aux},
      SmoothEnergy y → SmoothEnergy Y →
      SpatialJetMemLp ∞ (fun x => (baseDensityValues units y a x).coords) →
      ∀ z : StrongPhaseFourParameter,
      coordinates 4 y + z.1 = coordinates 4 Y → ∀ x,
      ‖(baseDensityValues units Y (phaseFourAuxiliary a z) x).coords -
        (baseDensityValues units y a x).coords‖ ≤ C * ‖z‖ := by
  let L := phaseFourValueBoundedMap [] (by simp)
  refine ⟨‖L‖, L.opNorm_nonneg, fun hy hY hA z hz x => ?_⟩
  have hZero := phaseFourCompletedValue_eq hy hy hA
    (z := (0 : StrongPhaseFourParameter)) (by simp) x
  rw [phaseFourAuxiliary_zero] at hZero
  rw [← phaseFourCompletedValue_eq hy hY hA hz x, ← hZero]
  change ‖phaseFourCompletedValue hA z x - phaseFourCompletedValue hA 0 x‖ ≤ ‖L‖ * ‖z‖
  simp only [phaseFourCompletedValue, BoundedContinuousFunction.add_apply, map_zero,
    add_zero, add_sub_cancel_left]
  exact ((L z).norm_coe_le_norm x).trans (L.le_opNorm z)

end QG.Scalar.Geometry.Dirichlet
