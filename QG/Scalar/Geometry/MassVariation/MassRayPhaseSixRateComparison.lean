import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixUniformResidual
import QG.Scalar.Geometry.MassVariation.MassRayFrozenConvergence
import QG.Scalar.Geometry.MassVariation.MassRayEntranceAction

/-! The actual first-order ADM rates depend affinely, with values in
Lebesgue L³, on a completed free and auxiliary order-six increment. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open QG.Canonical.BH.RegularFlow (coordinates)
local notation "PhaseSix" => QG.Canonical.BH.RegularFlow.Phase
private local instance phaseSixRateThreeExponent : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
open QG.Canonical.Energy (position_smooth velocity_smooth)

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 2048

open private rateDirection_eq_sum from QG.Scalar.Geometry.MassVariation.MassRayAffineRateFields
open private lpNorm_rateCoordinates_sub_le from QG.Scalar.Geometry.MassVariation.MassRaySelectedCoordinates
open private rateCoordinates_memLp_three_of_entries from QG.Scalar.Geometry.MassVariation.MassRayFrozenConvergence
open private variation_zero from QG.Scalar.Geometry.Dirichlet.PerturbNearby

private def freePhaseSixRateThree : RateIndex → PhaseSix →L[ℝ] SpatialLp 3
  | .inl (k,i,j) => units.kappa • phaseSixPositionDerivativeThree [k] (by simp) (by simp) (tt i j)
  | .inr (.inl (i,j)) => units.kappa⁻¹ • phaseSixVelocityDerivativeThree [] (by simp) (tt i j)
  | .inr (.inr (.inl _)) => phaseSixVelocityDerivativeThree [] (by simp) sc
  | .inr (.inr (.inr (.inl i))) => phaseSixPositionDerivativeThree [i] (by simp) (by simp) sc
  | .inr (.inr (.inr (.inr _))) => 0

private theorem freePhaseSixRateThree_ae (y : Amp) (hy : SmoothEnergy y) (i : RateIndex) :
    ⇑(freePhaseSixRateThree i (coordinates 6 y)) =ᵐ[volume] freeMassRate y i := by
  rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩
  · simp only [freePhaseSixRateThree, smul_apply,freeMassRate]
    filter_upwards [Lp.coeFn_smul units.kappa
      (phaseSixPositionDerivativeThree [k] (by simp) (by simp) (tt i j) (coordinates 6 y)),
      phaseSixPositionDerivativeThree_ae [k] (by simp) (by simp) (tt i j) hy] with x hx h
    simp only [hx,Pi.smul_apply,smul_eq_mul,h,spatialDerivative,List.foldr_cons,List.foldr_nil]
  · simp only [freePhaseSixRateThree, smul_apply,freeMassRate]
    filter_upwards [Lp.coeFn_smul units.kappa⁻¹
      (phaseSixVelocityDerivativeThree [] (by simp) (tt i j) (coordinates 6 y)),
      phaseSixVelocityDerivativeThree_ae [] (by simp) (tt i j) hy] with x hx h
    simp only [hx,Pi.smul_apply,smul_eq_mul,h,spatialDerivative,List.foldr_nil,div_eq_mul_inv,mul_comm]
  · exact phaseSixVelocityDerivativeThree_ae [] (by simp) sc hy
  · exact phaseSixPositionDerivativeThree_ae [i] (by simp) (by simp) sc hy
  · exact Lp.coeFn_zero ℝ 3 volume
  · exact Lp.coeFn_zero ℝ 3 volume

private def phaseSixAuxiliaryRateThree (i : Axis) : ScalarCompletion 6 →L[ℝ] SpatialLp 3 :=
  scalarDerivativeL3 [i] (by simp) (by simp) ∘L dirichletForget (by decide)

private theorem phaseSixAuxiliaryRateThree_ae (i : Axis) (u : ScalarCompletion 6) :
    ⇑(phaseSixAuxiliaryRateThree i u) =ᵐ[volume] partialD (dirichletValue 4 u) i := by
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
  have hf : (⇑(dirichletValue 4 u) : Function3) = ⇑(dirichletValue 0 v) := rfl
  rw [hf,he,scalarDerivativeBCF_partialD]
  exact (scalarDerivativeBCF_ae_L3 [i] (by simp) (by simp) v).symm

private def phaseSixRateIncrementThree (i : RateIndex) : StrongPhaseSixParameter →L[ℝ] SpatialLp 3 :=
  freePhaseSixRateThree i ∘L ContinuousLinearMap.fst ℝ PhaseSix (AuxiliarySlot → ScalarCompletion 6) +
    ∑ l : AuxiliarySlot × Axis, rateGradientEntry l i •
      (phaseSixAuxiliaryRateThree l.2 ∘L ContinuousLinearMap.proj l.1 ∘L
        ContinuousLinearMap.snd ℝ PhaseSix (AuxiliarySlot → ScalarCompletion 6))

private theorem freeMassRate_increment_three_ae {y Y : Amp} (hy : SmoothEnergy y) (hY : SmoothEnergy Y)
    {p : PhaseSix} (hp : coordinates 6 y + p = coordinates 6 Y) (i : RateIndex) :
    ⇑(freePhaseSixRateThree i p) =ᵐ[volume] freeMassRate Y i - freeMassRate y i := by
  have he : p = coordinates 6 Y - coordinates 6 y := by
    rw [← hp,add_comm,add_sub_cancel_right]
  rw [he,map_sub]
  filter_upwards [Lp.coeFn_sub (freePhaseSixRateThree i (coordinates 6 Y))
    (freePhaseSixRateThree i (coordinates 6 y)), freePhaseSixRateThree_ae Y hY i,
    freePhaseSixRateThree_ae y hy i] with x hx h₁ h₂
  simp only [hx,Pi.sub_apply,h₁,h₂]

/-- The completed physical coordinate difference has an entrywise
continuous linear realization even for auxiliary increments of finite
spatial regularity. -/
private theorem phaseSixRateIncrementThree_ae {y Y : Amp} (hy : SmoothEnergy y) (hY : SmoothEnergy Y)
    {a : Aux} (ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f)
    {z : StrongPhaseSixParameter} (hz : coordinates 6 y + z.1 = coordinates 6 Y) (i : RateIndex) :
    ⇑(phaseSixRateIncrementThree i z) =ᵐ[volume]
      (fun x => (baseDensityRates units Y (phaseSixAuxiliary a z) x).entry i) -
      (fun x => (baseDensityRates units y a x).entry i) := by
  let P (l : AuxiliarySlot × Axis) := phaseSixAuxiliaryRateThree l.2 (z.2 l.1)
  have hAux (q : AuxiliarySlot) : ContDiff ℝ 2 (auxiliarySlot (phaseSixAuxiliary a z) q) := by
    rw [phaseSixAuxiliary_slot]
    exact (ha _ (auxiliarySlot_mem _ q)).add (nativeAuxiliaryIncrement_dirichlet z.2 q).1
  have hEntry (l : AuxiliarySlot × Axis) :
      partialD (auxiliarySlot (phaseSixAuxiliary a z) l.1) l.2 =
        partialD (auxiliarySlot a l.1) l.2 + partialD (dirichletValue 4 (z.2 l.1)) l.2 := by
    rw [phaseSixAuxiliary_slot, nativeAuxiliaryIncrement_slot]
    funext x
    have h := (nativeAuxiliaryIncrement_dirichlet z.2 l.1).1
    rw [nativeAuxiliaryIncrement_slot] at h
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
      ∑ l : AuxiliarySlot × Axis, rateGradientEntry l i • partialD (dirichletValue 4 (z.2 l.1)) l.2 := by
    exact (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun l _ =>
      (Lp.coeFn_smul (rateGradientEntry l i) (P l)).trans
        ((phaseSixAuxiliaryRateThree_ae l.2 (z.2 l.1)).fun_comp (rateGradientEntry l i • ·)))
  have he : phaseSixRateIncrementThree i z =
      freePhaseSixRateThree i z.1 + ∑ l, rateGradientEntry l i • P l := by
    simp only [phaseSixRateIncrementThree, add_apply, sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply]
    rfl
  rw [he]
  exact (Lp.coeFn_add _ _).trans ((freeMassRate_increment_three_ae hy hY hz i).add hsum)

private theorem rateEntry_memLp_of_rateCoordinates {D : Space3 → DensityRates}
    (hD : MemLp (fun x => (D x).coords) 3 volume) (i : RateIndex) :
    MemLp (fun x => (D x).entry i) 3 volume := by
  rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩
  · exact hD.fst.eval k |>.eval i |>.eval j
  · exact hD.snd.fst.eval i |>.eval j
  · exact hD.snd.snd.fst
  · exact hD.snd.snd.snd.fst.eval i
  · exact hD.snd.snd.snd.snd.fst.eval i
  · exact hD.snd.snd.snd.snd.snd.eval i |>.eval j

private theorem phaseSix_rate_memLp_from_base {y Y : Amp} (hy : SmoothEnergy y) (hY : SmoothEnergy Y)
    {a : Aux} (ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f)
    {z : StrongPhaseSixParameter} (hz : coordinates 6 y + z.1 = coordinates 6 Y)
    (hD₀ : MemLp (fun x => (baseDensityRates units y a x).coords) 3 volume)
    (hD : Continuous (fun x => (baseDensityRates units Y (phaseSixAuxiliary a z) x).coords)) :
    MemLp (fun x => (baseDensityRates units Y (phaseSixAuxiliary a z) x).coords) 3 volume := by
  apply rateCoordinates_memLp_three_of_entries _ hD
  intro i
  have h := (Lp.memLp _).ae_eq (phaseSixRateIncrementThree_ae hy hY ha hz i)
  simpa only [sub_add_cancel] using h.add (rateEntry_memLp_of_rateCoordinates hD₀ i)

/-- The completed order-six rate map controls the actual spatial L³
difference of two represented physical endpoints on the same base. -/
theorem phaseSix_physical_rates_difference_le :
    ∃ C ≥ (0 : ℝ), ∀ (y Y₁ Y₂ : Amp) (a : Aux),
      SmoothEnergy y → SmoothEnergy Y₁ → SmoothEnergy Y₂ →
      (∀ f ∈ auxFields a, ContDiff ℝ 2 f) →
      MemLp (fun x => (baseDensityRates units y a x).coords) 3 volume →
      ∀ z₁ z₂ : StrongPhaseSixParameter,
        coordinates 6 y + z₁.1 = coordinates 6 Y₁ →
        coordinates 6 y + z₂.1 = coordinates 6 Y₂ →
        let D₁ (x : Space3) := (baseDensityRates units Y₁ (phaseSixAuxiliary a z₁) x).coords
        let D₂ (x : Space3) := (baseDensityRates units Y₂ (phaseSixAuxiliary a z₂) x).coords
        Continuous D₁ → Continuous D₂ →
        MemLp D₁ 3 volume ∧ MemLp D₂ 3 volume ∧ lpNorm (D₁-D₂) 3 volume ≤ C * ‖z₁-z₂‖ := by
  let C := ∑ i, ‖phaseSixRateIncrementThree i‖
  refine ⟨C,?_ ,?_⟩
  · exact Finset.sum_nonneg fun i _ => norm_nonneg (phaseSixRateIncrementThree i)
  intro y Y₁ Y₂ a hy hY₁ hY₂ ha hD₀ z₁ z₂ hz₁ hz₂
  let D₁ (x : Space3) := (baseDensityRates units Y₁ (phaseSixAuxiliary a z₁) x).coords
  let D₂ (x : Space3) := (baseDensityRates units Y₂ (phaseSixAuxiliary a z₂) x).coords
  change Continuous D₁ → Continuous D₂ → _
  intro hD₁ hD₂
  have hL₁ := phaseSix_rate_memLp_from_base hy hY₁ ha hz₁ hD₀ hD₁
  have hL₂ := phaseSix_rate_memLp_from_base hy hY₂ ha hz₂ hD₀ hD₂
  refine ⟨hL₁,hL₂,(lpNorm_rateCoordinates_sub_le hL₁ hL₂).trans ?_⟩
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  let L := phaseSixRateIncrementThree i
  have h₁ := phaseSixRateIncrementThree_ae hy hY₁ ha hz₁ i
  have h₂ := phaseSixRateIncrementThree_ae hy hY₂ ha hz₂ i
  have h := (Lp.coeFn_sub (L z₁) (L z₂)).trans (h₁.sub h₂)
  rw [← sub_sub_sub_comm, sub_self, sub_zero, ← map_sub] at h
  rw [← toReal_eLpNorm, ← eLpNorm_congr_ae h, ← Lp.norm_def]
  exact L.le_opNorm _

end QG.Scalar.Geometry.Dirichlet
