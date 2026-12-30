import QG.Scalar.Geometry.ForwardRates.ForwardFourTaylorRows
import QG.Scalar.Geometry.Radial.Evolution.RadialSpatialWeight

/-! The fixed-date symmetrizer converts completed spatial L² ADM rows to
the weighted variables used by the forward Taylor consumer. -/

noncomputable section
open Set Metric MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical.BH.RegularFlow

private abbrev SpatialL2 := Lp ℝ 2 (volume : Measure Space3)

set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

/-- The original centre weight preserves the uniform phase derivative
bounds of the raw ADM rows. The index and spatial Lebesgue representation
are those of the order-three energy equation. -/
theorem radial_forward_orderThree_weighted_velocity
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : QG.Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {n : ℕ} {R : ℝ} (V : K → StrongPhaseFourParameter → RadialEnergySlot 3 → SpatialL2)
    (hV : UniformFrechetBounds n (ball 0 R) V) :
    ∃ F : K → StrongPhaseFourParameter → RadialEnergySlot 3 → SpatialL2,
      UniformFrechetBounds n (ball 0 R) F ∧
      ∀ t z i, ⇑(F t z i) =ᵐ[volume] fun x =>
        Real.sqrt (radialPrincipalWeight A t x i.1.2 i.2) * V t z i x := by
  obtain ⟨_, _, M, hM, hBound⟩ := radial_principal_weight_margins_on_compact A hK
  obtain ⟨_, _, hJets⟩ := radial_principal_coefficient_jets_on_compact A hK
  let w (t : K) (i : RadialEnergySlot 3) (x : Space3) :=
    Real.sqrt (radialPrincipalWeight A t x i.1.2 i.2)
  have hMeas (t : K) (i : RadialEnergySlot 3) : AEStronglyMeasurable (w t i) volume :=
    (Real.continuous_sqrt.comp (((hJets t t.2).2 i.1.2 i.2).smooth 0).continuous).aestronglyMeasurable
  have hB (t : K) (i : RadialEnergySlot 3) : ∀ᵐ x ∂volume, ‖w t i x‖ ≤ Real.sqrt M :=
    .of_forall fun x => (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans_le
      (Real.sqrt_le_sqrt (hBound t t.2 x i.1.2 i.2).2)
  let F (t : K) (z : StrongPhaseFourParameter) (i : RadialEnergySlot 3) :=
    radialSpatialWeight (hMeas t i) (hB t i) (V t z i)
  refine ⟨F, ?_, fun t z i => radialSpatialWeight_apply (hMeas t i) (hB t i) (V t z i)⟩
  apply UniformFrechetBounds.pi (hU := isOpen_ball.uniqueDiffOn)
  intro i
  have hRaw := hV.clm isOpen_ball.uniqueDiffOn
    (ContinuousLinearMap.proj i : (RadialEnergySlot 3 → SpatialL2) →L[ℝ] SpatialL2)
  obtain ⟨C,hC,hRawB⟩ := hRaw.bounds
  refine ⟨fun t => (radialSpatialWeight (hMeas t i) (hB t i)).contDiff.comp_contDiffOn (hRaw.smooth t),
    Real.sqrt M * C, by positivity, fun t z hz k hk => ?_⟩
  let L := radialSpatialWeight (hMeas t i) (hB t i)
  have hL : ‖L‖ ≤ Real.sqrt M :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (radialSpatialWeight_norm (hMeas t i) (hB t i))
  exact (L.norm_iteratedFDerivWithin_comp_left ((hRaw.smooth t) z hz)
    isOpen_ball.uniqueDiffOn hz (by exact_mod_cast hk)).trans
      (mul_le_mul hL (hRawB t z hz k hk) (norm_nonneg _) (Real.sqrt_nonneg _))

end QG.Scalar.Geometry.Dirichlet
