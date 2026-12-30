import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierProjectedEntrance
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowerCaps

/-! The entrance rate is the exact sum of the projected derivative of the
free configuration and the projected tail rate. Each summand is formed from
its own density and the flow keeps the full entrance separately. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private sourceToCylinder_mode_ae from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierProjectedEntrance
open private carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private cylinder_ae_of_mode from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout

theorem carrierAffine_split_projectedGradient (Q : ℝ) (n : ℕ) (d : Axis)
    {G F T : ModeDensity} (hG : ∀ l, Measurable (G l)) (hF : ∀ l, Measurable (F l))
    (hT : ∀ l, Measurable (T l))
    (hG₂ : modeSourceNorm 45 2 G < ∞) (hF₂ : modeSourceNorm 45 2 F < ∞)
    (hT₂ : modeSourceNorm 45 2 T < ∞)
    (hGrad : ∀ l, G l =ᵐ[volume] (phaseModeDerivative Q d F + T) l) :
    let v := sourceToCylinder 45 (sourceOfMode hG₂)
    let z := sourceToCylinder 45 (sourceOfMode hF₂)
    let g := sourceToCylinder 45 (sourceOfMode hT₂)
    cylinderCut n v = cylinderCutDerivative Q n d (cylinderCut n z) + cylinderCut n g := by
  intro v z g
  have hGrad' := cylinder_ae_of_mode hG
    (fun l => (phaseModeDerivative_measurable Q d hF l).add (hT l)) hGrad
  apply Lp.ext
  filter_upwards [cylinderCut_ae n v, cylinderCut_ae n z, cylinderCut_ae n g,
    sourceToCylinder_mode_ae 45 hG hG₂, sourceToCylinder_mode_ae 45 hF hF₂,
    sourceToCylinder_mode_ae 45 hT hT₂, cylinderCutDerivative_ae Q n d (cylinderCut n z),
    Lp.coeFn_add (cylinderCutDerivative Q n d (cylinderCut n z)) (cylinderCut n g), hGrad']
      with p hv hz hg hG' hF' hT' hd ha hGrad'
  rw [ha, Pi.add_apply, hv, hg, hd]
  classical
  by_cases hp : p ∈ cylinderCutSet n
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Set.indicator_of_mem hp,
      hz, Set.indicator_of_mem hp, hG', hF', hT', hGrad']
    rfl
  · simp only [Set.indicator_of_notMem hp, add_zero]

theorem carrierAffine_cylinderRatePrice {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    {m : ℕ} (hm : m ≤ 22) {T : ModeDensity} (hT : ∀ l, Measurable (T l))
    (hT₂ : modeSourceNorm 45 2 T < ∞) :
    carrierRescaledNorm ε m (fun l ξ => sourceToCylinder 45 (sourceOfMode hT₂) (l,ξ)) ≤
      modeSourceNorm 45 2 T := by
  let v := sourceToCylinder 45 (sourceOfMode hT₂)
  refine (carrierRescaledNorm_scale_order_le hε hε₁ hm v).trans ?_
  have he : cylinderRescaledMode 1 22 (fun l ξ => v (l,ξ)) =ᵐ[phaseFrequencyMeasure]
      cylinderWeightedMode 22 T := by
    filter_upwards [sourceToCylinder_mode_ae 45 hT hT₂] with p hp
    rcases p with ⟨l,ξ⟩
    change v (l,ξ) = T l ξ at hp
    simp only [cylinderRescaledMode,cylinderWeightedMode,one_pow,one_mul,hp]
  change eLpNorm (cylinderRescaledMode 1 22 (fun l ξ => v (l,ξ))) 2 phaseFrequencyMeasure ≤ _
  rw [eLpNorm_congr_ae he]
  exact (cylinderL2_le_modeSourceNorm_two 22 hT).trans
    (modeSourceNorm_order_mono (by decide : 44 ≤ 45) 2 T)

theorem carrierAffine_split_tailPrice {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (n : ℕ)
    {T : ModeDensity} (hT : ∀ l, Measurable (T l)) (hT₂ : modeSourceNorm 45 2 T < ∞) :
    carrierRescaledNorm ε 22
      (fun l ξ => cylinderCut n (sourceToCylinder 45 (sourceOfMode hT₂)) (l,ξ)) ≤
      modeSourceNorm 45 2 T :=
  (carrierRescaledNorm_cut_le ε 22 n _).trans
    (carrierAffine_cylinderRatePrice hε hε₁ le_rfl hT hT₂)

end QG.Scalar.Geometry.AuxiliaryPrice
