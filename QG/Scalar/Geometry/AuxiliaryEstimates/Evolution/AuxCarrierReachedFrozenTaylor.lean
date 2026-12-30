import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenTaylorDifference
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighNorms

/-! The analytic coefficient on the reached orbit minus its entrance value
has a high cylindrical L² price controlled by the actual cutoff increment. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm carrierRescaledNorm_const_mul from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private cylinder_ae_of_mode from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout

theorem carrierRescaledNorm_reached_source_sub_entrance (ε : ℝ) (m s n : ℕ)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent) :
    carrierRescaledNorm ε m (sourceDensity s (configurationSources s n a u j) - sourceDensity s (a j)) ≤
      ENNReal.ofReal (carrierReachedConfigurationHigh ε m n u) := by
  let f := sourceDensity s (configurationSources s n a u j) - sourceDensity s (a j)
  let v := cylinderCut n (u (.inl j))
  have h (l : ℤ) : f l =ᵐ[volume] fun k => v (l,k) := by
    filter_upwards [sourceDensity_add s (a j) (cylinderCutToSource s n (Or.inl rfl) (u (.inl j))) l,
      cylinderCutToSource_density s n (Or.inl rfl) (u (.inl j)) l] with k h₁ h₂
    change (sourceDensity s (configurationSources s n a u j) l k) - sourceDensity s (a j) l k = _
    change sourceDensity s (configurationSources s n a u j) l k = _ at h₁
    simp only [Pi.add_apply] at h₁
    rw [h₁, h₂, add_sub_cancel_left]
  have hf (l : ℤ) : Measurable (f l) :=
    (sourceDensity_measurable s (configurationSources s n a u j) l).sub (sourceDensity_measurable s (a j) l)
  have hv (l : ℤ) : Measurable (fun k => v (l,k)) :=
    (Lp.stronglyMeasurable v).measurable.comp (measurable_const.prodMk measurable_id)
  have he := cylinder_ae_of_mode hf hv h
  exact (eLpNorm_congr_ae (he.mono fun p hp => by
    change f p.1 p.2 = v p at hp
    change _ * f p.1 p.2 = _ * v p
    rw [hp])).le.trans (carrierReachedConfigurationHigh_bounds ε m n u j)

set_option maxHeartbeats 1800000 in
/-- For the exact normalized coefficient used in the cylinder equation,
the analytic difference spends only the weighted L² norm of the reached
increment. The frozen input spends weighted L¹ under the same measure. -/
theorem carrierRescaledNorm_reached_normalizedTaylor_difference_le
    (P : FormalMultilinearSeries ℝ (ReducedComponent → ℝ) ℝ) {r : ℝ≥0}
    (hr : 0 < r) (hP : (r : ℝ≥0∞) < P.radius) {ε : ℝ} (hε : |ε| ≤ 1) (m s n : ℕ)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
    {h : ℝ≥0∞} (hh : h < ∞)
    (hF : ∀ j, modeSourceNorm 0 1 (sourceDensity s (configurationSources s n a u j)) ≤ h)
    (hG : ∀ j, modeSourceNorm (2*m) 1 (sourceDensity s (a j)) ≤ h)
    (hfit : (6 * (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((4 : ℝ)^m))) *
      ((Fintype.card ReducedComponent : ℝ≥0∞) * h) ≤ (r : ℝ≥0∞)) :
    let Z := configurationSources s n a u
    let N := (Fintype.card ReducedComponent : ℝ≥0∞)
    normalizedProductConstant s * (N * ‖Z‖ₑ) < r →
    normalizedProductConstant s * (N * ‖a‖ₑ) < r →
    let U := (sourceTaylorExpansion s (coordinateTaylorCoefficient P)).sum Z
    let V := (sourceTaylorExpansion s (coordinateTaylorCoefficient P)).sum a
    carrierRescaledNorm ε m (fun l k => normalizedCylinderCoefficient s U (l,k) -
      normalizedCylinderCoefficient s V (l,k)) ≤
      (‖(auxFourierNormalization : ℂ)‖ₑ * (N * ∑' n : ℕ, ‖P (n+1)‖ₑ * (r : ℝ≥0∞)^n)) *
        ENNReal.ofReal (carrierReachedConfigurationHigh ε m n u) := by
  intro Z N hZ ha U V
  let p := coordinateTaylorCoefficient P
  let f (j : ReducedComponent) := sourceDensity s (Z j)
  let g (j : ReducedComponent) := sourceDensity s (a j)
  let F := modeTaylorSeries p f
  let G := modeTaylorSeries p g
  let C := (auxFourierNormalization : ℂ)
  have hf (j l) : Measurable (f j l) := sourceDensity_measurable s (Z j) l
  have hg (j l) : Measurable (g j l) := sourceDensity_measurable s (a j) l
  have hU := cylinder_ae_of_mode (sourceDensity_measurable s U) (modeTaylorSeries_measurable p hf)
    (sourceTaylorSum_smooth_and_density s P Z hr hP hZ).2
  have hV := cylinder_ae_of_mode (sourceDensity_measurable s V) (modeTaylorSeries_measurable p hg)
    (sourceTaylorSum_smooth_and_density s P a hr hP ha).2
  have he : (fun q : PhaseFrequency => normalizedCylinderCoefficient s U q - normalizedCylinderCoefficient s V q)
      =ᵐ[phaseFrequencyMeasure] fun q => C * (F-G) q.1 q.2 := by
    filter_upwards [normalizedCylinderCoefficient_ae s U, normalizedCylinderCoefficient_ae s V, hU, hV]
      with q h₁ h₂ h₃ h₄
    change sourceDensity s U q.1 q.2 = F q.1 q.2 at h₃
    change sourceDensity s V q.1 q.2 = G q.1 q.2 at h₄
    rw [h₁, h₂, h₃, h₄, Pi.sub_apply, Pi.sub_apply, mul_sub]
  have he' : carrierRescaledNorm ε m (fun l k => normalizedCylinderCoefficient s U (l,k) -
      normalizedCylinderCoefficient s V (l,k)) = carrierRescaledNorm ε m (fun l k => C * (F-G) l k) :=
    eLpNorm_congr_ae (he.mono fun q hq => by simp only [cylinderRescaledMode, hq])
  rw [he', carrierRescaledNorm_const_mul, mul_assoc]
  exact mul_le_mul' le_rfl (carrierRescaledNorm_modeTaylorSeries_frozen_difference_le P hr hP hε m
    hh ENNReal.ofReal_lt_top hf hg hF hG (carrierRescaledNorm_reached_source_sub_entrance ε m s n a u) hfit)

/-- A coefficient evaluated on the entrance inherits the entrance's
weighted Fourier L¹ price. -/
theorem eLpNorm_entrance_normalizedTaylor_weighted_one_le
    (P : FormalMultilinearSeries ℝ (ReducedComponent → ℝ) ℝ) {r : ℝ≥0}
    (hr : 0 < r) (hP : (r : ℝ≥0∞) < P.radius) {ε : ℝ} (hε : |ε| ≤ 1) (m s : ℕ)
    (a : ReducedComponent → HarmonicLp 1) {h : ℝ≥0∞}
    (ha : ∀ j, modeSourceNorm (2*m) 1 (sourceDensity s (a j)) ≤ h)
    (hfit : (‖(auxFourierNormalization : ℂ)‖ₑ * ENNReal.ofReal ((2 : ℝ)^(2*m))) *
      ((Fintype.card ReducedComponent : ℝ≥0∞) * h) ≤ (r : ℝ≥0∞)) :
    let N := (Fintype.card ReducedComponent : ℝ≥0∞)
    normalizedProductConstant s * (N * ‖a‖ₑ) < r →
    let V := (sourceTaylorExpansion s (coordinateTaylorCoefficient P)).sum a
    eLpNorm (cylinderRescaledMode ε m (fun l k => normalizedCylinderCoefficient s V (l,k))) 1
        phaseFrequencyMeasure ≤
      (‖(auxFourierNormalization : ℂ)‖ₑ * (N * ∑' n : ℕ, ‖P (n+1)‖ₑ * (r : ℝ≥0∞)^n)) * h := by
  intro N hA V
  let p := coordinateTaylorCoefficient P
  let g (j : ReducedComponent) := sourceDensity s (a j)
  let C := (auxFourierNormalization : ℂ)
  have hg (j l) : Measurable (g j l) := sourceDensity_measurable s (a j) l
  have hV := (sourceTaylorSum_smooth_and_density s P a hr hP hA).2
  have he : (fun q : PhaseFrequency => normalizedCylinderCoefficient s V q)
      =ᵐ[phaseFrequencyMeasure] fun q => C * sourceDensity s V q.1 q.2 := normalizedCylinderCoefficient_ae s V
  have he' : cylinderRescaledMode ε m (fun l k => normalizedCylinderCoefficient s V (l,k))
      =ᵐ[phaseFrequencyMeasure] cylinderRescaledMode ε m (fun l k => C * sourceDensity s V l k) :=
    he.mono fun q hq => by simp only [cylinderRescaledMode, hq]
  rw [eLpNorm_congr_ae he']
  refine (eLpNorm_cylinderRescaledMode_one_le_modeSourceNorm hε m
    (fun l => measurable_const.mul (sourceDensity_measurable s V l))).trans ?_
  change modeSourceNorm (2*m) 1 (fun l k => C * sourceDensity s V l k) ≤ _
  rw [modeSourceNorm_L1_const_mul _ _ _ (fun l => (sourceDensity_measurable s V l).aestronglyMeasurable),
    modeSourceNorm_congr_ae hV]
  refine (mul_le_mul' le_rfl ((modeTaylorSeries_L1 (2*m) p hg).trans
    (modeTaylorMajorant_bound (2*m) p (fun n => ‖P (n+1)‖ₑ) ha
      (fun n w => coordinateTaylorCoefficient_bound P ⟨n,w⟩) hfit))).trans_eq ?_
  dsimp only [C, N]
  ac_rfl

end QG.Scalar.Geometry.AuxiliaryPrice
