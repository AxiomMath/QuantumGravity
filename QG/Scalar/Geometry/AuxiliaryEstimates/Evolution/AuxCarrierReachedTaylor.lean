import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledTaylor

/-! The reached configuration has the same rescaled high endpoint as
the entrance value and cutoff increment. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private cylinder_ae_of_mode from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout

private theorem measurable_cylinderL2_section (v : CylinderL2) (l : ℤ) :
    Measurable (fun k => v (l,k)) :=
  (Lp.stronglyMeasurable v).measurable.comp (measurable_const.prodMk measurable_id)

theorem carrierRescaledNorm_cut_le (ε : ℝ) (m n : ℕ) (v : CylinderL2) :
    carrierRescaledNorm ε m (fun l k => cylinderCut n v (l,k)) ≤
      carrierRescaledNorm ε m (fun l k => v (l,k)) := by
  apply eLpNorm_mono_ae (cylinderRescaledMode_measurable ε m
    (measurable_cylinderL2_section (cylinderCut n v))).aestronglyMeasurable
  filter_upwards [cylinderCut_ae n v] with p hp
  change ‖cylinderRescaledMode ε m (fun l k => cylinderCut n v (l,k)) p‖ ≤ _
  by_cases hc : p ∈ cylinderCutSet n
  · simp only [cylinderRescaledMode, hp, indicator_of_mem hc, le_refl]
  · simp only [cylinderRescaledMode, hp, indicator_of_notMem hc, mul_zero, norm_zero, norm_nonneg]

/-- The entrance configuration is kept uncut. Only the increment is
projected, and the projection has no scale loss in the weighted norm. -/
theorem carrierRescaledNorm_configurationSources_le (s n : ℕ)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
    (ε : ℝ) (m : ℕ) (j : ReducedComponent) :
    carrierRescaledNorm ε m (sourceDensity s (configurationSources s n a u j)) ≤
      carrierRescaledNorm ε m (sourceDensity s (a j)) +
        carrierRescaledNorm ε m (fun l k => u (.inl j) (l,k)) := by
  let v := u (.inl j)
  let A := configurationSources s n a u j
  let f := sourceDensity s (a j)
  let g : ModeDensity := fun l k => cylinderCut n v (l,k)
  have hg l : Measurable (g l) := measurable_cylinderL2_section (cylinderCut n v) l
  have he := cylinder_ae_of_mode (sourceDensity_measurable s A)
    (fun l => (sourceDensity_measurable s (a j) l).add (hg l)) (fun l =>
      (sourceDensity_add s (a j) (cylinderCutToSource s n (Or.inl rfl) v) l).trans
        (EventuallyEq.rfl.add (cylinderCutToSource_density s n (Or.inl rfl) v l)))
  have hw : cylinderRescaledMode ε m (sourceDensity s A) =ᵐ[phaseFrequencyMeasure]
      cylinderRescaledMode ε m f + cylinderRescaledMode ε m g := by
    filter_upwards [he] with p hp
    simp only [cylinderRescaledMode, Pi.add_apply, hp, mul_add, f]
  change carrierRescaledNorm ε m (sourceDensity s A) ≤ _
  unfold carrierRescaledNorm
  rw [eLpNorm_congr_ae hw]
  exact (eLpNorm_add_le (by norm_num)).trans
    (add_le_add le_rfl (carrierRescaledNorm_cut_le ε m n v))

/-- The reached low Fourier radius uses order four and pays only the
spatial scaling factor in the cylinder Sobolev embedding. -/
theorem exists_configurationSources_rescaled_L1_bound : ∃ K : ℝ≥0∞, K < ∞ ∧
    ∀ {ε : ℝ}, 0 < ε → ∀ s n (a : ReducedComponent → HarmonicLp 1)
      (u : CylinderReducedState) (j : ReducedComponent),
      modeSourceNorm 0 1 (sourceDensity s (configurationSources s n a u j)) ≤
        K * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) *
          (carrierRescaledNorm ε 2 (sourceDensity s (a j)) +
            carrierRescaledNorm ε 2 (fun l k => u (.inl j) (l,k))) := by
  obtain ⟨K,hK,hLow⟩ := exists_cylinderRescaledL1_bound
  refine ⟨K,hK,?_⟩
  intro ε hε s n a u j
  exact (hLow hε (sourceDensity_measurable s (configurationSources s n a u j))).trans
    (mul_le_mul' le_rfl (carrierRescaledNorm_configurationSources_le s n a u ε 2 j))

end QG.Scalar.Geometry.AuxiliaryPrice
