import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighNorms

/-! Fixed-order bounds of the original frozen entrance and its projected rates. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private weightedCut_memLp from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderSource

theorem carrierRescaledNorm_one_eq_weighted (m : ℕ) (f : ModeDensity) :
    carrierRescaledNorm 1 m f = eLpNorm (cylinderWeightedMode m f) 2 phaseFrequencyMeasure := by
  unfold carrierRescaledNorm
  congr 1
  funext p
  simp only [cylinderWeightedMode,cylinderRescaledMode,one_pow,one_mul]

/-- For a fixed projection each total configuration is finite at any
order of the frozen entrance. Only the actual increment is projected. -/
theorem carrierRescaledNorm_configurationSources_finite_of_entrance
    (s m n : ℕ) (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
    (hCut : ∀ j, cylinderCut n (u (.inl j)) = u (.inl j))
    (ha : ∀ j, carrierRescaledNorm 1 m (sourceDensity s (a j)) < ∞) (j : ReducedComponent) :
    carrierRescaledNorm 1 m (sourceDensity s (configurationSources s n a u j)) < ∞ := by
  refine (carrierRescaledNorm_configurationSources_le s n a u 1 m j).trans_lt
    (ENNReal.add_lt_top.mpr ⟨ha j,?_⟩)
  rw [carrierRescaledNorm_one_eq_weighted, ← hCut j]
  exact (weightedCut_memLp m n (u (.inl j))).eLpNorm_lt_top

/-- The original configuration and all projections of its original
velocity have a common finite order price at a fixed carrier and centre. -/
theorem exists_carrierFixedScale_entrance_bounds (s m : ℕ)
    (a : ReducedComponent → HarmonicLp 1) (v₀ : ReducedRate → CylinderL2)
    (ha : ∀ j, MemLp (cylinderWeightedMode m (sourceDensity s (a j))) 2 phaseFrequencyMeasure)
    (hv : ∀ k, MemLp (cylinderWeightedMode m (fun l ξ => v₀ k (l,ξ))) 2 phaseFrequencyMeasure) :
    ∃ H V : ℝ, 0 ≤ H ∧ 0 ≤ V ∧
      (∀ j, carrierRescaledNorm 1 m (sourceDensity s (a j)) ≤ ENNReal.ofReal H) ∧
      ∀ n k, carrierRescaledNorm 1 m (fun l ξ => cylinderCut n (v₀ k) (l,ξ)) ≤ ENNReal.ofReal V := by
  classical
  let H := ∑ j, eLpNorm (cylinderWeightedMode m (sourceDensity s (a j))) 2 phaseFrequencyMeasure
  let V := ∑ k, eLpNorm (cylinderWeightedMode m (fun l ξ => v₀ k (l,ξ))) 2 phaseFrequencyMeasure
  have hH : H < ∞ := ENNReal.sum_lt_top.mpr fun j _ => (ha j).eLpNorm_lt_top
  have hV : V < ∞ := ENNReal.sum_lt_top.mpr fun k _ => (hv k).eLpNorm_lt_top
  refine ⟨H.toReal,V.toReal,ENNReal.toReal_nonneg,ENNReal.toReal_nonneg,?_,?_⟩
  · intro j
    rw [carrierRescaledNorm_one_eq_weighted, ENNReal.ofReal_toReal hH.ne]
    exact Finset.single_le_sum
      (f := fun j => eLpNorm (cylinderWeightedMode m (sourceDensity s (a j))) 2 phaseFrequencyMeasure)
      (fun _ _ => bot_le) (Finset.mem_univ j)
  · intro n k
    refine (carrierRescaledNorm_cut_le 1 m n (v₀ k)).trans ?_
    rw [carrierRescaledNorm_one_eq_weighted, ENNReal.ofReal_toReal hV.ne]
    exact Finset.single_le_sum (f := fun k : ReducedRate =>
      eLpNorm (cylinderWeightedMode m (fun l ξ => v₀ k (l,ξ))) 2 phaseFrequencyMeasure)
      (fun _ _ => bot_le) (Finset.mem_univ k)

end QG.Scalar.Geometry.AuxiliaryPrice
