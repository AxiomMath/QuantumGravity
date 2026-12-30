import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierSymmetricEnergyBudget
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderWeightedConvergence
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighNorms
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledSourceComparison

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- A rescaled weighted Fourier L² bound passes to the actual ordinary
cylindrical L² limit at the same order. -/
theorem cylinderRescaledNorm_le_of_tendsto (ε : ℝ) (m : ℕ)
    {u : ℕ → CylinderL2} {v : CylinderL2} (hu : Tendsto u atTop (𝓝 v)) {A : ℝ≥0∞}
    (hA : ∀ᶠ n in atTop, eLpNorm
      (cylinderRescaledMode ε m (fun l ξ => u n (l,ξ))) 2 phaseFrequencyMeasure ≤ A) :
    eLpNorm (cylinderRescaledMode ε m (fun l ξ => v (l,ξ))) 2 phaseFrequencyMeasure ≤ A := by
  let w (g : CylinderL2) := cylinderRescaledMode ε m (fun l ξ => g (l,ξ))
  have hw (g : CylinderL2) : Measurable (w g) := cylinderRescaledMode_measurable ε m (fun _ =>
    (Lp.stronglyMeasurable g).measurable.comp (measurable_const.prodMk measurable_id))
  have hMeasure : TendstoInMeasure phaseFrequencyMeasure (fun n => ⇑(u n)) atTop (⇑v) :=
    tendstoInMeasure_of_tendsto_Lp hu
  obtain ⟨ns,hns,hAe⟩ := hMeasure.exists_seq_tendsto_ae
  apply Lp.eLpNorm_le_of_ae_tendsto (hns.tendsto_atTop.eventually hA)
    (fun n => (hw (u (ns n))).aestronglyMeasurable) (hw v).aestronglyMeasurable
  filter_upwards [hAe] with p hp
  exact hp.const_mul _

/-- A high symmetric energy bound on the same cutoff trajectories upgrades
the ordinary L² comparison limit, with exactly the same scale dependence
and no loss of envelope derivatives in the limit. -/
theorem carrierReachedHigherRate_bound_of_uniform {D : Set ℝ}
    {u : ℕ → ℝ → CylinderReducedState} {v : ℝ → CylinderReducedState}
    (hu : TendstoUniformlyOn u v atTop D) (ε : ℝ) (m : ℕ)
    (B : ℕ → ℝ → Index → Index → CylinderL1) {A : ℝ}
    (hA : ∀ᶠ n in atTop, ∀ t ∈ D,
      (∀ k : ReducedRate, cylinderCut n (u n t (.inr k)) = u n t (.inr k)) ∧
      (∑ b, ∑ k, ‖B n t b k‖) ≤ 1/2 ∧
      Real.sqrt (carrierSymmetricEnergySq ε m n (B n t) (fun k => u n t (.inr k))) ≤ A) :
    ∀ t ∈ D, ∀ k : ReducedRate,
      eLpNorm (cylinderRescaledMode ε m (fun l ξ => v t (.inr k) (l,ξ)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal (2*A) := by
  intro t ht k
  apply cylinderRescaledNorm_le_of_tendsto ε m
    (((continuous_apply (Sum.inr k : ReducedState)).tendsto (v t)).comp (hu.tendsto_at ht))
  filter_upwards [hA] with n hn
  obtain ⟨hcut,hrows,hcap⟩ := hn t ht
  have h := enorm_carrierSymmetricEnergySq_controls_rate ε m n (B n t)
    (fun l => u n t (.inr l)) hrows k
  rw [hcut k] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hcap (by norm_num)))

/-- Pass the configuration increment to the same cutoff limit. The full
configuration can retain its separate non-square-integrable entrance. -/
theorem carrierReachedHigherIncrement_bound_of_uniform {D : Set ℝ}
    {u : ℕ → ℝ → CylinderReducedState} {v : ℝ → CylinderReducedState}
    (hu : TendstoUniformlyOn u v atTop D) (ε : ℝ) (m : ℕ) {A : ℝ}
    (hA : ∀ᶠ n in atTop, ∀ t ∈ D,
      (∀ j : ReducedComponent, cylinderCut n (u n t (.inl j)) = u n t (.inl j)) ∧
      carrierReachedConfigurationHigh ε m n (u n t) ≤ A) :
    ∀ t ∈ D, ∀ j : ReducedComponent,
      eLpNorm (cylinderRescaledMode ε m (fun l ξ => v t (.inl j) (l,ξ)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal A := by
  intro t ht j
  apply cylinderRescaledNorm_le_of_tendsto ε m
    (((continuous_apply (Sum.inl j : ReducedState)).tendsto (v t)).comp (hu.tendsto_at ht))
  filter_upwards [hA] with n hn
  obtain ⟨hcut,hcap⟩ := hn t ht
  have h := carrierReachedConfigurationHigh_bounds ε m n (u n t) j
  rw [hcut j] at h
  exact h.trans (ENNReal.ofReal_le_ofReal hcap)

/-- The order-44 loss from undoing the spatial rescaling is exactly
`S^(44*γ)`. The harmonic variable and cylindrical measure are fixed. -/
theorem cylinderOrdinaryFortyFour_le_of_rescaled {S γ β η B : ℝ}
    (hS : 1 ≤ S) (hγ : 0 ≤ γ) (hη : 44*γ+β ≤ η) (hB : 0 ≤ B)
    (f : CylinderL2)
    (hf : eLpNorm (cylinderRescaledMode (S ^ (-γ)) 22 (fun l ξ => f (l,ξ)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal (S^β*B)) :
    eLpNorm (cylinderWeightedMode 22 (fun l ξ => f (l,ξ))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal (S^η*B) := by
  have hS₀ : 0 < S := zero_lt_one.trans_le hS
  have hε := Real.rpow_pos_of_pos hS₀ (-γ)
  have hε₁ := Real.rpow_le_one_of_one_le_of_nonpos hS (neg_nonpos.mpr hγ)
  have hMeas (l : ℤ) : Measurable (fun ξ => f (l,ξ)) :=
    (Lp.stronglyMeasurable f).measurable.comp (measurable_const.prodMk measurable_id)
  refine (eLpNorm_cylinderWeightedMode_le_rescaled hε hε₁ 22 2 hMeas).trans
    ((mul_le_mul' le_rfl hf).trans ?_)
  have hPow : (((S ^ (-γ)) ^ (2*22 : ℕ))⁻¹) = S^(44*γ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS₀.le, ← Real.rpow_neg hS₀.le]
    congr 1
    push_cast
    ring
  rw [hPow, ← ENNReal.ofReal_mul (Real.rpow_nonneg hS₀.le _), ← mul_assoc, ← Real.rpow_add hS₀]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hS hη) hB)

end QG.Scalar.Geometry.AuxiliaryPrice
