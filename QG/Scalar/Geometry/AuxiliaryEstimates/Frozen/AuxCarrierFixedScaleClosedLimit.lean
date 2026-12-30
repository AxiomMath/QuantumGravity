import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleLimit

/-! Absolute rate prices extend to both endpoints of the original
closed comparison without extending the cutoff equation. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- The energy inequality in the open wait controls the same cutoff
limit on the closed wait, using continuous (L²) entrance and end traces. -/
theorem carrierReachedHigherRate_bound_of_fixed_scale_closed_rows {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s m : ℕ)
    (Q : ℝ) (a : ReducedComponent → HarmonicLp 1)
    {ρ D C : ℝ} (hρ : 0 < ρ) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (u : ℕ → ℝ → CylinderReducedState) (v : ℝ → CylinderReducedState)
    (B : ℕ → ℝ → Index → Index → CylinderL1) :
    let I := Ioo (-ρ) ρ
    let E n t := Real.sqrt (carrierSymmetricEnergySq 1 m n (B n t) (fun k => u n t (.inr k)))
    let H n t := carrierReachedConfigurationHigh 1 m n (u n t)
    TendstoUniformlyOn u v atTop (Icc (-ρ) ρ) →
    ContinuousOn v (Icc (-ρ) ρ) →
    (∀ᶠ n in atTop,
      (∀ j, u n 0 (.inl j) = 0) ∧
      (∀ t ∈ I, HasDerivAt (u n) (cylinderCompressedField P M s n Q a (u n t)) t) ∧
      ContinuousOn (E n) I ∧
      (∀ t ∈ I, (∑ b, ∑ k, ‖B n t b k‖) ≤ 1/2) ∧
      (∀ t ∈ I, ∀ k : ReducedRate, cylinderCut n (u n t (.inr k)) = u n t (.inr k)) ∧
      (∀ t ∈ I, E n t ≤ D + C * ∫ x in Ι 0 t, (E n x + H n x))) →
    ∀ t ∈ Icc (-ρ) ρ, ∀ k : ReducedRate,
      eLpNorm (cylinderWeightedMode m (fun l ξ => v t (.inr k) (l,ξ))) 2
        phaseFrequencyMeasure ≤ ENNReal.ofReal (2 * (D * Real.exp ((C+2)*ρ))) := by
  intro I E H hLimit hContinuous hRow
  have hInterior (t : ℝ) (ht : t ∈ I) (k : ReducedRate) :
      eLpNorm (cylinderWeightedMode m (fun l ξ => v t (.inr k) (l,ξ))) 2
        phaseFrequencyMeasure ≤ ENNReal.ofReal (2 * (D * Real.exp ((C+2)*ρ))) := by
    let σ := (|t|+ρ)/2
    have hσ : 0 < σ := by dsimp [σ]; linarith [abs_nonneg t]
    have ht' : |t| < ρ := abs_lt.mpr ht
    have hσρ : σ < ρ := by dsimp [σ]; linarith
    have htσ : t ∈ Icc (-σ) σ := abs_le.mp (by dsimp [σ]; linarith)
    have hSub : Icc (-σ) σ ⊆ Icc (-ρ) ρ := Icc_subset_Icc (by linarith) hσρ.le
    have h := carrierReachedHigherRate_bound_of_fixed_scale_rows P M s m Q a hσ hσρ hD hC
      u v B (hLimit.mono hSub) hRow t htσ k
    exact h.trans (ENNReal.ofReal_le_ofReal (by
      gcongr))
  intro t ht k
  have hCt : t ∈ closure I := by
    change t ∈ closure (Ioo (-ρ) ρ)
    rwa [closure_Ioo (by linarith : -ρ ≠ ρ)]
  obtain ⟨seq,hseq,hTend⟩ := mem_closure_iff_seq_limit.mp hCt
  have hPath : Tendsto (fun n => v (seq n) (.inr k)) atTop (𝓝 (v t (.inr k))) := by
    apply ((continuous_apply (Sum.inr k : ReducedState)).tendsto (v t)).comp
    have htend : Tendsto v (𝓝[Icc (-ρ) ρ] t) (𝓝 (v t)) := hContinuous t ht
    exact htend.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hTend,.of_forall fun n => Ioo_subset_Icc_self (hseq n)⟩)
  have he (f : ModeDensity) : cylinderRescaledMode 1 m f = cylinderWeightedMode m f := by
    funext p
    simp only [cylinderWeightedMode,cylinderRescaledMode,one_pow,one_mul]
  rw [← he]
  apply cylinderRescaledNorm_le_of_tendsto 1 m hPath
  exact Eventually.of_forall fun n => (he _).symm ▸ hInterior (seq n) (hseq n) k

end QG.Scalar.Geometry.AuxiliaryPrice
