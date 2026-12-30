import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedStationaryAffineAllOrderRates
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierWholeSpacePrices

/-! All weighted Fourier orders of the old scalar on the physical offer. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private evalMode_eq_ofReal_re from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFlatTrace
open private CarrierUncutEvolution.field_development from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierWholeSpacePrices

/-- The frozen scalar and the signed time integral of the actual affine
scalar rate give one Fourier density for the old scalar on the offer.
The old physical development is identified by its scalar germ. -/
theorem CarrierUncutEvolution.oldScalar_source_weights_of_rates
    {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
    {Q ρ t : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
    (U : CarrierUncutEvolution c P M Q ρ a v₀) (hρ : 0 < ρ)
    (ht : t+1 ∈ Ioo (-ρ) ρ)
    (ha : ModeConjugateSymmetric (sourceDensity 2 (a (.inr ()))))
    (hA : ∀ m, modeSourceNorm m 1 (sourceDensity 2 (a (.inr ()))) < ∞)
    (hRate : ∀ m, ∃ H : ℝ≥0∞, H < ∞ ∧ ∀ τ ∈ Icc (-ρ) ρ, ∀ k : ReducedRate,
      eLpNorm (cylinderWeightedMode m (fun l ξ => U.state τ (.inr k) (l,ξ))) 2
        phaseFrequencyMeasure ≤ H)
    {G : ℝ → Development}
    (hGerm : ∀ θ x, (U.development θ).2 =ᶠ[𝓝 (t+1,x)] (G θ).2) :
    ∃ φ₀ : ModeDensity, (∀ l, Measurable (φ₀ l)) ∧ (∀ m, modeSourceNorm m 1 φ₀ < ∞) ∧
      ∀ θ x, evalMode Q φ₀ θ x = ((carrierCanonicalDevelopment (G θ)).2 (t,x) : ℂ) := by
  obtain ⟨K,hK,hLoss⟩ := exists_developedSource_cylinderL2_constant
  let j : ReducedComponent := .inr ()
  let τ := t+1
  have ht' : τ ∈ Icc (-ρ) ρ := Ioo_subset_Icc_self ht
  let F := sourceDensity 2 (a j + U.increment τ j)
  let I : ModeDensity := fun l ξ => U.state τ (.inl j) (l,ξ)
  have hI (l : ℤ) : Measurable (I l) :=
    (Lp.stronglyMeasurable (U.state τ (.inl j))).measurable.comp
      (measurable_const.prodMk measurable_id)
  have hEq (l : ℤ) : F l =ᵐ[volume] (sourceDensity 2 (a j) + I) l := by
    refine (sourceDensity_add 2 _ _ l).trans ?_
    filter_upwards [U.increment_density τ ht' j l] with ξ hξ
    simp only [Pi.add_apply,I,hξ]
  refine ⟨F,sourceDensity_measurable 2 _,?_,?_⟩
  · intro m
    obtain ⟨H,hH,hRate⟩ := hRate (m+2)
    have hi := U.increment_weight_of_time_rate hρ ht j (m+2) hH (fun r hr =>
      hRate r (Ioo_subset_Icc_self (ordConnected_Ioo.uIcc_subset ⟨by linarith,hρ⟩ ht hr)) (0,j))
    rw [modeSourceNorm_congr_ae hEq]
    exact (modeSourceNorm_add_le m le_rfl _ _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨hA m,((le_max_left _ _).trans (hLoss m hI)).trans_lt
        (ENNReal.mul_lt_top hK (hi.trans_lt ENNReal.ofReal_lt_top))⟩)
  · intro θ x
    have hRead : evalMode Q F θ x = (U.configurationField θ j (τ,x) : ℂ) := by
      change evalMode Q F θ x = ((evalMode Q F θ x).re : ℂ)
      rw [U.configuration_readout ht' j θ x,evalMode_eq_ofReal_re ha θ x,
        evalMode_eq_ofReal_re ((cylinderRealityReflection_eq_iff _).mp (U.real τ ht' (.inl j))) θ x]
      simp
    rw [hRead, ← CarrierUncutEvolution.field_development]
    exact congrArg (fun y : ℝ => (y : ℂ)) (hGerm θ x).eq_of_nhds

end QG.Scalar.Geometry.AuxiliaryPrice
