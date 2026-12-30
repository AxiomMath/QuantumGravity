import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierWholeSpacePrices
import QG.Canonical.CarrierLabels

/-! The conserved phased flights give the canonical carrier estimate on both waits. -/

noncomputable section
open Set QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- Enlarge the common physical stress and metric-rate constant on a global slab. -/
theorem globalSlab_mono_price {c : Constants} {F : Development} {I : Set ℝ}
    {S B C ε : ℝ} (hS : 1 ≤ S) (hBC : B ≤ C) (h : Lab.GlobalSlab c F I S B ε) :
    Lab.GlobalSlab c F I S C ε := by
  intro p hp
  obtain ⟨hEq,hWave,hPos,hDet,hN,hV,hG,hCone⟩ := h p hp
  refine ⟨hEq,hWave,hPos,hDet,hN,hV,fun i j => ?_,hCone⟩
  obtain ⟨hMetric,hStress,hRate⟩ := hG i j
  exact ⟨hMetric, hStress.trans (mul_le_mul_of_nonneg_right hBC (sq_nonneg _)),
    fun k => (hRate k).trans (mul_le_mul_of_nonneg_right hBC (weakScale_nonneg hS))⟩

/-- The order-20 reopening price and the four-vector bounds are installed
on the same canonical pair of phased developments. -/
theorem carrierEstimates_of_conserved_flights {c : Constants}
    {S Q B B' C K₀ K₁ ξ κ δ t : ℝ} {u v : CarrierData}
    {a a' : ℝ → Aux} {Z Z' : ℝ → Development}
    (hS : 1 ≤ S) (hBC : B ≤ C) (hB'C : B' ≤ C) (hK₁ : 0 ≤ K₁)
    (hKC : K₀ + K₁ ≤ C) (hK₁C : K₁ ≤ C) (hξδ : ξ ≤ δ) (hκδ : κ ≤ δ)
    (hu : CarrierInput S Q B u) (hv : RestartInput S ξ v)
    (hSolve : QG.Canonical.solvesCarrier c Q u a Z)
    (hPrice : auxPrice Q 12 a (B' * weakScale S ^ 2))
    (hReopenPrice : auxPrice Q 20 a' (weakScale S ^ 3 * S ^ κ))
    (hSmall : S ^ (-1 + δ) < 1)
    (hPair : ∀ θ,
      Lab.GlobalSlab c (Z θ) (Icc (-2) 5) S B' (S ^ (-1 + δ)) ∧
      Reopened c v (Z θ) (Z' θ) t (a' θ) ∧
      Lab.GlobalSlab c (Z' θ) (Icc t 5) S B' (S ^ (-1 + δ)) ∧
      ∃ p q : Four, Lab.Flight c (Z θ) (Icc (-2) 5) p ∧
        Lab.Flight c (Z' θ) (Icc t 5) q ∧ ‖p‖ ≤ K₀ * weakScale S ^ 2 ∧
        ‖q‖ ≤ (K₀ + K₁) * weakScale S ^ 2 ∧
        |q.1 - p.1| ≤ K₁ * weakScale S ^ 3 * S ^ δ) :
    QG.Canonical.CarrierEstimates c S Q C δ t u v Z Z' := by
  have hμ := weakScale_nonneg hS
  obtain ⟨⟨hSQ,hQ,hUq,hUp,hUB⟩,hDecay⟩ := hu
  obtain ⟨⟨hVq,hVp,hVconst,hVB⟩,hVDecay⟩ := hv
  refine ⟨⟨⟨hSQ,hQ,hUq,hUp,fun i => ?_⟩,hDecay⟩,
    ⟨⟨hVq,hVp,hVconst,fun i => ?_⟩,hVDecay⟩,a,a',hSolve,?_,?_,fun θ => ?_⟩
  · exact ⟨(hUB i).1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hBC (sq_nonneg _))),
      (hUB i).2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hBC hμ))⟩
  · exact (hVB i).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hS hξδ) (sq_nonneg _)))
  · exact auxPrice_mono hPrice le_rfl (mul_le_mul_of_nonneg_right hB'C (sq_nonneg _))
  · exact auxPrice_mono hReopenPrice le_rfl
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hS hκδ) (pow_nonneg hμ _))
  · obtain ⟨hBefore,hReopened,hAfter,p,q,hp,hq,hPNorm,hQNorm,hEnergy⟩ := hPair θ
    refine ⟨globalSlab_mono_price hS hB'C hBefore,hReopened,globalSlab_mono_price hS hB'C hAfter,
      ⟨p,q,hp,hq,?_,?_,?_⟩,hSmall⟩
    · exact hPNorm.trans (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right hK₁).trans hKC) (sq_nonneg _))
    · exact hQNorm.trans (mul_le_mul_of_nonneg_right hKC (sq_nonneg _))
    · exact hEnergy.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hK₁C (pow_nonneg hμ _)) (Real.rpow_nonneg (by linarith) _))

end QG.Scalar.Geometry.AuxiliaryPrice
