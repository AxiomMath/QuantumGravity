import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleLow
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleCoefficients
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleEnergyRows
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighNorms

/-! The original high energy row at fixed physical scale. The only
high configuration cost is the fixed entrance plus the cut increment. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 5000000
set_option maxRecDepth 3600

open private carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierRootNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleProducts

/-- The actual fixed-scale forcing is linear in the reached energy and
the high total configuration price. Low norms and the Taylor
neighborhood may be fixed before the projection is increased. -/
theorem exists_carrierFixedScale_energy_forcing_of_profile {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (s : ℕ) :
    ∃ δ > 0, ∀ (m : ℕ) (_hm : 0 < m) (Q L : ℝ), 0 ≤ L →
      ∃ K ≥ 0, ∀ (n : ℕ) (a : ReducedComponent → HarmonicLp 1)
        (u : CylinderReducedState) (j : ReducedComponent) (H₀ : ℝ), 0 ≤ H₀ →
    let A := configurationSources s n a u
    let C := cylinderUndividedCoefficient P M s A
    let B := cylinderUndividedTimeTail P M s A
    let V := cylinderUndividedSpaceTail P M s A
    let w (b : Index) := u (.inr (b,j))
    let v (b : Index) := cylinderCompressedField P M s n Q a u (.inr (b,j))
    let F := cylinderCut n (cylinderCarrierFullForcing P M s n a u (.inr (0,j)))
    let E := Real.sqrt (carrierSymmetricEnergySq 1 m n B (fun k => u (.inr k)))
    let H := H₀ + carrierReachedConfigurationHigh 1 m n u
    ‖A‖ < δ →
    (∀ k, cylinderCut n (u k) = u k) →
    (∀ k, eLpNorm (carrierRootMode 1 1 (u (.inr k))) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L) →
    (∀ k, ‖C k‖ₑ ≤ ENNReal.ofReal L) →
    (∀ k, eLpNorm (carrierRootMode 1 1 (C k)) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L) →
    (∀ j, carrierRescaledNorm 1 m (sourceDensity s (a j)) ≤ ENNReal.ofReal H₀) →
    (∀ j, carrierRescaledNorm 1 (2*m+6) (sourceDensity s (A j)) < ∞) →
    ‖cylinderMassSource M s A‖ ≤ 1/4 →
    (∑ b, ∑ k, ‖B b k‖) ≤ 1/2 →
    (∀ b, eLpNorm (v b) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L) →
    ∀ (I : Fin (2*m) → Option Index) (b : Index),
      let J := cylinderRescaledCutJet 1 I n
      let comm (p : CylinderL1) (x : CylinderL2) :=
        J (cylinderCut n (cylinderConvolution p x)) - cylinderCut n (cylinderConvolution p (J x))
      ‖J (if b = 0 then F else 0) +
        (∑ i, ∑ k, comm (V i b k) (cylinderCutDerivative Q n i (cylinderCut n (w k)))) -
        (∑ k, comm (B b k) (cylinderCut n (v k)))‖ ≤ K*(E+H) := by
  classical
  obtain ⟨δ,hδ,hC⟩ := exists_cylinderUndividedCoefficient_fixed_scale P M s
  refine ⟨δ,hδ,?_⟩
  intro m hm Q L hL
  obtain ⟨K₀,hK₀,hC₀⟩ := hC m
  obtain ⟨K₁,hK₁,hC₁⟩ := hC (2*m+6)
  let D := max L (max 2 K₀.toReal)
  have hD : 0 ≤ D := hL.trans (le_max_left _ _)
  obtain ⟨K,hK,hF⟩ := exists_carrier_fixed_scale_forcing_bound m hm P M Q D hD
  refine ⟨K,hK,?_⟩
  intro n a u j H₀ hH₀ A C B V w v F E H hNear hCut hLow hCnorm hCweighted ha hAreg hMass hB hV
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hH : 0 ≤ H := add_nonneg hH₀ (norm_nonneg _)
  have hX : 0 ≤ E+H := add_nonneg hE hH
  have hLD : ENNReal.ofReal L ≤ ENNReal.ofReal D := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hNorm (d : ℕ) (f : PhaseFrequency → ℂ) :
      carrierRootNorm (2*d) f = carrierRescaledNorm 1 d (fun l ξ => f (l,ξ)) := by
    unfold carrierRootNorm carrierRescaledNorm
    rw [carrierRootMode_one_even]
    congr 1
    funext p
    simp only [cylinderWeightedMode,cylinderRescaledMode,one_pow,one_mul]
  have hRate (k : ReducedRate) : carrierRootNorm (2*m) (u (.inr k)) ≤ ENNReal.ofReal (D*(E+H)) := by
    rw [hNorm]
    have hRate := enorm_carrierSymmetricEnergySq_controls_rate 1 m n B
      (fun k => u (.inr k)) hB k
    rw [hCut (.inr k)] at hRate
    exact hRate.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul ((le_max_left _ _).trans (le_max_right L _)) (le_add_of_nonneg_right hH) hE hD))
  have hCoeff (k : Option ReducedCoefficient) :
      carrierRootNorm (2*m) (C k) ≤ ENNReal.ofReal (D*(E+H)) := by
    rw [hNorm]
    refine (hC₀ A hNear 1 ENNReal.ofReal_lt_top (fun j =>
      carrierReachedConfigurationHigh_bounds_source 1 m s n a u
        (fun j => hCut (.inl j)) hH₀ ha j) k).trans ?_
    rw [← ENNReal.ofReal_toReal hK₀.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul ((le_max_right _ _).trans (le_max_right L _))
      (le_add_of_nonneg_left hE) hH hD)
  let N := ∑ j, carrierRescaledNorm 1 (2*m+6) (sourceDensity s (A j))
  have hN : N < ∞ := ENNReal.sum_lt_top.mpr fun j _ => hAreg j
  have hFin (k : Option ReducedCoefficient) :
      eLpNorm (cylinderWeightedMode (2*m+6) (fun l ξ => C k (l,ξ))) 2 phaseFrequencyMeasure < ∞ := by
    have h' := hC₁ A hNear 1 hN (fun j =>
      Finset.single_le_sum (f := fun j => carrierRescaledNorm 1 (2*m+6) (sourceDensity s (A j)))
        (fun _ _ => zero_le) (Finset.mem_univ j)) k
    have hWeight :
        cylinderRescaledMode 1 (2*m+6) (fun l ξ => C k (l,ξ)) =
          cylinderWeightedMode (2*m+6) (fun l ξ => C k (l,ξ)) := by
      funext p
      simp only [cylinderRescaledMode, cylinderWeightedMode, one_pow, one_mul]
    change eLpNorm (cylinderRescaledMode 1 (2*m+6) (fun l ξ => C k (l,ξ))) 2
      phaseFrequencyMeasure ≤ _ at h'
    rw [hWeight] at h'
    exact h'.trans_lt (ENNReal.mul_lt_top hK₁ hN)
  exact hF s n a u j (E+H) hX hCut (fun k => (hLow k).trans hLD) hRate
    (fun k => (hCnorm k).trans hLD) (fun k => (hCweighted k).trans hLD) hCoeff hFin hMass
    (fun b => (hV b).trans hLD)

end QG.Scalar.Geometry.AuxiliaryPrice
