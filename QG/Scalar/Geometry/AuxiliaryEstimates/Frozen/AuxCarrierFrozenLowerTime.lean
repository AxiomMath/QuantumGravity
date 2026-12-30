import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighLowerRate
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenEnergyCommutator

/-! The order-43 time rate follows by absorbing the actual
time-matrix commutator in the lower-order equation. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 1300000
set_option maxRecDepth 3000

/-- The exact compressed matrix equation controls the time rate through
nine derivatives by its actual spatial and forcing right side through
nine. Its differentiated time matrix is absorbed using the order-44
coefficient size. -/
theorem exists_cylinderRescaledCutJetMax_fortyThree_of_orderFortyFour_timeBlock_frozen :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (n : ℕ)
      (B B₀ : Index → Index → CylinderL1) (v f : Index → CylinderL2) (BF BA F : ℝ),
      0 ≤ BF →
      (∀ a b, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => B₀ a b (l,ξ)))
        1 phaseFrequencyMeasure ≤ ENNReal.ofReal BF) →
      (2 : ℝ)^43 * BF ≤ 1/32 →
      (∀ a, (∑ b, ‖B a b‖) ≤ 1/4) →
      (∀ a b, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => (B a b-B₀ a b) (l,ξ)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal BA) →
      (2 : ℝ≥0∞)^43 * (K * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * ENNReal.ofReal BA *
        (Fintype.card (Fin 42 → Option Index) : ℝ≥0∞)) ≤ ENNReal.ofReal (1/32) →
      (∀ a, (∑ b, cylinderMatrixTimeBlock n B a b (v b)) = f a) →
      (∀ (I : Fin 43 → Option Index) a, ‖cylinderRescaledCutJet ε I n (f a)‖ ≤ F) →
      cylinderRescaledCutJetMax ε n 43 v ≤ 2 * F := by
  obtain ⟨K,hK,hC⟩ := exists_enorm_cylinderRescaledCutJet_lower_time_commutator_orderFortyFour_le
  refine ⟨K,hK,?_⟩
  intro ε hε hε₁ n B B₀ v f BF BA F hBF hB₀ hSmall₀ hB hA hSmall hFlow hF
  let N := cylinderRescaledCutJetMax ε n 43 v
  have hN : 0 ≤ N := (norm_nonneg _).trans (norm_cylinderRescaledCutJet_le_max ε n 43 v (fun _ => none) 0)
  have hCost (I : Fin 43 → Option Index) (a b : Index) :
      let J := cylinderRescaledCutJet ε I n
      ‖J (cylinderTimePerturbation n (B a b) (v b)) -
        cylinderTimePerturbation n (B a b) (J (v b))‖ ≤ (1/16 : ℝ) * N := by
    intro J
    let S := Finset.univ.filter (fun i => (I i).isSome)
    let W (j : Fin S.card) := (I (S.equivFin.symm j)).getD 0
    have hS : S.card ≤ 43 := by simpa using Finset.card_le_univ S
    have hW : J = cylinderRescaledCutJet ε (some ∘ W) n := cylinderRescaledCutJet_eq_selected ε I n
    have hSplit := cylinderRescaledCutJet_commutator_split ε I n (B a b) (B₀ a b) (v b)
    dsimp only at hSplit
    rw [hSplit]
    have hFrozen := norm_cylinderRescaledCutJet_frozen_commutator_option_le ε
      (show 43 ≤ 44 by decide) I n (B₀ a b) (v b) hBF hN (hB₀ a b)
      (fun W => norm_cylinderRescaledCutJet_le_max ε n 43 v W b)
    refine (norm_add_le _ _).trans ?_
    have hfrozen' := hFrozen.trans (mul_le_mul_of_nonneg_right hSmall₀ hN)
    have hDeveloped :
        ‖J (cylinderTimePerturbation n (B a b-B₀ a b) (v b)) -
          cylinderTimePerturbation n (B a b-B₀ a b) (J (v b))‖ ≤ (1/32 : ℝ) * N := by
      rw [hW]
      have h := (hC hε hε₁ hS W n (B a b-B₀ a b) (v b) ((hA a b).trans_lt ENNReal.ofReal_lt_top)).trans
        (mul_le_mul' (pow_le_pow_right' (by norm_num) hS) (mul_le_mul'
          (mul_le_mul' le_rfl (hA a b)) (eLpNorm_cylinderRescaledMode_twentyOne_le_timeWordMax ε n v b)))
      have h' := h.trans (show _ ≤ ENNReal.ofReal ((1/32 : ℝ) * N) from by
        rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/32 : ℝ))]
        simpa only [← mul_assoc] using (mul_le_mul' hSmall (le_rfl : ENNReal.ofReal N ≤ ENNReal.ofReal N)))
      have hNN : 0 ≤ (1/32 : ℝ) * N := mul_nonneg (by norm_num) hN
      simpa only [toReal_enorm, ENNReal.toReal_ofReal hNN] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h'
    calc
      _ ≤ (1/32 : ℝ)*N + (1/32 : ℝ)*N := add_le_add hfrozen' hDeveloped
      _ = _ := by ring
  have hR (I : Fin 43 → Option Index) (a : Index) :
      let J := cylinderRescaledCutJet ε I n
      ‖∑ b, (J (cylinderTimePerturbation n (B a b) (v b)) -
        cylinderTimePerturbation n (B a b) (J (v b)))‖ ≤ (1/4 : ℝ) * N + 0 := by
    intro J
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => hCost I a b)).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,add_zero]
    change (4 : ℝ) * ((1/16 : ℝ) * N) = _
    ring
  simpa only [add_zero] using cylinderRescaledCutJetMax_of_timeBlock ε n 43 B v f hB hFlow hF hR

end QG.Scalar.Geometry.AuxiliaryPrice
