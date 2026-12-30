import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierLowerTimeCommutator
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierLowerTimeWord

/-! The ninth-order time rate follows by absorbing the actual
time-matrix commutator in the lower-order equation. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 1300000
set_option maxRecDepth 3000

/-- The exact compressed matrix equation controls the time rate through
nine derivatives by its actual spatial and forcing right side through
nine. Its differentiated time matrix is absorbed using the tenth-order
coefficient size. The additional Fourier L¹ finiteness premise only
justifies exact Leibniz expansion and contributes no factor to the bound. -/
theorem exists_cylinderRescaledCutJetMax_nine_of_timeBlock :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ {ε : ℝ}, 0 < ε → ∀ (n : ℕ)
      (B : Index → Index → CylinderL1) (v f : Index → CylinderL2) (BA F : ℝ),
      (∀ a, (∑ b, ‖B a b‖) ≤ 1/4) →
      (∀ a b, eLpNorm (cylinderRescaledMode ε 5 (fun l ξ => B a b (l,ξ)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal BA) →
      (∀ a b, ∀ {d : ℕ}, d ≤ 9 → ∀ (I : Fin d → Index) S,
        modeSourceNorm 0 1 (carrierRescaledEnvelopeJet ε I S (fun l ξ => B a b (l,ξ))) < ∞) →
      (2 : ℝ≥0∞)^9 * (K * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * ENNReal.ofReal BA *
        (Fintype.card (Fin 8 → Option Index) : ℝ≥0∞)) ≤ ENNReal.ofReal (1/16) →
      (∀ a, (∑ b, cylinderMatrixTimeBlock n B a b (v b)) = f a) →
      (∀ (I : Fin 9 → Option Index) a, ‖cylinderRescaledCutJet ε I n (f a)‖ ≤ F) →
      cylinderRescaledCutJetMax ε n 9 v ≤ 2 * F := by
  obtain ⟨K,hK,hC⟩ := exists_enorm_cylinderRescaledCutJet_time_commutator_le
  refine ⟨K,hK,?_⟩
  intro ε hε n B v f BA F hB hA hFin hSmall hFlow hF
  let N := cylinderRescaledCutJetMax ε n 9 v
  have hN : 0 ≤ N := (norm_nonneg _).trans (norm_cylinderRescaledCutJet_le_max ε n 9 v (fun _ => none) 0)
  have hCost (I : Fin 9 → Option Index) (a b : Index) :
      let J := cylinderRescaledCutJet ε I n
      ‖J (cylinderTimePerturbation n (B a b) (v b)) -
        cylinderTimePerturbation n (B a b) (J (v b))‖ ≤ (1/16 : ℝ) * N := by
    intro J
    let S := Finset.univ.filter (fun i => (I i).isSome)
    let W (j : Fin S.card) := (I (S.equivFin.symm j)).getD 0
    have hS : S.card ≤ 9 := by simpa using Finset.card_le_univ S
    have hW : J = cylinderRescaledCutJet ε (some ∘ W) n := cylinderRescaledCutJet_eq_selected ε I n
    rw [hW]
    have h := (hC hε hS W n (B a b) (v b) (hFin a b hS W)).trans
      (mul_le_mul' (pow_le_pow_right' (by norm_num) hS) (mul_le_mul'
        (mul_le_mul' le_rfl (hA a b)) (eLpNorm_cylinderRescaledMode_four_le_timeWordMax ε n v b)))
    have h' := h.trans (show _ ≤ ENNReal.ofReal ((1/16 : ℝ) * N) from by
      rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/16 : ℝ))]
      simpa only [← mul_assoc] using (mul_le_mul' hSmall (le_rfl : ENNReal.ofReal N ≤ ENNReal.ofReal N)))
    have hNN : 0 ≤ (1/16 : ℝ) * N := mul_nonneg (by norm_num) hN
    simpa only [toReal_enorm, ENNReal.toReal_ofReal hNN] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h'
  have hR (I : Fin 9 → Option Index) (a : Index) :
      let J := cylinderRescaledCutJet ε I n
      ‖∑ b, (J (cylinderTimePerturbation n (B a b) (v b)) -
        cylinderTimePerturbation n (B a b) (J (v b)))‖ ≤ (1/4 : ℝ) * N + 0 := by
    intro J
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => hCost I a b)).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,add_zero]
    change (4 : ℝ) * ((1/16 : ℝ) * N) = _
    ring
  simpa only [add_zero] using cylinderRescaledCutJetMax_of_timeBlock ε n 9 B v f hB hFlow hF hR

end QG.Scalar.Geometry.AuxiliaryPrice
