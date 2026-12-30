import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighTimeCommutator
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedLowerTime

/-! The lower reached rate pays the time commutator in each exact
commuted energy row. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- An order-43 bound on the actual time rate and the real endpoint prices bound the time
part of the exact commuted energy forcing. The statement is in the same projected density
variables as the undivided energy inequality. -/
theorem exists_norm_cylinderUndividedTimeCommSum_orderFortyFour_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (B : Index → Index → CylinderL1)
      (v : Index → CylinderL2) {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ {B₁ B₁₀ V₀ V₉ : ℝ},
      0 ≤ B₁ → 0 ≤ B₁₀ → 0 ≤ V₀ →
      cylinderRescaledCutJetMax ε n 43 v ≤ V₉ →
      (∀ b k a θ x, ‖(evalMode 0 (cylinderEnvelopeDifferentiated ε (fun _ : Fin 1 => some a)
        (fun l ξ => B b k (l,ξ))) θ x).re‖ ≤ B₁) →
      (∀ k θ x, ‖(evalMode 0 (fun l ξ => cylinderCut n (v k) (l,ξ)) θ x).re‖ ≤ V₀) →
      (∀ b k, ModeConjugateSymmetric (fun l ξ => B b k (l,ξ))) →
      (∀ k, ModeConjugateSymmetric (fun l ξ => cylinderCut n (v k) (l,ξ))) →
      (∀ b k, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => B b k (l,ξ))) 2 phaseFrequencyMeasure ≤
        ENNReal.ofReal B₁₀) →
      ∀ (I : Fin 44 → Option Index) (b : Index),
      let J := cylinderRescaledCutJet ε I n
      let comm (p : CylinderL1) (x : CylinderL2) :=
        J (cylinderCut n (cylinderConvolution p x)) - cylinderCut n (cylinderConvolution p (J x))
      ‖∑ k, comm (B b k) (cylinderCut n (v k))‖ ≤ K * (B₁ * V₉ + B₁₀ * V₀) := by
  obtain ⟨K,hK,hTop⟩ := exists_enorm_cylinderRescaledCutJet_orderFortyFour_time_commutator_le
  refine ⟨4 * K.toReal,mul_nonneg (by norm_num) ENNReal.toReal_nonneg,?_⟩
  intro n B v ε hε hε₁ B₁ B₁₀ V₀ V₉ hB₁ hB₁₀ hV₀ hV₉ hBsup hVsup hBReal hVReal hBHigh I b J comm
  have hV₉₀ : 0 ≤ V₉ := (norm_nonneg _).trans ((norm_cylinderRescaledCutJet_le_max ε n 43 v
    (fun _ => none) 0).trans hV₉)
  have hPrice : 0 ≤ B₁ * V₉ + B₁₀ * V₀ := add_nonneg (mul_nonneg hB₁ hV₉₀) (mul_nonneg hB₁₀ hV₀)
  have hTerm (k : Index) : ‖comm (B b k) (cylinderCut n (v k))‖ ≤ K.toReal * (B₁ * V₉ + B₁₀ * V₀) := by
    have hEq : comm (B b k) (cylinderCut n (v k)) =
        J (cylinderTimePerturbation n (B b k) (v k)) - cylinderTimePerturbation n (B b k) (J (v k)) := by
      change J (cylinderCut n (cylinderConvolution (B b k) (cylinderCut n (v k)))) -
        cylinderCut n (cylinderConvolution (B b k) (J (cylinderCut n (v k)))) =
          J (cylinderCut n (cylinderConvolution (B b k) (cylinderCut n (v k)))) -
            cylinderCut n (cylinderConvolution (B b k) (cylinderCut n (J (v k))))
      rw [show J (cylinderCut n (v k)) = cylinderCut n (J (v k)) from cylinderRescaledCutJet_cut ε I n (v k)]
    have hHigh := hBHigh b k
    have h := hTop n (B b k) v k hε hε₁ I hB₁ hV₀ (hBsup b k) (hVsup k) (hBReal b k) (hVReal k)
      (hHigh.trans_lt ENNReal.ofReal_lt_top)
    have hh : ‖comm (B b k) (cylinderCut n (v k))‖ₑ ≤ K * ENNReal.ofReal (B₁ * V₉ + B₁₀ * V₀) := by
      rw [hEq]
      refine h.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (add_le_add
        (mul_le_mul_of_nonneg_left hV₉ hB₁) (mul_le_mul_of_nonneg_right ?_ hV₀))))
      simpa only [ENNReal.toReal_ofReal hB₁₀] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hHigh
    simpa only [toReal_enorm,ENNReal.toReal_mul,ENNReal.toReal_ofReal hPrice] using
      ENNReal.toReal_mono (ENNReal.mul_lt_top hK ENNReal.ofReal_lt_top).ne hh
  calc
    _ ≤ ∑ k, ‖comm (B b k) (cylinderCut n (v k))‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Index, K.toReal * (B₁ * V₉ + B₁₀ * V₀) := Finset.sum_le_sum fun k _ => hTerm k
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; change 4 * _ = _; ring

end QG.Scalar.Geometry.AuxiliaryPrice
