import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighLowerWord
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighLowerCommutator
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenEnergyCommutator

/-! The actual order-43 undivided spatial row on order-44 coefficients. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cylinderCutDerivative_cut_input from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedMatrix

/-- Order-43 bound on the spatial and quadratic right side of the
undivided system. Only the shifted derivative of the projected rate
uses a 44th word slot. The sum has the exact block indices. -/
theorem exists_norm_cylinderRescaledCutJet_undividedRhs_fortyThree_of_orderFortyFour_frozen_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q : ℝ) (n : ℕ)
      (A AC : Axis → Index → Index → CylinderL1) (A₀ : Axis → Index → Index → ℝ)
      (w : Index → CylinderL2) (F : CylinderL2) {E HF H F₉ : ℝ},
      0 ≤ E → 0 ≤ HF → 0 ≤ H → 0 ≤ F₉ →
      (∀ i b k, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => AC i b k (l,ξ)))
        1 phaseFrequencyMeasure ≤ ENNReal.ofReal HF) →
      (∀ k, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => cylinderCut n (w k) (l,ξ)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal E) →
      (∀ i b k, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => (A i b k-AC i b k) (l,ξ)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal H) →
      (∀ I : Fin 43 → Option Index, ‖cylinderRescaledCutJet ε I n F‖ ≤ F₉) →
      ∀ (I : Fin 43 → Option Index) (b : Index),
        let J := cylinderRescaledCutJet ε I n
        let D := (ε⁻¹ + |Q|) * E
        ‖J ((∑ i : Axis, ∑ k : Index, cylinderCut n (cylinderConvolution (A i b k)
            (cylinderCutDerivative Q n i (cylinderCut n (w k))))) +
          (∑ i : Axis, ∑ k : Index, (A₀ i b k : ℂ) • cylinderCutDerivative Q n i (w k)) +
          (if b = 0 then F else 0))‖ ≤
          (∑ i : Axis, ∑ k : Index,
            (‖A i b k‖ + |A₀ i b k| + 2^43 * HF + K * ε ^ (-3/2 : ℝ) * H) * D) + F₉ := by
  obtain ⟨K,hK,hComm⟩ := exists_enorm_cylinderRescaledCutJet_lower_time_commutator_orderFortyFour_le
  let L : ℝ≥0∞ := 2^43 * K * (Fintype.card (Fin 42 → Option Index) : ℝ≥0∞)
  have hL : L < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hK) (ENNReal.natCast_lt_top _)
  refine ⟨L.toReal,ENNReal.toReal_nonneg,?_⟩
  intro ε hε hε₁ Q n A AC A₀ w F E HF H F₉ hE hHF hH hF hAC hw hA hForce I b J D
  let v (i : Axis) (k : Index) := cylinderCutDerivative Q n i (w k)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hV (i : Axis) (T : Fin 43 → Option Index) (k : Index) : ‖cylinderRescaledCutJet ε T n (v i k)‖ ≤ D :=
    norm_cylinderRescaledCutJet_fortyThree_shifted_le hε Q n i T _ hE (hw k)
  have hMax (i : Axis) : cylinderRescaledCutJetMax ε n 43 (v i) ≤ D :=
    Finset.sup'_le _ _ fun p _ => hV i p.2 p.1
  let S := Finset.univ.filter (fun j => (I j).isSome)
  let W (j : Fin S.card) := (I (S.equivFin.symm j)).getD 0
  have hS : S.card ≤ 43 := by simpa using Finset.card_le_univ S
  have hJ : J = cylinderRescaledCutJet ε (some ∘ W) n := cylinderRescaledCutJet_eq_selected ε I n
  have hP (i : Axis) (k : Index) :
      cylinderCut n (cylinderConvolution (A i b k) (cylinderCutDerivative Q n i (cylinderCut n (w k)))) =
        cylinderTimePerturbation n (A i b k) (v i k) := by
    change _ = cylinderCut n (cylinderConvolution (A i b k) (cylinderCut n (v i k)))
    rw [cylinderCutDerivative_cut_input,cylinderCut_cutDerivative]
  have hDeveloped (i : Axis) (k : Index) :
      ‖J (cylinderTimePerturbation n (A i b k-AC i b k) (v i k)) -
        cylinderTimePerturbation n (A i b k-AC i b k) (J (v i k))‖ ≤ L.toReal * ε ^ (-3/2 : ℝ) * H * D := by
    have hB := hA i b k
    have hZ := (eLpNorm_cylinderRescaledMode_twentyOne_le_timeWordMax ε n (v i) k).trans
      (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hMax i)))
    have h := (hComm hε hε₁ hS W n (A i b k-AC i b k) (v i k) (hB.trans_lt ENNReal.ofReal_lt_top)).trans
      (mul_le_mul' (pow_le_pow_right' (by norm_num) hS) (mul_le_mul'
        (mul_le_mul' le_rfl hB) hZ))
    have h' : ‖J (cylinderTimePerturbation n (A i b k-AC i b k) (v i k)) -
        cylinderTimePerturbation n (A i b k-AC i b k) (J (v i k))‖ₑ ≤
        L * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * ENNReal.ofReal H * ENNReal.ofReal D := by
      rw [hJ]
      refine h.trans_eq ?_
      dsimp only [L]
      ac_rfl
    have hFinite : L * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * ENNReal.ofReal H * ENNReal.ofReal D < ∞ :=
      ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top hL ENNReal.ofReal_lt_top)
        ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
    simpa only [toReal_enorm,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg hε.le _),
      ENNReal.toReal_ofReal hH,ENNReal.toReal_ofReal hD] using ENNReal.toReal_mono hFinite.ne h'
  have hR (i : Axis) (k : Index) :
      ‖J (cylinderTimePerturbation n (A i b k) (v i k)) -
        cylinderTimePerturbation n (A i b k) (J (v i k))‖ ≤ (2^43 * HF + L.toReal * ε ^ (-3/2 : ℝ) * H) * D := by
    have hSplit := cylinderRescaledCutJet_commutator_split ε I n (A i b k) (AC i b k) (v i k)
    dsimp only at hSplit
    rw [hSplit,add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hDeveloped i k))
    exact norm_cylinderRescaledCutJet_frozen_commutator_option_le ε (by decide) I n (AC i b k)
      (v i k) hHF hD (hAC i b k) (fun W => hV i W k)
  have hPrincipal (i : Axis) (k : Index) :
      ‖J (cylinderTimePerturbation n (A i b k) (v i k))‖ ≤
        (‖A i b k‖ + (2^43 * HF + L.toReal * ε ^ (-3/2 : ℝ) * H)) * D := by
    let T := cylinderTimePerturbation n (A i b k)
    have hT : ‖T (J (v i k))‖ ≤ ‖A i b k‖ * D := ((T.le_opNorm _).trans
      (mul_le_mul (cylinderTimePerturbation_norm_le n _) (hV i I k) (norm_nonneg _) (norm_nonneg _)))
    have hEq : J (T (v i k)) = T (J (v i k)) + (J (T (v i k)) - T (J (v i k))) := by abel
    rw [hEq,add_mul]
    exact (norm_add_le _ _).trans (add_le_add hT (hR i k))
  have hFlat (i : Axis) (k : Index) : ‖J ((A₀ i b k : ℂ) • v i k)‖ ≤ |A₀ i b k| * D := by
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hV i I k) (abs_nonneg _)
  have hSource : ‖J (if b = 0 then F else 0)‖ ≤ F₉ := by
    by_cases hb : b = 0
    · rw [ite_eq_left hb]
      exact hForce I
    · rwa [ite_eq_right hb,map_zero,norm_zero]
  simp only [hP,map_add,map_sum]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) hSource)
  calc
    _ ≤ (∑ i : Axis, ∑ k : Index, (‖A i b k‖ + (2^43 * HF + L.toReal * ε ^ (-3/2 : ℝ) * H)) * D) +
        (∑ i : Axis, ∑ k : Index, |A₀ i b k| * D) := add_le_add
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hPrincipal i k)))
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hFlat i k)))
    _ = _ := by
      simp only [← Finset.sum_add_distrib,← add_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

end QG.Scalar.Geometry.AuxiliaryPrice
