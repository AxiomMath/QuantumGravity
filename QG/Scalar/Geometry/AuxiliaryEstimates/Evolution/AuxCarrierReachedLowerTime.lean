import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierLowerTimeRhs
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierLowerTimeCoefficient

/-! The lower time estimate on the actual compressed carrier field. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private enorm_cylinderRescaledCutJet_le_weight from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierLowerTimeRhs

set_option maxHeartbeats 1000000 in
/-- A slice of the exact reached flow has a cutoff-uniform ninth-order
time rate. The small time-block commutator is absorbed using the tenth
coefficient norm. The spatial right side uses the tenth rate norm and
the same quadratic source as the undivided equations. -/
theorem exists_reached_cylinderRescaledCutJetMax_nine_le :
    ∃ KT : ℝ≥0∞, KT < ∞ ∧ ∃ KS : ℝ, 0 ≤ KS ∧
      ∀ {c : Constants} (P : ReducedTaylorData c) (M : ReducedMassTaylor)
        (s n : ℕ), 9 ≤ s → ∀ (Q : ℝ) {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent)
        {E HT HS H₀ F₁₀ : ℝ},
      0 ≤ E → 0 ≤ HS → 0 ≤ F₁₀ →
      let Z := configurationSources s n a u
      let B := cylinderUndividedTimeTail P M s Z
      let A := cylinderUndividedSpaceTail P M s Z
      let w (k : Index) := u (.inr (k,j))
      let v (k : Index) := cylinderCompressedField P M s n Q a u (.inr (k,j))
      let L (k l : ReducedRate) := accelerationToCylinder s (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))
      let F := cylinderCut n (∑ k : ReducedRate, ∑ l : ReducedRate,
        ((reducedQuadratic c 0 j k l : ℂ) • L k l + cylinderConvolution
          (normalizedCylinderCoefficient s (undividedCoefficientTail P M s Z (.inr (j,k,l)))) (L k l)))
      ‖cylinderMassSource M s Z‖ < 1 →
      (∀ b k, B b k = B k b) →
      (∀ b, (∑ k, ‖B b k‖) ≤ 1/4) →
      (∀ b k, eLpNorm (cylinderRescaledMode ε 5 (fun l ξ => B b k (l,ξ)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal HT) →
      (2 : ℝ≥0∞)^9 * (KT * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * ENNReal.ofReal HT *
        (Fintype.card (Fin 8 → Option Index) : ℝ≥0∞)) ≤ ENNReal.ofReal (1/16) →
      (∀ i b k, eLpNorm (cylinderRescaledMode ε 5 (fun l ξ => A i b k (l,ξ)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal HS) →
      (∀ i b k, ‖A i b k‖ + |cylinderUndividedSpaceFlat i b k| ≤ H₀) →
      (∀ k, eLpNorm (cylinderRescaledMode ε 5 (fun l ξ => cylinderCut n (w k) (l,ξ)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal E) →
      eLpNorm (cylinderRescaledMode ε 5 (fun l ξ => F (l,ξ)))
        2 phaseFrequencyMeasure ≤ ENNReal.ofReal F₁₀ →
      cylinderRescaledCutJetMax ε n 9 v ≤
        2 * (12 * ((H₀ + KS * ε ^ (-3/2 : ℝ) * HS) * ((ε⁻¹ + |Q|) * E)) + F₁₀) := by
  obtain ⟨KT,hKT,hRate⟩ := exists_cylinderRescaledCutJetMax_nine_of_timeBlock
  obtain ⟨KS,hKS,hRhs⟩ := exists_norm_cylinderRescaledCutJet_undividedRhs_nine_le
  refine ⟨KT,hKT,KS,hKS,?_⟩
  intro c P M s n hs Q ε hε hε₁ a u j E HT HS H₀ F₁₀ hE hHS hF₁₀ Z B A w v L F
    hMass hSymm hB hBT hSmall hA h₀ hw hF
  let D := (ε⁻¹ + |Q|) * E
  let R (b : Index) :=
    (∑ i : Axis, ∑ k : Index, cylinderCut n (cylinderConvolution (A i b k)
      (cylinderCutDerivative Q n i (cylinderCut n (w k))))) +
    (∑ i : Axis, ∑ k : Index, (cylinderUndividedSpaceFlat i b k : ℂ) • cylinderCutDerivative Q n i (w k)) +
    (if b = 0 then F else 0)
  have hε' : |ε| ≤ 1 := by rwa [abs_of_pos hε]
  have hCard {d : ℕ} (hd : d ≤ 9) (S : Finset (Fin d)) : S.card ≤ s :=
    (by simpa only [Fintype.card_fin] using Finset.card_le_univ S : S.card ≤ d).trans (hd.trans hs)
  have hFlow b : (∑ k, cylinderMatrixTimeBlock n B b k (v k)) = R b :=
    cylinderCompressedField_eq_undividedMatrix P M s n Q a u j hMass hSymm b
  have hFR (I : Fin 9 → Option Index) : ‖cylinderRescaledCutJet ε I n F‖ ≤ F₁₀ := by
    rw [← ENNReal.ofReal_le_ofReal_iff hF₁₀, ofReal_norm, ← cylinderRescaledCutJet_snoc_none ε I n F]
    have hProj : cylinderCut n F = F := cylinderCut_idem n _
    apply (enorm_cylinderRescaledCutJet_le_weight ε n 5 _ F).trans
    rwa [hProj]
  have hFinA (i : Axis) (b k : Index) {d : ℕ} (hd : d ≤ 9) (W : Fin d → Index) (S : Finset (Fin d)) :
      modeSourceNorm 0 1 (carrierRescaledEnvelopeJet ε W S (fun l ξ => A i b k (l,ξ))) < ∞ :=
    modeSourceNorm_rescaledJet_cylinderUndividedSpaceTail_lt_top P M s Z hε' W S (hCard hd S) i b k
  have hFinB (b k : Index) {d : ℕ} (hd : d ≤ 9) (W : Fin d → Index) (S : Finset (Fin d)) :
      modeSourceNorm 0 1 (carrierRescaledEnvelopeJet ε W S (fun l ξ => B b k (l,ξ))) < ∞ :=
    modeSourceNorm_rescaledJet_cylinderUndividedTimeTail_lt_top P M s Z hε' W S (hCard hd S) b k
  refine hRate hε n B v R HT _ hB hBT hFinB hSmall hFlow fun I b => ?_
  have hD : 0 ≤ D := by dsimp [D]; positivity
  calc
    _ ≤ _ := hRhs hε Q n A cylinderUndividedSpaceFlat w F hE hHS hF₁₀ hw hA hFinA hFR I b
    _ ≤ (∑ _ : Axis, ∑ _ : Index, (H₀ + KS * ε ^ (-3/2 : ℝ) * HS) * D) + F₁₀ :=
      add_le_add (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_right (add_le_add (h₀ i b k) le_rfl) hD) le_rfl
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      change 3 * (4 * _) + F₁₀ = 12 * _ + F₁₀
      ring

end QG.Scalar.Geometry.AuxiliaryPrice
