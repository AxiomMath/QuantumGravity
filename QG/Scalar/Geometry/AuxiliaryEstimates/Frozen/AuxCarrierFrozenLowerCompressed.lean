import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowerTime
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowerRhs
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedMatrix

/-! Controlling the order-43 compressed time rate in the actual
undivided matrix equation, with the full quadratic forcing cost. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private enorm_cylinderRescaledCutJet_le_weight from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighShiftedJet

set_option maxHeartbeats 2200000 in
theorem exists_cylinderCompressedField_fortyThree_rate_frozen_le {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∃ L : ℝ, 0 ≤ L ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (s n : ℕ) (Q : ℝ)
      (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent)
      {E H F₁₀ : ℝ}, 0 ≤ E → 0 ≤ H → 0 ≤ F₁₀ →
    ∀ {HF : ℝ}, 0 ≤ HF → 2^43*HF ≤ 1/32 →
    let Z := configurationSources s n a u
    let w (k : Index) := u (.inr (k,j))
    let v (k : Index) := cylinderCompressedField P M s n Q a u (.inr (k,j))
    let B := cylinderUndividedTimeTail P M s Z
    let A := cylinderUndividedSpaceTail P M s Z
    let BF := cylinderUndividedTimeTail P M s a
    let AF := cylinderUndividedSpaceTail P M s a
    let R (k l : ReducedRate) := accelerationToCylinder s
      (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))
    let F := cylinderCut n (∑ k : ReducedRate, ∑ l : ReducedRate,
      ((reducedQuadratic c 0 j k l : ℂ) • R k l + cylinderConvolution
        (normalizedCylinderCoefficient s (undividedCoefficientTail P M s Z (.inr (j,k,l)))) (R k l)))
    ‖cylinderMassSource M s Z‖ < 1 →
    (∀ b k, B b k = B k b) →
    (∀ b, (∑ k, ‖B b k‖) ≤ 1/4) →
    (∀ i b k, ‖A i b k‖ ≤ 1) →
    (∀ b k, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => BF b k (l,ξ))) 1
      phaseFrequencyMeasure ≤ ENNReal.ofReal HF) →
    (∀ i b k, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => AF i b k (l,ξ))) 1
      phaseFrequencyMeasure ≤ ENNReal.ofReal HF) →
    (∀ b k, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => (B b k-BF b k) (l,ξ))) 2
      phaseFrequencyMeasure ≤ ENNReal.ofReal H) →
    (∀ i b k, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => (A i b k-AF i b k) (l,ξ))) 2
      phaseFrequencyMeasure ≤ ENNReal.ofReal H) →
    ε ^ (-3/2 : ℝ) * H ≤ 1 →
    (2 : ℝ≥0∞)^43 * (K * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) * ENNReal.ofReal H *
      (Fintype.card (Fin 42 → Option Index) : ℝ≥0∞)) ≤ ENNReal.ofReal (1/32) →
    (∀ k, eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => cylinderCut n (w k) (l,ξ))) 2
      phaseFrequencyMeasure ≤ ENNReal.ofReal E) →
    eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => F (l,ξ))) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal F₁₀ →
    cylinderRescaledCutJetMax ε n 43 v ≤ L * ((ε⁻¹+|Q|)*E + F₁₀) := by
  obtain ⟨K,hK,hTime⟩ := exists_cylinderRescaledCutJetMax_fortyThree_of_orderFortyFour_timeBlock_frozen
  obtain ⟨J,hJ,hRhs⟩ := exists_norm_cylinderRescaledCutJet_undividedRhs_fortyThree_of_orderFortyFour_frozen_le
  let C := ∑ i : Axis, ∑ b : Index, ∑ k : Index, |cylinderUndividedSpaceFlat i b k|
  let Amax := (Fintype.card Axis : ℝ) * Fintype.card Index * (2+C+J)
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hAmax : 0 ≤ Amax := by dsimp [Amax]; positivity
  refine ⟨K,hK,2*(Amax+1),by positivity,?_⟩
  intro ε hε hε₁ s n Q a u j E H F₁₀ hE hH hF₁₀ HF hHF hSmallF Z w v B A BF AF R F
    hMass hSymm hB hA hBF hAF hBH hAH hSmall hAbsorb hw hF
  let f (b : Index) :=
    (∑ i : Axis, ∑ k : Index, cylinderCut n (cylinderConvolution (A i b k)
      (cylinderCutDerivative Q n i (cylinderCut n (w k))))) +
    (∑ i : Axis, ∑ k : Index, (cylinderUndividedSpaceFlat i b k : ℂ) • cylinderCutDerivative Q n i (w k)) +
    (if b = 0 then F else 0)
  have hFlat (i : Axis) (b k : Index) : |cylinderUndividedSpaceFlat i b k| ≤ C :=
    (Finset.single_le_sum (f := fun x => |cylinderUndividedSpaceFlat i b x|)
      (fun x _ => abs_nonneg _) (Finset.mem_univ k)).trans
      ((Finset.single_le_sum (f := fun y => ∑ x, |cylinderUndividedSpaceFlat i y x|)
        (fun y _ => Finset.sum_nonneg fun x _ => abs_nonneg _) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (f := fun z => ∑ y, ∑ x, |cylinderUndividedSpaceFlat z y x|)
          (fun z _ => Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x _ => abs_nonneg _)
          (Finset.mem_univ i)))
  let D := (ε⁻¹ + |Q|)*E
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hForce (I : Fin 43 → Option Index) : ‖cylinderRescaledCutJet ε I n F‖ ≤ F₁₀ := by
    rw [← cylinderRescaledCutJet_snoc_none, ← ENNReal.ofReal_le_ofReal_iff hF₁₀,ofReal_norm]
    refine (enorm_cylinderRescaledCutJet_le_weight ε n 22 _ F).trans ?_
    rwa [show cylinderCut n F = F from cylinderCut_idem n _]
  have hRows (I : Fin 43 → Option Index) (b : Index) :
      ‖cylinderRescaledCutJet ε I n (f b)‖ ≤ Amax * D + F₁₀ := by
    refine (hRhs hε hε₁ Q n A AF cylinderUndividedSpaceFlat w F hE hHF hH hF₁₀ hAF hw hAH hForce I b).trans ?_
    refine add_le_add ?_ le_rfl
    have hJSmall : J * ε ^ (-3/2 : ℝ) * H ≤ J := by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hSmall hJ).trans_eq (mul_one _)
    have hEach (i : Axis) (k : Index) :
        (‖A i b k‖ + |cylinderUndividedSpaceFlat i b k| + 2^43*HF + J * ε ^ (-3/2 : ℝ) * H) * D ≤
          (2+C+J) * D := by
      apply mul_le_mul_of_nonneg_right _ hD
      linarith only [hA i b k,hFlat i b k,hSmallF,hJSmall]
    exact (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hEach i k).trans_eq (by
      simp only [Amax,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      ring)
  have hEq (b : Index) : (∑ k, cylinderMatrixTimeBlock n B b k (v k)) = f b :=
    cylinderCompressedField_eq_undividedMatrix P M s n Q a u j hMass hSymm b
  refine (hTime hε hε₁ n B BF v f HF H (Amax*D+F₁₀) hHF hBF hSmallF hB hBH hAbsorb hEq hRows).trans ?_
  dsimp only [D] at hD ⊢
  nlinarith only [hD,mul_nonneg hAmax hF₁₀]

end QG.Scalar.Geometry.AuxiliaryPrice
