import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineFrozenEnergyProducts
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierQuadraticDifference
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedRows

/-! The literal undivided Einstein–scalar forcing and velocity
right side are linear in the high value and rate prices. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxHeartbeats 2200000
set_option maxRecDepth 3000

open private carrierRootNorm carrierRootNorm_add_le carrierRootNorm_sum_le
  carrierRootNorm_smul carrierRootNorm_cut_le
  exists_carrierRootNorm_rateProduct_le from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleProducts

private theorem affineEnergyNorm_unweighted_le (d : ℕ) {f : PhaseFrequency → ℂ}
    (hf : Measurable f) : eLpNorm f 2 phaseFrequencyMeasure ≤ carrierRootNorm d f := by
  have he : carrierRootMode 1 0 f = f := by
    funext p
    simp only [carrierRootMode,pow_zero,Complex.ofReal_one,one_mul]
  have h := eLpNorm_carrierRootMode_mono_order 1 (Nat.zero_le d) hf 2
  rw [he] at h
  exact h

private theorem carrierRootNorm_affine_linear_row_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (d : ℕ) (A A₀ : ι → κ → CylinderL1) (v : ι → κ → CylinderL2) (a : ι → κ → ℂ)
    (M₀ M₁ M₂ M₃ M₄ K X : ℝ≥0∞)
    (hConv : ∀ (p p₀ : CylinderL1) (q : CylinderL2),
      carrierRootNorm d (cylinderConvolution p q) ≤
        2 * ((‖p₀‖ₑ + ‖p-p₀‖ₑ) * carrierRootNorm d q) +
        K * (eLpNorm (carrierRootMode 1 d p₀) 1 phaseFrequencyMeasure * eLpNorm q 2 phaseFrequencyMeasure +
          eLpNorm q 1 phaseFrequencyMeasure * carrierRootNorm d (⇑(p-p₀))))
    (hFlat : ∀ i k, ‖a i k‖ₑ ≤ M₀)
    (hA₀ : ∀ i k, ‖A₀ i k‖ₑ + ‖A i k-A₀ i k‖ₑ ≤ M₁)
    (hA₁ : ∀ i k, eLpNorm (carrierRootMode 1 d (A₀ i k)) 1 phaseFrequencyMeasure ≤ M₂)
    (hAΔ : ∀ i k, carrierRootNorm d (⇑(A i k-A₀ i k)) ≤ M₂*X)
    (hv₀ : ∀ i k, eLpNorm (v i k) 1 phaseFrequencyMeasure ≤ M₃)
    (hv₁ : ∀ i k, carrierRootNorm d (v i k) ≤ M₄*X) :
    let row (i : ι) (k : κ) : CylinderL2 :=
      a i k • v i k + (cylinderConvolution (A i k)) (v i k)
    carrierRootNorm d (⇑(∑ i : ι, ∑ k : κ, row i k : CylinderL2)) ≤
      ((Fintype.card ι : ℝ≥0∞) * (Fintype.card κ : ℝ≥0∞) *
        (M₀*M₄ + 2*(M₁*M₄) + K*(M₂*M₄ + M₃*M₂))) * X := by
  classical
  intro row
  let D := M₀*M₄ + 2*(M₁*M₄) + K*(M₂*M₄ + M₃*M₂)
  calc
    _ ≤ ∑ i : ι, ∑ k : κ, carrierRootNorm d (row i k) :=
      (carrierRootNorm_sum_le d Finset.univ _).trans
        (Finset.sum_le_sum fun i _ => carrierRootNorm_sum_le d Finset.univ _)
    _ ≤ ∑ _ : ι, ∑ _ : κ, D*X := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
      have hscalar : carrierRootNorm d (a i k • v i k : CylinderL2) ≤ M₀*(M₄*X) := by
        rw [carrierRootNorm_smul]
        exact mul_le_mul' (hFlat i k) (hv₁ i k)
      have hv₂ : eLpNorm (v i k) 2 phaseFrequencyMeasure ≤ M₄*X :=
        (affineEnergyNorm_unweighted_le d (Lp.stronglyMeasurable (v i k)).measurable).trans (hv₁ i k)
      have hprod := (hConv (A i k) (A₀ i k) (v i k)).trans
        (add_le_add (mul_le_mul' le_rfl (mul_le_mul' (hA₀ i k) (hv₁ i k)))
          (mul_le_mul' le_rfl (add_le_add (mul_le_mul' (hA₁ i k) hv₂)
            (mul_le_mul' (hv₀ i k) (hAΔ i k)))))
      dsimp only [row]
      exact ((carrierRootNorm_add_le d _ _).trans (add_le_add hscalar hprod)).trans_eq
        (by dsimp only [D]; ring)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ,nsmul_eq_mul,D,mul_assoc]

/-- At derivative order (d), the exact undivided quadratic forcing
costs one high rate and at most one high coefficient. The unprojected
and projected rows have the same majorant. -/
theorem exists_carrierRootNorm_undividedQuadratic_affine {c : Constants} (d : ℕ)
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) (L : ℝ≥0∞) (hL : L < ∞) :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ (s n : ℕ) (a : ReducedComponent → HarmonicLp 1)
      (u : CylinderReducedState) (j : ReducedComponent) (X : ℝ≥0∞),
    let A := configurationSources s n a u
    let C (k l : ReducedRate) :=
      normalizedCylinderCoefficient s (undividedCoefficientTail P M s A (.inr (j,k,l)))
    let C₀ (k l : ReducedRate) :=
      normalizedCylinderCoefficient s (undividedCoefficientTail P M s a (.inr (j,k,l)))
    let R (k l : ReducedRate) :=
      accelerationToCylinder s (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))
    let F : CylinderL2 := ∑ k : ReducedRate, ∑ l : ReducedRate,
      ((reducedQuadratic c 0 j k l : ℂ) • R k l + cylinderConvolution (C k l) (R k l))
    (∀ k, cylinderCut n (u (.inr k)) = u (.inr k)) →
    (∀ k, eLpNorm (u (.inr k)) 1 phaseFrequencyMeasure ≤ L) →
    (∀ k, carrierRootNorm d (u (.inr k)) ≤ L*X) →
    (∀ k l, ‖C₀ k l‖ₑ + ‖C k l-C₀ k l‖ₑ ≤ L) →
    (∀ k l, eLpNorm (carrierRootMode 1 d (C₀ k l)) 1 phaseFrequencyMeasure ≤ L) →
    (∀ k l, carrierRootNorm d (⇑(C k l-C₀ k l)) ≤ L*X) →
    carrierRootNorm d F ≤ K*X ∧ carrierRootNorm d (cylinderCut n F) ≤ K*X := by
  classical
  obtain ⟨Kc,hKc,hConv⟩ := exists_carrierRootNorm_affine_convolution_le d
  obtain ⟨Kr,hKr,hRate⟩ := exists_carrierRootNorm_rateProduct_le d
  let N := (Fintype.card ReducedRate : ℝ≥0∞)
  let D := ∑ j : ReducedComponent, ∑ k : ReducedRate, ∑ l : ReducedRate,
    ‖(reducedQuadratic c 0 j k l : ℂ)‖ₑ
  let G₁ := ‖(auxFourierNormalization : ℂ)‖ₑ * (L*L)
  let G₂ := Kr * (L*L + L*L)
  let K := N*N*(D*G₂ + 2*(L*G₂) + Kc*(L*G₂+G₁*L))
  have hN : N < ∞ := ENNReal.natCast_lt_top _
  have hD : D < ∞ := by simp only [D,ENNReal.sum_lt_top,enorm_lt_top,implies_true]
  have hG₁ : G₁ < ∞ := ENNReal.mul_lt_top enorm_lt_top (ENNReal.mul_lt_top hL hL)
  have hG₂ : G₂ < ∞ := ENNReal.mul_lt_top hKr
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hL hL,ENNReal.mul_lt_top hL hL⟩)
  have hK : K < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top hN hN)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hD hG₂,
      ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top hL hG₂)⟩,
      ENNReal.mul_lt_top hKc (ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top hL hG₂,ENNReal.mul_lt_top hG₁ hL⟩)⟩)
  refine ⟨K,hK,?_⟩
  intro s n a u j X A C C₀ R F hCut hLow hHigh hC₀ hC₁ hCΔ
  have hFlat (k l : ReducedRate) : ‖(reducedQuadratic c 0 j k l : ℂ)‖ₑ ≤ D := by
    refine (Finset.single_le_sum (f := fun l => ‖(reducedQuadratic c 0 j k l : ℂ)‖ₑ)
      (fun _ _ => zero_le) (Finset.mem_univ l)).trans ?_
    exact (Finset.single_le_sum
      (f := fun k => ∑ l : ReducedRate, ‖(reducedQuadratic c 0 j k l : ℂ)‖ₑ)
      (fun _ _ => zero_le) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun j : ReducedComponent => ∑ k : ReducedRate, ∑ l : ReducedRate,
        ‖(reducedQuadratic c 0 j k l : ℂ)‖ₑ) (fun _ _ => zero_le) (Finset.mem_univ j))
  have hLowR (k l : ReducedRate) : eLpNorm (R k l) 1 phaseFrequencyMeasure ≤ G₁ :=
    (eLpNorm_cylinderRateProduct_one_le s n u k l hCut).trans
      (mul_le_mul' le_rfl (mul_le_mul' (hLow k) (hLow l)))
  have hMem (k : ReducedRate) : MemLp (⇑(u (.inr k))) 1 phaseFrequencyMeasure := by
    exact (hLow k).trans_lt hL
  have hHighR (k l : ReducedRate) : carrierRootNorm d (R k l) ≤ G₂*X := by
    refine (hRate s n (u (.inr k)) (u (.inr l)) (hCut k) (hCut l) (hMem k) (hMem l)).trans ?_
    refine (mul_le_mul' le_rfl (add_le_add (mul_le_mul' (hLow k) (hHigh l))
      (mul_le_mul' (hLow l) (hHigh k)))).trans_eq ?_
    simp only [G₂, add_mul, mul_assoc]
  exact ⟨carrierRootNorm_affine_linear_row_le d C C₀ R _ D L L G₁ G₂ Kc X
    hConv hFlat hC₀ hC₁ hCΔ hLowR hHighR,
    (carrierRootNorm_cut_le d n F).trans (carrierRootNorm_affine_linear_row_le d C C₀ R _ D L L G₁ G₂ Kc X
      hConv hFlat hC₀ hC₁ hCΔ hLowR hHighR)⟩

end QG.Scalar.Geometry.AuxiliaryPrice
