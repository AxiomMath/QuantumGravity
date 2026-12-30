import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierTaylorDifferenceL2
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCarrierFullMatrix
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderRelativeForcing
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedCoefficientReadout

/-! Ordinary cylindrical L² prices for the quadratic lower-order forcing
on two attained carrier states. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private modeL2 modeL2_normalizedModeProduct_sub_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierTaylorDifferenceL2
open private cylinder_ae_of_mode from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout
open private eLpNorm_cylinderMode_L1_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

private abbrev cylinderMode (v : CylinderL2) : ModeDensity := fun l ξ => v (l,ξ)

private theorem cylinderMode_measurable (v : CylinderL2) (l : ℤ) : Measurable (cylinderMode v l) :=
  (Lp.stronglyMeasurable v).measurable.comp (measurable_const.prodMk measurable_id)

private theorem modeL2_cylinderMode_sub (u v : CylinderL2) :
    modeL2 (cylinderMode u - cylinderMode v) = ‖u-v‖ₑ :=
  (eLpNorm_congr_ae (Lp.coeFn_sub u v).symm).trans (Lp.enorm_def (u-v)).symm

/-- The quadratic expression uses the same two rate densities at each
cutoff. Its difference is a sum of two Young terms, with one rate
difference measured in cylindrical L². -/
theorem enorm_cylinderRateProduct_sub_le (s n m : ℕ) (u v : CylinderReducedState)
    (k l : ReducedRate) (hu : ∀ j, cylinderCut n (u (.inr j)) = u (.inr j))
    (hv : ∀ j, cylinderCut m (v (.inr j)) = v (.inr j))
    (hU : ∀ j, eLpNorm (⇑(u (.inr j))) 1 phaseFrequencyMeasure < ∞)
    (hV : ∀ j, eLpNorm (⇑(v (.inr j))) 1 phaseFrequencyMeasure < ∞) :
    let T := accelerationToCylinder s (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))
    let S := accelerationToCylinder s (rateProductL2 s (sourceRate s m v k) (sourceRate s m v l))
    ‖T-S‖ₑ ≤ ‖(auxFourierNormalization : ℂ)‖ₑ *
      (eLpNorm (⇑(u (.inr k))) 1 phaseFrequencyMeasure * ‖u (.inr l)-v (.inr l)‖ₑ +
        ‖u (.inr k)-v (.inr k)‖ₑ * eLpNorm (⇑(v (.inr l))) 1 phaseFrequencyMeasure) := by
  intro T S
  let U (j : ReducedRate) := intersectionDensity s (sourceRate s n u j)
  let V (j : ReducedRate) := intersectionDensity s (sourceRate s m v j)
  have hUae (j : ReducedRate) (a : ℤ) : U j a =ᵐ[volume] cylinderMode (u (.inr j)) a := by
    simpa only [U, sourceRate, cylinderMode, hu j] using cylinderCutToRate_density s n (u (.inr j)) a
  have hVae (j : ReducedRate) (a : ℤ) : V j a =ᵐ[volume] cylinderMode (v (.inr j)) a := by
    simpa only [V, sourceRate, cylinderMode, hv j] using cylinderCutToRate_density s m (v (.inr j)) a
  have hF (j : ReducedRate) : modeSourceNorm 0 1 (U j) < ∞ := by
    rw [modeSourceNorm_congr_ae (hUae j), ← eLpNorm_cylinderMode_L1_eq _ (cylinderMode_measurable _)]
    exact hU j
  have hG (j : ReducedRate) : modeSourceNorm 0 1 (V j) < ∞ := by
    rw [modeSourceNorm_congr_ae (hVae j), ← eLpNorm_cylinderMode_L1_eq _ (cylinderMode_measurable _)]
    exact hV j
  have hUm (j a) : Measurable (U j a) := intersectionDensity_measurable s _ a
  have hVm (j a) : Measurable (V j a) := intersectionDensity_measurable s _ a
  have hD (j : ReducedRate) : modeL2 (U j - V j) = ‖u (.inr j)-v (.inr j)‖ₑ := by
    have hMeas (a : ℤ) : Measurable ((U j - V j) a) := (hUm j a).sub (hVm j a)
    have hMeas' (a : ℤ) : Measurable ((cylinderMode (u (.inr j)) - cylinderMode (v (.inr j))) a) :=
      (cylinderMode_measurable _ a).sub (cylinderMode_measurable _ a)
    have hEq : modeL2 (U j - V j) = modeL2 (cylinderMode (u (.inr j)) - cylinderMode (v (.inr j))) :=
      eLpNorm_congr_ae (cylinder_ae_of_mode hMeas hMeas' (fun a => (hUae j a).sub (hVae j a)))
    exact hEq.trans (modeL2_cylinderMode_sub ..)
  have hTa : ⇑T =ᵐ[phaseFrequencyMeasure] fun p =>
      normalizedModeProduct (U k) (U l) p.1 p.2 := by
    exact (accelerationToCylinder_ae s _).trans (cylinder_ae_of_mode
      (intersectionDensity_measurable s _) (normalizedModeProduct_measurable (hUm k) (hUm l))
      (rateProductL2_density s _ _))
  have hSa : ⇑S =ᵐ[phaseFrequencyMeasure] fun p =>
      normalizedModeProduct (V k) (V l) p.1 p.2 := by
    exact (accelerationToCylinder_ae s _).trans (cylinder_ae_of_mode
      (intersectionDensity_measurable s _) (normalizedModeProduct_measurable (hVm k) (hVm l))
      (rateProductL2_density s _ _))
  have hEval : ⇑(T-S) =ᵐ[phaseFrequencyMeasure] fun p =>
      (normalizedModeProduct (U k) (U l) - normalizedModeProduct (V k) (V l)) p.1 p.2 :=
    (Lp.coeFn_sub T S).trans (hTa.sub hSa)
  rw [Lp.enorm_def, eLpNorm_congr_ae hEval]
  have h := modeL2_normalizedModeProduct_sub_le (hUm k) (hUm l) (hVm k) (hVm l)
    (hF k) (hF l) (hG k) (hG l) ((hD k).trans_lt enorm_lt_top) ((hD l).trans_lt enorm_lt_top)
  rw [hD k, hD l, modeSourceNorm_congr_ae (hUae k), modeSourceNorm_congr_ae (hVae l),
    ← eLpNorm_cylinderMode_L1_eq _ (cylinderMode_measurable _),
    ← eLpNorm_cylinderMode_L1_eq _ (cylinderMode_measurable _)] at h
  exact h

/-- A difference of quadratic terms with a nonconstant coefficient uses
the left Young price for the rate difference and the right Young price
for the coefficient difference. -/
theorem enorm_cylinderQuadraticTerm_sub_le (a : ℂ) (A B : CylinderL1) (u v : CylinderL2) :
    ‖(a • u + cylinderConvolution A u) - (a • v + cylinderConvolution B v)‖ₑ ≤
      (‖a‖ₑ + ‖A‖ₑ) * ‖u-v‖ₑ +
        eLpNorm (⇑(A-B)) 2 phaseFrequencyMeasure * eLpNorm (⇑v) 1 phaseFrequencyMeasure := by
  have h : (a • u + cylinderConvolution A u) - (a • v + cylinderConvolution B v) =
      (a • (u-v) + cylinderConvolution A (u-v)) + cylinderConvolution (A-B) v := by
    simp only [map_sub, sub_apply, smul_sub]
    abel
  rw [h, add_mul]
  have hc : ‖cylinderConvolution A (u-v)‖ₑ ≤ ‖A‖ₑ * ‖u-v‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    exact ((cylinderConvolution A).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (cylinderConvolution_norm_le A) (norm_nonneg _))
  have ha : ‖a • (u-v)‖ₑ ≤ ‖a‖ₑ * ‖u-v‖ₑ := enorm_smul_le
  exact (enorm_add_le _ _).trans (add_le_add ((enorm_add_le _ _).trans (add_le_add ha hc))
    (enorm_cylinderConvolution_le_right _ _))

/-- The full forcing obtained from the actual reduced equations has one
ordinary (L^2) Lipschitz constant from the rate and coefficient prices.
Here the positive powers of the finite rate count come from its two
original tensor contraction indices. -/
theorem enorm_cylinderCarrierFullForcing_sub_le {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) (s n m : ℕ) (a : ReducedComponent → HarmonicLp 1)
    (u v : CylinderReducedState)
    (hu : ∀ k, cylinderCut n (u (.inr k)) = u (.inr k))
    (hv : ∀ k, cylinderCut m (v (.inr k)) = v (.inr k))
    {B G C J K : ℝ≥0∞} (hB : B < ∞)
    (hU : ∀ k, eLpNorm (⇑(u (.inr k))) 1 phaseFrequencyMeasure ≤ B)
    (hV : ∀ k, eLpNorm (⇑(v (.inr k))) 1 phaseFrequencyMeasure ≤ B)
    (hFlat : ∀ j k l, ‖(reducedQuadratic c 0 j k l : ℂ)‖ₑ ≤ G)
    (hCoeff : ∀ j k l, ‖cylinderUndividedCoefficient P M s
      (configurationSources s n a u) (some (.inr (j,k,l)))‖ₑ ≤ C)
    (hDiff : ∀ j k l,
      eLpNorm (⇑(cylinderUndividedCoefficient P M s (configurationSources s n a u) (some (.inr (j,k,l))) -
        cylinderUndividedCoefficient P M s (configurationSources s m a v) (some (.inr (j,k,l)))))
        2 phaseFrequencyMeasure ≤ K * ‖u-v‖ₑ)
    (hProduct : ∀ k l, eLpNorm (⇑(accelerationToCylinder s
      (rateProductL2 s (sourceRate s m v k) (sourceRate s m v l)))) 1 phaseFrequencyMeasure ≤ J)
    (j : ReducedState) :
    ‖cylinderCarrierFullForcing P M s n a u j - cylinderCarrierFullForcing P M s m a v j‖ₑ ≤
      (1 + (Fintype.card ReducedRate : ℝ≥0∞)^2 *
        ((G+C) * (‖(auxFourierNormalization : ℂ)‖ₑ * (2*B)) + K*J)) * ‖u-v‖ₑ := by
  let D := ‖u-v‖ₑ
  let N := (Fintype.card ReducedRate : ℝ≥0∞)
  let L := (G+C) * (‖(auxFourierNormalization : ℂ)‖ₑ * (2*B)) + K*J
  have hD (k : ReducedState) : ‖u k - v k‖ₑ ≤ D := by
    change ‖u k - v k‖ₑ ≤ ‖u-v‖ₑ
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_le_pi_norm (u-v) k)
  cases j with
  | inl j =>
    calc
      _ ≤ D := hD (.inr (0,j))
      _ ≤ _ := by
        change D ≤ (1 + N^2 * L) * D
        exact le_mul_of_one_le_left bot_le (le_add_of_nonneg_right bot_le)
  | inr j =>
    rcases j with ⟨b,j⟩
    by_cases hb : b = 0
    · let T (k l : ReducedRate) := accelerationToCylinder s
        (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))
      let S (k l : ReducedRate) := accelerationToCylinder s
        (rateProductL2 s (sourceRate s m v k) (sourceRate s m v l))
      let A (k l : ReducedRate) := cylinderUndividedCoefficient P M s (configurationSources s n a u)
        (some (.inr (j,k,l)))
      let E (k l : ReducedRate) := cylinderUndividedCoefficient P M s (configurationSources s m a v)
        (some (.inr (j,k,l)))
      let X (k l : ReducedRate) := (reducedQuadratic c 0 j k l : ℂ) • T k l + cylinderConvolution (A k l) (T k l)
      let Y (k l : ReducedRate) := (reducedQuadratic c 0 j k l : ℂ) • S k l + cylinderConvolution (E k l) (S k l)
      have hT k l : ‖T k l - S k l‖ₑ ≤
          (‖(auxFourierNormalization : ℂ)‖ₑ * (2*B)) * D := by
        have h := enorm_cylinderRateProduct_sub_le s n m u v k l hu hv
          (fun k => (hU k).trans_lt hB) (fun k => (hV k).trans_lt hB)
        refine h.trans (mul_le_mul' le_rfl
          (add_le_add (mul_le_mul' (hU k) (hD (.inr l))) (mul_le_mul' (hD (.inr k)) (hV l)))) |>.trans_eq ?_
        ring
      have hXY k l : ‖X k l - Y k l‖ₑ ≤ L * D := by
        have h := enorm_cylinderQuadraticTerm_sub_le (reducedQuadratic c 0 j k l : ℂ) (A k l) (E k l) (T k l) (S k l)
        have h' := h.trans (add_le_add (mul_le_mul' (add_le_add (hFlat j k l) (hCoeff j k l)) (hT k l))
          (mul_le_mul' (hDiff j k l) (hProduct k l)))
        exact h'.trans_eq (by dsimp only [L]; ring)
      have hSum : ‖∑ k, ∑ l, (X k l - Y k l)‖ₑ ≤ N^2 * (L * D) := by
        calc
          _ ≤ ∑ k : ReducedRate, ∑ l : ReducedRate, L * D := (enorm_sum_le _ _).trans
            (Finset.sum_le_sum fun k _ => (enorm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hXY k l))
          _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]; ring
      simp only [cylinderCarrierFullForcing, hb, ↓reduceIte]
      change ‖(∑ k, ∑ l, X k l) - (∑ k, ∑ l, Y k l)‖ₑ ≤ (1+N^2*L)*D
      simp only [← Finset.sum_sub_distrib]
      exact hSum.trans (by
        rw [← mul_assoc (N^2)]
        exact mul_le_mul' (le_add_of_nonneg_left bot_le) le_rfl)
    · simp [cylinderCarrierFullForcing, hb]

/-- The uncompressed quadratic rate product also has a uniform Fourier
(L^1) price. This is the norm used when it multiplies a coefficient
difference. -/
theorem eLpNorm_cylinderRateProduct_one_le (s n : ℕ) (u : CylinderReducedState)
    (k l : ReducedRate) (hu : ∀ j, cylinderCut n (u (.inr j)) = u (.inr j)) :
    eLpNorm (⇑(accelerationToCylinder s (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))))
      1 phaseFrequencyMeasure ≤ ‖(auxFourierNormalization : ℂ)‖ₑ *
        (eLpNorm (⇑(u (.inr k))) 1 phaseFrequencyMeasure * eLpNorm (⇑(u (.inr l))) 1 phaseFrequencyMeasure) := by
  let U (j : ReducedRate) := intersectionDensity s (sourceRate s n u j)
  let F := normalizedModeProduct (U k) (U l)
  have hUae (j : ReducedRate) (a : ℤ) : U j a =ᵐ[volume] cylinderMode (u (.inr j)) a := by
    simpa only [U, sourceRate, cylinderMode, hu j] using cylinderCutToRate_density s n (u (.inr j)) a
  have hUm (j a) : Measurable (U j a) := intersectionDensity_measurable s _ a
  have hn (j : ReducedRate) :
      modeSourceNorm 0 1 (U j) = eLpNorm (⇑(u (.inr j))) 1 phaseFrequencyMeasure :=
    (modeSourceNorm_congr_ae (hUae j)).trans
      (eLpNorm_cylinderMode_L1_eq _ (cylinderMode_measurable _)).symm
  have he : ⇑(accelerationToCylinder s (rateProductL2 s (sourceRate s n u k) (sourceRate s n u l))) =ᵐ[phaseFrequencyMeasure]
      fun p => F p.1 p.2 :=
    (accelerationToCylinder_ae s _).trans (cylinder_ae_of_mode
      (intersectionDensity_measurable s _) (normalizedModeProduct_measurable (hUm k) (hUm l))
      (rateProductL2_density s _ _))
  rw [eLpNorm_congr_ae he, eLpNorm_cylinderMode_L1_eq _ (normalizedModeProduct_measurable (hUm k) (hUm l)),
    ← hn k, ← hn l]
  have h := normalizedModeYoung_L1 0 (hUm k) (hUm l)
  simpa only [normalizedProductConstant, pow_zero, ENNReal.ofReal_one, mul_one] using h

end QG.Scalar.Geometry.AuxiliaryPrice
