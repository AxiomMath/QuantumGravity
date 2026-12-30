import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedSplitGradient

/-! Bounds for the augmented inputs on the same compatible orbit.
Only the developed difference uses cylindrical L². -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierRescaledNorm_order_mono_density from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanUniformForcing

theorem exists_reached_liftedCoefficientInputs_split_prices {m : ℕ} (hm : 2 ≤ m) :
    ∃ K : ℝ≥0∞, K < ∞ ∧
    ∀ {ε : ℝ}, 0 < ε → ∀ (s n : ℕ) (Q : ℝ) (i : Axis)
      (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState)
      (g : ReducedComponent → CylinderL2) {E E₀ : ℝ} {F : ℝ≥0∞},
    0 ≤ E → 0 ≤ E₀ →
    let Z := configurationSources s n a u
    let N (v : CylinderL2) := carrierRescaledNorm ε m (fun l ξ => v (l,ξ))
    let H := carrierReachedConfigurationHigh ε m n u
    let D := ENNReal.ofReal (H+E+E₀)
    (∀ k l, (fun ξ => g k (l,ξ)) =ᵐ[volume] phaseModeDerivative Q i (sourceDensity s (a k)) l) →
    (∀ k, u (.inr (i.succ,k)) = cylinderCut n (g k) + cylinderCutDerivative Q n i (u (.inl k))) →
    (∀ k, N (u (.inr (i.succ,k))) ≤ ENNReal.ofReal E) →
    (∀ k, N (cylinderCut n (g k)) ≤ ENNReal.ofReal E₀) →
    (∀ k, modeSourceNorm (2*m) 1 (liftedCoefficientInputs s Q i a k) ≤ F) →
    (∀ k, carrierRescaledNorm ε m (liftedCoefficientInputs s Q i Z k -
      liftedCoefficientInputs s Q i a k) ≤ D) ∧
    (∀ k, modeSourceNorm 0 1 (liftedCoefficientInputs s Q i Z k) ≤
      F + K * ENNReal.ofReal (ε ^ (-3/2 : ℝ))*D) := by
  obtain ⟨K,hK,hL1⟩ := exists_cylinderRescaledL1_bound
  refine ⟨K,hK,?_⟩
  intro ε hε s n Q i a u g E E₀ F hE hE₀ Z N H D hg hCompat hRate hRate₀ h₀
  have hNonneg : 0 ≤ H := norm_nonneg _
  have hD (k : Bool × ReducedComponent) :
      carrierRescaledNorm ε m (liftedCoefficientInputs s Q i Z k -
        liftedCoefficientInputs s Q i a k) ≤ D := by
    rcases k with ⟨k,j⟩
    cases k
    · exact (carrierRescaledNorm_reached_source_sub_entrance ε m s n a u j).trans
        (ENNReal.ofReal_le_ofReal (by linarith))
    · refine (carrierRescaledNorm_reached_gradient_sub_entrance_le ε m s n Q a u i j (g j)
        (hg j) (hCompat j)).trans ((add_le_add (hRate j) (hRate₀ j)).trans ?_)
      rw [← ENNReal.ofReal_add hE hE₀]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨hD,?_⟩
  intro k
  let f := liftedCoefficientInputs s Q i Z k
  let b := liftedCoefficientInputs s Q i a k
  have hMeas (X : ReducedComponent → HarmonicLp 1) (k : Bool × ReducedComponent) (l : ℤ) :
      Measurable (liftedCoefficientInputs s Q i X k l) := by
    rcases k with ⟨k,j⟩
    cases k
    · exact sourceDensity_measurable s (X j) l
    · exact phaseModeDerivative_measurable Q i (sourceDensity_measurable s (X j)) l
  have hDiff (l : ℤ) : Measurable ((f-b) l) := (hMeas Z k l).sub (hMeas a k l)
  have hb := (modeSourceNorm_order_mono (Nat.zero_le (2*m)) 1 b).trans (h₀ k)
  have hf := (hL1 hε hDiff).trans (mul_le_mul' le_rfl
    ((carrierRescaledNorm_order_mono_density ε hm hDiff).trans (hD k)))
  change modeSourceNorm 0 1 f ≤ _
  conv_lhs => rw [show f = b + (f-b) by abel]
  exact (modeSourceNorm_add_le 0 le_rfl _ _).trans (add_le_add hb hf)

end QG.Scalar.Geometry.AuxiliaryPrice
