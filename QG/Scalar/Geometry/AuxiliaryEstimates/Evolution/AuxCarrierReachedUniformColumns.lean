import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicColumns
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialCharacteristicExistence

/-! Reached longitudinal columns with a coarse intermediate rate price.
The actual characteristic coefficient costs only the square of this price
after it is multiplied by the second column. -/

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal Interval

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 4500
set_option maxHeartbeats 4500000

/-- A signed bound for the actual reached longitudinal columns after any
compatible commuting cutoff operator. The output constant is independent of
the coarse envelope coefficient (L) provided (L^2 μ ≤ 1). -/
theorem exists_reached_uniformCharacteristic_columns_le :
    ∃ δ K J : ℝ, 0 < δ ∧ 0 ≤ K ∧ 0 ≤ J ∧
    ∀ (s n : ℕ), 1 ≤ s → ∀ (Q : ℝ), 0 < Q →
    ∀ (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState)
      (g₀ : ReducedComponent → CylinderL2) (j : ReducedComponent)
      (D : CylinderL2 →L[ℂ] CylinderL2) (v' : ℝ → CylinderL2)
      (R : ℝ → Space3 × ℝ → ℝ) (x : Space3) (θ : ℝ)
      {t T μ L C₀ C₁ : ℝ},
    |t| ≤ T → 0 ≤ μ → 0 ≤ L → L ^ 2 * μ ≤ 1 → 0 ≤ C₀ → 0 ≤ C₁ →
    ContinuousOn u (uIcc 0 t) →
    (∀ v : CylinderL2, D (cylinderCutDerivative Q n 2 v) = cylinderCutDerivative Q n 2 (D v)) →
    (∀ τ ∈ uIcc 0 t, ∀ k : ReducedComponent,
      HasDerivWithinAt (fun y => u y (.inl k)) (u τ (.inr (0,k))) (uIcc 0 t) τ ∧
      u τ (.inr (((2 : Axis).succ),k)) = cylinderCut n (g₀ k) + cylinderCutDerivative Q n 2 (u τ (.inl k))) →
    (∀ τ ∈ uIcc 0 t, HasDerivWithinAt (fun y => u y (.inr (0,j))) (v' τ) (uIcc 0 t) τ) →
    let z τ (p : Space3 × ℝ) k :=
      realEnvelopeMode (sourceDensity s (configurationSources s n a (u τ) k)) p
    let W τ k (p : Space3 × ℝ) := (cylinderCutReadout n 0 p.2 p.1 (u τ (.inr k))).re
    let Tail (p : Space3 × ℝ) k :=
      realEnvelopeMode (phaseModeDerivative Q 2 (sourceDensity s (a k))) p -
        (cylinderCutReadout n 0 p.2 p.1 (g₀ k)).re
    let v τ := D (u τ (.inr (0,j)))
    let g τ := D (u τ (.inr (((2 : Axis).succ),j)))
    let L₃ := cylinderCutDerivative Q n 2
    (∀ p, ‖Tail p‖ ≤ L * μ) →
    (∀ τ ∈ uIcc 0 t, ∀ p, ‖z τ p‖ < δ ∧ (∀ k, |W τ k p| ≤ L * μ) ∧
      |(cylinderCutReadout n 0 p.2 p.1 (g τ)).re| ≤ L * μ) →
    (∀ τ ∈ uIcc 0 t, ∀ p,
      (cylinderCutReadout n 0 p.2 p.1 (D (v' τ))).re =
        reducedLongitudinalVelocityCoeff (z τ p) * (cylinderCutReadout n 0 p.2 p.1 (L₃ (v τ))).re +
        reducedLongitudinalGradientCoeff (z τ p) * (cylinderCutReadout n 0 p.2 p.1 (L₃ (g τ))).re +
        R τ p) →
    (∀ τ ∈ uIcc 0 t, ∀ p, |R τ p| ≤ C₁ * μ) →
    (∀ p : Space3 × ℝ, |(cylinderCutReadout n 0 p.2 p.1 (v 0)).re| ≤ C₀ * μ ∧
      |(cylinderCutReadout n 0 p.2 p.1 (g 0)).re| ≤ C₀ * μ) →
    let U := ((1 + K) * C₀ + (C₁ + J) * T) * μ
    |(cylinderCutReadout n 0 θ x (v t)).re| ≤ (1 + 2 * K) * U ∧
      |(cylinderCutReadout n 0 θ x (g t)).re| ≤ 2 * U := by
  classical
  obtain ⟨δ₀,K,hδ₀,hK,hCoeff⟩ := exists_reducedLongitudinalCoefficient_prices
  obtain ⟨δ₁,hδ₁,hPaths⟩ := exists_reached_spatialCharacteristics
  let J := K * (1 + K * (1 + 1))
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  refine ⟨min δ₀ δ₁,K,J,lt_min hδ₀ hδ₁,hK,hJ,?_⟩
  intro s n hs Q hQ a u g₀ j D v' R x θ t T μ L C₀ C₁ ht hμ hL hScale hC₀ hC₁ hu hComm
    hFlow hVel z W Tail v g L₃ hTail hCap hEquation hR hEntry U
  have ha₁ k : modeSourceNorm 1 1 (sourceDensity s (a k)) < (⊤ : ℝ≥0∞) :=
    ((modeSourceNorm_order_mono hs 1 (sourceDensity s (a k))).trans_eq
      (modeSourceNorm_sourceDensity s (a k))).trans_lt enorm_lt_top
  have hComp τ hτ k := (hFlow τ hτ k).2
  let Λ : NNReal := ⟨L * μ + L * μ, by positivity⟩
  have hNorm τ hτ p b : ‖fun k : ReducedComponent => W τ (b,k) p‖ ≤ L * μ :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg hL hμ)).mpr (fun k => (hCap τ hτ p).2.1 (b,k))
  obtain ⟨γ,hEnd,hγ⟩ := hPaths s n Q θ x a u g₀ (L := Λ) ha₁ hu hComp
    (fun τ hτ φ y => (hCap τ hτ (y,φ)).1.trans_le (min_le_right _ _))
    (fun τ hτ φ y => (norm_add_le (fun k => W τ (((2 : Axis).succ),k) (y,φ)) (Tail (y,φ))).trans
      (add_le_add (hNorm τ hτ (y,φ) ((2 : Axis).succ)) (hTail (y,φ))))
  let p σ τ := (x + γ σ τ • axis 2, θ + Q * γ σ τ)
  have hPrice τ hτ q := hCoeff (z τ q) ((hCap τ hτ q).1.trans_le (min_le_left _ _))
  have hb σ τ (hτ : τ ∈ uIcc 0 t) : ∃ d,
      HasDerivWithinAt (fun r => reducedLongitudinalEigenvalue σ (z r (p σ r)) -
        reducedLongitudinalVelocityCoeff (z r (p σ r))) d (uIcc 0 t) τ ∧ |d| ≤ J * (L * μ) := by
    let q := p σ τ
    have hdz := hasDerivWithinAt_reachedConfiguration_liftedPath s n Q θ x a u g₀ ha₁
      (fun k => (hFlow τ hτ k).1) (hComp τ hτ) (hγ σ τ hτ)
    have hP := (hPrice τ hτ q).2.2.1 σ
    exact hasDerivWithinAt_reducedLongitudinalRowCoeff_le σ (fun r => z r (p σ r))
      (uIcc 0 t) τ (fun k => W τ (0,k) q) (fun k => W τ (((2 : Axis).succ),k) q) (Tail q)
      (mul_nonneg hL hμ) zero_le_one hK hdz
      (by simpa only [one_mul] using hNorm τ hτ q 0)
      (by simpa only [one_mul] using hNorm τ hτ q ((2 : Axis).succ))
      (hTail q) (by
        change |-reducedLongitudinalEigenvalue σ (z τ q)| ≤ K
        rw [abs_neg]
        exact ((hPrice τ hτ q).2.1 σ).1)
      (hP.2.2.differentiableAt (by decide)) hP.2.1
  choose β hβ hβb using hb
  let β' σ τ := if hτ : τ ∈ uIcc 0 t then β σ τ hτ else 0
  have hDg τ (hτ : τ ∈ uIcc 0 t) : HasDerivWithinAt g (L₃ (v τ)) (uIcc 0 t) τ := by
    have hZ := ((L₃.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt τ (hFlow τ hτ j).1).const_add
      (cylinderCut n (g₀ j))
    have hDz := (D.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hZ
    have h := hDz.congr (fun r hr => congrArg D (hComp r hr j)) (congrArg D (hComp τ hτ j))
    change HasDerivWithinAt g (D (L₃ (u τ (.inr (0,j))))) (uIcc 0 t) τ at h
    rw [hComm] at h
    exact h
  have hP : (L * μ) * (L * μ) ≤ μ := by
    calc
      _ = (L ^ 2 * μ) * μ := by ring
      _ ≤ 1 * μ := mul_le_mul_of_nonneg_right hScale hμ
      _ = _ := one_mul _
  refine abs_cutoffCharacteristic_columns_le n Q θ x v g (fun τ => D (v' τ)) z R γ β'
    hμ hQ.le (add_nonneg hC₁ hJ) hK ht (hPrice t right_mem_uIcc (x,θ)).1
    ((hPrice t right_mem_uIcc (x,θ)).2.2.1 true).1 hEnd
    (fun τ hτ => (D.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt τ (hVel τ hτ))
    hDg hEquation (fun σ τ hτ => (by norm_num : (0 : ℝ) ≤ 1/2).trans (hPrice τ hτ (p σ τ)).1)
    hγ (fun σ τ hτ => by simpa only [β',dite_eq_left hτ] using hβ σ τ hτ) ?_ ?_
  · intro σ τ hτ
    let q := p σ τ
    rw [add_mul]
    refine (abs_add_le _ _).trans (add_le_add (hR τ hτ q) ?_)
    rw [abs_mul]
    have hβ' : |β' σ τ| ≤ J * (L * μ) := by simpa only [β',dite_eq_left hτ] using hβb σ τ hτ
    calc
      _ ≤ J * (L * μ) * (L * μ) :=
        mul_le_mul hβ' (hCap τ hτ q).2.2 (abs_nonneg _) (by positivity)
      _ = J * ((L * μ) * (L * μ)) := by ring
      _ ≤ J * μ := mul_le_mul_of_nonneg_left hP hJ
  · intro σ
    let q := p σ 0
    unfold reducedLongitudinalRow
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add (hEntry q).1 (mul_le_mul ((hPrice 0 left_mem_uIcc q).2.2.1 σ).1
      (hEntry q).2 (abs_nonneg _) hK)).trans_eq (by ring)

end QG.Scalar.Geometry.AuxiliaryPrice
