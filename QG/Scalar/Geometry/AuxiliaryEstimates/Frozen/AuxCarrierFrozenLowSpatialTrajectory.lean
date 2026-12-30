import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenLowCompatibility
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedSpatialRows
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialCharacteristicExistence
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialPrincipalPrices
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialTrajectoryBudget
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierOrderTenCompressedMean
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealSymmetricFlow

/-! Spatial-rate inequality on the real reached compressed trajectory
from the actual pointwise configuration, source, and cutoff prices. -/

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.Canonical
open scoped ContDiff ENNReal Interval

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 3500
set_option maxHeartbeats 5000000

/-- The two characteristics on the actual reached orbit supply the
spatial inequality used by the signed coupled phase-mean bound. The
local prices are expressed on the original pointwise reduced source and
the full compression defect. -/
theorem exists_reached_spatialRate_signed_budget_of_frozen_prices {c : Constants}
    (P : ReducedTaylorData c) (M : ReducedMassTaylor) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
    ∀ (s n : ℕ), 1 ≤ s → ∀ (Q : ℝ), 0 < Q →
    ∀ (a : ReducedComponent → HarmonicLp 1) (u : ℝ → CylinderReducedState)
      (g₀ : Axis → ReducedComponent → CylinderL2)
      {t T μ L G A D C₀ C₁ : ℝ},
    |t| ≤ T → 0 ≤ T → 0 ≤ μ → 0 ≤ L → L * μ ≤ 1 →
    0 ≤ G → 0 ≤ A → 0 ≤ D → 0 ≤ C₀ → 0 ≤ C₁ →
    (∀ j, ModeConjugateSymmetric (sourceDensity s (a j))) →
    (∀ b j l, (fun ξ => g₀ b j (l,ξ)) =ᵐ[volume] phaseModeDerivative Q b (sourceDensity s (a j)) l) →
    ContinuousOn u (uIcc 0 t) →
    let Z τ := configurationSources s n a (u τ)
    let z τ (p : Space3 × ℝ) j := realEnvelopeMode (sourceDensity s (Z τ j)) p
    let w τ (p : Space3 × ℝ) k := (cylinderCutReadout n 0 p.2 p.1 (u τ (.inr k))).re
    let m τ j (p : Space3 × ℝ) b k :=
      (cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative Q n b (u τ (.inr (k,j))))).re
    let R τ j p := reducedLongitudinalSource c (z τ p) j (w τ p) (m τ j p)
    let E τ j := realEnvelopeMode (fun l ξ =>
      (cylinderCompressedField P M s n Q a (u τ) (.inr (0,j)) -
        accelerationToCylinder s (cylinderReducedAcceleration P s n Q a (u τ) j)) (l,ξ))
    let Tail (p : Space3 × ℝ) j :=
      realEnvelopeMode (phaseModeDerivative Q 2 (sourceDensity s (a j))) p -
        (cylinderCutReadout n 0 p.2 p.1 (g₀ 2 j)).re
    let B τ := carrierReachedMeanRate n (u τ)
    (∀ τ ∈ uIcc 0 t, (u τ).FourierReal ∧ P.Fits s (Z τ) ∧ ‖cylinderMassSource M s (Z τ)‖ < 1 ∧
      (∀ j, HasDerivAt (fun y => u y (.inl j)) (u τ (.inr (0,j))) τ) ∧
      (∀ j, HasDerivAt (fun y => u y (.inr (0,j))) (cylinderCompressedField P M s n Q a (u τ) (.inr (0,j))) τ) ∧
      (∀ j, HasDerivAt (fun y => u y (.inr (((2 : Axis).succ),j)))
        (cylinderCutDerivative Q n 2 (u τ (.inr (0,j)))) τ) ∧
      (∀ b : Axis, ∀ j, u τ (.inr (b.succ,j)) =
        cylinderCut n (g₀ b j) + cylinderCutDerivative Q n b (u τ (.inl j)))) →
    (∀ p, ‖Tail p‖ ≤ μ) →
    (∀ τ ∈ uIcc 0 t, ∀ p, ‖z τ p‖ < δ ∧ (∀ k, |w τ p k| ≤ G * μ) ∧
      (∀ i, ‖envelopeLineD (z τ) p i‖ ≤ B τ + L * μ / Q) ∧
      ∀ j, DifferentiableAt ℝ (R τ j) p ∧ DifferentiableAt ℝ (E τ j) p ∧
        (∀ k, |m τ j p 2 k| ≤ G * Q * μ) ∧
        ∀ i, |envelopeLineD (R τ j) p i| ≤ A * μ ∧ |envelopeLineD (E τ j) p i| ≤ D * μ ∧
           |(cylinderCutReadout n 0 p.2 p.1
              (cylinderCutDerivative 0 n i (u τ (.inr (((2 : Axis).succ),j))))).re| ≤ L * μ) →
    (∀ (j : ReducedComponent) (i : Axis) (p : Space3 × ℝ) (k : Index),
      |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative 0 n i (u 0 (.inr (k,j))))).re| ≤ C₀ * μ) →
    (∀ (j : ReducedComponent) (b i : Axis) (p : Space3 × ℝ), b ≠ 2 →
      |(cylinderCutReadout n 0 p.2 p.1 (cylinderCutDerivative 0 n i (u t (.inr (b.succ,j))))).re| ≤ C₁ * μ) →
    let J := K * (G + K * (G + 1))
    let U := max K G
    let C := A + D + J + 2 * U ^ 2
    let F := max (1 + 2 * K) 2
    carrierReachedSpatialRate n (u t) ≤
      max (F * ((1 + K) * C₀ + C * T)) C₁ * μ +
        (F * (2 * U ^ 2)) * Q * μ * ∫ τ in Ι 0 t, B τ := by
  classical
  obtain ⟨δ₀,K₀,hδ₀,hK₀,hCoeff⟩ := exists_reducedLongitudinalCoefficient_prices
  obtain ⟨δ₁,K₁,hδ₁,hK₁,hPrincipal⟩ := exists_reducedLongitudinal_principal_spatialPrices
  obtain ⟨δ₂,hδ₂,hPaths⟩ := exists_reached_spatialCharacteristics
  refine ⟨min δ₀ (min δ₁ δ₂), max K₀ K₁, lt_min hδ₀ (lt_min hδ₁ hδ₂),
    hK₀.trans (le_max_left _ _), ?_⟩
  intro s n hs Q hQ a u g₀ t T μ L G A D C₀ C₁ ht hT hμ hL hLμ hG hA hD h₀ h₁
    ha hg hu Z z w m R E Tail B hTraj hTail hCap hEntry hTrans J U C F
  let K := max K₀ K₁
  have hK : 0 ≤ K := hK₀.trans (le_max_left _ _)
  have hK₀' : K₀ ≤ K := le_max_left _ _
  have hK₁' : K₁ ≤ K := le_max_right _ _
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hB₀ τ : 0 ≤ B τ := carrierReachedMeanRate_nonneg n (u τ)
  have hB : ContinuousOn B (uIcc 0 t) :=
    (continuous_carrierReachedMeanRate n).comp_continuousOn hu
  have ha₁ j : modeSourceNorm 1 1 (sourceDensity s (a j)) < (∞ : ℝ≥0∞) :=
    ((modeSourceNorm_order_mono hs 1 (sourceDensity s (a j))).trans_eq
      (modeSourceNorm_sourceDensity s (a j))).trans_lt enorm_lt_top
  have hCompAll τ hτ := (hTraj τ hτ).2.2.2.2.2.2
  have hComp τ hτ := hCompAll τ hτ 2
  have hTime τ hτ := (hTraj τ hτ).2.2.2.1
  have hVel τ hτ := (hTraj τ hτ).2.2.2.2.1
  have hGrad τ hτ := (hTraj τ hτ).2.2.2.2.2.1
  have hSmall₀ τ hτ p := (hCap τ hτ p).1.trans_le (min_le_left _ _)
  have hSmall₁ τ hτ p := (hCap τ hτ p).1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hSmall₂ τ hτ p := (hCap τ hτ p).1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hZ τ : ContDiff ℝ 1 (z τ) := contDiff_pi.mpr fun j =>
    contDiff_realEnvelopeMode 1 (sourceDensity_measurable s (Z τ j))
      (((modeSourceNorm_order_mono hs 1 (sourceDensity s (Z τ j))).trans_eq
        (modeSourceNorm_sourceDensity s (Z τ j))).trans_lt enorm_lt_top)
  have hGV τ hτ p : ‖fun j : ReducedComponent => w τ p (((2 : Axis).succ),j)‖ ≤ G * μ :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg hG hμ)).mpr fun j => (hCap τ hτ p).2.1 (((2 : Axis).succ),j)
  have hVT τ hτ p : ‖fun j : ReducedComponent => w τ p (0,j)‖ ≤ G * μ :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg hG hμ)).mpr fun j => (hCap τ hτ p).2.1 (0,j)
  have hEnergy := carrierReachedSpatialRate_le_of_signed_columns n (u t) B (t := t) hμ hQ.le
    (C₀ := (1+K)*C₀) (C₁ := C) (C₂ := 2 * U ^ 2) (K := K) (T := T) (L := C₁)
    (by positivity) hC (by positivity) hK hT (fun τ _ => hB₀ τ)
  refine hEnergy ?_ (fun j b i x θ hb => hTrans j b i (x,θ) hb)
  intro j i x θ
  let L₀ : NNReal := ⟨G * μ + μ, by positivity⟩
  obtain ⟨γ,hEnd,hγ⟩ := hPaths s n Q θ x a u (g₀ 2) (L := L₀) ha₁ hu hComp
    (fun τ hτ φ y => hSmall₂ τ hτ (y,φ))
    (fun τ hτ φ y => (norm_add_le (fun j => w τ (y,φ) (((2 : Axis).succ),j)) (Tail (y,φ))).trans
      (add_le_add (hGV τ hτ (y,φ)) (hTail (y,φ))))
  let p σ τ := (x + γ σ τ • axis 2, θ + Q * γ σ τ)
  let v τ := u τ (.inr (0,j))
  let g τ := u τ (.inr (((2 : Axis).succ),j))
  let D₀ := cylinderCutDerivative 0 n i
  let S τ q := (envelopeLineD (reducedLongitudinalVelocityCoeff ∘ z τ) q i * m τ j q 2 0 +
      envelopeLineD (reducedLongitudinalGradientCoeff ∘ z τ) q i * m τ j q 2 ((2 : Axis).succ)) +
      envelopeLineD (R τ j) q i + envelopeLineD (E τ j) q i
  have hPrice' τ hτ q := hCoeff (z τ q) (hSmall₀ τ hτ q)
  have hP' τ hτ q := hPrincipal (z τ) q i (hSmall₁ τ hτ q) ((hZ τ).differentiable one_ne_zero q)
  have hβ σ τ (hτ : τ ∈ uIcc 0 t) : ∃ d,
      HasDerivWithinAt (fun r => reducedLongitudinalEigenvalue σ (z r (p σ r)) -
        reducedLongitudinalVelocityCoeff (z r (p σ r))) d (uIcc 0 t) τ ∧ |d| ≤ J * μ := by
    let q := p σ τ
    let speed := reducedLongitudinalEigenvalue σ (z τ q)
    have hγ' : HasDerivWithinAt (γ σ) (-speed) (uIcc 0 t) τ := hγ σ τ hτ
    have hdz := hasDerivWithinAt_reachedConfiguration_liftedPath s n Q θ x a u (g₀ 2)
      ha₁ (fun k => (hTime τ hτ k).hasDerivWithinAt) (hComp τ hτ) hγ'
    have hβP := (hPrice' τ hτ q).2.2.1 σ
    exact hasDerivWithinAt_reducedLongitudinalRowCoeff_le σ (fun r => z r (p σ r))
      (uIcc 0 t) τ (fun k => w τ q (0,k)) (fun k => w τ q (((2 : Axis).succ),k)) (Tail q)
      hμ hG hK hdz (hVT τ hτ q) (hGV τ hτ q) (hTail q)
      (by simpa only [abs_neg,speed] using ((hPrice' τ hτ q).2.1 σ).1.trans hK₀')
      (hβP.2.2.differentiableAt (by decide)) (hβP.2.1.trans hK₀')
  choose β hβdiff hβb using hβ
  let β' σ τ := if hτ : τ ∈ uIcc 0 t then β σ τ hτ else 0
  have hdf σ τ (hτ : τ ∈ uIcc 0 t) :
      HasDerivWithinAt (fun r => reducedLongitudinalEigenvalue σ (z r (p σ r)) -
        reducedLongitudinalVelocityCoeff (z r (p σ r))) (β' σ τ) (uIcc 0 t) τ := by
    simpa only [β', dite_eq_left hτ] using hβdiff σ τ hτ
  have hSrc σ τ (hτ : τ ∈ uIcc 0 t) :
      |S τ (p σ τ) + β' σ τ * (cylinderCutReadout n 0 (p σ τ).2 (p σ τ).1 (D₀ (g τ))).re| ≤
        C * μ + 2 * U ^ 2 * Q * μ * B τ := by
    let q := p σ τ
    have hLocal := (hCap τ hτ q).2.2.2 j
    have hLocalI := hLocal.2.2.2 i
    have hP := hP' τ hτ q
    exact abs_reducedSpatialLongitudinal_inhomogeneity_le (z τ) q i (R τ j) (E τ j)
      hμ hQ hL hLμ hK hA hG hD hJ (hB₀ τ) hLocalI.1 hLocalI.2.1 ((hCap τ hτ q).2.2.1 i)
      (hP.1.2.trans (mul_le_mul_of_nonneg_right hK₁' (norm_nonneg _)))
      (hP.2.2.trans (mul_le_mul_of_nonneg_right hK₁' (norm_nonneg _)))
      (hLocal.2.2.1 0) (hLocal.2.2.1 ((2 : Axis).succ))
      (by simpa only [β', dite_eq_left hτ] using hβb σ τ hτ) hLocalI.2.2
  have hRow τ (hτ : τ ∈ uIcc 0 t) (q : Space3 × ℝ) :=
    hasDerivAt_cylinderCompressed_spatialVelocity_longitudinal P M s n Q q.2 q.1 i a u τ j
      (z τ) (w τ) (m τ j) (hVel τ hτ j) (hTraj τ hτ).2.1 (hTraj τ hτ).2.2.1
      (fun p k => reducedTaylor_readout_mem_eball_of_fits P s (Z τ) (hTraj τ hτ).2.1 0 p.2 p.1 k)
      (carrierReached_spatialLongitudinalRows_frozen s n (by omega) Q a (u τ) j (fun b => g₀ b j)
        ha (fun b => hg b j) (hTraj τ hτ).1 (fun b => hCompAll τ hτ b j)).1
      (by simpa only [w,realEnvelopeMode,cylinderCutReadout_apply] using
        (carrierReached_spatialLongitudinalRows_frozen s n (by omega) Q a (u τ) j (fun b => g₀ b j)
          ha (fun b => hg b j) (hTraj τ hτ).1 (fun b => hCompAll τ hτ b j)).2.1)
      (carrierReached_spatialLongitudinalRows_frozen s n (by omega) Q a (u τ) j (fun b => g₀ b j)
        ha (fun b => hg b j) (hTraj τ hτ).1 (fun b => hCompAll τ hτ b j)).2.2.1
      (carrierReached_spatialLongitudinalRows_frozen s n (by omega) Q a (u τ) j (fun b => g₀ b j)
        ha (fun b => hg b j) (hTraj τ hτ).1 (fun b => hCompAll τ hτ b j)).2.2.2
      (hP' τ hτ q).1.1 (hP' τ hτ q).2.1 ((hCap τ hτ q).2.2.2 j).1
      ((hCap τ hτ q).2.2.2 j).2.1
  have hEntryRow σ :
      |reducedLongitudinalRow σ (z 0 (p σ 0))
        (cylinderCutReadout n 0 (p σ 0).2 (p σ 0).1 (D₀ (v 0))).re
        (cylinderCutReadout n 0 (p σ 0).2 (p σ 0).1 (D₀ (g 0))).re| ≤ (1+K)*C₀*μ := by
    unfold reducedLongitudinalRow
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have hInit := (hPrice' 0 left_mem_uIcc (p σ 0)).2.2.1 σ
    exact (add_le_add (hEntry j i (p σ 0) 0) (mul_le_mul (hInit.1.trans hK₀')
      (hEntry j i (p σ 0) ((2 : Axis).succ)) (abs_nonneg _) hK)).trans_eq (by ring)
  exact abs_cutoffSpatialCharacteristic_columns_le n Q θ x i v g
    (fun r => cylinderCompressedField P M s n Q a (u r) (.inr (0,j))) z S B γ β'
    hμ hQ.le hC hK ht hB (hPrice' t right_mem_uIcc (x,θ)).1
    (((hPrice' t right_mem_uIcc (x,θ)).2.2.1 true).1.trans hK₀') hEnd
    (fun τ hτ => hVel τ hτ j) (fun τ hτ => (hGrad τ hτ j).hasDerivWithinAt)
    (fun τ hτ q => by
      rcases q with ⟨y,φ⟩
      simpa only [S, R, E, Function.comp_def, add_assoc] using hRow τ hτ (y,φ))
    (fun σ τ hτ => le_trans (by norm_num) (hPrice' τ hτ (p σ τ)).1) hγ hdf hSrc hEntryRow

end QG.Scalar.Geometry.AuxiliaryPrice
