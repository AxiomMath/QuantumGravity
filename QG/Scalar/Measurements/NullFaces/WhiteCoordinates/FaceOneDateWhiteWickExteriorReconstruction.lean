import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickCauchyCutoff
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickMovingGate

noncomputable section

open MeasureTheory QG.ScalarModel
open scoped ContDiff
open QG.Scalar.Evaporation.TerminalContractedShell QG.Scalar.Evaporation.TerminalOuterSymbolBudget

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 900000

/-- The two original compact Cauchy cutoffs transport a joint exterior
derivative envelope into the squared weighted Hilbert bound. The constant
is uniform over the attained chart length, the potential, and the weights
within the stated two radial envelopes. -/
theorem whiteWickCauchyOmitted_weighted_of_exterior_jets
    {b R : ℝ} (hb : 0 < b) (hR : b < R) {n m : ℕ} (hn : 3 < n) (hm : 3 < m)
    (d e : ℕ) (A : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j) :
    ∃ C ≥ 0, ∀ {ℓ : ℝ} (hℓ : 0 < ℓ) (U : Plane → ℂ), ContDiff ℝ ∞ U →
      ∀ {B : ℝ}, 0 ≤ B →
      (∀ j ≤ d+e+4, ∀ x : Plane, ℓ*b ≤ ‖x.1‖ →
        ‖iteratedFDeriv ℝ j U x‖ ≤
          A j * (B * (‖x.1‖/ℓ)^(-(n : ℝ)) * (max 1 (‖x.2‖/ℓ))^(-(m : ℝ)))) →
      (∀ j ≤ d+e+4, ∀ x : Plane, ℓ*b ≤ ‖x.2‖ →
        ‖iteratedFDeriv ℝ j U x‖ ≤
          A j * (B * (‖x.2‖/ℓ)^(-(n : ℝ)) * (max 1 (‖x.1‖/ℓ))^(-(m : ℝ)))) →
      ∀ (w₁ w₂ : Space3 → ℝ), Measurable w₁ → Measurable w₂ →
      (∀ x, 0 ≤ w₁ x) → (∀ x, 0 ≤ w₂ x) →
      (∀ x, ‖x‖ ≤ 1 → w₁ x ≤ ‖x‖ ^ (-(5/2) : ℝ)) →
      (∀ x, ‖x‖ ≤ 1 → w₂ x ≤ ‖x‖ ^ (-(5/2) : ℝ)) →
      (∀ x, 1 < ‖x‖ → w₁ x ≤ (‖x‖^d)^2) → (∀ x, 1 < ‖x‖ → w₂ x ≤ (‖x‖^e)^2) →
      let f := whiteWickOmittedPair
        (oneDateCauchyMask (mul_pos hℓ hb) (mul_lt_mul_of_pos_left hR hℓ)) U
      let g := fun q : Plane => w₁ q.1 * w₂ q.2 * ‖whiteWickPlaneMomentum f q‖^2
      Integrable g whiteWickPlaneVolume ∧
        (∫ q, g q ∂whiteWickPlaneVolume) ≤ C * (ℓ^6 * (max 1 ℓ⁻¹)^(d+e+4) * B)^2 := by
  obtain ⟨D, hD, hMask⟩ := whiteWickOmittedPair_fderiv_le hb hR
  obtain ⟨L, hL, hIntegral⟩ := whiteWickOmittedPair_fderiv_integrable hb hn hm
  obtain ⟨S, hS, hRebuild⟩ := whiteWickPlaneMomentum_weighted_sq_le d e
  let N := d+e+4
  let H := ∑ j ∈ Finset.range (N+1), leibnizConstant D A j
  have hLeib := leibnizConstant_nonneg hD hA
  have hH : 0 ≤ H := Finset.sum_nonneg fun j _ => hLeib j
  have hRow (j : ℕ) (hj : j ≤ N) : leibnizConstant D A j ≤ H :=
    Finset.single_le_sum (fun p _ => hLeib p) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  refine ⟨S * (L*H)^2, mul_nonneg hS (sq_nonneg _), ?_⟩
  intro ℓ hℓ U hU B hB hU₁ hU₂ w₁ w₂ hw₁ hw₂ hw₁₀ hw₂₀ hlo₁ hlo₂ hhi₁ hhi₂ f
  let s := max 1 ℓ⁻¹
  have hs : 1 ≤ s := le_max_left _ _
  let price := H * s^N * B
  have hPrice : 0 ≤ price := mul_nonneg (mul_nonneg hH (pow_nonneg (zero_le_one.trans hs) _)) hB
  have hAt {j : ℕ} (hj : j ≤ N) (x : Plane) (v w : Space3)
      (hbound : ∀ l ≤ N, ‖iteratedFDeriv ℝ l U x‖ ≤
        A l * (B * (‖v‖/ℓ)^(-(n : ℝ)) * (max 1 (‖w‖/ℓ))^(-(m : ℝ)))) :
      ‖iteratedFDeriv ℝ j f x‖ ≤
        price * (‖v‖/ℓ)^(-(n : ℝ)) * (max 1 (‖w‖/ℓ))^(-(m : ℝ)) := by
    let p := (‖v‖/ℓ)^(-(n : ℝ))
    let q := (max 1 (‖w‖/ℓ))^(-(m : ℝ))
    have hP : 0 ≤ B*p*q := mul_nonneg (mul_nonneg hB (Real.rpow_nonneg (by positivity) _))
      (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
    have hMasked := hMask hℓ U x A (B*p*q) hU.contDiffAt hP j
      (fun l hl => hbound l (hl.trans hj))
    refine hMasked.trans ?_
    calc
      _ ≤ H * (B*p*q) * s^N := mul_le_mul
        (mul_le_mul_of_nonneg_right (hRow j hj) hP) (pow_le_pow_right₀ hs hj)
        (pow_nonneg (zero_le_one.trans hs) _) (mul_nonneg hH hP)
      _ = _ := by change H * (B*p*q) * s^N = price*p*q; dsimp [price]; ring
  have hFinal j (hj : j ≤ N) :=
    hIntegral hℓ (mul_lt_mul_of_pos_left hR hℓ) U hU j hPrice
      (fun x hx => hAt hj x x.1 x.2 (fun l hl => hU₁ l hl x hx))
      (fun x hx => hAt hj x x.2 x.1 (fun l hl => hU₂ l hl x hx))
  obtain ⟨hi, hp⟩ := hRebuild f w₁ w₂ (L*ℓ^6*price) (whiteWickOmittedPair_contDiff _ hU)
    (mul_nonneg (mul_nonneg hL (pow_nonneg hℓ.le _)) hPrice)
    (fun j hj => (hFinal j hj).1) (fun j hj => (hFinal j hj).2)
    hw₁ hw₂ hw₁₀ hw₂₀ hlo₁ hlo₂ hhi₁ hhi₂
  exact ⟨hi, hp.trans_eq (by dsimp [price]; change S * (L*ℓ^6*(H*s^N*B))^2 =
    S*(L*H)^2*(ℓ^6*s^N*B)^2; ring)⟩

end QG.Scalar.Laboratory
