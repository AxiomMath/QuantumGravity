import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickOmittedIntegral
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateWhiteWickDifferential

noncomputable section

open Filter Set QG.ScalarModel QG.Boson
open scoped ContDiff Topology
open QG.Scalar.Evaporation.TerminalContractedShell QG.Scalar.Evaporation.TerminalOuterSymbolBudget

namespace QG.Scalar.Laboratory

open private oneDateCauchyBump from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCauchyQuadratures

/-- Scaling the two radii in the installed bump is exactly dilation of the
position argument. This uses the same bump at both outgoing positions. -/
theorem whiteWickCauchyMask_scale {b R ℓ : ℝ} (hb : 0 < b) (hR : b < R) (hℓ : 0 < ℓ)
    (x : Space3) :
    oneDateCauchyMask (mul_pos hℓ hb) (mul_lt_mul_of_pos_left hR hℓ) x =
      oneDateCauchyMask hb hR (ℓ⁻¹ • x) := by
  change oneDateCauchyBump (mul_pos hℓ hb) (mul_lt_mul_of_pos_left hR hℓ) x =
    oneDateCauchyBump hb hR (ℓ⁻¹ • x)
  rw [ContDiffBump.apply, ContDiffBump.apply]
  change (someContDiffBumpBase Space3).toFun (ℓ*R/(ℓ*b)) ((ℓ*b)⁻¹ • (x-0)) =
    (someContDiffBumpBase Space3).toFun (R/b) (b⁻¹ • (ℓ⁻¹ • x-0))
  rw [mul_div_mul_left _ _ hℓ.ne', sub_zero, sub_zero, smul_smul, mul_inv, mul_comm ℓ⁻¹]

/-- Multiplication by the difference of the original two cutoffs preserves
any common pointwise exterior derivative budget, with a fixed dilation price
for each derivative of the cutoff. -/
theorem whiteWickOmittedPair_fderiv_le {b R : ℝ} (hb : 0 < b) (hR : b < R) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ {ℓ : ℝ} (hℓ : 0 < ℓ) (U : Plane → ℂ) (x : Plane)
        (A : ℕ → ℝ) (D : ℝ), ContDiffAt ℝ ∞ U x → 0 ≤ D →
        ∀ n, (∀ j ≤ n, ‖iteratedFDeriv ℝ j U x‖ ≤ A j * D) →
           ‖iteratedFDeriv ℝ n
          (whiteWickOmittedPair (oneDateCauchyMask (mul_pos hℓ hb) (mul_lt_mul_of_pos_left hR hℓ)) U) x‖ ≤
          leibnizConstant C A n * D * (max 1 ℓ⁻¹)^n := by
  let F := whiteWickOmittedPair (oneDateCauchyMask hb hR) (fun _ => (1 : ℂ))
  have hF : ContDiff ℝ ∞ F := whiteWickOmittedPair_contDiff _ contDiff_const
  let T : Plane →L[ℝ] Plane := (R/2) • ContinuousLinearMap.id ℝ Plane
  have hR₀ : 0 < R := hb.trans hR
  have hFT : ContDiff ℝ ∞ (F ∘ T) := hF.comp T.contDiff
  have hTail (q : Plane) (hq : 2 < ‖q‖) : F (T q) = 1 := by
    have hq' : R < ‖T q‖ := by
      change R < ‖(R/2) • q‖
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      nlinarith [mul_pos hR₀ (sub_pos.mpr hq)]
    have hzero (z : Space3) (hz : R < ‖z‖) : oneDateCauchyMask hb hR z = 0 := by
      by_contra hn
      have ht : z ∈ tsupport (oneDateCauchyMask hb hR : Space3 → ℝ) := subset_closure hn
      rw [oneDateCauchyMask_support hb hR, mem_closedBall_zero_iff] at ht
      exact (not_lt_of_ge ht) hz
    change R < max ‖(T q).1‖ ‖(T q).2‖ at hq'
    rcases lt_max_iff.mp hq' with hq₁ | hq₂
    · simp [F, whiteWickOmittedPair, hzero _ hq₁]
    · simp [F, whiteWickOmittedPair, hzero _ hq₂]
  choose E hE hBound using fun n => wick_fderiv_constant_tail hFT 1 hTail n
  let C := fun n => E n * ((R/2)⁻¹)^n
  have hC (n : ℕ) : 0 ≤ C n := mul_nonneg (hE n) (pow_nonneg (by positivity) _)
  refine ⟨C, hC, ?_⟩
  intro ℓ hℓ U x A D hU hD n hA
  let L : Plane →L[ℝ] Plane := ((R/2)⁻¹ * ℓ⁻¹) • ContinuousLinearMap.id ℝ Plane
  let B := whiteWickOmittedPair (oneDateCauchyMask (mul_pos hℓ hb) (mul_lt_mul_of_pos_left hR hℓ))
    (fun _ => (1 : ℂ))
  have he : B = fun q => (F ∘ T) (L q) := by
    funext q
    have hTL : T (L q) = ℓ⁻¹ • q := by
      change (R/2) • (((R/2)⁻¹*ℓ⁻¹) • q) = ℓ⁻¹ • q
      rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ (by positivity : R/2 ≠ 0), one_mul]
    rw [Function.comp_apply, hTL]
    simp only [B, F, whiteWickOmittedPair, mul_one, whiteWickCauchyMask_scale hb hR hℓ]
    rfl
  have hL : ‖L‖ ≤ (R/2)⁻¹ * ℓ⁻¹ := by
    apply L.opNorm_le_bound (by positivity)
    intro q
    change ‖((R/2)⁻¹*ℓ⁻¹) • q‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  let s := max 1 ℓ⁻¹
  have hs : 1 ≤ s := le_max_left _ _
  have hB (j : ℕ) : ‖iteratedFDeriv ℝ j B x‖ ≤ C j * s^j := by
    have hh := wick_fderiv_affine_le L 0 x j (f := F ∘ T) hFT.contDiffAt
    simp only [zero_add] at hh
    rw [he]
    refine hh.trans ((mul_le_mul (hBound j (L x)) (pow_le_pow_left₀ (norm_nonneg _) hL _)
      (by positivity) (hE j)).trans ?_)
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) (hC j)
  have hU' (j : ℕ) (hj : j ≤ n) : ‖iteratedFDeriv ℝ j U x‖ ≤ A j * D * s^j :=
    (hA j hj).trans (le_mul_of_one_le_right ((norm_nonneg _).trans (hA j hj)) (one_le_pow₀ hs))
  have heO : whiteWickOmittedPair
      (oneDateCauchyMask (mul_pos hℓ hb) (mul_lt_mul_of_pos_left hR hℓ)) U =
      fun q => B q * U q := by
    funext q
    simp only [B, whiteWickOmittedPair, mul_one]
  rw [heO]
  refine (wick_fderiv_mul_le_up_to x n
    (whiteWickOmittedPair_contDiff _ contDiff_const).contDiffAt hU (zero_le_one.trans hs)
    hC (fun j _ => hB j) hU').trans_eq ?_
  congr 1
  simp only [leibnizConstant, Finset.sum_mul, mul_assoc]

end QG.Scalar.Laboratory
