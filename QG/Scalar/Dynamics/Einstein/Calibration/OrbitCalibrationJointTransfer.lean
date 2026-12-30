import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationJointWeight

/-! Transfer of a comparison weight from the tested input to its paired amplitude. -/

noncomputable section

open MeasureTheory Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering.ParticleCalibration
open private orbit_calibration_clip orbit_calibration_taper_bounds from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationNorms

set_option autoImplicit false
set_option maxHeartbeats 2000000

local notation "E" => (screenSpace : Type)

private theorem joint_weighted_rep (w : Space3 → ℝ) {f g : Amp} (h : f =ᵐ[volume] g) :
    weightAmp w f =ᵐ[volume] weightAmp w g := by
  filter_upwards [h] with p hp
  simp only [weightAmp, hp]

private theorem joint_pair_rep (j : ℕ) {f g f' g' : Amp}
    (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g') : orbitPairCost j f g = orbitPairCost j f' g' := by
  unfold orbitPairCost
  apply Finset.sum_congr rfl
  intro t _
  have he := joint_weighted_rep (pairTaper t) hf
  have hg' := joint_weighted_rep (pairTaper t) hg
  simp only [normAmp, realFrame_pair_congr he he, realFrame_pair_congr hg' hg']

private theorem pair_taper_annulus_bound {j : ℕ} (t : Index j) {p : Space3} (hp : p ∈ annulus t) :
    pairTaper t p ≤ (Real.sqrt (radius t))⁻¹ := by
  rw [pairTaper, indicator_of_mem hp]
  exact (min_le_right _ _).trans (inv_anti₀ (Real.sqrt_pos.2 (radius_pos t))
    (Real.sqrt_le_sqrt hp.1))

private theorem pair_taper_product_bound {j : ℕ} (t : Index j) {p q : Space3}
    (hp : p ∈ annulus t) (hq : q ∈ annulus t) :
    max 1 ‖p‖ * pairTaper t p * pairTaper t q ≤ 2 := by
  rcases le_total ‖p‖ 1 with hOne | hRadius
  · rw [max_eq_left hOne, one_mul]
    calc
      _ ≤ (1 : ℝ) * 1 := mul_le_mul (pairTaper_bounds t p).2 (pairTaper_bounds t q).2
        (pairTaper_bounds t q).1 zero_le_one
      _ ≤ _ := by norm_num
  rw [max_eq_right hRadius]
  let d := (Real.sqrt (radius t))⁻¹
  have hd : 0 ≤ d := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hR : 0 ≤ 2 * radius t := mul_nonneg (by norm_num) (radius_pos t).le
  calc
    _ ≤ (2 * radius t) * d * d :=
      mul_le_mul (mul_le_mul hp.2.le (pair_taper_annulus_bound t hp)
        (pairTaper_bounds t p).1 hR) (pair_taper_annulus_bound t hq)
        (pairTaper_bounds t q).1 (mul_nonneg hR hd)
    _ = 2 * (radius t * d^2) := by ring
    _ = 2 := by
      dsimp only [d]
      rw [inv_pow, Real.sq_sqrt (radius_pos t).le, mul_inv_cancel₀ (radius_pos t).ne', mul_one]

private theorem global_taper_product_bound (j : ℕ) (i : Fin 2) (p : Space3) :
    max 1 ‖p‖ * (orbitCalibrationTaper j i p)^2 ≤ 1 := by
  rcases le_total ‖p‖ 1 with hOne | hRadius
  · rw [max_eq_left hOne, one_mul]
    obtain ⟨h₀, h₁⟩ := orbit_calibration_taper_bounds j i p
    exact pow_le_one₀ h₀ h₁
  rw [max_eq_right hRadius]
  have hBase : ‖p‖ * (min 1 (Real.sqrt ‖p‖)⁻¹)^2 ≤ 1 := by
    rw [mul_comm, orbit_calibration_clip _ (norm_nonneg _)]
    exact min_le_right _ _
  refine Fin.cases ?_ (fun _ => hBase) i
  change ‖p‖ * ((unitBand j).indicator (fun q => min 1 (Real.sqrt ‖q‖)⁻¹) p)^2 ≤ 1
  by_cases hp : p ∈ unitBand j
  · rw [indicator_of_mem hp]
    exact hBase
  · rw [indicator_of_notMem hp, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    exact zero_le_one

private theorem global_taper_at_zero (j : ℕ) (i : Fin 2) :
    orbitCalibrationTaper j i (0 : Space3) = 0 := by
  refine Fin.cases ?_ (fun _ => ?_) i
  · change (unitBand j).indicator (fun q => min 1 (Real.sqrt ‖q‖)⁻¹) (0 : Space3) = 0
    by_cases h : (0 : Space3) ∈ unitBand j
    · rw [indicator_of_mem h]
      simp
    · exact indicator_of_notMem h _
  · change min 1 (Real.sqrt ‖(0 : Space3)‖)⁻¹ = 0
    simp

/-- Annular comparability transfers the multiplier on the tested leg. The
two ratio inequalities say that the nonzero norms differ by at most a
factor of two in either direction. -/
theorem orbit_joint_weight_transfer (j : ℕ) (x v : E) {z u : Amp} {m W : Space3 → ℝ}
    {C : ℝ} (hC : 1 ≤ C) (hz : Amplitude z) (hu : Amplitude u)
    (hmz : Amplitude (weightAmp m z)) (hWu : Amplitude (weightAmp W u))
    (hx : frameRep x =ᵐ[volume] u) (hv : frameRep v =ᵐ[volume] weightAmp m z)
    (hm : ∀ p, p ≠ 0 → |m p| ≤ max 1 ‖p‖ * W p) (hW : ∀ p, 0 ≤ W p)
    (hCompare : ∀ ⦃p q : Space3⦄, p ≠ 0 → q ≠ 0 → ‖p‖ ≤ 2 * ‖q‖ →
      ‖q‖ ≤ 2 * ‖p‖ → W p ≤ C * W q) :
    orbitJointWeight j x v ≤ 4 * C * normAmp z * normAmp (weightAmp W u) := by
  have hC₀ := zero_le_one.trans hC
  have hPair :
      orbitPairWeight j x v ≤ (2*C) * normAmp z * normAmp (weightAmp W u) := by
    change orbitPairCost j (frameRep x) (frameRep v) ≤ _
    rw [orbit_pair_cost_symm j, joint_pair_rep j hv hx]
    refine orbit_pair_cost_transfer j m W (mul_nonneg (by norm_num) hC₀) hz hu hmz hWu ?_
    intro t p hp q hq
    have hp₀ := norm_pos_iff.mp ((radius_pos t).trans_le hp.1)
    have hq₀ := norm_pos_iff.mp ((radius_pos t).trans_le hq.1)
    have hpq : ‖p‖ ≤ 2 * ‖q‖ :=
      hp.2.le.trans (mul_le_mul_of_nonneg_left hq.1 (by norm_num))
    have hqp : ‖q‖ ≤ 2 * ‖p‖ :=
      hq.2.le.trans (mul_le_mul_of_nonneg_left hp.1 (by norm_num))
    calc
      _ ≤ (max 1 ‖p‖ * W p) * pairTaper t p * pairTaper t q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hm p hp₀)
          (pairTaper_bounds t p).1) (pairTaper_bounds t q).1
      _ = (max 1 ‖p‖ * pairTaper t p * pairTaper t q) * W p := by ring
      _ ≤ 2 * W p := mul_le_mul_of_nonneg_right (pair_taper_product_bound t hp hq) (hW p)
      _ ≤ 2 * (C * W q) := mul_le_mul_of_nonneg_left (hCompare hp₀ hq₀ hpq hqp) (by norm_num)
      _ = _ := by rw [abs_of_nonneg (hW q), mul_assoc]
  have hTaper (i : Fin 2) :
      |orbitTaperForm j i x v| ≤ normAmp z * normAmp (weightAmp W u) := by
    let T := orbitCalibrationTaper j i
    rw [orbit_taper_form_symm j i x v, orbitTaperForm_apply,
      realFrame_pair_congr (joint_weighted_rep T hv) (joint_weighted_rep T hx)]
    rw [← one_mul (normAmp z)]
    refine orbit_taper_multiplier_bound j i zero_le_one hz hu hmz hWu fun p => ?_
    rw [one_mul, abs_of_nonneg (hW p)]
    by_cases hp : p = 0
    · subst p
      rw [global_taper_at_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
      exact hW 0
    · calc
        _ ≤ (max 1 ‖p‖ * W p) * (T p)^2 := mul_le_mul_of_nonneg_right (hm p hp) (sq_nonneg _)
        _ = (max 1 ‖p‖ * (T p)^2) * W p := by ring
        _ ≤ 1 * W p := mul_le_mul_of_nonneg_right (global_taper_product_bound j i p) (hW p)
        _ = _ := one_mul _
  let a := normAmp z
  let b := normAmp (weightAmp W u)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  calc
    _ ≤ (2*C) * a * b + (a * b + a * b) := add_le_add hPair (add_le_add (hTaper 0) (hTaper 1))
    _ = (2*C + 2) * a * b := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : 2*C + 2 ≤ 4*C) ha) hb

/-- The constant weight transfers to the ordinary norm of the paired leg. -/
theorem orbit_joint_weight_transfer_unweighted (j : ℕ) (x v : E) {z u : Amp}
    {m : Space3 → ℝ} (hz : Amplitude z) (hu : Amplitude u) (hmz : Amplitude (weightAmp m z))
    (hx : frameRep x =ᵐ[volume] u) (hv : frameRep v =ᵐ[volume] weightAmp m z)
    (hm : ∀ p, p ≠ 0 → |m p| ≤ max 1 ‖p‖) :
    orbitJointWeight j x v ≤ 4 * normAmp z * normAmp u := by
  have hOne : weightAmp (fun _ => 1) u = u := by
    funext p
    simp only [weightAmp, Complex.ofReal_one, one_smul]
  have h := orbit_joint_weight_transfer j x v (W := fun _ => 1) le_rfl hz hu hmz
    (hOne.symm ▸ hu) hx hv (fun p hp => by simpa only [mul_one] using hm p hp)
    (fun _ => zero_le_one) (fun _ _ _ _ => by norm_num)
  simpa only [mul_one, hOne] using h

/-- A bracket weight of order (k) has comparison constant (2^k). -/
theorem orbit_bracket_weight_comparable (k : ℕ) {B : ℝ} (hB : 0 < B) {p q : Space3}
    (hpq : ‖p‖ ≤ 2 * ‖q‖) :
    QG.Geometry.bracket (B • p)^k ≤ (2 : ℝ)^k * QG.Geometry.bracket (B • q)^k := by
  have hScaled : ‖B • p‖ ≤ 2 * ‖B • q‖ := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hB.le, mul_left_comm 2 B]
    exact mul_le_mul_of_nonneg_left hpq hB.le
  have hBracket : QG.Geometry.bracket (B • p) ≤ 2 * QG.Geometry.bracket (B • q) := by
    apply (sq_le_sq₀ (QG.Geometry.bracket_pos (B • p)).le
      (mul_nonneg (by norm_num) (QG.Geometry.bracket_pos (B • q)).le)).mp
    rw [QG.Geometry.bracket_sq, mul_pow, QG.Geometry.bracket_sq]
    have hSq := pow_le_pow_left₀ (norm_nonneg _) hScaled 2
    nlinarith only [hSq]
  rw [← mul_pow]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hBracket _

/-- The infrared weight has comparison constant (2^{5/4}). Its negative
exponent uses the reverse inequality between the two nonzero radii. -/
theorem orbit_infrared_weight_comparable {B : ℝ} (hB : 0 < B) {p q : Space3}
    (hq : q ≠ 0) (hqp : ‖q‖ ≤ 2 * ‖p‖) :
    ‖B • p‖ ^ (-5/4 : ℝ) ≤ (2 : ℝ) ^ (5/4 : ℝ) * ‖B • q‖ ^ (-5/4 : ℝ) := by
  have hScaled : ‖B • q‖ ≤ 2 * ‖B • p‖ := by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hB.le, mul_left_comm 2 B]
    exact mul_le_mul_of_nonneg_left hqp hB.le
  have hqPos : 0 < ‖B • q‖ := by
    rw [norm_smul, Real.norm_of_nonneg hB.le]
    exact mul_pos hB (norm_pos_iff.mpr hq)
  calc
    _ = (2 : ℝ) ^ (5/4 : ℝ) * (2 * ‖B • p‖) ^ (-5/4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _),
        show (-5/4 : ℝ) = -(5/4) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hqPos hScaled (by norm_num)) (by positivity)

end QG.Scalar.Dynamics.Einstein
