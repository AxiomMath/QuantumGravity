import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialGrowingShift
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpliceFlow

/-! The first-order expansion of the free-conjugated hard shift on lab energy sublevels. -/

noncomputable section
open Set
open QG.Scalar.Fields

namespace QG.Scalar.Scattering
open ScalarModel

open private lowerClock_free_boundedEnergy from QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds
open private skewExponential_deriv_zero from QG.Scalar.Scattering.Shifts.HardShiftGatedFlow
open private rareReturn_flow_derivative_at from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialSpliceFlow

/-- The hard-shift generator doubles the energy ceiling at most. Applying
the uniform flow increment on that doubled sublevel bounds the remainder
with a second factor of the small-energy power. -/
theorem fastShift_taylor {c : Constants} (x : Realized c) {B : ℝ} (hB : 0 < B)
    (hb : B ≤ c.mass / 2) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : ℝ}, 0 < D → 4 * D ≤ c.mass →
      ∀ {u : x.H.E}, boundedEnergy x D u → ∀ t : ℝ,
      let j := delayFreeConjugate x (hardShiftGatedSkew hB hb) t u
      let w := delayFreeConjugate x (unitaryOp ((hardShiftGatedFlow hB hb).run 1)) t u
      boundedEnergy x (2 * D) j ∧ ‖j‖ ≤ C * D^(1 - ρ) * ‖u‖ ∧
        ‖w - u - j‖ ≤ C * D^(2 - 2 * ρ) * ‖u‖ := by
  obtain ⟨K, hK, hFirst⟩ := rareReturn_hardShift_gated_uniform c hρ hρ₁
  obtain ⟨L, hL, hFlow⟩ := rareReturn_hardShift_flow_uniform (x := x) hB hb le_rfl hρ hρ₁
  let C₁ := 2 * K
  let C₂ := L * (2 : ℝ)^(1 - ρ) * C₁
  let C := 1 + C₁ + C₂
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro D hD hMass u hu t j w
  let V := x.F.free t u
  let J := hardShiftGatedSkew (x := x) hB hb
  let F := hardShiftGatedFlow (x := x) hB hb
  have hV : boundedEnergy x D V := lowerClock_free_boundedEnergy t hu
  have hSupport : boundedEnergy x (2 * D) (J V) := by
    obtain ⟨hRaise, hLower⟩ := rareReturn_hardShift_gated_boundedEnergy hB hb hV
    unfold boundedEnergy at hRaise hLower ⊢
    simp only [J, hardShiftGatedSkew, sub_apply, map_sub, hRaise, hLower]
  have hJ : ‖J V‖ ≤ C₁ * D^(1 - ρ) * ‖u‖ := by
    obtain ⟨⟨hRaise, hLower⟩, _⟩ := hFirst hB hb hD (by linarith) (show (0 : ℝ) ≤ 0 by rfl) hV
    simp only [J, hardShiftGatedSkew, sub_apply]
    refine (norm_sub_le _ _).trans ((add_le_add hRaise hLower).trans_eq ?_)
    rw [show ‖V‖ = ‖u‖ from free_norm t u]
    dsimp only [C₁]
    ring
  have hDeriv₀ : HasDerivAt (fun r => F.run r V) (J V) 0 := by
    simpa only [F, hardShiftGatedFlow_apply] using skewExponential_deriv_zero J V
  let g (r : ℝ) := F.run r V - V - r • J V
  have hDeriv (r : ℝ) : HasDerivAt g (F.run r (J V) - J V) r := by
    have hOrbit := rareReturn_flow_derivative_at F hDeriv₀ r
    have hLinear := (hasDerivAt_id r).smul_const (J V)
    change HasDerivAt ((fun q : ℝ => F.run q V - V) - fun q : ℝ => q • J V) _ r
    simpa only [id_eq, one_smul] using (hOrbit.sub_const V).sub hLinear
  have hDerivativeBound (r : ℝ) (hr : r ∈ Ico 0 1) :
      ‖F.run r (J V) - J V‖ ≤ C₂ * D^(2 - 2 * ρ) * ‖u‖ := by
    have hr₁ : |r| ≤ 1 := (abs_of_nonneg hr.1).trans_le hr.2.le
    have hFlowPrice := (hFlow (D := 2 * D) (t := r) (by positivity) (by linarith) hr₁ hSupport).1
    calc
      _ ≤ L * (2 * D)^(1 - ρ) * ‖J V‖ := hFlowPrice
      _ ≤ L * (2 * D)^(1 - ρ) * (C₁ * D^(1 - ρ) * ‖u‖) :=
        mul_le_mul_of_nonneg_left hJ (by positivity)
      _ = C₂ * D^(2 - 2 * ρ) * ‖u‖ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hD.le,
          show 2 - 2 * ρ = (1 - ρ) + (1 - ρ) by ring, Real.rpow_add hD]
        dsimp only [C₂]
        ring
  have hMean := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun r _ => (hDeriv r).hasDerivWithinAt) hDerivativeBound
  have hg₀ : g 0 = 0 := by simp only [g, F.zero, sub_self, zero_smul]
  rw [hg₀, sub_zero] at hMean
  have hC₁C : C₁ ≤ C := by dsimp only [C]; linarith
  have hC₂C : C₂ ≤ C := by dsimp only [C]; linarith
  change boundedEnergy x (2 * D) (x.F.free (-t) (J V)) ∧
    ‖x.F.free (-t) (J V)‖ ≤ C * D^(1 - ρ) * ‖u‖ ∧
    ‖x.F.free (-t) (F.run 1 V) - u - x.F.free (-t) (J V)‖ ≤ C * D^(2 - 2 * ρ) * ‖u‖
  refine ⟨lowerClock_free_boundedEnergy (-t) hSupport, ?_, ?_⟩
  · rw [free_norm]
    exact hJ.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₁C (Real.rpow_nonneg hD.le _)) (norm_nonneg _))
  · have hCancel : x.F.free (-t) V = u := by
      simpa only [V, neg_neg] using delay_free_cancel x (-t) u
    have hRestored : x.F.free (-t) (g 1) =
        x.F.free (-t) (F.run 1 V) - u - x.F.free (-t) (J V) := by
      simp only [g, one_smul, map_sub, hCancel]
    rw [← hRestored, free_norm]
    exact hMean.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₂C (Real.rpow_nonneg hD.le _)) (norm_nonneg _))

end QG.Scalar.Scattering
