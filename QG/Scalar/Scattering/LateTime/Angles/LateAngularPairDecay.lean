import QG.Scalar.Scattering.LateTime.Angles.LateAngularAverage
import QG.Scalar.Scattering.LateTime.Angles.LateAngularBoost
import QG.Scalar.Scattering.LateTime.Groups.LateRelativeSphere

/-! Angular decay for a translated two-leg phase on the pair rest sphere. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

private theorem lateAngularPairDecay_length {η r : ℝ} (hη : 0 < η)
    {p q : Space3} (hp : 2*η ≤ ‖p‖) (hq : ‖q-p‖ ≤ r) :
    |‖q‖ - ‖p‖ - ⟪unitDirection p,q-p⟫_ℝ| ≤ (2*η)⁻¹*r^2 := by
  have h₂ : 0 < 2*η := mul_pos (by norm_num) hη
  have h := late_length_linear p (q-p) (h₂.trans_le hp)
  rw [show p + (q-p) = q by abel] at h
  rw [inv_mul_eq_div]
  refine h.trans ((div_le_div_of_nonneg_right ?_ (norm_nonneg p)).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) h₂ hp))
  exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hq)).mpr hq

theorem late_angular_pair_decay {P : Four} (hP : P ∈ futureCone) (he : P.1 ≤ 1)
    {t η D L : ℝ} (hη : η ∈ Ioc (0:ℝ) 1) (ht : 1 ≤ |t| * η^8)
    (hD : 0 ≤ D) (hL : 0 ≤ L) (hl : L ≤ D*(|t| * η^3))
    (F : Angle → ℂ) (hf : Measurable F) (hb : ∀ x, ‖F x‖ ≤ D)
    (hd : ∀ x y, ‖F x-F y‖ ≤ L*‖x.val-y.val‖) (d : ℝ) (u v : Space3)
    (hg : ∀ x, F x ≠ 0 → let p := boostedRestPair P x
      let a := unitDirection (p 0) - unitDirection (p 1)
      let g := unitDirection (p 0 + u) - unitDirection (p 1 + v)
      2*η ≤ ‖p 0 + u‖ ∧ 2*η ≤ ‖p 1 + v‖ ∧
      16*η^2 ≤ invariantMass P ^ 2 * ⟪g,lateTangent a g⟫_ℝ) :
    ‖∫ x, cis (-t*(d + (‖boostedRestPair P x 0 + u‖ + ‖boostedRestPair P x 1 + v‖))) *
      F x ∂phaseTwo‖ ≤ 64*phaseTwo.real univ*D*η := by
  let φ (x : Angle) := d + (‖boostedRestPair P x 0 + u‖ + ‖boostedRestPair P x 1 + v‖)
  have hp : Measurable (boostedRestPair P) := measurable_boostedRestPair.of_uncurry_left
  have hφ : Measurable φ := by
    have h₀ := ((measurable_pi_apply (0 : Fin 2)).comp hp).add_const u
    have h₁ := ((measurable_pi_apply (1 : Fin 2)).comp hp).add_const v
    exact (h₀.norm.add h₁.norm).const_add d
  refine late_angular_average hη ht hD hL hl F φ hφ hf hb hd ?_
  intro x hx
  let p := boostedRestPair P x
  let g := unitDirection (p 0 + u) - unitDirection (p 1 + v)
  obtain ⟨h₀, h₁, hSlope⟩ := hg x hx
  obtain ⟨w, hw, hCompare, hLinear⟩ := late_angular_boost hP he x g
  have hG : ‖g‖ ≤ 2 := by
    calc
      _ ≤ ‖unitDirection (p 0 + u)‖ + ‖unitDirection (p 1 + v)‖ := norm_sub_le _ _
      _ ≤ 1+1 := add_le_add (norm_unitDirection_le_one _) (norm_unitDirection_le_one _)
      _ = _ := by norm_num
  refine ⟨w, hw.trans hG, ?_, ?_⟩
  · rw [lateTangent_slope] at hSlope
    linarith only [hSlope, hCompare]
  intro y
  let q := boostedRestPair P y
  obtain ⟨hNear, hOpp, hProj⟩ := hLinear y
  change q 1 - p 1 = -(q 0 - p 0) at hOpp
  have hNear₁ : ‖q 1 - p 1‖ ≤ ‖y.val - x.val‖ := by
    rw [hOpp,norm_neg]
    exact hNear
  have hShift (i : Fin 2) (b : Space3) : (q i + b) - (p i + b) = q i - p i := by abel
  have hRest₀ := lateAngularPairDecay_length hη.1 h₀
    (show ‖(q 0 + u) - (p 0 + u)‖ ≤ ‖y.val - x.val‖ by rw [hShift]; exact hNear)
  have hRest₁ := lateAngularPairDecay_length hη.1 h₁
    (show ‖(q 1 + v) - (p 1 + v)‖ ≤ ‖y.val - x.val‖ by rw [hShift]; exact hNear₁)
  rw [hShift] at hRest₀ hRest₁
  have hInner : ⟪unitDirection (p 0 + u),q 0 - p 0⟫_ℝ +
      ⟪unitDirection (p 1 + v),q 1 - p 1⟫_ℝ = ⟪w,y.val - x.val⟫_ℝ := by
    rw [hOpp,inner_neg_right,← sub_eq_add_neg,← inner_sub_left]
    exact hProj
  rw [show φ y - φ x - ⟪w,y.val-x.val⟫_ℝ =
    (‖q 0 + u‖ - ‖p 0 + u‖ - ⟪unitDirection (p 0 + u),q 0 - p 0⟫_ℝ) +
    (‖q 1 + v‖ - ‖p 1 + v‖ - ⟪unitDirection (p 1 + v),q 1 - p 1⟫_ℝ) by
      rw [← hInner]
      change (d + (‖q 0 + u‖ + ‖q 1 + v‖)) - (d + (‖p 0 + u‖ + ‖p 1 + v‖)) - _ = _
      ring]
  refine (abs_add_le _ _).trans ((add_le_add hRest₀ hRest₁).trans_eq ?_)
  rw [← add_mul]
  congr 1
  field_simp [hη.1.ne']
  norm_num

end QG.Scalar.Scattering
