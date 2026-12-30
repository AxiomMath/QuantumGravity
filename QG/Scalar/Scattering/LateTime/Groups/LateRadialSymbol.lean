import QG.Scalar.Scattering.Radial.LateMultiplier
import QG.Scalar.Scattering.LateTime.Groups.LogMassOscillation
import QG.Scalar.Scattering.Radial.RadialMovingFourier

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

/-- The fixed-width multiplier at the local frequency of the signed energy phase. -/
def lateRadialSymbol (ϑ : Cutoff) (w t r : ℝ) : ℂ :=
  radialMultiplier ϑ w ((-t) * r / (2 * Real.pi))

/-- Uniform radial bounds and the signed high-frequency error. -/
theorem lateRadialSymbol_price (ϑ : Cutoff) :
    ∃ C ≥ (0 : ℝ), ∀ w t : ℝ, ContDiff ℝ 1 (lateRadialSymbol ϑ w t) ∧
      (∀ r : ℝ, ‖lateRadialSymbol ϑ w t r‖ ≤ C ∧
        |r| * ‖deriv (lateRadialSymbol ϑ w t) r‖ ≤ C) ∧
      (∀ r s m : ℝ, 0 < m → m ≤ r → m ≤ s →
        ‖lateRadialSymbol ϑ w t r - lateRadialSymbol ϑ w t s‖ ≤ C / m * |r-s|) ∧
      (∀ r : ℝ, 0 < w → 0 < r → t ≠ 0 →
        ‖lateRadialSymbol ϑ w t r - (if 0 < t then Complex.I else -Complex.I)‖ ≤
          C / (w * |t| * r)) := by
  obtain ⟨B, hB, hMultiplier⟩ := late_multiplier ϑ
  obtain ⟨D, _, hDecay⟩ := radialMultiplier_signed_decay ϑ 0
  let C := max B (D * (2 * Real.pi))
  have hBC : B ≤ C := le_max_left _ _
  have hDC : D * (2 * Real.pi) ≤ C := le_max_right _ _
  refine ⟨C, hB.trans hBC, fun w t => ?_⟩
  let f := lateRadialSymbol ϑ w t
  have hf : f = fun r => radialMultiplier ϑ w ((-t / (2 * Real.pi)) * r) := by
    funext r
    dsimp [f, lateRadialSymbol]
    rw [div_mul_eq_mul_div]
  obtain ⟨hSmooth, hBound⟩ := hMultiplier w (-t / (2 * Real.pi))
  rw [← hf] at hSmooth hBound
  have hWeighted (r : ℝ) : |r| * ‖deriv f r‖ ≤ C := (hBound r).2.trans hBC
  have hVal (r : ℝ) : ‖f r‖ ≤ C := by
    rw [hf]
    exact (hBound r).1.trans hBC
  refine ⟨hSmooth, fun r => ⟨hVal r, hWeighted r⟩, ?_, ?_⟩
  · intro r s m hm hr hs
    have hSlope (x : ℝ) (hx : x ∈ Ici m) : ‖deriv f x‖ ≤ C / m := by
      have hmx : m ≤ x := hx
      have hxp := hm.trans_le hmx
      apply (le_div_iff₀ hm).mpr
      rw [mul_comm]
      calc
        m * ‖deriv f x‖ ≤ x * ‖deriv f x‖ := by gcongr
        _ = |x| * ‖deriv f x‖ := by rw [abs_of_pos hxp]
        _ ≤ C := hWeighted x
    simpa only [Real.norm_eq_abs] using
      (convex_Ici m).norm_image_sub_le_of_norm_deriv_le
        (fun x _ => hSmooth.differentiable (by norm_num) x) hSlope hs hr
  · intro r hw hr ht
    let ξ := (-t) * r / (2 * Real.pi)
    have hp : 0 < 2 * Real.pi := by positivity
    have hRate (a : ℝ) (ha : 0 < a) :
        D / (w * (a * r / (2 * Real.pi))) ≤ C / (w * a * r) := by
      rw [show w * (a * r / (2 * Real.pi)) = (w * a * r) / (2 * Real.pi) by ring,
        div_div_eq_mul_div]
      exact div_le_div_of_nonneg_right hDC (by positivity)
    change ‖radialMultiplier ϑ w ξ - (if 0 < t then Complex.I else -Complex.I)‖ ≤ _
    rcases lt_or_gt_of_ne ht with ht' | ht'
    · have hξ : 0 < ξ := div_pos (mul_pos (neg_pos.mpr ht') hr) hp
      rw [ite_eq_right (not_lt_of_gt ht'), abs_of_neg ht']
      exact (by simpa only [Nat.zero_add, pow_one] using (hDecay w ξ hw).1 hξ :
        ‖radialMultiplier ϑ w ξ - -Complex.I‖ ≤ D / (w * ξ)).trans
        (hRate (-t) (neg_pos.mpr ht'))
    · have hξ : ξ < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos ht') hr) hp
      have hξEq : -ξ = t * r / (2 * Real.pi) := by dsimp [ξ]; ring
      rw [ite_eq_left ht', abs_of_pos ht']
      have h := (hDecay w ξ hw).2 hξ
      simp only [Nat.zero_add, pow_one, hξEq] at h
      exact h.trans (hRate t ht')

open private continuous_momentumAt_energy_twice from QG.Scalar.Scattering.Radial.RadialNonstationary

private theorem hasDerivAt_energyJacobian_rel (ϑ : Cutoff) (v : Space3) (y : ℝ) :
    HasDerivAt (energyJacobian ϑ v)
      (2 * energyJacobian ϑ v y - (energyJacobian ϑ v y)^2 / (momentumAt ϑ v y).1) y := by
  let E := fun z => (momentumAt ϑ v z).1
  let m := massAt ϑ
  have hE : 0 < E y := (norm_nonneg v).trans_lt (momentumAt_future ϑ v y)
  have hm : HasDerivAt m (m y) y := (Real.hasDerivAt_exp y).const_mul ϑ.massUnit
  refine ((hm.pow 2).div (hasDerivAt_momentumAt_energy ϑ v y) hE.ne').congr_deriv ?_
  change (2 * m y ^ (2-1 : ℕ) * m y * E y - m y ^ 2 * (m y ^ 2 / E y)) / E y ^ 2 =
    2 * (m y ^ 2 / E y) - (m y ^ 2 / E y)^2 / E y
  norm_num only [Nat.sub_self, Nat.reduceSub, pow_one]
  field_simp [hE.ne']

/-- The weighted radial derivative remains bounded after composition with the
exact log-mass energy Jacobian, at every velocity and log mass. -/
theorem lateRadialSymbol_log (ϑ : Cutoff) :
    ∃ C ≥ (0 : ℝ), ∀ w t : ℝ, ∀ v : Space3,
      ContDiff ℝ 1 (fun y => lateRadialSymbol ϑ w t (energyJacobian ϑ v y)) ∧
      ∀ y : ℝ, ‖deriv (fun z => lateRadialSymbol ϑ w t (energyJacobian ϑ v z)) y‖ ≤ C := by
  obtain ⟨B, hB, hPrice⟩ := lateRadialSymbol_price ϑ
  refine ⟨2 * B, by positivity, fun w t v => ?_⟩
  obtain ⟨hSmooth, hWeighted, _, _⟩ := hPrice w t
  let E := fun z => (momentumAt ϑ v z).1
  let J := energyJacobian ϑ v
  have hE (y : ℝ) : 0 < E y := (norm_nonneg v).trans_lt (momentumAt_future ϑ v y)
  have hJsmooth : ContDiff ℝ 1 J := by
    have hm : ContDiff ℝ 1 (massAt ϑ) := by
      unfold massAt
      exact contDiff_const.mul Real.contDiff_exp
    exact (hm.pow 2).div
      ((continuous_momentumAt_energy_twice ϑ v).of_le (by norm_num)) (fun y => (hE y).ne')
  refine ⟨hSmooth.comp hJsmooth, fun y => ?_⟩
  have hJ : 0 < J y := energyJacobian_pos ϑ v y
  have hJE : J y ≤ E y := by
    have hESq : E y ^ 2 = ‖v‖ ^ 2 + massAt ϑ y ^ 2 := Real.sq_sqrt (by positivity)
    change massAt ϑ y ^ 2 / E y ≤ E y
    apply (div_le_iff₀ (hE y)).mpr
    nlinarith [sq_nonneg ‖v‖]
  have hJ2 : (J y)^2 / E y ≤ J y := by
    apply (div_le_iff₀ (hE y)).mpr
    nlinarith [mul_nonneg hJ.le (sub_nonneg.mpr hJE)]
  let d := 2 * J y - (J y)^2 / E y
  have hd₀ : 0 ≤ d := by dsimp [d]; linarith
  have hd₂ : d ≤ 2 * J y := sub_le_self _ (div_nonneg (sq_nonneg _) (hE y).le)
  have hInner : HasDerivAt J d y := hasDerivAt_energyJacobian_rel ϑ v y
  have hChain := ((hSmooth.differentiable (by norm_num) (J y)).hasDerivAt).scomp y hInner
  change ‖deriv (lateRadialSymbol ϑ w t ∘ J) y‖ ≤ 2 * B
  rw [hChain.deriv, norm_smul, Real.norm_eq_abs, abs_of_nonneg hd₀]
  calc
    d * ‖deriv (lateRadialSymbol ϑ w t) (J y)‖ ≤
        (2 * J y) * ‖deriv (lateRadialSymbol ϑ w t) (J y)‖ := by gcongr
    _ = 2 * (|J y| * ‖deriv (lateRadialSymbol ϑ w t) (J y)‖) := by
      rw [abs_of_pos hJ, mul_assoc]
    _ ≤ 2 * B := by gcongr; exact (hWeighted (J y)).2

end QG.Scalar.Scattering
