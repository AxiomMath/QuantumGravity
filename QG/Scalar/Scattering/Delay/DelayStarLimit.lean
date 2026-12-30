import QG.Scalar.Scattering.Delay.DelayStarGenerator
import QG.Scalar.Scattering.Delay.DelayStarConjugate

/-! The actual bounded star generator converges strongly to the same
signed half-quartic as the total-mass circle generator. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped Topology ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical.RadialDelay Canonical.LogMass

variable {c : Constants} {x : Realized c} {M : UpperMesh}

open private AllActiveColumns from QG.Scalar.Scattering.Delay.DelayStarQuartic
open private originalActiveCutQuartic rawActiveColumns starActiveColumns from QG.Scalar.Scattering.Delay.DelayStarForms
open private rawActiveColumnsCLM_eq rawActiveColumnsCLM from QG.Scalar.Scattering.Delay.DelayStarColumns
open private originalActiveCutQuartic_phase rawActiveColumns_free starActiveColumns_free
  starConjugateActiveColumns from QG.Scalar.Scattering.Delay.DelayStarCovariance
open private conjugateActiveColumnsCLM conjugateActiveColumnsCLM_eq conjugateActiveColumnsDifference
  conjugateActiveColumnsDifference_apply conjugateActiveColumnsDifference_strong
  conjugateActiveColumnsDifference_dual_bound from QG.Scalar.Scattering.Delay.DelayStarConjugate
open private delayStarGenerator_inner from QG.Scalar.Scattering.Delay.DelayStarGenerator
open private delay_free_adjoint from QG.Scalar.Scattering.Delay.DelayQuarticFree

private theorem delayStarGenerator_free_inner (p : Packets x) (A : CollisionData)
    (d : Design c M) (ϑ : Cutoff) (n : ℕ) (a : ℤ) (t : ℝ) (u v : x.H.E) :
    let P := Pna x d (2+n) a
    let D := delayPieceEnergyCap c d.windows (2+n) a
    let Q := originalActiveCutQuartic p A D n
    let U := rawActiveColumnsCLM ϑ d.windows n
    let T := conjugateActiveColumnsCLM ϑ d.windows n t
    ⟪v, delayFreeConjugate x (delayStarGenerator p A d ϑ n a) t u⟫_ℂ =
      (Q (U (P u)) (T (P v)) - Q (T (P u)) (U (P v))) / 4 := by
  rw [delayFreeConjugate_apply, ← delay_free_adjoint t, adjoint_inner_right,
    delayStarGenerator_inner]
  simp only [delayPna_free_commute, rawActiveColumnsCLM_eq, conjugateActiveColumnsCLM_eq]
  rw [originalActiveCutQuartic_phase p A _ n t _ _ _ _
    (rawActiveColumns_free d.windows n _ t) (starActiveColumns_free ϑ d.windows n _ t),
    originalActiveCutQuartic_phase p A _ n t _ _ _ _
    (starActiveColumns_free ϑ d.windows n _ t) (rawActiveColumns_free d.windows n _ t)]

set_option maxHeartbeats 800000 in
theorem delayStarGenerator_free_tendsto (p : Packets x) (A : CollisionData)
    (d : Design c M) (ϑ : Cutoff) (n : ℕ) (a : ℤ) (out : Bool) (u : x.H.E) :
    let P := Pna x d (2+n) a
    let K := delayPieceQuartic p A d (2+n) a
    let σ := if out then Complex.I else -Complex.I
    Tendsto (fun t => delayFreeConjugate x (delayStarGenerator p A d ϑ n a) t u)
      (times out) (𝓝 (((-σ / 2) • (P * K * P)) u)) := by
  let P := Pna x d (2+n) a
  let D := delayPieceEnergyCap c d.windows (2+n) a
  let Q := originalActiveCutQuartic p A D n
  let U := rawActiveColumnsCLM (x := x) ϑ d.windows n
  let Δ := conjugateActiveColumnsDifference (x := x) ϑ d.windows n out
  let σ := if out then Complex.I else -Complex.I
  let Y := (-σ / 2) • (P * delayPieceQuartic p A d (2+n) a * P)
  let X := delayStarGenerator p A d ϑ n a
  let f (t : ℝ) := delayFreeConjugate x X t u - Y u
  have hσ : star σ = -σ := by
    change conj σ = -σ
    cases out <;> simp [σ]
  have hi (t : ℝ) (v : x.H.E) :
      ⟪v, f t⟫_ℂ = (Q (U (P u)) (Δ t (P v)) - Q (Δ t (P u)) (U (P v))) / 4 := by
    dsimp only [f]
    rw [inner_sub_right, delayStarGenerator_free_inner]
    change (_ - _) / 4 - ⟪v, (-σ / 2) • (P * delayPieceQuartic p A d (2+n) a * P) u⟫_ℂ = _
    rw [inner_smul_right, ← delayActiveCutQuartic_piece]
    simp only [Δ, conjugateActiveColumnsDifference_apply, map_sub, sub_apply, map_smulₛₗ,
      smul_apply, starRingEnd_apply, smul_eq_mul]
    change (_ - _) / 4 - (-σ / 2) * Q (rawActiveColumns d.windows n (P u))
      (rawActiveColumns d.windows n (P v)) = _
    have hRaw (w : x.H.E) : rawActiveColumns d.windows n w = U w :=
      (rawActiveColumnsCLM_eq ϑ d.windows n w).symm
    rw [hRaw (P u), hRaw (P v)]
    let T := conjugateActiveColumnsCLM (x := x) ϑ d.windows n t
    change (Q (U (P u)) (T (P v)) - Q (T (P u)) (U (P v))) / 4 -
        (-σ / 2) * Q (U (P u)) (U (P v)) =
      ((Q (U (P u)) (T (P v)) - star σ * Q (U (P u)) (U (P v))) -
        (Q (T (P u)) (U (P v)) - σ * Q (U (P u)) (U (P v)))) / 4
    rw [hσ]
    ring
  let F : StrongDual ℂ (AllActiveColumns n) :=
    ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap).comp (Q (U (P u)))
  obtain ⟨b, hb, hb0, hbound⟩ := conjugateActiveColumnsDifference_dual_bound ϑ d.windows n out F
  let C (t : ℝ) := (b t * ‖P‖ + ‖Q‖ * ‖Δ t (P u)‖ * ‖U.comp P‖) / 4
  have hC (t : ℝ) : 0 ≤ C t := by
    have := hb t
    dsimp [C]
    positivity
  have hC0 : Tendsto C (times out) (𝓝 0) := by
    have hd := (conjugateActiveColumnsDifference_strong ϑ d.windows n out (P u)).norm
    simpa only [C, Δ, norm_zero, zero_mul, mul_zero, add_zero, zero_div] using
      ((hb0.mul_const ‖P‖).add ((hd.const_mul ‖Q‖).mul_const ‖U.comp P‖)).div_const 4
  have hbnd (t : ℝ) (v : x.H.E) : ‖⟪v, f t⟫_ℂ‖ ≤ C t * ‖v‖ := by
    have h₁ : ‖Q (U (P u)) (Δ t (P v))‖ ≤ b t * ‖P‖ * ‖v‖ := by
      have hF : ‖F (Δ t (P v))‖ = ‖Q (U (P u)) (Δ t (P v))‖ := Complex.norm_conj _
      rw [← hF, mul_assoc]
      exact (hbound t (P v)).trans (mul_le_mul_of_nonneg_left (P.le_opNorm v) (hb t))
    have h₂ : ‖Q (Δ t (P u)) (U (P v))‖ ≤ ‖Q‖ * ‖Δ t (P u)‖ * ‖U.comp P‖ * ‖v‖ := by
      have hA (w : AllActiveColumns n) : ‖Q (Δ t (P u)) w‖ ≤
          ‖Q‖ * ‖Δ t (P u)‖ * ‖w‖ :=
        ((Q (Δ t (P u))).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right (Q.le_opNorm (Δ t (P u))) (norm_nonneg _))
      have hB := (U.comp P).le_opNorm v
      rw [mul_assoc (‖Q‖ * ‖Δ t (P u)‖)]
      exact (hA _).trans (mul_le_mul_of_nonneg_left hB (by positivity))
    rw [hi, norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num]
    calc
      _ ≤ (b t * ‖P‖ * ‖v‖ + ‖Q‖ * ‖Δ t (P u)‖ * ‖U.comp P‖ * ‖v‖) / 4 :=
        div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add h₁ h₂)) (by norm_num)
      _ = C t * ‖v‖ := by dsimp [C]; ring
  have hn (t : ℝ) : ‖f t‖ ≤ C t := by
    by_cases hz : f t = 0
    · simpa only [hz, norm_zero] using hC t
    · have h := hbnd t (f t)
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, pow_two] at h
      exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hz)
  have ht : Tendsto f (times out) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hn hC0)
  simpa only [f, sub_add_cancel, zero_add] using ht.add_const (Y u)

end QG.Scalar.Scattering
