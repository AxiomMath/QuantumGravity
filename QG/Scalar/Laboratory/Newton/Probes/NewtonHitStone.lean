import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalGroup
import QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine

/-! Stone differentiation of a bounded conjugation between finite-count projections. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open private stone_zero stone_add stone_orbit_deriv from QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The finite-count compression of the conjugation has a derivative in operator norm. -/
theorem newton_hit_stone {c : Constants} (D : NewtonLocalGroup c) (A : Op completedHilbert)
    (n : ℕ) :
    let Q : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
    let Q' : Op completedHilbert := (base c).F.number.P (Iic ((n+1 : ℕ) : ℝ))
    let R := D.row n * Q
    let P := fun t => unitaryOp (D.flow t) * A * unitaryOp (D.flow t).symm
    ‖R‖ ≤ D.C * ((n : ℝ) + 1) ∧ Q' * R = R ∧
      ∀ t, HasDerivAt (fun s => Q * P s * Q)
        (Complex.I • (R.adjoint * P t * Q - Q * P t * R)) t := by
  intro Q Q' R P
  let N : Spectrum completedHilbert := (base c).F.number
  have hCount (v : completedHilbert.E) : finiteCount (base c) n (Q v) := by
    change (N.P (Iic (n : ℝ)) * N.P (Iic (n : ℝ))) v = Q v
    rw [← N.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hRaise (v : completedHilbert.E) : finiteCount (base c) (n+1) (R v) :=
    D.raises n (Q v) (hCount v)
  have hRow (v : completedHilbert.E) : ‖R v‖ ≤ D.C * ((n : ℝ) + 1) * ‖v‖ :=
    (D.step n (Q v) (hCount v)).2.trans (mul_le_mul_of_nonneg_left
      ((fromSpectral N).contract measurableSet_Iic v) (by positivity [D.nonneg]))
  refine ⟨R.opNorm_le_bound (by positivity [D.nonneg]) hRow,
    ContinuousLinearMap.ext hRaise, ?_⟩
  let V (s : ℝ) : Op completedHilbert := unitaryOp (D.flow (-s))
  have hOrbit {v w : completedHilbert.E} (hg : Graph D.generator.operator v w) (s : ℝ) :
      HasDerivAt (fun r => V r v) (-Complex.I • V s w) s := by
    change HasDerivAt (fun r => D.flow (-r) v) (-Complex.I • D.flow (-s) w) s
    simpa only [Function.comp_def, neg_smul, one_smul] using
      (stone_orbit_deriv D.stone hg (-s)).scomp s (hasDerivAt_id' s).neg
  -- One count bound controls the variation of the first orbit derivative.
  have hLip (m : ℕ) {v : completedHilbert.E} (hv : finiteCount (base c) m v) (t s : ℝ) :
      ‖V s v - V t v‖ ≤ (D.C * ((m : ℝ) + 1) * ‖v‖) * ‖s - t‖ := by
    refine (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => (hOrbit (D.step m v hv).1 r).hasDerivWithinAt) ?_ (mem_univ t) (mem_univ s)
    intro r _
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    change ‖D.flow (-r) (D.row m v)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact (D.step m v hv).2
  let M := (D.C * (((n+1 : ℕ) : ℝ) + 1)) * (D.C * ((n : ℝ) + 1))
  have hM : 0 ≤ M := by dsimp [M]; positivity [D.nonneg]
  have hRemainder (t s : ℝ) :
      ‖V s * Q - V t * Q - (s-t) • (-Complex.I • (V t * R))‖ ≤
        (M * ‖s-t‖) * ‖s-t‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    let w := -Complex.I • V t (R v)
    let F (r : ℝ) := V r (Q v) - (r-t) • w
    have hF0 : F t = V t (Q v) := by simp [F]
    have hF (r : ℝ) : HasDerivAt F (-Complex.I • (V r (R v) - V t (R v))) r := by
      have hGraph : Graph D.generator.operator (Q v) (R v) := (D.step n (Q v) (hCount v)).1
      have hAffine := ((hasDerivAt_id' r).sub_const t).smul_const w
      simpa only [F, w, Pi.sub_def, smul_sub, one_smul] using (hOrbit hGraph r).sub hAffine
    have hBound (r : ℝ) (hr : r ∈ Metric.closedBall t ‖s-t‖) :
        ‖-Complex.I • (V r (R v) - V t (R v))‖ ≤ M * ‖s-t‖ * ‖v‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hr
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      calc
        _ ≤ (D.C * (((n+1 : ℕ) : ℝ) + 1) * ‖R v‖) * ‖r-t‖ :=
          hLip (n+1) (hRaise v) t r
        _ ≤ (D.C * (((n+1 : ℕ) : ℝ) + 1) * (D.C * ((n : ℝ) + 1) * ‖v‖)) * ‖s-t‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hRow v) (by positivity [D.nonneg]))
            hr (norm_nonneg _) (by positivity [D.nonneg])
        _ = _ := by dsimp [M]; ring
    have hMove := (convex_closedBall t ‖s-t‖).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => (hF r).hasDerivWithinAt) hBound
      (Metric.mem_closedBall_self (norm_nonneg _))
      (show s ∈ Metric.closedBall t ‖s-t‖ by rw [Metric.mem_closedBall, dist_eq_norm])
    change ‖V s (Q v) - V t (Q v) - (s-t) • w‖ ≤ _
    rw [sub_right_comm]
    change ‖F s - V t (Q v)‖ ≤ _
    rw [← hF0]
    exact hMove.trans_eq (by ring)
  have hCutDeriv (t : ℝ) :
      HasDerivAt (fun s => V s * Q) (-Complex.I • (V t * R)) t := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hZero : Tendsto (fun s : ℝ => M * ‖s-t‖) (𝓝 t) (𝓝 0) := by
      have hContinuous : Continuous (fun s : ℝ => M * ‖s-t‖) :=
        continuous_const.mul (continuous_id.sub continuous_const).norm
      simpa only [sub_self, norm_zero, mul_zero] using
        (hContinuous.continuousAt (x := t)).tendsto
    filter_upwards [hZero.eventually_lt_const hε] with s hs
    exact (hRemainder t s).trans (mul_le_mul_of_nonneg_right hs.le (norm_nonneg _))
  have hInverse (t : ℝ) : V t = unitaryOp (D.flow t).symm := by
    apply ContinuousLinearMap.ext
    intro v
    change D.flow (-t) v = (D.flow t).symm v
    apply (D.flow t).injective
    rw [stone_add D.stone, add_neg_cancel, stone_zero D.stone, LinearIsometryEquiv.apply_symm_apply]
  have hAdjoint (t : ℝ) : star (V t) = unitaryOp (D.flow t) := by
    rw [hInverse]
    exact (D.flow t).symm.adjoint_eq_symm
  have hQ : star Q = Q := (N.symm _ measurableSet_Iic).star_eq
  intro t
  let W (s : ℝ) := V s * Q
  let W' := -Complex.I • (V t * R)
  have hW : HasDerivAt W W' t := hCutDeriv t
  let adjointR : Op completedHilbert →L[ℝ] Op completedHilbert := (starL ℝ).toContinuousLinearMap
  have hStar : HasDerivAt (fun s => star (W s)) (star W') t :=
    adjointR.hasFDerivAt.comp_hasDerivAt t hW
  have hSandwich (s : ℝ) : star (W s) * A * W s = Q * P s * Q := by
    dsimp only [W, P]
    rw [star_mul, hQ, hAdjoint, hInverse]
    simp only [mul_assoc]
  have hDerivative : (star W' * A) * W t + (star (W t) * A) * W' =
      Complex.I • (R.adjoint * P t * Q - Q * P t * R) := by
    dsimp only [W', W, P]
    simp only [star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg, star_mul,
      hAdjoint, hQ, smul_mul_assoc, mul_smul_comm]
    rw [neg_smul, ← sub_eq_add_neg, ← smul_sub]
    simp only [hInverse, mul_assoc, ContinuousLinearMap.star_eq_adjoint]
  have hResult := (hStar.mul_const A).mul hW
  change HasDerivAt (fun s => star (W s) * A * W s) _ t at hResult
  simpa only [hSandwich, hDerivative] using hResult

end QG.Scalar.Laboratory
