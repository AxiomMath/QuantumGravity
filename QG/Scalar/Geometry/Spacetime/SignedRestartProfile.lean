import QG.Scalar.Geometry.Spacetime.AttachedRestartSection
import QG.Scalar.Geometry.Spacetime.LocalCausalTime
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A smooth restart profile from a signed normal interval. An exponential
cutoff in signed date pays a strictly positive coordinate derivative price. -/

noncomputable section
open Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment

/-- Smoothly cut off the squared normal interval to the correct temporal
side of the tip. -/
def signedRestartProfile (tip : Four) (sgn : ℝ) (ρ : Four → ℝ) (p : Four) : ℝ :=
  expNegInvGlue (ρ p) * expNegInvGlue (sgn*(p.1-tip.1))

theorem signedRestartProfile_pos {tip p : Four} {sgn : ℝ} {ρ : Four → ℝ}
    (hρ : 0 < ρ p) (hDate : 0 < sgn*(p.1-tip.1)) : 0 < signedRestartProfile tip sgn ρ p :=
  mul_pos (expNegInvGlue.pos_of_pos hρ) (expNegInvGlue.pos_of_pos hDate)

private theorem expNegInvGlue_hasDerivAt (a : ℝ) :
    HasDerivAt expNegInvGlue (expNegInvGlue a / a^2) a := by
  simpa [div_eq_mul_inv,inv_pow,mul_comm] using
    expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) a

private theorem metricPair_neg_both (g : Tensor) (v : Four) : metricPair g (-v) (-v) = metricPair g v v := by
  simp only [metricPair,← Gauge.coordinate_apply,map_neg,mul_neg,neg_mul,neg_neg]

/-- The smooth signed profile supplies the restart geometry if a smooth
normal interval has the causal derivative sign on its positive region,
and positive normal intervals precede the tip in the marked relation. -/
theorem restartTimeSeparation_of_signed_normal_interval {c : Constants} {A : Wait}
    (hA : MarkedCausalControl (c := c) A) {W : Set Four}
    (hW : IsOpen W) (hConv : CausallyConvexIn A W) (hStrip : ∀ p ∈ W, p.1 ∈ A.times)
    {tip : Four} {sgn D : ℝ} (hD : 0 < D) (hSgn : sgn = 1 ∨ sgn = -1)
    (hSide : ∀ p ∈ W, (sgn = 1 ∧ p.1 < A.time) ∨ (sgn = -1 ∧ A.time < p.1))
    (hDate : ∀ p ∈ W, sgn*(p.1-tip.1) ≤ D)
    {ρ : Four → ℝ} (hρ : ContDiffOn ℝ ∞ ρ W)
    (hCone : ∀ p ∈ W, 0 < ρ p → 0 < sgn*(p.1-tip.1) →
      ∀ w : Four, 0 ≤ w.1 → metricPair (A.metric p) w w ≤ 0 → 0 ≤ sgn*fderiv ℝ ρ p w)
    (hReach : ∀ p ∈ W, 0 < ρ p → 0 < sgn*(p.1-tip.1) →
      (p,tip) ∈ closure (towardsMarkedSliceGraph A)) :
    RestartTimeSeparation A W tip (signedRestartProfile tip sgn ρ) := by
  let d (p : Four) := sgn*(p.1-tip.1)
  let τ := signedRestartProfile tip sgn ρ
  have hds : ContDiff ℝ ∞ d := contDiff_const.mul (contDiff_fst.sub contDiff_const)
  have hτ : ContDiffOn ℝ ∞ τ W :=
    (expNegInvGlue.contDiff.comp_contDiffOn hρ).mul ((expNegInvGlue.contDiff.comp hds).contDiffOn)
  have hρD (p : Four) (hp : p ∈ W) : DifferentiableAt ℝ ρ p :=
    (hρ.contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)
  have hDiff (p : Four) (hp : p ∈ W) : DifferentiableAt ℝ τ p :=
    (hτ.contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)
  have hSq : sgn*sgn = 1 := hSgn.elim (fun h => by norm_num [h]) (fun h => by norm_num [h])
  have hSigns (p : Four) (hp : 0 < τ p) : 0 < ρ p ∧ 0 < d p := by
    constructor
    · by_contra! h
      exact hp.ne' (by simp [τ,signedRestartProfile,expNegInvGlue.zero_of_nonpos h])
    · by_contra! h
      exact hp.ne' (by simp [τ,signedRestartProfile,d,expNegInvGlue.zero_of_nonpos h])
  have hFormula (p : Four) (hp : p ∈ W) (w : Four) :
      sgn*fderiv ℝ τ p w = (τ p / (ρ p)^2) * (sgn*fderiv ℝ ρ p w) + (τ p / (d p)^2)*w.1 := by
    have hDd : HasFDerivAt d (sgn • ContinuousLinearMap.fst ℝ ℝ Space3) p :=
      (((ContinuousLinearMap.fst ℝ ℝ Space3).hasFDerivAt (x := p)).sub_const tip.1).const_mul sgn
    have hFirst := (expNegInvGlue_hasDerivAt (ρ p)).comp_hasFDerivAt p (hρD p hp).hasFDerivAt
    have hSecond := (expNegInvGlue_hasDerivAt (d p)).comp_hasFDerivAt p hDd
    have hProd : HasFDerivAt τ _ p := hFirst.mul hSecond
    rw [hProd.fderiv]
    simp only [add_apply,smul_apply,smul_eq_mul,Function.comp_apply]
    change sgn * (expNegInvGlue (ρ p) * (expNegInvGlue (d p) / (d p)^2 * (sgn*w.1)) +
      expNegInvGlue (d p) * (expNegInvGlue (ρ p) / (ρ p)^2 * fderiv ℝ ρ p w)) = _
    rw [show τ p = expNegInvGlue (ρ p) * expNegInvGlue (d p) from rfl]
    simp only [div_eq_mul_inv]
    linear_combination (expNegInvGlue (ρ p) * expNegInvGlue (d p) * ((d p)^2)⁻¹ * w.1) * hSq
  have hCost (p : Four) (hp : p ∈ W) (w : Four) (hw : 0 ≤ w.1)
      (hc : metricPair (A.metric p) w w ≤ 0) :
      (τ p / (d p)^2)*w.1 ≤ sgn*fderiv ℝ τ p w := by
    rw [hFormula p hp w]
    apply le_add_of_nonneg_left
    by_cases hρPos : 0 < ρ p
    · by_cases hdPos : 0 < d p
      · exact mul_nonneg (div_nonneg (mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))
          (sq_nonneg _)) (hCone p hp hρPos hdPos w hw hc)
      · have hτ0 : τ p = 0 := by simp [τ,signedRestartProfile,d,expNegInvGlue.zero_of_nonpos (le_of_not_gt hdPos)]
        simp [hτ0]
    · have hτ0 : τ p = 0 := by simp [τ,signedRestartProfile,expNegInvGlue.zero_of_nonpos (le_of_not_gt hρPos)]
      simp [hτ0]
  have hMono (p : Four) (hp : p ∈ W) (w : Four) (hw : 0 ≤ w.1)
      (hc : metricPair (A.metric p) w w ≤ 0) : 0 ≤ sgn*fderiv ℝ τ p w :=
    (mul_nonneg (div_nonneg (mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))
      (sq_nonneg _)) hw).trans (hCost p hp w hw hc)
  have hPrice (η : ℝ) (hη : 0 < η) : ∃ k > 0, ∀ p ∈ W, η ≤ τ p →
      ∀ w : Four, 0 ≤ w.1 → metricPair (A.metric p) w w ≤ 0 → k*w.1 ≤ sgn*fderiv ℝ τ p w := by
    refine ⟨η/D^2,div_pos hη (sq_pos_of_pos hD),fun p hp hηp w hw hc => ?_⟩
    have hd := (hSigns p (hη.trans_le hηp)).2
    have hBound : η / D^2 ≤ τ p / (d p)^2 := by
      apply (div_le_div_iff₀ (sq_pos_of_pos hD) (sq_pos_of_pos hd)).mpr
      exact (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hd.le hD.le).mpr (hDate p hp)) hη.le).trans
        (mul_le_mul_of_nonneg_right hηp (sq_nonneg D))
    exact (mul_le_mul_of_nonneg_right hBound hw).trans (hCost p hp w hw hc)
  have hPositive (p : Four) (hp : p ∈ W) (hpPos : 0 < τ p) {w : Four} (hw : 0 < w.1)
      (hc : metricPair (A.metric p) w w ≤ 0) : 0 < sgn*fderiv ℝ τ p w :=
    (mul_pos (div_pos hpPos (sq_pos_of_pos (hSigns p hpPos).2)) hw).trans_le (hCost p hp w hw.le hc)
  refine ⟨hτ.continuousOn,hτ.mono inter_subset_left,?_,?_,?_,?_⟩
  · intro p hp hPos hZero
    change fderiv ℝ τ p (1,0) = 0 at hZero
    have h := hPositive p hp hPos (w := (1,0)) zero_lt_one (hA.vertical _ (hStrip p hp)).le
    simp only [hZero,mul_zero,lt_irrefl] at h
  · intro p hp hPos w hNe hZero
    change fderiv ℝ τ p w = 0 at hZero
    by_contra! hc
    by_cases hw : 0 ≤ w.1
    · rcases eq_or_lt_of_le hw with hEq | hGt
      · have hb := hA.speed_bound p (hStrip p hp) w hw hc
        rw [← hEq,mul_zero] at hb
        exact hNe (Prod.ext hEq.symm (norm_le_zero_iff.mp hb))
      · have h := hPositive p hp hPos hGt hc
        simp only [hZero,mul_zero,lt_irrefl] at h
    · have hNeg : 0 < (-w).1 := neg_pos.mpr (lt_of_not_ge hw)
      have h := hPositive p hp hPos hNeg (by rwa [metricPair_neg_both])
      simp only [map_neg,hZero,neg_zero,mul_zero,lt_irrefl] at h
  · exact fun p hp hPos => hReach p hp (hSigns p hPos).1 (hSigns p hPos).2
  · intro q hq p hp hPos hNe hqp
    exact closed_marked_strict_of_gradient hA.speed_nonneg hA.speed_bound hW hConv hDiff hMono hPrice
      hq hp hPos hNe hqp (hSide p hp)

end QG.Scalar.Geometry
