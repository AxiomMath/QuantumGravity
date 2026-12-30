import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationRows

/-! Motion and fixed-vector identities for the full colour groups. -/

noncomputable section

open Filter NormedSpace
open scoped Topology

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel BoundedInteraction

section Exponential

variable {H : Hilbert}

local instance colourMotionNormedAlgebraReal : NormedAlgebra ℝ (Op H) :=
  NormedAlgebra.restrictScalars ℝ ℂ (Op H)

private theorem exp_apply_hasSum (X : Op H) (v : H.E) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (X ^ n) v) (exp X v) := by
  simpa only [map_smul, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.apply_apply] using
    ((ContinuousLinearMap.apply ℂ H.E v).restrictScalars ℝ).hasSum
      (exp_series_hasSum_exp' (𝕂 := ℝ) X)

private theorem exp_commute_real (X : Op H) (S : H.E ≃ₗᵢ[ℝ] H.E)
    (h : Function.Commute X S) : Function.Commute (exp X : Op H) S := by
  intro v
  have hPow (n : ℕ) : (X ^ n) (S v) = S ((X ^ n) v) := by
    induction n with
    | zero => simp only [pow_zero, one_apply_eq_self]
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, h]
  apply (exp_apply_hasSum X (S v)).unique
  refine (S.toLinearIsometry.toContinuousLinearMap.hasSum (exp_apply_hasSum X v)).congr_fun fun n => ?_
  change (n.factorial : ℝ)⁻¹ • (X ^ n) (S v) = S ((n.factorial : ℝ)⁻¹ • (X ^ n) v)
  rw [map_smul, hPow]

private theorem exp_fixed_of_apply_zero (X : Op H) (v : H.E) (h : X v = 0) : exp X v = v := by
  apply (exp_apply_hasSum X v).unique
  refine (hasSum_ite_eq (0 : ℕ) v).congr_fun fun n => ?_
  cases n with
  | zero => simp
  | succ n =>
    simp only [ite_eq_right (Nat.succ_ne_zero n), pow_succ, mul_apply_eq_comp, h, map_zero, smul_zero]

end Exponential

variable {c : Constants} {x : Realized c} {K : ℕ → Op x.H} {i : ℕ}
variable (h : ∀ d, Row x d (K d)) (C : Colour K i)

/-- Isometry controls the error off the common finite prefix. -/
theorem Colour.tendsto (t : ℝ) (v : x.H.E) :
    Tendsto (fun m => (Group.exponentialGroup (generator K i m) (generator_self h i m)).U t v)
      atTop (𝓝 (C.run t v)) := by
  let U (m : ℕ) := (Group.exponentialGroup (generator K i m) (generator_self h i m)).U t
  let P := past x i
  have hAgree (m : ℕ) : U m (P m v) = C.run t (P m v) := by
    have hp : P m (P m v) = P m v := DFunLike.congr_fun (past_projection x i m).2 v
    exact (C.orbit m t _ hp).symm
  have hDist (m : ℕ) : dist (U m v) (C.run t v) ≤ 2 * dist (P m v) v := by
    calc
      _ ≤ dist (U m v) (U m (P m v)) + dist (U m (P m v)) (C.run t v) := dist_triangle _ _ _
      _ = _ := by
        rw [(U m).isometry.dist_eq, hAgree, (C.run t).isometry.dist_eq,
          dist_comm v (P m v), two_mul]
  have hError := ((past_tendsto x i v).dist (tendsto_const_nhds (x := v))).const_mul (2 : ℝ)
  rw [dist_self, mul_zero] at hError
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hError.eventually_lt_const hε] with m hm
  exact (hDist m).trans_lt hm

include h in
/-- The infinitesimal action includes the factor `I`, so the same
real-linear argument also covers the antiunitary mate. -/
theorem Colour.motion (S : RadialMotion) (t : ℝ) : Function.Commute (C.run t) (S.act x) := by
  intro v
  let U (m : ℕ) := (Group.exponentialGroup (generator K i m) (generator_self h i m)).U t
  have hComm (m : ℕ) : Function.Commute (U m) (S.act x) := by
    let X : Op x.H := t • (Complex.I • generator K i m)
    have hReal : Function.Commute X (S.realAction x) := by
      intro u
      change t • ((Complex.I • generator K i m : Op x.H) (S.realAction x u)) =
        S.realAction x (t • ((Complex.I • generator K i m : Op x.H) u))
      rw [map_smul, S.realAction_apply, S.realAction_apply, generator_motion h i m S]
    intro u
    simpa only [S.realAction_apply, U, Group.exponentialGroup_apply, X] using
      exp_commute_real X (S.realAction x) hReal u
  apply tendsto_nhds_unique (Colour.tendsto h C t (S.act x v))
  exact (((S.continuous_act x).tendsto _).comp (Colour.tendsto h C t v)).congr
    fun m => (hComm m v).symm

include h in
/-- A vector killed by every individual row is fixed for every signed
time by the full colour group. -/
theorem Colour.fixed (t : ℝ) {v : x.H.E} (hv : ∀ d, K d v = 0) : C.run t v = v := by
  apply tendsto_nhds_unique (Colour.tendsto h C t v)
  refine tendsto_const_nhds.congr fun m => ?_
  have hz : generator K i m v = 0 := by
    simp only [generator_apply, hv, Finset.sum_const_zero]
  have hFix := (exp_fixed_of_apply_zero (t • (Complex.I • generator K i m)) v
    (by simp only [smul_apply, hz, smul_zero])).symm
  simpa only [Group.exponentialGroup_apply] using hFix

end QG.Scalar.Scattering.ParticleCalibration
