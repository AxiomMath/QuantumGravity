import QG.Scalar.Integration.LocalTests.RegisteredNearbySum
import QG.Scalar.Integration.LocalTests.RegisteredNearbyMotion
import QG.Scalar.Integration.LocalTests.RegisteredNearbyFree

/-! The exact orthogonal count sum is positive, respects all the signed
motions and vanishes on free translates at either time end. -/

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Scattering Canonical.RadialDelay
open private number_sector_norm_sq_hasSum from QG.Scalar.Scattering.Collision.Occupation.OriginalMarkCountBound
open private delay_number_free_commute from QG.Scalar.Scattering.Delay.DelayQuarticFree

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} (x : Realized c) (g : Bump) (D : ℝ)

theorem nearbyFull_self : IsSelfAdjoint (nearbyFull x g D) := by
  change (nearbyFull x g D).adjoint = _
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hL := (nearbyFull_sum x g D u).inner (𝕜 := ℂ) (tendsto_const_nhds (x := v))
  have hR := (tendsto_const_nhds (x := u)).inner (𝕜 := ℂ) (nearbyFull_sum x g D v)
  apply tendsto_nhds_unique_of_forall hL hR
  intro I
  rw [sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← ContinuousLinearMap.adjoint_inner_right, (nearbySector_self x g n D).adjoint_eq]

theorem nearbyFull_nonneg : 0 ≤ nearbyFull x g D := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  refine ContinuousLinearMap.isPositive_def'.mpr ⟨nearbyFull_self x g D, fun v => ?_⟩
  have ht := (nearbyFull_sum x g D v).inner (𝕜 := ℂ) (tendsto_const_nhds (x := v))
  apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp ht)
  apply Eventually.of_forall
  intro I
  change 0 ≤ (⟪∑ n ∈ I, nearbySector x g n D v,v⟫_ℂ).re
  rw [sum_inner, Complex.re_sum]
  exact Finset.sum_nonneg fun n _ => (ContinuousLinearMap.isPositive_def'.mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (nearbySector_nonneg x g n D))).2 v

theorem nearbyFull_motion (M : RadialMotion) :
    Function.Commute (nearbyFull x g D) (M.act x) := by
  intro v
  apply tendsto_nhds_unique_of_forall (nearbyFull_sum x g D (M.act x v))
    (((M.continuous_act x).tendsto _).comp (nearbyFull_sum x g D v))
  intro I
  simp only [Function.comp_apply, M.act_sum, nearbySector_motion]

theorem nearbyFull_free {D : ℝ} (hD : D ≠ 0) (v : x.H.E) :
    Tendsto (fun t => nearbyFull x g D (x.F.free t v)) (cocompact ℝ) (𝓝 0) := by
  let f (t : ℝ) (n : ℕ) := ‖nearbySector x g n D (x.F.free t v)‖^2
  have hl (n : ℕ) : Tendsto (fun t => f t n) (cocompact ℝ) (𝓝 0) := by
    simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0)] using (nearbySector_free x g n hD v).norm.pow 2
  have hB (t : ℝ) (n : ℕ) : ‖f t n‖ ≤ ‖x.F.number.P {(n : ℝ)} v‖^2 := by
    have h := nearbySector_price x g D n (x.F.free t v)
    rw [delay_number_free_commute _ (measurableSet_singleton _), free_norm] at h
    exact (Real.norm_of_nonneg (show 0 ≤ f t n from sq_nonneg _)).trans_le h
  have hs := tendsto_tsum_of_dominated_convergence
    (number_sector_norm_sq_hasSum (x := x) v).summable hl (Eventually.of_forall hB)
  simp only [tsum_zero] at hs
  have hsq := hs.congr fun t => (nearbyFull_square x g D (x.F.free t v)).symm
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

end QG.Scalar.Integration.RegisteredNearby
