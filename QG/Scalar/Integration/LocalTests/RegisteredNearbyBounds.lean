import QG.Scalar.Integration.LocalTests.RegisteredNearby
import QG.Scalar.Scattering.UpperClock.Operators.UpperDelayBounds

/-! Positivity, the exact count cut and the unit price of each
sixteen-leg test on the actual Fock measure. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Scattering Canonical.RadialDelay
open private positionCoord sectors from QG.Canonical.RadialDelay
open private fieldPositionMultiplier from QG.Scalar.Scattering.Delay.FieldPositionClose
open private delayRealMultiplier_adjoint delaySumAdjoint from QG.Scalar.Scattering.Delay.DelayMaskAdjoints
open private positionCoord_norm_eq delayPosition_number from QG.Scalar.Scattering.UpperClock.Operators.UpperDelayBounds

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {c : Constants} {n : ℕ}

private theorem nearbyMultiplier_form (c : Constants) (g : Bump) (D : ℝ)
    (S : Finset (Fin n)) (v : Lp ℂ 2 (volume : Measure (Position n))) :
    (⟪v, nearbyMultiplier c g D S v⟫_ℂ).re ∈ Icc (0 : ℝ) (‖v‖^2) := by
  let T := nearbyMultiplier c g D S
  constructor
  · rw [L2.inner_def, ← RCLike.re_to_complex, ← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)]
    apply integral_nonneg_of_ae
    filter_upwards [nearbyMultiplier_ae c g D S v] with z hz
    rw [RCLike.re_to_complex, hz, ← smul_eq_mul, inner_smul_right, Complex.re_ofReal_mul,
      ← RCLike.re_to_complex, ← norm_sq_eq_re_inner]
    exact mul_nonneg (nearbyWeight_bounds c g D S z).1 (sq_nonneg _)
  · have hT : ‖T v‖ ≤ 1 * ‖v‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [nearbyMultiplier_ae c g D S v] with z hz
      have hb := nearbyWeight_bounds c g D S z
      rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.1]
      exact mul_le_mul_of_nonneg_right hb.2 (norm_nonneg _)
    rw [one_mul] at hT
    exact (Complex.re_le_norm _).trans ((norm_inner_le_norm v (T v)).trans
      ((mul_le_mul_of_nonneg_left hT (norm_nonneg v)).trans_eq (sq ‖v‖).symm))

variable (x : Realized c) (g : Bump) (n : ℕ) (D : ℝ)

theorem nearbySector_self : IsSelfAdjoint (nearbySector x g n D) := by
  unfold nearbySector nearbyMultiplier fieldPositionMultiplier
  exact delaySumAdjoint (positionCoord x) _ (delayRealMultiplier_adjoint _ _ fun z =>
    Complex.conj_ofReal _)

private theorem nearbySector_form (v : x.H.E) :
    (⟪nearbySector x g n D v,v⟫_ℂ).re ∈ Icc (0 : ℝ) (‖v‖^2) := by
  rw [← ContinuousLinearMap.adjoint_inner_right, (nearbySector_self x g n D).adjoint_eq,
    nearbySector_inner, Complex.re_sum]
  have h (s : Spins n) := nearbyMultiplier_form c g D Finset.univ (positionCoord x s v)
  refine ⟨Finset.sum_nonneg fun s _ => (h s).1, ?_⟩
  calc
    _ ≤ ∑ s : Spins n, ‖(sectors x).coordinate ⟨n,s⟩ v‖^2 := by
      refine Finset.sum_le_sum fun s _ => ?_
      rw [← positionCoord_norm_eq]
      exact (h s).2
    _ = ∑ i ∈ ({n} : Finset ℕ).sigma (fun k => (Finset.univ : Finset (Spins k))),
        ‖(sectors x).coordinate i v‖^2 := by rw [Finset.sum_sigma, Finset.sum_singleton]
    _ ≤ ‖v‖^2 := by
      have hi := (sectors x).coordinate_sum v
      rw [← hi.tsum_eq]
      exact hi.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)

theorem nearbySector_nonneg : 0 ≤ nearbySector x g n D :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (ContinuousLinearMap.isPositive_def'.mpr
    ⟨nearbySector_self x g n D, fun v => (nearbySector_form x g n D v).1⟩)

theorem nearbySector_norm : ‖nearbySector x g n D‖ ≤ 1 := by
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (nearbySector_nonneg x g n D)).mpr
  apply ContinuousLinearMap.le_def.mpr
  refine ContinuousLinearMap.isPositive_def'.mpr
    ⟨by
      change star (1 - nearbySector x g n D) = _
      rw [star_sub, star_one, (nearbySector_self x g n D).star_eq], fun v => ?_⟩
  change 0 ≤ (⟪(1 - nearbySector x g n D) v, v⟫_ℂ).re
  rw [sub_apply, one_apply_eq_self, inner_sub_left, Complex.sub_re, ← RCLike.re_to_complex, ← norm_sq_eq_re_inner]
  exact sub_nonneg.mpr (nearbySector_form x g n D v).2

theorem nearbySector_number {U : Set ℝ} (hU : MeasurableSet U) :
    nearbySector x g n D * x.F.number.P U = if (n : ℝ) ∈ U then nearbySector x g n D else 0 := by
  apply ContinuousLinearMap.ext
  intro v
  change nearbySector x g n D (x.F.number.P U v) = _
  by_cases h : (n : ℝ) ∈ U <;>
    simp [nearbySector, sum_apply, ContinuousLinearMap.comp_apply, delayPosition_number x hU, h]

theorem number_nearbySector {U : Set ℝ} (hU : MeasurableSet U) :
    x.F.number.P U * nearbySector x g n D = if (n : ℝ) ∈ U then nearbySector x g n D else 0 := by
  have h := congrArg star (nearbySector_number x g n D hU)
  rwa [star_mul, (x.F.number.symm U hU).star_eq, (nearbySector_self x g n D).star_eq,
    apply_ite star, (nearbySector_self x g n D).star_eq, star_zero] at h

end QG.Scalar.Integration.RegisteredNearby
