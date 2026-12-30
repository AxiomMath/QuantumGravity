import QG.Canonical.LogMass
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBoost
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The total-energy Jacobian in the exact log-mass coordinate used by the
canonical radial transforms. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

theorem massAt_pos (ϑ : Cutoff) (y : ℝ) : 0 < massAt ϑ y :=
  mul_pos ϑ.massUnit_pos (Real.exp_pos y)

theorem momentumAt_future (ϑ : Cutoff) (v : Space3) (y : ℝ) :
    ‖v‖ < (momentumAt ϑ v y).1 := by
  change ‖v‖ < Real.sqrt (‖v‖ ^ 2 + massAt ϑ y ^ 2)
  have h := Real.sq_sqrt (by positivity : 0 ≤ ‖v‖ ^ 2 + massAt ϑ y ^ 2)
  apply (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [h]
  exact lt_add_of_pos_right _ (sq_pos_of_pos (massAt_pos ϑ y))

theorem invariantMass_momentumAt (ϑ : Cutoff) (v : Space3) (y : ℝ) :
    invariantMass (momentumAt ϑ v y) = massAt ϑ y := by
  have hP := momentumAt_future ϑ v y
  have hM := invariantMass_pos_of_future (momentumAt ϑ v y) hP
  apply (sq_eq_sq₀ hM.le (massAt_pos ϑ y).le).mp
  rw [invariantMass_sq_of_future (momentumAt ϑ v y) hP]
  change Real.sqrt (‖v‖ ^ 2 + massAt ϑ y ^ 2) ^ 2 - ‖v‖ ^ 2 = _
  rw [Real.sq_sqrt (by positivity), add_sub_cancel_left]

theorem logCoordinate_momentumAt (ϑ : Cutoff) (v : Space3) (y : ℝ) :
    logCoordinate ϑ (momentumAt ϑ v y) = y := by
  rw [logCoordinate, invariantMass_momentumAt, massAt,
    mul_div_cancel_left₀ _ ϑ.massUnit_pos.ne', Real.log_exp]

theorem momentumAt_logCoordinate (ϑ : Cutoff) (P : Four) (hP : ‖P.2‖ < P.1) :
    momentumAt ϑ P.2 (logCoordinate ϑ P) = P := by
  have hm := invariantMass_pos_of_future P hP
  have hmass : massAt ϑ (logCoordinate ϑ P) = invariantMass P := by
    rw [massAt, logCoordinate, Real.exp_log (div_pos hm ϑ.massUnit_pos),
      mul_div_cancel₀ _ ϑ.massUnit_pos.ne']
  refine Prod.ext ?_ rfl
  change Real.sqrt (‖P.2‖ ^ 2 + massAt ϑ (logCoordinate ϑ P) ^ 2) = P.1
  rw [hmass, invariantMass_sq_of_future P hP, add_sub_cancel,
    Real.sqrt_sq ((norm_nonneg _).trans hP.le)]

theorem hasDerivAt_momentumAt_energy (ϑ : Cutoff) (v : Space3) (y : ℝ) :
    HasDerivAt (fun z => (momentumAt ϑ v z).1)
      (massAt ϑ y ^ 2 / (momentumAt ϑ v y).1) y := by
  have hm : HasDerivAt (massAt ϑ) (massAt ϑ y) y :=
    (Real.hasDerivAt_exp y).const_mul ϑ.massUnit
  have hs : HasDerivAt (fun z => ‖v‖ ^ 2 + massAt ϑ z ^ 2)
      (0 + 2 * massAt ϑ y ^ (2 - 1 : ℕ) * massAt ϑ y) y :=
    (hasDerivAt_const y (‖v‖ ^ 2)).add (hm.pow 2)
  have hp : 0 < ‖v‖ ^ 2 + massAt ϑ y ^ 2 :=
    (sq_pos_of_pos (massAt_pos ϑ y)).trans_le (le_add_of_nonneg_left (sq_nonneg _))
  have h := hs.sqrt hp.ne'
  convert h using 1
  · rfl
  change massAt ϑ y ^ 2 / Real.sqrt (‖v‖ ^ 2 + massAt ϑ y ^ 2) =
    (0 + 2 * massAt ϑ y ^ (2 - 1 : ℕ) * massAt ϑ y) /
      (2 * Real.sqrt (‖v‖ ^ 2 + massAt ϑ y ^ 2))
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hp)]
  ring

theorem momentumAt_energy_injective (ϑ : Cutoff) (v : Space3) :
    Function.Injective (fun y => (momentumAt ϑ v y).1) := by
  intro y z h
  have hP : momentumAt ϑ v y = momentumAt ϑ v z := Prod.ext h rfl
  simpa only [logCoordinate_momentumAt] using congrArg (logCoordinate ϑ) hP

theorem range_momentumAt_energy (ϑ : Cutoff) (v : Space3) :
    range (fun y => (momentumAt ϑ v y).1) = Ioi ‖v‖ := by
  ext E
  refine ⟨?_, fun hE => ?_⟩
  · rintro ⟨y, rfl⟩
    exact momentumAt_future ϑ v y
  · exact ⟨logCoordinate ϑ (E, v),
      congrArg Prod.fst (momentumAt_logCoordinate ϑ (E, v) hE)⟩

/-- Change variables on the full future timelike energy interval at fixed
spatial momentum. The Jacobian is positive on the entire log-mass line. -/
theorem lintegral_momentumAt_energy (ϑ : Cutoff) (v : Space3) (F : ℝ → ℝ≥0∞) :
    (∫⁻ E in Ioi ‖v‖, F E) =
      ∫⁻ y : ℝ, ENNReal.ofReal (massAt ϑ y ^ 2 / (momentumAt ϑ v y).1) *
        F (momentumAt ϑ v y).1 := by
  rw [← range_momentumAt_energy ϑ v, ← image_univ,
    lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
      (fun y _ => (hasDerivAt_momentumAt_energy ϑ v y).hasDerivWithinAt)
      (momentumAt_energy_injective ϑ v).injOn, Measure.restrict_univ]
  apply lintegral_congr
  intro y
  rw [abs_of_pos (div_pos (sq_pos_of_pos (massAt_pos ϑ y))
    ((norm_nonneg v).trans_lt (momentumAt_future ϑ v y)))]

/-- The square of the canonical half density is the total-energy Jacobian
times the radial phase-space scale and the Cartesian normalization. -/
theorem halfDensity_momentumAt_sq (ϑ : Cutoff) (n : ℕ) (v : Space3) (y : ℝ) :
    halfDensity n (massAt ϑ y) (momentumAt ϑ v y).1 ^ 2 =
      massAt ϑ y ^ (2 * (n - 2)) *
        ((massAt ϑ y ^ 2 / (momentumAt ϑ v y).1) / (2 * Real.pi)^4) := by
  have hm := massAt_pos ϑ y
  have hE := (norm_nonneg v).trans_lt (momentumAt_future ϑ v y)
  unfold halfDensity
  rw [mul_pow, Real.sq_sqrt (by positivity), pow_mul']
  field_simp

end QG.Scalar.Scattering
