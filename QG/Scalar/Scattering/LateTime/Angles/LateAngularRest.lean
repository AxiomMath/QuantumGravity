import QG.Scalar.Scattering.LateTime.Angles.LateAngularRow
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationChart
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedOrdinary

/-! The active angular row in the common-total unit-rest chart. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical.LogMass

open private shellAt_leg_ne_zero_iff from QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedOrdinary
open private jac_pos_of_legs from QG.Scalar.Scattering.Radial.OccupationRestWaveLp

/-- The Cartesian row with the output half-density is the rest-fibre integral
with the input half-density and the mass factor. -/
theorem late_angular_rest (c : Constants) (ϑ : Cutoff) {m l n : ℕ}
    (K : KernelRS (2+m) (2+l)) (i : Spins (2+m)) (j : Spins (2+l))
    (U : Shell n × Shell (2+m) → ℂ) (k : Shell n) (v : Space3) (q : Shell (2+l))
    (hq : total q = (1,0)) (hne : ∀ a, q a ≠ 0) (y : ℝ) :
    let P := momentumAt ϑ v y
    let M := massAt ϑ y
    let Q := shellAt q M P
    (halfDensity (2+l) M P.1 : ℂ) * ((jac c Q : ℂ) * lateAngularRow c K i j U (k,c.hbar⁻¹ • Q)) =
      ∫ w, let p := shellAt w M P
        ((M^(m+l) : ℝ) : ℂ) * K p Q i j *
          (((halfDensity (2+m) M P.1 * jac c p : ℝ) : ℂ) * U (k,c.hbar⁻¹ • p))
        ∂occupationRestMeasure m := by
  intro P M Q
  have hP : P ∈ futureCone := momentumAt_future ϑ v y
  have hM : invariantMass P = M := invariantMass_momentumAt ϑ v y
  have htotal : total Q = P := total_shellAt_momentumAt ϑ q hq v y
  have hQ : ∀ a, Q a ≠ 0 := by
    intro a
    change shellAt q M P a ≠ 0
    rw [← hM]
    exact (shellAt_leg_ne_zero_iff q hP a).mpr (hne a)
  have hJ : (jac c Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (jac_pos_of_legs c hQ).ne'
  let F (p : Shell (2+m)) := K p Q i j * ((jac c p : ℂ) * U (k,c.hbar⁻¹ • p))
  have hrow : (jac c Q : ℂ) * lateAngularRow c K i j U (k,c.hbar⁻¹ • Q) =
      ∫ p, F p ∂occupationFibreMeasure m P := by
    simp only [lateAngularRow, smul_inv_smul₀ c.quantum.ne', htotal]
    rw [← mul_div_assoc]
    exact mul_div_cancel_left₀ _ hJ
  rw [hrow, occupationFibreMeasure_shellEquiv m P hP, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg (invariantMass_pos_of_future P hP).le _), integral_map_equiv]
  simp_rw [fixedTotalShellEquiv_apply, hM]
  rw [Algebra.smul_def]
  change (halfDensity (2+l) M P.1 : ℂ) *
      (((M^(2*m) : ℝ) : ℂ) * ∫ w, F (shellAt w M P) ∂occupationRestMeasure m) = _
  simp_rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun w => ?_
  simp only [F, halfDensity, Nat.add_sub_cancel_left, Complex.ofReal_mul, Complex.ofReal_pow,
    two_mul, pow_add]
  ring

end QG.Scalar.Scattering
