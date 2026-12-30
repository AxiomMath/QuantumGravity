import QG.Scalar.Scattering.Shifts.HardShiftChartInverse
import QG.Scalar.Scattering.Collision.Occupation.MarkedRestRadial
import QG.Scalar.Scattering.Collision.Angular.PairAngles
import QG.Scalar.Scattering.Radial.RadialHardDilation

/-! Zero recoil and positive dilation of the canonical nominal hard leg. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private nullVec_smul from QG.Scalar.Scattering.SoftLimits.Packets.Hard
open private rest_mem_cone from QG.Scalar.Scattering.Shifts.HardShiftGeometry
open private unitDirection_pos_smul from QG.Scalar.Scattering.Collision.Occupation.MarkedRestRadial
open private boostTo_scale_total from QG.Scalar.Scattering.PhaseSpace.PairFibreLorentz
open private boostTo_smul from QG.Scalar.Scattering.PhaseSpace.PairBoostScreen
open private rest_smul_total from QG.Scalar.Scattering.Radial.RadialHardDilation
open private direction_opposite_first from QG.Scalar.Scattering.PhaseSpace.Rest

/-- With the zero mark, the nominal emitter is the corresponding original hard leg. -/
theorem hardShift_nominal_zero (p : Shell 2) (hp : total p ∈ futureCone) (i : Fin 2) :
    nominal (Fin.snoc p (0 : Space3)) i = nullVec (p i) := by
  let P := total p
  let m := invariantMass P
  let k : Shell 3 := Fin.snoc p (0 : Space3)
  have hm : 0 < m := invariantMass_pos_of_future P hp
  obtain ⟨n, hn⟩ := pair_has_restAngle p hp
  have htotal : total k = P := by
    simp [k, total_shell_snoc, nullVec, P]
  have hrecoil : recoil k = (m, 0) := by
    have hlast : k 2 = 0 := Fin.snoc_last (α := fun _ : Fin 3 => Space3) 0 p
    rw [recoil, htotal, hlast, show nullVec (0 : Space3) = 0 by simp [nullVec],
      sub_zero, rest_totalMomentum P hp]
  have hfirst : k 0 = p 0 := Fin.snoc_apply_zero (α := fun _ : Fin 3 => Space3) 0 p
  have hdir : direction k = n.val := by
    rw [direction, htotal, hrecoil, rest_at_rest m hm, hfirst,
      congrFun hn 0, rest_boostedRestPair_spatial P hp, direction_opposite_first m hm]
  have hunit : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hleg : restLeg P n.val i = nullVec (opposite m n.val i) := by
    refine Prod.ext ?_ (show (restLeg P n.val i).2 = (nullVec (opposite m n.val i)).2 from rfl)
    have hneg : |(-m / 2 : ℝ)| = m / 2 := by
      rw [abs_of_neg (by linarith)]
      ring
    fin_cases i
    · change m / 2 = ‖(m / 2) • n.val‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hm), hunit, mul_one]
    · change m / 2 = ‖(-m / 2) • n.val‖
      rw [norm_smul, Real.norm_eq_abs, hneg, hunit, mul_one]
  change nominal k i = nullVec (p i)
  rw [nominal, htotal, hdir, hleg, congrFun hn i]
  exact Prod.ext (boostTo_null_energy P hp _) rfl

private theorem rest_smul_input (P : Four) (a : ℝ) (q : Four) :
    rest P (a • q) = a • rest P q :=
  boostTo_smul (P.1, -P.2) a q

private theorem hardShift_direction_smul {a : ℝ} (ha : 0 < a) (k : Shell 3)
    (hk : total k ∈ futureCone) (hq : total k - nullVec (k 2) ∈ futureCone) :
    direction (a • k) = direction k := by
  have hrecoil : recoil (a • k) = a • recoil k := by
    simp only [recoil, total_smul a ha.le, Pi.smul_apply, nullVec_smul a ha.le,
      ← smul_sub, rest_smul_total ha hk, rest_smul_input]
  have hr : recoil k ∈ futureCone := rest_mem_cone hk hq
  simp only [direction, hrecoil, total_smul a ha.le, Pi.smul_apply, nullVec_smul a ha.le,
    rest_smul_total ha hk, rest_smul_total ha hr, rest_smul_input, Prod.smul_snd,
    unitDirection_pos_smul a ha]

/-- Positive common dilation scales the nominal four-momentum of each emitter. -/
theorem hardShift_nominal_smul {a : ℝ} (ha : 0 < a) (k : Shell 3)
    (hk : total k ∈ futureCone) (hq : total k - nullVec (k 2) ∈ futureCone) (i : Fin 2) :
    nominal (a • k) i = a • nominal k i := by
  have hleg : restLeg (a • total k) (direction k) i = a • restLeg (total k) (direction k) i := by
    have hm := invariantMass_smul a ha.le (total k)
    apply Prod.ext
    · simp only [restLeg, Prod.smul_fst, smul_eq_mul, hm, mul_div_assoc]
    · fin_cases i
      · change (invariantMass (a • total k) / 2) • direction k =
          a • ((invariantMass (total k) / 2) • direction k)
        rw [hm, smul_smul, mul_div_assoc]
      · change (-invariantMass (a • total k) / 2) • direction k =
          a • ((-invariantMass (total k) / 2) • direction k)
        rw [hm, smul_smul, ← mul_div_assoc, mul_neg]
  rw [nominal, total_smul a ha.le, hardShift_direction_smul ha k hk hq, hleg,
    boostTo_scale_total ha (total k) hk, boostTo_smul]
  rfl

/-- The signed angular argument uses directions only and survives common dilation. -/
theorem hardShift_emissionAngle_smul {a : ℝ} (ha : 0 < a) (k : Shell 3)
    (hk : total k ∈ futureCone) (hq : total k - nullVec (k 2) ∈ futureCone) (i : Fin 2) :
    emissionAngle (a • k) i = emissionAngle k i := by
  simp only [emissionAngle, hardShift_nominal_smul ha k hk hq, Prod.smul_snd, Pi.smul_apply,
    unitDirection_pos_smul a ha]

end QG.Scalar.Scattering
