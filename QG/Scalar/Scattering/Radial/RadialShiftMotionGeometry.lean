import QG.Scalar.Scattering.Radial.RadialMotion
import QG.Scalar.Scattering.Reserves.ReserveHalfRotation
import QG.Scalar.Scattering.Shifts.HardShiftTensorTransport
import QG.Scalar.Scattering.Reserves.ReserveAxialCovariance

/-! Orthogonal covariance of the exact hard-shift sampling geometry. -/

noncomputable section
open MeasureTheory
open scoped Classical InnerProductSpace Matrix

namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel Canonical.HardShift
open QG.Scalar.Records (axisRotation entrance_TTproject_rotation)
open QG.Geometry (SpatialSimilarity)
open private reserveRotateFour reserve_total_rotate reserve_mass_rotate reserve_boost_rotate
  reserve_massShell_rotate from QG.Scalar.Scattering.Reserves.ReserveHalfRotation
open private hardShiftTurnLinear hardShiftTurnLinear_apply from QG.Scalar.Scattering.Shifts.HardShiftSpinMatrix
open private reserveAxialRankOne_rotation from QG.Scalar.Scattering.Reserves.ReserveAxialCovariance

variable (R : Space3 ≃ₗᵢ[ℝ] Space3)

private theorem null_rotate (v : Space3) :
    nullVec (R v) = reserveRotateFour R (nullVec v) := by simp [nullVec, reserveRotateFour]

private theorem rest_rotate (P q : Four) :
    rest (reserveRotateFour R P) (reserveRotateFour R q) = reserveRotateFour R (rest P q) := by
  simpa only [rest, reserveRotateFour, map_neg] using
    reserve_boost_rotate R (P.1, -P.2) q

private theorem unit_rotate (v : Space3) : unitDirection (R v) = R (unitDirection v) := by
  simp [unitDirection, map_smul]

private theorem radius_rotate (k : Shell 3) : radius (R ∘ k) = radius k := R.norm_map _
private theorem energy_rotate (k : Shell 3) : energy (R ∘ k) = energy k := by
  rw [energy, reserve_total_rotate]
  rfl

private theorem ratio_rotate (k : Shell 3) : Canonical.HardShift.ratio (R ∘ k) = Canonical.HardShift.ratio k := by
  rw [Canonical.HardShift.ratio, radius_rotate, energy_rotate]
  rfl

theorem shiftArguments_rotate (k : Shell 3) : arguments (R ∘ k) = arguments k := by
  unfold arguments Canonical.HardShift.mass
  rw [energy_rotate, radius_rotate, reserve_total_rotate, reserve_mass_rotate]

private theorem recoil_rotate (k : Shell 3) :
    recoil (R ∘ k) = reserveRotateFour R (recoil k) := by
  simp only [recoil, Function.comp_apply, reserve_total_rotate, null_rotate]
  rw [show reserveRotateFour R (total k) - reserveRotateFour R (nullVec (k 2)) =
    reserveRotateFour R (total k - nullVec (k 2)) by simp [reserveRotateFour], rest_rotate]

private theorem direction_rotate (k : Shell 3) : direction (R ∘ k) = R (direction k) := by
  simp only [direction, Function.comp_apply, recoil_rotate, reserve_total_rotate, null_rotate,
    rest_rotate]
  exact unit_rotate R _

private theorem restLeg_rotate (P : Four) (v : Space3) (j : Fin 2) :
    restLeg (reserveRotateFour R P) (R v) j = reserveRotateFour R (restLeg P v j) := by
  unfold restLeg
  rw [reserve_mass_rotate]
  refine Prod.ext rfl ?_
  fin_cases j <;> exact (map_smul R _ _).symm

private theorem nominal_rotate (k : Shell 3) (i : Fin 2) :
    nominal (R ∘ k) i = reserveRotateFour R (nominal k i) := by
  simp only [nominal, reserve_total_rotate, direction_rotate, restLeg_rotate, reserve_boost_rotate]

private theorem emissionAngle_rotate (k : Shell 3) (i : Fin 2) :
    emissionAngle (R ∘ k) i = emissionAngle k i := by
  simp only [emissionAngle, Function.comp_apply, nominal_rotate, reserveRotateFour, unit_rotate,
    R.inner_map_map]

private theorem shifted_rotate (c : Constants) (k : Shell 3) (i : Fin 2) (b : ℝ) :
    Canonical.HardShift.shifted c (R ∘ k) i b = reserveRotateFour R (Canonical.HardShift.shifted c k i b) := by
  simp only [Canonical.HardShift.shifted, radius_rotate, emissionAngle_rotate, logFactor, scale, energy_rotate,
    reserve_total_rotate]
  rfl

theorem shiftIncoming_rotate (c : Constants) (k : Shell 3) (i : Fin 2) (b : ℝ) (a : Angle) :
    incoming c (R ∘ k) i b (angleIsometry R a) = R ∘ incoming c k i b a := by
  funext j
  simp only [incoming, shifted_rotate, angleIsometry, restLeg_rotate, reserve_boost_rotate]
  rfl

def shiftSampleEquiv (R : Space3 ≃ₗᵢ[ℝ] Space3) : Sample ≃ᵐ Sample :=
  (MeasurableEquiv.refl ℝ).prodCongr
    { toFun := angleIsometry R
      invFun := angleIsometry R.symm
      left_inv := fun a => Subtype.ext (R.symm_apply_apply a.val)
      right_inv := fun a => Subtype.ext (R.apply_symm_apply a.val)
      measurable_toFun := (angleIsometry_measurePreserving R).measurable
      measurable_invFun := (angleIsometry_measurePreserving R.symm).measurable }

theorem shiftSampleEquiv_preserving :
    MeasurePreserving (shiftSampleEquiv R) sampleMeasure sampleMeasure :=
  (MeasurePreserving.id volume).prod (angleIsometry_measurePreserving R)

theorem shiftSampleGuard_rotate (c : Constants) (k : Shell 3) (i : Fin 2) (z : Sample) :
    (activeSample (R ∘ k) (shiftSampleEquiv R z) ∧ future (Canonical.HardShift.shifted c (R ∘ k) i z.1))
      ↔ (activeSample k z ∧ future (Canonical.HardShift.shifted c k i z.1)) := by
  have hf (P : Four) : future (reserveRotateFour R P) ↔ future P := by
    unfold future
    rw [reserve_mass_rotate]
    rfl
  change (|z.1| < 1/2 ∧ 1 - ⟪direction (R ∘ k), R z.2.val⟫_ℝ < Canonical.HardShift.ratio (R ∘ k) ^ 2) ∧
    future (Canonical.HardShift.shifted c (R ∘ k) i z.1) ↔ _
  rw [direction_rotate, R.inner_map_map, ratio_rotate, shifted_rotate, hf]
  rfl

theorem shiftAngular_rotate (k : Shell 3) (a : Angle) :
    angular (Canonical.HardShift.ratio (R ∘ k)) (direction (R ∘ k)) (angleIsometry R a) =
      angular (Canonical.HardShift.ratio k) (direction k) a := by
  rw [ratio_rotate, direction_rotate]
  have hcap (v : Angle) :
      capBump (Canonical.HardShift.ratio k) (R (direction k)) (angleIsometry R v) =
        capBump (Canonical.HardShift.ratio k) (direction k) v := by
    simp [capBump, angleIsometry, R.inner_map_map]
  unfold angular
  rw [hcap]
  congr 1
  let E : Angle ≃ᵐ Angle :=
    { toFun := angleIsometry R
      invFun := angleIsometry R.symm
      left_inv := fun v => Subtype.ext (R.symm_apply_apply v.val)
      right_inv := fun v => Subtype.ext (R.apply_symm_apply v.val)
      measurable_toFun := (angleIsometry_measurePreserving R).measurable
      measurable_invFun := (angleIsometry_measurePreserving R.symm).measurable }
  rw [← (angleIsometry_measurePreserving R).integral_comp E.measurableEmbedding]
  exact integral_congr_ae (ae_of_all _ hcap)

theorem shiftMarkGuard_rotate {c : Constants} {B : ℝ} (d : Data c B) (k : Shell 3) :
    (massShell (R ∘ k) ∧ d.mask (arguments (R ∘ k)) ≠ 0) ↔
      (massShell k ∧ d.mask (arguments k) ≠ 0) := by
  rw [reserve_massShell_rotate, shiftArguments_rotate]

private theorem screen_rotate (P q : Four) (v : Space3) :
    screenBoost (reserveRotateFour R P) (reserveRotateFour R q) (R v) = R (screenBoost P q v) := by
  have h0 : (0, R v) = reserveRotateFour R (0,v) := rfl
  unfold screenBoost
  rw [h0, reserve_boost_rotate, reserve_boost_rotate]
  simp only [reserveRotateFour, map_sub, map_smul]

private theorem turn_rotate (a b v : Space3) :
    turn (R a) (R b) (R v) = R (turn a b v) := by
  let skew (a b w : Space3) := ⟪a,w⟫_ℝ • b - ⟪b,w⟫_ℝ • a
  have hskew (w : Space3) : skew (R a) (R b) (R w) = R (skew a b w) := by
    simp only [skew, R.inner_map_map, map_sub, map_smul]
  change R v + skew (R a) (R b) (R v) +
      (1 + ⟪R a,R b⟫_ℝ)⁻¹ • skew (R a) (R b) (skew (R a) (R b) (R v)) =
    R (v + skew a b v + (1 + ⟪a,b⟫_ℝ)⁻¹ • skew a b (skew a b v))
  simp only [hskew, R.inner_map_map, map_add, map_smul]

private def screenLinear (P q : Four) : Space3 →ₗ[ℝ] Space3 :=
  let L := (innerSL ℝ P.2).toLinearMap
  let m := invariantMass P
  LinearMap.id + ((m⁻¹ • ((P.1 + m)⁻¹ • L)).smulRight P.2) -
    (((boostTo P q).1⁻¹ • (m⁻¹ • L)).smulRight (boostTo P q).2)

private theorem screenLinear_apply (P q : Four) (v : Space3) :
    screenLinear P q v = screenBoost P q v := by
  simp only [screenLinear, screenBoost, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.smulRight_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
    smul_eq_mul]
  change v + (_ * (_ * ⟪P.2,v⟫_ℝ)) • P.2 - (_ * (_ * ⟪P.2,v⟫_ℝ)) • (boostTo P q).2 =
    v + ((0 + ⟪P.2,v⟫_ℝ / (P.1 + invariantMass P)) / invariantMass P) • P.2 -
      ((P.1 * 0 + ⟪P.2,v⟫_ℝ) / invariantMass P / (boostTo P q).1) • (boostTo P q).2
  simp only [zero_add, mul_zero, div_eq_mul_inv]
  ac_rfl

def shiftSpinLinear (c : Constants) (k : Shell 3) (i j : Fin 2) (b : ℝ) (a : Angle) :
    Space3 →ₗ[ℝ] Space3 :=
  let P := Canonical.HardShift.shifted c k i b
  let initial := boostTo P (restLeg P a.val j)
  let finalRest := restLeg (recoil k) (direction k) j
  (screenLinear (total k) (boostTo (recoil k) finalRest)).comp
    ((screenLinear (recoil k) finalRest).comp
      ((hardShiftTurnLinear a.val (direction k)).comp (screenLinear (P.1,-P.2) initial)))

theorem shiftSpinLinear_axis (c : Constants) (k : Shell 3) (i j : Fin 2) (b : ℝ) (a : Angle)
    (l : Axis) :
    shiftSpinLinear c k i j b a (axis l) = spinVector c k i j b a l := by
  simp only [shiftSpinLinear, spinVector, LinearMap.comp_apply, screenLinear_apply,
    hardShiftTurnLinear_apply]

theorem shiftSpinLinear_rotate (c : Constants) (k : Shell 3) (i j : Fin 2) (b : ℝ) (a : Angle)
    (v : Space3) :
    shiftSpinLinear c (R ∘ k) i j b (angleIsometry R a) (R v) =
      R (shiftSpinLinear c k i j b a v) := by
  simp only [shiftSpinLinear, LinearMap.comp_apply, screenLinear_apply, hardShiftTurnLinear_apply,
    angleIsometry, shifted_rotate, reserve_total_rotate, recoil_rotate, direction_rotate,
    restLeg_rotate, reserve_boost_rotate]
  have hneg (P : Four) :
      ((reserveRotateFour R P).1, -(reserveRotateFour R P).2) =
        reserveRotateFour R (P.1,-P.2) := by simp [reserveRotateFour]
  simp only [hneg, screen_rotate, turn_rotate]

theorem shiftSoftTensor_rotate (P : Four) (v : Space3) :
    Tsoft (reserveRotateFour R P) (R v) = (axisRotation R).mat (Tsoft P v) := by
  unfold Tsoft
  change (P.1 - ⟪R P.2,R v⟫_ℝ)⁻¹ • TTproject (R v) (Matrix.of fun i j => R P.2 i * R P.2 j) = _
  rw [R.inner_map_map, ← reserveAxialRankOne_rotation, entrance_TTproject_rotation]
  simp only [SpatialSimilarity.mat, Matrix.mul_smul, Matrix.smul_mul]

theorem shiftSoft_rotate (k : Shell 3) (i : Fin 2) (u v : Axis) :
    soft (R ∘ k) i (.inl (u,v)) =
    ((axisRotation R).mat (Tsoft (nominal k i) (unitDirection (k 2)))) u v := by
  simp only [soft, Function.comp_apply, nominal_rotate, unit_rotate, shiftSoftTensor_rotate]

end QG.Scalar.Scattering.RadialMotion
