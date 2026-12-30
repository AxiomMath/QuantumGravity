import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleScreenOde

/-! Reduction of the weighted screen equation to the Cartesian curvature. -/

noncomputable section
open Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Geometry
open scoped Matrix

namespace QG.Scalar.Laboratory

open private freeMetricEntry freeMetricEntry_symm from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular
open private screenAxis from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
open private project_as_rank_one normal_dot_normal from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra

private def angularAccelerationLinear (c : Constants) (z : Amp) (p K : Four)
    (n : Space3) (r : ℝ) (l : Axis) : Four →L[ℝ] ℝ :=
  let h := fun i j x => freeMetricEntry c z x i j
  show Four →L[ℝ] ℝ from
    -(∑ j : Axis, ((fderiv ℝ (h l j) p K) • Gauge.coordinate j.succ +
      n j • (r • fderiv ℝ (fun x => fderiv ℝ (h l j) x K) p + fderiv ℝ (h l j) p))) +
    (2 : ℝ)⁻¹ • (∑ i : Axis, ∑ j : Axis,
      (d4 (h i j) l.succ p • (n j • Gauge.coordinate i.succ + n i • Gauge.coordinate j.succ) +
        (n i * n j) • (r • fderiv ℝ (d4 (h i j) l.succ) p)))

private theorem freeAngularAcceleration_apply (c : Constants) (z : Amp) (p K : Four)
    (n X : Space3) (r : ℝ) (l : Axis) :
    angularAccelerationLinear c z p K n r l (0,X) = freeAngularAcceleration c z p K n X r l := by
  have he : ((0,r • X) : Four) = r • ((0,X) : Four) := by simp [Prod.smul_mk]
  have hAt (j : Axis) : at4 ((0,X) : Four) j.succ = X j := rfl
  simp only [angularAccelerationLinear, freeAngularAcceleration, he, map_smul, smul_eq_mul,
    _root_.add_apply, _root_.neg_apply, _root_.sum_apply, _root_.smul_apply,
    Gauge.coordinate_apply, hAt]
  rw [div_eq_mul_inv, mul_comm _ ((2 : ℝ)⁻¹)]
  congr 2
  · exact Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem screen_support_annihilates_normal {n : Space3} (hn : ‖n‖ = 1)
    {S : Mat3} (hPS : Project n * S = S) (l : Axis) :
    ∑ i : Axis, S i l * n i = 0 := by
  let v : Axis → ℝ := fun i => n i
  have hP : v ᵥ* Project n = 0 := by
    rw [project_as_rank_one n hn, Matrix.vecMul_sub, Matrix.vecMul_one, vecMul_vecMulVec,
      show v ⬝ᵥ v = 1 from normal_dot_normal n hn, one_smul, sub_self]
  have h := congrFun (show v ᵥ* S = 0 by rw [← hPS, ← Matrix.vecMul_vecMul, hP, Matrix.zero_vecMul]) l
  simpa only [Matrix.vecMul, dotProduct, v, Pi.zero_apply, mul_comm] using h

private theorem freeAngularAcceleration_contract_axis (c : Constants) (z : Amp) (p K : Four)
    {n : Space3} (hn : ‖n‖ = 1) (r : ℝ) {S : Mat3} (hPS : Project n * S = S) :
    (∑ i : Axis, ∑ l : Axis, S i l * freeAngularAcceleration c z p K n (screenAxis n i) r l) =
      ∑ i : Axis, ∑ l : Axis, S i l * freeAngularAcceleration c z p K n (axis i) r l := by
  have he (i l : Axis) : freeAngularAcceleration c z p K n (screenAxis n i) r l =
      freeAngularAcceleration c z p K n (axis i) r l -
        n i * freeAngularAcceleration c z p K n n r l := by
    simp_rw [← freeAngularAcceleration_apply]
    rw [show ((0,screenAxis n i) : Four) = ((0,axis i) : Four) - n i • ((0,n) : Four) by
      simp [screenAxis, Prod.smul_mk, Prod.sub_def], map_sub, map_smul, smul_eq_mul]
  simp_rw [he, mul_sub, Finset.sum_sub_distrib, ← mul_assoc]
  suffices (∑ i : Axis, ∑ l : Axis, (S i l * n i) * freeAngularAcceleration c z p K n n r l) = 0 by
    rw [this, sub_zero]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, screen_support_annihilates_normal hn hPS, zero_mul,
    Finset.sum_const_zero]

/-- The free curvature term with the two optical slots held in Cartesian
directions. The symmetrization of the mixed term is implemented by the
symmetry of the final screen contraction. -/
def screenOpticalCurvature (c : Constants) (z : Amp) (p K : Four) (n : Space3) (S : Mat3) : ℝ :=
  let h := fun i l x => freeMetricEntry c z x i l
  ∑ i : Axis, ∑ l : Axis, S i l *
    (fderiv ℝ (fun x => fderiv ℝ (h i l) x K) p K -
      2 * (∑ j : Axis, n j * d4 (fun x => fderiv ℝ (h l j) x K) i.succ p) +
      (∑ a : Axis, ∑ b : Axis, n a * n b * d4 (d4 (h a b) l.succ) i.succ p))

private theorem freeAngularAcceleration_axis (c : Constants) {z : Amp} (hz : Annular z)
    (p K : Four) (n : Space3) (r : ℝ) (i l : Axis) :
    let h := fun a b x => freeMetricEntry c z x a b
    freeAngularAcceleration c z p K n (axis i) r l =
      -(fderiv ℝ (h i l) p K) -
      r * (∑ j : Axis, n j * d4 (fun x => fderiv ℝ (h l j) x K) i.succ p) -
      (∑ j : Axis, n j * d4 (h l j) i.succ p) +
      (∑ j : Axis, n j * d4 (h i j) l.succ p) +
      r / 2 * (∑ a : Axis, ∑ b : Axis, n a * n b * d4 (d4 (h a b) l.succ) i.succ p) := by
  intro h
  have hSym (a b : Axis) : h a b = h b a := funext fun x => freeMetricEntry_symm c hz x a b
  have hAx (j : Axis) : axis i j = if j = i then 1 else 0 := by
    simp [axis, PiLp.single_apply, eq_comm]
  have hW : ((0,r • axis i) : Four) = r • unit4 i.succ := by
    simp [unit4, Prod.smul_mk]
  have hY : ((0,axis i) : Four) = unit4 i.succ := rfl
  have hD (f : Four → ℝ) : fderiv ℝ f p (unit4 i.succ) = d4 f i.succ p := rfl
  have h₁ : (∑ j : Axis, axis i j * fderiv ℝ (h l j) p K) = fderiv ℝ (h i l) p K := by
    simp only [hAx, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hSym l i]
  have h₂ : (∑ a : Axis, ∑ b : Axis, (axis i a * n b + n a * axis i b) *
      d4 (h a b) l.succ p) = 2 * (∑ j : Axis, n j * d4 (h i j) l.succ p) := by
    simp only [add_mul, Finset.sum_add_distrib, hAx, ite_mul, mul_ite, one_mul, mul_one,
      zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [hSym _ i]
    ring
  dsimp only [h] at h₁ h₂ ⊢
  simp only [freeAngularAcceleration, hW, hY, map_smul, smul_eq_mul, hD,
    mul_add, Finset.sum_add_distrib, h₁, h₂]
  simp_rw [mul_left_comm _ r, ← Finset.mul_sum]
  ring

/-- In the symmetric screen contraction the derivatives of the generator
cancel, leaving the standard linearized optical curvature. -/
theorem screenOpticalDerivative_eq_curvature
    (c : Constants) {z : Amp} (hz : Annular z) (p K : Four) {n : Space3} (hn : ‖n‖ = 1)
    (r : ℝ) {S : Mat3} (hS : Sᵀ = S) (hPS : Project n * S = S) :
    let h := fun i l x => freeMetricEntry c z x i l
    r^2 * (∑ i : Axis, ∑ l : Axis, S i l * fderiv ℝ (fun x => fderiv ℝ (h i l) x K) p K) +
      2 * r * (∑ i : Axis, ∑ l : Axis, S i l *
        (fderiv ℝ (h i l) p K + freeAngularAcceleration c z p K n (screenAxis n i) r l)) =
      r^2 * screenOpticalCurvature c z p K n S := by
  intro h
  have hSwap :
      (∑ i : Axis, ∑ l : Axis, S i l * (∑ j : Axis, n j * d4 (h i j) l.succ p)) =
        ∑ i : Axis, ∑ l : Axis, S i l * (∑ j : Axis, n j * d4 (h l j) i.succ p) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
      congrArg (fun x : ℝ => x * _) (congrFun (congrFun hS i) l)
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [freeAngularAcceleration_contract_axis c z p K hn r hPS]
  simp_rw [freeAngularAcceleration_axis c hz]
  change _ = r^2 * (∑ i : Axis, ∑ l : Axis, S i l *
    (fderiv ℝ (fun x => fderiv ℝ (h i l) x K) p K -
      2 * (∑ j : Axis, n j * d4 (fun x => fderiv ℝ (h l j) x K) i.succ p) +
      (∑ a : Axis, ∑ b : Axis, n a * n b * d4 (d4 (h a b) l.succ) i.succ p)))
  dsimp only [h] at hSwap ⊢
  simp only [mul_add, mul_sub, mul_neg, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  simp_rw [mul_left_comm (S _ _) r, mul_left_comm (S _ _) (r / 2),
    mul_left_comm (S _ _) 2, ← Finset.mul_sum]
  rw [hSwap]
  ring


end QG.Scalar.Laboratory
